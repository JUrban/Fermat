(* ========================================================================= *)
(* Smooth (C-infinity) functions on euclidean space: iterated partial        *)
(* derivatives higher_partial l f (l a list of coordinate indices, innermost *)
(* last), smooth_on s f (every iterated partial is differentiable and        *)
(* continuous on s), vanishing of the partials off the closed support, and   *)
(* differentiation under the integral sign for a smooth function of compact  *)
(* support on real^1 x real^N, and smoothness in p of integral (\x. w x %    *)
(* f(pastecart (c x) p)), and a smooth radial bump function of compact       *)
(* support equal to 1 on the closed unit ball, and the Gaussian exp(--(pi *  *)
(* norm x pow 2)) as a Schwartz function (smooth, every iterated partial     *)
(* rapidly decreasing).                                                      *)
(*                                                                           *)
(* Theorems:                                                                 *)
(*   HAS_DERIV_AT_INTEGRAL_PROD_MK_OF_CONT_DIFF_OF_HAS_COMPACT_SUPPORT       *)
(*   ABS_ONE_SUB_EXP_INV_EQ_EXP_NEG_MUL_ABS_ONE_SUB_EXP_AND_CONT_DIFF        *)
(*   NORM_ONE_SUB_INV_EXP_AND_SQ_MUL_LOG_EQ_AND_CONT_DIFF                    *)
(*   EXISTS_HAS_COMPACT_SUPPORT_RE_NONNEG_APPLY_EQ_ONE_OF_NORM_LE_ONE        *)
(*   EXISTS_EUCLIDEAN_SPACE_APPLY_EQ_EXP_NEG_PI_MUL_NORM_SQ                  *)
(*   EXISTS_CONT_DIFF_ON_NORM_ONE_SUB_EXP_SQ_MUL_LOG_EQ_MUL_ADD              *)
(*   EXISTS_FORALL_NORM_POW_MUL_NORM_ITERATED_FDERIV_MUL_LOG_QUADRATIC_LE    *)
(*                                                                           *)
(* Helper, Lebesgue form:                                                    *)
(*   CONT_DIFF_INTEGRAL_SMUL_COMP_LEBESGUE                                   *)
(*                                                                           *)
(* Generic closure lemmas for smooth_on on open sets (constants, sums,       *)
(* products, real composition, real parts of holomorphic maps, log) are at   *)
(* top level; other helpers are local lets.                                  *)
(* New constants: higher_partial, smooth_on.                                 *)
(* ========================================================================= *)
(* Pruned for this repository: 46 of the 53 theorems of this file are kept.  *)

needs "Multivariate/transcendentals.ml";;
needs "Multivariate/realanalysis.ml";;
needs "Multivariate/cauchy.ml";;


(* ------------------------------------------------------------------------- *)
(* Iterated partial derivatives and smooth functions                         *)
(* ------------------------------------------------------------------------- *)

(* higher_partial (CONS i l) f is the partial derivative in the direction    *)
(* basis i of higher_partial l f (the Frechet derivative applied to basis i). *)
let higher_partial = new_recursive_definition list_RECURSION
 `(!f:real^M->real^N. higher_partial [] f = f) /\
  (!(i:num) l (f:real^M->real^N). higher_partial (CONS i l) f =
     \x:real^M. frechet_derivative (higher_partial l f) (at x) (basis i))`;;

let smooth_on = new_definition
 `smooth_on (s:real^M->bool) (f:real^M->real^N) <=>
    !l. ALL (\i:num. 1 <= i /\ i <= dimindex(:M)) l
        ==> (higher_partial l f) differentiable_on s /\
            (higher_partial l f) continuous_on s`;;

let HIGHER_PARTIAL_APPEND = prove
 (`!l m (f:real^M->real^N).
        higher_partial (APPEND l m) f = higher_partial l (higher_partial m f)`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[APPEND; higher_partial]);;

let SMOOTH_ON_HIGHER_PARTIAL = prove
 (`!s (f:real^M->real^N) l.
        smooth_on s f /\ ALL (\i:num. 1 <= i /\ i <= dimindex(:M)) l
        ==> smooth_on s (higher_partial l f)`,
  REWRITE_TAC[smooth_on; GSYM HIGHER_PARTIAL_APPEND] THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `APPEND l' (l:num list)`)
    THEN
  ASM_REWRITE_TAC[ALL_APPEND] THEN SIMP_TAC[]);;

(* Functions that agree on an open set have the same iterated partials       *)
(* there.                                                                    *)
let HIGHER_PARTIAL_TRANSFORM = prove
 (`!s (f:real^M->real^N) g.
      open s /\ (!y. y IN s ==> f y = g y)
      ==> !l x. x IN s ==> higher_partial l f x = higher_partial l g x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  LIST_INDUCT_TAC THEN ASM_SIMP_TAC[higher_partial] THEN
  REPEAT STRIP_TAC THEN AP_THM_TAC THEN REWRITE_TAC[frechet_derivative] THEN
  AP_TERM_TAC THEN ABS_TAC THEN EQ_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC HAS_DERIVATIVE_TRANSFORM_WITHIN_OPEN THENL
   [EXISTS_TAC `higher_partial t (f:real^M->real^N)`;
    EXISTS_TAC `higher_partial t (g:real^M->real^N)`] THEN
  EXISTS_TAC `s:real^M->bool` THEN ASM_SMT_TAC[]);;

(* Smoothness on a set is inherited by its subsets.                          *)
let SMOOTH_ON_SUBSET = prove
 (`!s t (f:real^M->real^N). smooth_on s f /\ t SUBSET s ==> smooth_on t f`,
  REWRITE_TAC[smooth_on] THEN
  MESON_TAC[DIFFERENTIABLE_ON_SUBSET; CONTINUOUS_ON_SUBSET]);;

(* ------------------------------------------------------------------------- *)
(* Partials vanish off the closed support                                    *)
(* ------------------------------------------------------------------------- *)

let HIGHER_PARTIAL_EQ_0_ON_OPEN = prove
 (`!f:real^M->real^N u l.
     open u /\ (!x. x IN u ==> f x = vec 0)
     ==> !x. x IN u ==> higher_partial l f x = vec 0`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[higher_partial] THENL [MESON_TAC[]; ALL_TAC] THEN
  STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN X_GEN_TAC `x:real^M` THEN DISCH_TAC THEN
  UNDISCH_TAC `open(u:real^M->bool)` THEN REWRITE_TAC[OPEN_CONTAINS_BALL] THEN
  DISCH_THEN(MP_TAC o SPEC `x:real^M`) THEN ASM_REWRITE_TAC[SUBSET; IN_BALL]
    THEN
  DISCH_THEN(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `frechet_derivative (higher_partial t (f:real^M->real^N)) (at x) =
    (\h. vec 0)` SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC FRECHET_DERIVATIVE_AT THEN
    MATCH_MP_TAC HAS_DERIVATIVE_TRANSFORM_AT THEN
    MAP_EVERY EXISTS_TAC [`\y:real^M. vec 0:real^N`; `d:real`] THEN
    ASM_REWRITE_TAC[HAS_DERIVATIVE_CONST] THEN ASM_MESON_TAC[DIST_SYM];
    REWRITE_TAC[]]);;

let HIGHER_PARTIAL_EQ_0_OUTSIDE_CLOSURE_SUPPORT = prove
 (`!f:real^M->real^N l x.
     ~(x IN closure{y | ~(f y = vec 0)}) ==> higher_partial l f x = vec 0`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`f:real^M->real^N`;
    `(:real^M) DIFF closure{y | ~((f:real^M->real^N) y = vec 0)}`;
    `l:num list`] HIGHER_PARTIAL_EQ_0_ON_OPEN) THEN
  REWRITE_TAC[GSYM closed; CLOSED_CLOSURE; IN_DIFF; IN_UNIV] THEN
  ANTS_TAC THENL
   [MP_TAC(ISPEC `{y | ~((f:real^M->real^N) y = vec 0)}` CLOSURE_SUBSET) THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[];
    ASM_MESON_TAC[]]);;

let COMPACT_SUPPORT_HIGHER_PARTIAL = prove
 (`!f:real^M->real^N l.
     compact(closure{x | ~(f x = vec 0)})
     ==> compact(closure{x | ~(higher_partial l f x = vec 0)})`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[COMPACT_CLOSURE] THEN
  MATCH_MP_TAC BOUNDED_SUBSET THEN
  EXISTS_TAC `closure{x | ~((f:real^M->real^N) x = vec 0)}` THEN
  ASM_SIMP_TAC[COMPACT_IMP_BOUNDED] THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `x:real^M` THEN
  ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`f:real^M->real^N`;
    `(:real^M) DIFF closure{x | ~((f:real^M->real^N) x = vec 0)}`;
    `l:num list`] HIGHER_PARTIAL_EQ_0_ON_OPEN) THEN
  REWRITE_TAC[GSYM closed; CLOSED_CLOSURE; IN_DIFF; IN_UNIV] THEN
  ANTS_TAC THENL
   [MP_TAC(ISPEC `{x | ~((f:real^M->real^N) x = vec 0)}` CLOSURE_SUBSET) THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[];
    ASM_MESON_TAC[]]);;


(* ------------------------------------------------------------------------- *)
(* The partial derivative in the first coordinate of real^1 x real^N         *)
(* ------------------------------------------------------------------------- *)

let PASTECART_VEC_0_EQ_DROP_MUL_BASIS_1 = prove
 (`!u:real^1. pastecart u (vec 0:real^N) = drop u % basis 1`,
  GEN_TAC THEN
  SIMP_TAC[CART_EQ; pastecart; LAMBDA_BETA; VECTOR_MUL_COMPONENT;
           BASIS_COMPONENT; VEC_COMPONENT; DIMINDEX_1; drop;
           DIMINDEX_FINITE_SUM] THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN ASM_CASES_TAC `i = 1` THEN
  ASM_SIMP_TAC[ARITH_RULE `1 <= i /\ ~(i = 1) ==> ~(i <= 1)`; LE_REFL;
               REAL_MUL_RID; REAL_MUL_RZERO]);;

let HAS_VECTOR_DERIVATIVE_PASTECART_HIGHER_PARTIAL_1 = prove
 (`!f:real^(1,N)finite_sum->real^E t y.
     f differentiable (at (pastecart t y))
     ==> ((\t. f(pastecart t y)) has_vector_derivative
          higher_partial [1] f (pastecart t y)) (at t)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[FRECHET_DERIVATIVE_WORKS] THEN
  REWRITE_TAC[higher_partial; has_vector_derivative] THEN
  ABBREV_TAC
   `D = frechet_derivative (f:real^(1,N)finite_sum->real^E)
                           (at (pastecart t y))` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `((\t:real^1. pastecart t (y:real^N)) has_derivative
                 (\u. pastecart u (vec 0))) (at t)` ASSUME_TAC THENL
   [MATCH_MP_TAC HAS_DERIVATIVE_PASTECART THEN
    REWRITE_TAC[HAS_DERIVATIVE_ID; HAS_DERIVATIVE_CONST];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\t:real^1. pastecart t (y:real^N)`;
                 `f:real^(1,N)finite_sum->real^E`;
                 `\u:real^1. pastecart u (vec 0:real^N)`;
                 `D:real^(1,N)finite_sum->real^E`; `t:real^1`]
         DIFF_CHAIN_AT) THEN
  ASM_REWRITE_TAC[o_DEF] THEN MATCH_MP_TAC EQ_IMP THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
  X_GEN_TAC `u:real^1` THEN
  REWRITE_TAC[PASTECART_VEC_0_EQ_DROP_MUL_BASIS_1] THEN
  ASM_SMT_TAC[has_derivative; LINEAR_CMUL]);;


(* ------------------------------------------------------------------------- *)
(* Differentiation under the integral sign                                   *)
(* ------------------------------------------------------------------------- *)

(* A mean value bound on segments, then the parametric integral over a box   *)
(* whose integrand has a parameter derivative uniformly continuous in the    *)
(* parameter (uniformly in the integration variable).                        *)
let DIFFERENTIABLE_BOUND_SEGMENT_LINEAR = prove
 (`!g:real^P->real^E g' L p q e.
     (!r. r IN segment[p,q] ==> (g has_derivative g' r) (at r)) /\
     linear L /\
     (!r u. r IN segment[p,q] ==> norm(g' r u - L u) <= e * norm u)
     ==> norm(g q - g p - L(q - p)) <= e * norm(q - p)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\r. (g:real^P->real^E) r - L r`;
                 `\r u. (g':real^P->real^P->real^E) r u - L u`;
                 `segment[p:real^P,q]`; `e:real`] DIFFERENTIABLE_BOUND) THEN
  REWRITE_TAC[CONVEX_SEGMENT] THEN ANTS_TAC THENL
   [CONJ_TAC THEN X_GEN_TAC `r:real^P` THEN DISCH_TAC THENL
     [MATCH_MP_TAC HAS_DERIVATIVE_AT_WITHIN THEN
      MATCH_MP_TAC HAS_DERIVATIVE_SUB THEN
      ASM_SIMP_TAC[HAS_DERIVATIVE_LINEAR; ETA_AX];
      SUBGOAL_THEN `linear((g':real^P->real^P->real^E) r)` ASSUME_TAC THENL
       [ASM_SMT_TAC[has_derivative]; ALL_TAC] THEN
      ASM_SIMP_TAC[ONORM_LE_EQ; LINEAR_COMPOSE_SUB; ETA_AX]];
    DISCH_THEN(MP_TAC o SPECL [`q:real^P`; `p:real^P`]) THEN
    REWRITE_TAC[ENDS_IN_SEGMENT] THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP LINEAR_SUB th]) THEN
    REWRITE_TAC[VECTOR_ARITH
     `(gq - lq) - (gp - lp):real^N = gq - gp - (lq - lp)`]]);;

let HAS_DERIVATIVE_INTEGRAL_INTERVAL_PARAMETER = prove
 (`!f:real^K->real^P->real^E f' a b.
     (!x p. x IN interval[a,b] ==> (f x has_derivative f' x p) (at p)) /\
     (!p. (\x. f x p) integrable_on interval[a,b]) /\
     (!p u. (\x. f' x p u) integrable_on interval[a,b]) /\
     (!e. &0 < e
          ==> ?d. &0 < d /\
                  !x p q u. x IN interval[a,b] /\ norm(q - p) < d
                            ==> norm(f' x q u - f' x p u) <= e * norm u)
     ==> !p. ((\p. integral (interval[a,b]) (\x. f x p)) has_derivative
              (\u. integral (interval[a,b]) (\x. f' x p u))) (at p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `p:real^P` THEN
  SUBGOAL_THEN `!x p. x IN interval[a:real^K,b]
                      ==> linear((f':real^K->real^P->real^P->real^E) x p)`
  ASSUME_TAC THENL [ASM_SMT_TAC[has_derivative]; ALL_TAC] THEN
  REWRITE_TAC[HAS_DERIVATIVE_AT_ALT] THEN CONJ_TAC THENL
   [REWRITE_TAC[linear] THEN CONJ_TAC THEN REPEAT GEN_TAC THEN
    ASM_SIMP_TAC[GSYM INTEGRAL_ADD; GSYM INTEGRAL_CMUL] THEN
    MATCH_MP_TAC INTEGRAL_EQ THEN X_GEN_TAC `x:real^K` THEN DISCH_TAC THEN
    ASM_SMT_TAC[LINEAR_ADD; LINEAR_CMUL];
    ALL_TAC] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `e / (content(interval[a:real^K,b]) + &1)`) THEN
  ASM_SIMP_TAC[REAL_LT_DIV; CONTENT_POS_LE;
               REAL_ARITH `&0 <= c:real ==> &0 < c + &1`] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `d:real` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `q:real^P` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[GSYM INTEGRAL_SUB; INTEGRABLE_SUB] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `(e / (content(interval[a:real^K,b]) + &1) * norm(q - p:real^P)) *
              content(interval[a:real^K,b])` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC HAS_INTEGRAL_BOUND THEN
    EXISTS_TAC `\x:real^K. (f:real^K->real^P->real^E) x q - f x p -
                           f' x p (q - p:real^P)` THEN
    ASM_SIMP_TAC[GSYM HAS_INTEGRAL_INTEGRAL; INTEGRABLE_SUB; REAL_LE_MUL;
                 REAL_LE_DIV; NORM_POS_LE; CONTENT_POS_LE; REAL_LT_IMP_LE;
                 REAL_ARITH `&0 <= c:real ==> &0 <= c + &1`] THEN
    X_GEN_TAC `x:real^K` THEN DISCH_TAC THEN
    MATCH_MP_TAC DIFFERENTIABLE_BOUND_SEGMENT_LINEAR THEN
    EXISTS_TAC `(f':real^K->real^P->real^P->real^E) x` THEN
    ASM_SIMP_TAC[] THEN REPEAT STRIP_TAC THEN REWRITE_TAC[ETA_AX] THEN
    ASM_SIMP_TAC[] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    TRANS_TAC REAL_LET_TRANS `norm(q - p:real^P)` THEN
    ASM_SMT_TAC[SEGMENT_BOUND];
    ONCE_REWRITE_TAC[REAL_ARITH `(a * n) * c:real = (a * c) * n`] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[NORM_POS_LE] THEN
    MP_TAC(ISPECL [`a:real^K`; `b:real^K`] CONTENT_POS_LE) THEN
    SPEC_TAC(`content(interval[a:real^K,b])`,`c:real`) THEN
    REPEAT STRIP_TAC THEN
    REWRITE_TAC[real_div; REAL_ARITH `(e * i) * c:real = (e * c) * i`] THEN
    REWRITE_TAC[GSYM real_div] THEN
    ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_ARITH `&0 <= c:real ==> &0 < c + &1`]
      THEN
    ASM_REAL_ARITH_TAC]);;

let UNIFORMLY_CONTINUOUS_ON_UNIV_BOUNDED_SUPPORT = prove
 (`!f:real^M->real^N.
     f continuous_on (:real^M) /\ bounded {x | ~(f x = vec 0)}
     ==> f uniformly_continuous_on (:real^M)`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[BOUNDED_POS; IN_ELIM_THM]) THEN
  DISCH_THEN(X_CHOOSE_THEN `B:real` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`f:real^M->real^N`; `cball(vec 0:real^M,B + &1)`]
         COMPACT_UNIFORMLY_CONTINUOUS) THEN
  ANTS_TAC THENL
   [ASM_MESON_TAC[CONTINUOUS_ON_SUBSET; SUBSET_UNIV; COMPACT_CBALL];
    ALL_TAC] THEN
  REWRITE_TAC[uniformly_continuous_on; IN_UNIV; IN_CBALL_0] THEN
  DISCH_TAC THEN X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `e:real`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `min (d:real) (&1)` THEN ASM_REWRITE_TAC[REAL_LT_MIN; REAL_LT_01]
    THEN
  MAP_EVERY X_GEN_TAC [`x:real^M`; `y:real^M`] THEN STRIP_TAC THEN
  ASM_CASES_TAC `norm(x:real^M) <= B \/ norm(y:real^M) <= B` THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `dist(y:real^M,x) < &1` THEN
    UNDISCH_TAC `norm(x:real^M) <= B \/ norm(y:real^M) <= B` THEN
    REWRITE_TAC[dist] THEN CONV_TAC NORM_ARITH;
    SUBGOAL_THEN `(f:real^M->real^N) x = vec 0 /\ f y = vec 0`
     (fun th -> ASM_REWRITE_TAC[th; DIST_REFL]) THEN
    ASM_MESON_TAC[]]);;

let INTEGRAL_UNIV_EQ_INTERVAL_OF_VANISHING = prove
 (`!g:real^N->real^E a b.
     g integrable_on interval[a,b] /\
     (!y. ~(y IN interval[a,b]) ==> g y = vec 0)
     ==> integral (:real^N) g = integral (interval[a,b]) g`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC INTEGRAL_UNIQUE THEN
  MATCH_MP_TAC HAS_INTEGRAL_ON_SUPERSET THEN
  EXISTS_TAC `interval[a:real^N,b]` THEN
  ASM_REWRITE_TAC[SUBSET_UNIV; GSYM HAS_INTEGRAL_INTEGRAL]);;


(* ------------------------------------------------------------------------- *)
(* Smooth functions of compact support on real^1 x real^N                    *)
(* ------------------------------------------------------------------------- *)

(* The derivative in the first coordinate is higher_partial [1]; compact     *)
(* support is a compact closure of the support.                              *)
let HAS_VECTOR_DERIVATIVE_INTEGRAL_PASTECART_SMOOTH_ON = prove
 (`!f:real^(1,N)finite_sum->real^E t.
     smooth_on (:real^(1,N)finite_sum) f /\
     compact(closure{x | ~(f x = vec 0)})
     ==> ((\t. integral (:real^N) (\y. f(pastecart t y))) has_vector_derivative
          integral (:real^N) (\y. higher_partial [1] f (pastecart t y))) (at
            t)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `D = higher_partial [1] (f:real^(1,N)finite_sum->real^E)` THEN
  SUBGOAL_THEN
   `(!z. (f:real^(1,N)finite_sum->real^E) differentiable (at z)) /\
    f continuous_on (:real^(1,N)finite_sum) /\
    (D:real^(1,N)finite_sum->real^E) continuous_on (:real^(1,N)finite_sum)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `smooth_on (:real^(1,N)finite_sum)
                           (f:real^(1,N)finite_sum->real^E)` THEN
    REWRITE_TAC[smooth_on] THEN
    DISCH_THEN(fun th -> MP_TAC(SPEC `[]:num list` th) THEN
                         MP_TAC(SPEC `[1]` th)) THEN
    EXPAND_TAC "D" THEN REWRITE_TAC[ALL; higher_partial] THEN
    SIMP_TAC[DIMINDEX_GE_1; LE_REFL; DIFFERENTIABLE_ON_EQ_DIFFERENTIABLE_AT;
             OPEN_UNIV; IN_UNIV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?a:real^N. !s y. ~(y IN interval[--a,a])
                     ==> (f:real^(1,N)finite_sum->real^E)(pastecart s y) = vec
                       0 /\
                         (D:real^(1,N)finite_sum->real^E)(pastecart s y) = vec
                           0`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPEC
     `{y:real^N | ?s:real^1. pastecart s y IN
          closure{x | ~((f:real^(1,N)finite_sum->real^E) x = vec 0)}}`
     BOUNDED_SUBSET_CLOSED_INTERVAL_SYMMETRIC) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC BOUNDED_SUBSET THEN
      EXISTS_TAC `IMAGE (sndcart:real^(1,N)finite_sum->real^N)
        (closure{x | ~((f:real^(1,N)finite_sum->real^E) x = vec 0)})` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC COMPACT_IMP_BOUNDED THEN
        MATCH_MP_TAC COMPACT_LINEAR_IMAGE THEN
        ASM_REWRITE_TAC[LINEAR_SNDCART];
        REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_IMAGE] THEN
        MESON_TAC[SNDCART_PASTECART]];
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `a:real^N` THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN DISCH_TAC THEN
      REPEAT GEN_TAC THEN DISCH_TAC THEN EXPAND_TAC "D" THEN CONJ_TAC THENL
       [MP_TAC(ISPECL [`f:real^(1,N)finite_sum->real^E`; `[]:num list`;
                       `pastecart (s:real^1) (y:real^N)`]
               HIGHER_PARTIAL_EQ_0_OUTSIDE_CLOSURE_SUPPORT) THEN
        REWRITE_TAC[higher_partial] THEN ASM_SMT_TAC[];
        MATCH_MP_TAC HIGHER_PARTIAL_EQ_0_OUTSIDE_CLOSURE_SUPPORT THEN
        ASM_MESON_TAC[]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g:real^(1,N)finite_sum->real^E s.
       g continuous_on (:real^(1,N)finite_sum)
       ==> (\y:real^N. g(pastecart s y)) continuous_on (:real^N)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(\y:real^N. (g:real^(1,N)finite_sum->real^E)(pastecart s y)) =
                  g o (\y. pastecart s y)` SUBST1_TAC THENL
     [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_ON_PASTECART THEN
      REWRITE_TAC[CONTINUOUS_ON_CONST; CONTINUOUS_ON_ID];
      ASM_MESON_TAC[CONTINUOUS_ON_SUBSET; SUBSET_UNIV]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g:real^(1,N)finite_sum->real^E s.
       g continuous_on (:real^(1,N)finite_sum) /\
       (!y. ~(y IN interval[--a,a]) ==> g(pastecart s y) = vec 0)
       ==> integral (:real^N) (\y. g(pastecart s y)) =
           integral (interval[--a,a]) (\y. g(pastecart s y))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC INTEGRAL_UNIV_EQ_INTERVAL_OF_VANISHING THEN
    ASM_SIMP_TAC[] THEN MATCH_MP_TAC INTEGRABLE_CONTINUOUS THEN
    ASM_SMT_TAC[CONTINUOUS_ON_SUBSET; SUBSET_UNIV];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  REWRITE_TAC[has_vector_derivative] THEN
  MP_TAC(ISPECL
   [`\(y:real^N) (s:real^1). (f:real^(1,N)finite_sum->real^E)(pastecart s y)`;
    `\(y:real^N) (s:real^1) (u:real^1).
        drop u % (D:real^(1,N)finite_sum->real^E)(pastecart s y)`;
    `--a:real^N`; `a:real^N`] HAS_DERIVATIVE_INTEGRAL_INTERVAL_PARAMETER) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
  [REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "D" THEN
    REWRITE_TAC[GSYM has_vector_derivative] THEN
    MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_PASTECART_HIGHER_PARTIAL_1 THEN
    ASM_REWRITE_TAC[];
    GEN_TAC THEN MATCH_MP_TAC INTEGRABLE_CONTINUOUS THEN
    ASM_SMT_TAC[CONTINUOUS_ON_SUBSET; SUBSET_UNIV];
    REPEAT GEN_TAC THEN MATCH_MP_TAC INTEGRABLE_CMUL THEN
    MATCH_MP_TAC INTEGRABLE_CONTINUOUS THEN
    ASM_SMT_TAC[CONTINUOUS_ON_SUBSET; SUBSET_UNIV];
    SUBGOAL_THEN
   `(D:real^(1,N)finite_sum->real^E) uniformly_continuous_on
    (:real^(1,N)finite_sum)` MP_TAC THENL
   [MATCH_MP_TAC UNIFORMLY_CONTINUOUS_ON_UNIV_BOUNDED_SUPPORT THEN
    ASM_REWRITE_TAC[GSYM COMPACT_CLOSURE] THEN EXPAND_TAC "D" THEN
    MATCH_MP_TAC COMPACT_SUPPORT_HIGHER_PARTIAL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[uniformly_continuous_on; IN_UNIV] THEN DISCH_TAC THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `e:real`) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `d:real` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM VECTOR_SUB_LDISTRIB; NORM_MUL; GSYM NORM_1] THEN
  ONCE_REWRITE_TAC[REAL_ARITH `n * x <= e * n <=> n * x <= n * e:real`] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[NORM_POS_LE] THEN
  MATCH_MP_TAC REAL_LT_IMP_LE THEN REWRITE_TAC[GSYM dist] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[dist; PASTECART_SUB; VECTOR_SUB_REFL; NORM_PASTECART_0]];
  DISCH_THEN(MP_TAC o SPEC `t:real^1`) THEN MATCH_MP_TAC EQ_IMP THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
  X_GEN_TAC `u:real^1` THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC INTEGRAL_CMUL THEN MATCH_MP_TAC INTEGRABLE_CONTINUOUS THEN
  ASM_SMT_TAC[CONTINUOUS_ON_SUBSET; SUBSET_UNIV]]);;


(* ------------------------------------------------------------------------- *)
(* Smoothness of parametric integrals (Lebesgue form)                        *)
(* ------------------------------------------------------------------------- *)

(* The Frechet derivative as a sum of first partials, uniform continuity of  *)
(* the derivative of a smooth function of compact support, differentiation   *)
(* under the integral sign for                                               *)
(*   p |-> integral (\x. w x % f(pastecart (c x) p))                         *)
(* (w continuous with compact support, c continuous, f smooth with compact   *)
(* support), its iterated partials, and smoothness.                          *)

let PASTECART_VEC_0_BASIS = prove
 (`!i. 1 <= i /\ i <= dimindex(:P)
       ==> pastecart (vec 0:real^M) (basis i:real^P) =
           basis (dimindex(:M) + i)`,
  REPEAT STRIP_TAC THEN
  SIMP_TAC[CART_EQ; pastecart; LAMBDA_BETA; DIMINDEX_FINITE_SUM] THEN
  X_GEN_TAC `j:num` THEN STRIP_TAC THEN
  SUBGOAL_THEN `(basis (dimindex(:M) + i):real^(M,P)finite_sum) $ j =
                (if j = dimindex(:M) + i then &1 else &0)` SUBST1_TAC THENL
   [MATCH_MP_TAC BASIS_COMPONENT THEN ASM_REWRITE_TAC[DIMINDEX_FINITE_SUM];
    ALL_TAC] THEN
  COND_CASES_TAC THENL
   [REWRITE_TAC[VEC_COMPONENT] THEN
    ASM_SIMP_TAC[ARITH_RULE `(j:num) <= m /\ 1 <= i ==> ~(j = m + i)`];
    ALL_TAC] THEN
  SUBGOAL_THEN `(basis i:real^P) $ (j - dimindex(:M)) =
                (if j - dimindex(:M) = i then &1 else &0)` SUBST1_TAC THENL
   [MATCH_MP_TAC BASIS_COMPONENT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[ARITH_RULE `~((j:num) <= m) ==> (j - m = i <=> j = m + i)`]);;

let FRECHET_DERIVATIVE_EQ_VSUM_HIGHER_PARTIAL = prove
 (`!f:real^M->real^N z v.
     f differentiable (at z)
     ==> frechet_derivative f (at z) v =
         vsum(1..dimindex(:M)) (\j. v$j % higher_partial [j] f z)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[higher_partial] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP LINEAR_FRECHET_DERIVATIVE) THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [GSYM BASIS_EXPANSION] THEN
  ASM_SIMP_TAC[LINEAR_VSUM_MUL; FINITE_NUMSEG]);;

let UNIFORMLY_CONTINUOUS_ON_FINITE_FAMILY = prove
 (`!(f:A->real^M->real^N) s k.
     FINITE k /\ (!i. i IN k ==> f i uniformly_continuous_on s)
     ==> !e. &0 < e
             ==> ?d. &0 < d /\
                     !i x x'. i IN k /\ x IN s /\ x' IN s /\ dist(x',x) < d
                              ==> dist(f i x',f i x) < e`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  REWRITE_TAC[NOT_IN_EMPTY] THEN CONJ_TAC THENL
   [MESON_TAC[REAL_LT_01]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:A`; `k:A->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN STRIP_TAC THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `?d1. &0 < d1 /\
         !x x'. x IN s /\ x' IN s /\ dist(x',x) < d1
                ==> dist((f:A->real^M->real^N) a x',f a x) < e`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[uniformly_continuous_on]; ALL_TAC] THEN
  SUBGOAL_THEN
   `?d2. &0 < d2 /\
         !i x x'. i IN k /\ x IN s /\ x' IN s /\ dist(x',x) < d2
                  ==> dist((f:A->real^M->real^N) i x',f i x) < e`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  EXISTS_TAC `min d1 d2:real` THEN
  ASM_REWRITE_TAC[REAL_LT_MIN; IN_INSERT] THEN ASM_SMT_TAC[]);;

let FRECHET_DERIVATIVE_UNIFORM_SMOOTH_ON = prove
 (`!f:real^N->real^E.
     smooth_on (:real^N) f /\ compact(closure{z | ~(f z = vec 0)})
     ==> !e. &0 < e
             ==> ?d. &0 < d /\
                     !z z' v. dist(z',z) < d
                              ==> norm(frechet_derivative f (at z') v -
                                       frechet_derivative f (at z) v)
                                  <= e * norm v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!z. (f:real^N->real^E) differentiable (at z)` ASSUME_TAC
  THENL
   [UNDISCH_TAC `smooth_on (:real^N) (f:real^N->real^E)` THEN
    REWRITE_TAC[smooth_on] THEN DISCH_THEN(MP_TAC o SPEC `[]:num list`) THEN
    SIMP_TAC[ALL; higher_partial; DIFFERENTIABLE_ON_EQ_DIFFERENTIABLE_AT;
             OPEN_UNIV; IN_UNIV];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\j. higher_partial [j] (f:real^N->real^E)`; `(:real^N)`;
                 `1..dimindex(:N)`] UNIFORMLY_CONTINUOUS_ON_FINITE_FAMILY) THEN
  REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG; IN_UNIV] THEN ANTS_TAC THENL
   [X_GEN_TAC `j:num` THEN STRIP_TAC THEN
    MATCH_MP_TAC UNIFORMLY_CONTINUOUS_ON_UNIV_BOUNDED_SUPPORT THEN
    CONJ_TAC THENL
     [UNDISCH_TAC `smooth_on (:real^N) (f:real^N->real^E)` THEN
      REWRITE_TAC[smooth_on] THEN DISCH_THEN(MP_TAC o SPEC `[j:num]`) THEN
      ASM_SIMP_TAC[ALL];
      REWRITE_TAC[GSYM COMPACT_CLOSURE] THEN
      MATCH_MP_TAC COMPACT_SUPPORT_HIGHER_PARTIAL THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_TAC THEN X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `e / &(dimindex(:N))`) THEN
  ASM_SIMP_TAC[REAL_LT_DIV; REAL_OF_NUM_LT; DIMINDEX_GE_1;
               ARITH_RULE `1 <= n ==> 0 < n`] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `d:real` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`z:real^N`; `z':real^N`; `v:real^N`] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[FRECHET_DERIVATIVE_EQ_VSUM_HIGHER_PARTIAL; GSYM VSUM_SUB;
               FINITE_NUMSEG; GSYM VECTOR_SUB_LDISTRIB] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `sum(1..dimindex(:N)) (\j. norm(v:real^N) * e / &(dimindex(:N)))`
  THEN CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_NORM_LE THEN
    REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG; NORM_MUL] THEN
    X_GEN_TAC `j:num` THEN STRIP_TAC THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN
    ASM_SIMP_TAC[REAL_ABS_POS; NORM_POS_LE; COMPONENT_LE_NORM] THEN
    MATCH_MP_TAC REAL_LT_IMP_LE THEN REWRITE_TAC[GSYM dist] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[SUM_CONST_NUMSEG; ADD_SUB] THEN
    SIMP_TAC[REAL_OF_NUM_LT; DIMINDEX_GE_1; ARITH_RULE `1 <= n ==> 0 < n`;
             REAL_FIELD `&0 < n ==> n * (x * e / n) = e * x`; REAL_LE_REFL]]);;

let CONTINUOUS_ON_FRECHET_DERIVATIVE_SMOOTH_ON = prove
 (`!f:real^N->real^E v.
     smooth_on (:real^N) f
     ==> (\z. frechet_derivative f (at z) v) continuous_on (:real^N)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[smooth_on] THEN DISCH_TAC THEN
  SUBGOAL_THEN `!z. (f:real^N->real^E) differentiable (at z)` ASSUME_TAC
  THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `[]:num list`) THEN
    SIMP_TAC[ALL; higher_partial; DIFFERENTIABLE_ON_EQ_DIFFERENTIABLE_AT;
             OPEN_UNIV; IN_UNIV];
    ALL_TAC] THEN
  ASM_SIMP_TAC[FRECHET_DERIVATIVE_EQ_VSUM_HIGHER_PARTIAL] THEN
  MATCH_MP_TAC CONTINUOUS_ON_VSUM THEN
  REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN
  X_GEN_TAC `j:num` THEN STRIP_TAC THEN MATCH_MP_TAC CONTINUOUS_ON_CMUL THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `[j:num]`) THEN ASM_SIMP_TAC[ALL; ETA_AX]);;

let HAS_DERIVATIVE_PASTECART_RIGHT_COMP = prove
 (`!f:real^(M,P)finite_sum->real^E y p.
     f differentiable (at (pastecart y p))
     ==> ((\p. f(pastecart y p)) has_derivative
          (\u. frechet_derivative f (at (pastecart y p)) (pastecart (vec 0) u)))
         (at p)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\p. (f:real^(M,P)finite_sum->real^E)(pastecart y p)) =
                f o (\p. pastecart y p)` SUBST1_TAC THENL
   [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(\u. frechet_derivative (f:real^(M,P)finite_sum->real^E)
           (at (pastecart y p)) (pastecart (vec 0) u)) =
    frechet_derivative f (at (pastecart y p)) o
    (\u:real^P. pastecart (vec 0:real^M) u)` SUBST1_TAC THENL
   [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
  MATCH_MP_TAC DIFF_CHAIN_AT THEN CONJ_TAC THENL
   [MATCH_MP_TAC HAS_DERIVATIVE_PASTECART THEN
    REWRITE_TAC[HAS_DERIVATIVE_CONST; HAS_DERIVATIVE_ID];
    ASM_REWRITE_TAC[GSYM FRECHET_DERIVATIVE_WORKS]]);;

let HAS_DERIVATIVE_INTEGRAL_SMUL_COMP = prove
 (`!(w:real^K->real) (c:real^K->real^M) (f:real^(M,P)finite_sum->real^E) p.
     (lift o w) continuous_on (:real^K) /\ compact(closure{x | ~(w x = &0)}) /\
     c continuous_on (:real^K) /\
     smooth_on (:real^(M,P)finite_sum) f /\
     compact(closure{z | ~(f z = vec 0)})
     ==> ((\p. integral (:real^K) (\x. w x % f(pastecart (c x) p)))
          has_derivative
          (\u. integral (:real^K)
                 (\x. w x % frechet_derivative f (at (pastecart (c x) p))
                                (pastecart (vec 0) u)))) (at p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!z. (f:real^(M,P)finite_sum->real^E) differentiable (at z)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `smooth_on (:real^(M,P)finite_sum)
                           (f:real^(M,P)finite_sum->real^E)` THEN
    REWRITE_TAC[smooth_on] THEN DISCH_THEN(MP_TAC o SPEC `[]:num list`) THEN
    SIMP_TAC[ALL; higher_partial; DIFFERENTIABLE_ON_EQ_DIFFERENTIABLE_AT;
             OPEN_UNIV; IN_UNIV];
    ALL_TAC] THEN
  SUBGOAL_THEN `?a:real^K. !x. ~(x IN interval[--a,a])
                             ==> (w:real^K->real) x = &0`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPEC `closure{x:real^K | ~((w:real^K->real) x = &0)}`
      BOUNDED_SUBSET_CLOSED_INTERVAL_SYMMETRIC) THEN
    ASM_SIMP_TAC[COMPACT_IMP_BOUNDED] THEN MATCH_MP_TAC MONO_EXISTS THEN
    X_GEN_TAC `a:real^K` THEN REWRITE_TAC[SUBSET] THEN DISCH_TAC THEN
    X_GEN_TAC `x:real^K` THEN ASM_CASES_TAC `(w:real^K->real) x = &0` THEN
    ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    MATCH_MP_TAC(REWRITE_RULE[SUBSET] CLOSURE_SUBSET) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `?B. &0 < B /\ !x:real^K. abs((w:real^K->real) x) <= B`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPEC `IMAGE (lift o (w:real^K->real)) (interval[--a,a])`
      COMPACT_IMP_BOUNDED) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC COMPACT_CONTINUOUS_IMAGE THEN
      REWRITE_TAC[COMPACT_INTERVAL] THEN
      ASM_SMT_TAC[CONTINUOUS_ON_SUBSET; SUBSET_UNIV];
      ALL_TAC] THEN
    REWRITE_TAC[BOUNDED_POS; FORALL_IN_IMAGE; o_THM; NORM_LIFT] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `B:real` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:real^K` THEN
    ASM_CASES_TAC `x IN interval[--a:real^K,a]` THEN
    ASM_SIMP_TAC[REAL_ABS_NUM; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(g:real^(M,P)finite_sum->real^E) p.
       g continuous_on (:real^(M,P)finite_sum)
       ==> (\x. w x % g(pastecart (c x) p)) continuous_on (:real^K)`
  (LABEL_TAC "cont") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTINUOUS_ON_MUL THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(\x. (g:real^(M,P)finite_sum->real^E)(pastecart (c x) p)) =
                  g o (\x:real^K. pastecart (c x) p)` SUBST1_TAC THENL
     [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_ON_PASTECART THEN
      ASM_REWRITE_TAC[CONTINUOUS_ON_CONST; ETA_AX];
      ASM_SMT_TAC[CONTINUOUS_ON_SUBSET; SUBSET_UNIV]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(g:real^(M,P)finite_sum->real^E) p.
       g continuous_on (:real^(M,P)finite_sum)
       ==> integral (:real^K) (\x. w x % g(pastecart (c x) p)) =
           integral (interval[--a,a]) (\x. w x % g(pastecart (c x) p))`
  (LABEL_TAC "box") THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC INTEGRAL_UNIV_EQ_INTERVAL_OF_VANISHING THEN
    ASM_SIMP_TAC[VECTOR_MUL_LZERO] THEN MATCH_MP_TAC INTEGRABLE_CONTINUOUS THEN
    MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `(:real^K)` THEN
    ASM_SIMP_TAC[SUBSET_UNIV];
    ALL_TAC] THEN
  SUBGOAL_THEN `(f:real^(M,P)finite_sum->real^E) continuous_on
                (:real^(M,P)finite_sum)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[DIFFERENTIABLE_IMP_CONTINUOUS_ON;
                 DIFFERENTIABLE_ON_EQ_DIFFERENTIABLE_AT; OPEN_UNIV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. integral (:real^K) (\x. w x % (f:real^(M,P)finite_sum->real^E)
                                        (pastecart (c x) p)) =
        integral (interval[--a,a]) (\x. w x % f(pastecart (c x) p))`
  (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN USE_THEN "box" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p u. integral (:real^K)
            (\x. w x % frechet_derivative (f:real^(M,P)finite_sum->real^E)
                         (at (pastecart (c x) p)) (pastecart (vec 0) u)) =
          integral (interval[--a,a])
            (\x. w x % frechet_derivative f (at (pastecart (c x) p))
                         (pastecart (vec 0) u))`
  (fun th -> REWRITE_TAC[th]) THENL
   [REPEAT GEN_TAC THEN
    USE_THEN "box" (MP_TAC o SPECL
     [`\z. frechet_derivative (f:real^(M,P)finite_sum->real^E) (at z)
             (pastecart (vec 0) (u:real^P))`; `p:real^P`]) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[CONTINUOUS_ON_FRECHET_DERIVATIVE_SMOOTH_ON];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\(x:real^K) (p:real^P).
       w x % (f:real^(M,P)finite_sum->real^E)(pastecart (c x) p)`;
    `\(x:real^K) (p:real^P) (u:real^P).
       w x % frechet_derivative (f:real^(M,P)finite_sum->real^E)
               (at (pastecart (c x) p)) (pastecart (vec 0) u)`;
    `--a:real^K`; `a:real^K`] HAS_DERIVATIVE_INTEGRAL_INTERVAL_PARAMETER) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC HAS_DERIVATIVE_CMUL THEN
      MATCH_MP_TAC HAS_DERIVATIVE_PASTECART_RIGHT_COMP THEN ASM_REWRITE_TAC[];
      REPEAT GEN_TAC THEN MATCH_MP_TAC INTEGRABLE_CONTINUOUS THEN
      MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `(:real^K)` THEN
      REWRITE_TAC[SUBSET_UNIV] THEN USE_THEN "cont" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      REPEAT GEN_TAC THEN MATCH_MP_TAC INTEGRABLE_CONTINUOUS THEN
      MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `(:real^K)` THEN
      REWRITE_TAC[SUBSET_UNIV] THEN
      USE_THEN "cont" (MP_TAC o SPECL
       [`\z. frechet_derivative (f:real^(M,P)finite_sum->real^E) (at z)
               (pastecart (vec 0) (u:real^P))`; `p:real^P`]) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_SIMP_TAC[CONTINUOUS_ON_FRECHET_DERIVATIVE_SMOOTH_ON];
      X_GEN_TAC `e:real` THEN DISCH_TAC THEN
      MP_TAC(ISPEC `f:real^(M,P)finite_sum->real^E`
        FRECHET_DERIVATIVE_UNIFORM_SMOOTH_ON) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `(e:real) / B`) THEN
      ASM_SIMP_TAC[REAL_LT_DIV] THEN MATCH_MP_TAC MONO_EXISTS THEN
      X_GEN_TAC `d:real` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      MAP_EVERY X_GEN_TAC [`x:real^K`; `p:real^P`; `q:real^P`; `u:real^P`]
      THEN STRIP_TAC THEN
      REWRITE_TAC[GSYM VECTOR_SUB_LDISTRIB; NORM_MUL] THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `B * e / B * norm(u:real^P)` THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL2 THEN
        ASM_REWRITE_TAC[REAL_ABS_POS; NORM_POS_LE] THEN
        FIRST_X_ASSUM(MP_TAC o SPECL
         [`pastecart (c(x:real^K)) (p:real^P):real^(M,P)finite_sum`;
          `pastecart (c(x:real^K)) (q:real^P):real^(M,P)finite_sum`;
          `pastecart (vec 0:real^M) (u:real^P)`]) THEN
        REWRITE_TAC[NORM_PASTECART_0; dist; PASTECART_SUB; VECTOR_SUB_REFL] THEN
        ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[REAL_FIELD `&0 < (B:real) ==> B * e / B * n = e * n`;
                     REAL_LE_REFL]]];
    DISCH_THEN(MP_TAC o SPEC `p:real^P`) THEN REWRITE_TAC[]]);;

let HIGHER_PARTIAL_1_INTEGRAL_SMUL_COMP = prove
 (`!(w:real^K->real) (c:real^K->real^M) (f:real^(M,P)finite_sum->real^E) i.
     (lift o w) continuous_on (:real^K) /\ compact(closure{x | ~(w x = &0)}) /\
     c continuous_on (:real^K) /\
     smooth_on (:real^(M,P)finite_sum) f /\
     compact(closure{z | ~(f z = vec 0)}) /\
     1 <= i /\ i <= dimindex(:P)
     ==> higher_partial [i]
           (\p. integral (:real^K) (\x. w x % f(pastecart (c x) p))) =
         (\p. integral (:real^K)
                (\x. w x % higher_partial [dimindex(:M) + i] f
                             (pastecart (c x) p)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `p:real^P` THEN
  REWRITE_TAC[higher_partial] THEN
  MP_TAC(ISPECL [`w:real^K->real`; `c:real^K->real^M`;
                 `f:real^(M,P)finite_sum->real^E`; `p:real^P`]
    HAS_DERIVATIVE_INTEGRAL_SMUL_COMP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM o MATCH_MP FRECHET_DERIVATIVE_AT) THEN
  ASM_SIMP_TAC[PASTECART_VEC_0_BASIS]);;

let HIGHER_PARTIAL_INTEGRAL_SMUL_COMP = prove
 (`!(w:real^K->real) (c:real^K->real^M) (f:real^(M,P)finite_sum->real^E) l.
     (lift o w) continuous_on (:real^K) /\ compact(closure{x | ~(w x = &0)}) /\
     c continuous_on (:real^K) /\
     smooth_on (:real^(M,P)finite_sum) f /\
     compact(closure{z | ~(f z = vec 0)}) /\
     ALL (\i. 1 <= i /\ i <= dimindex(:P)) l
     ==> higher_partial l
           (\p. integral (:real^K) (\x. w x % f(pastecart (c x) p))) =
         (\p. integral (:real^K)
                (\x. w x % higher_partial (MAP (\i. dimindex(:M) + i) l) f
                             (pastecart (c x) p)))`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THENL
   [REWRITE_TAC[MAP; higher_partial]; ALL_TAC] THEN
  REWRITE_TAC[ALL; MAP] THEN STRIP_TAC THEN
  ONCE_REWRITE_TAC[GEN_ALL(REWRITE_RULE[APPEND]
    (SPEC `[h:num]` HIGHER_PARTIAL_APPEND))] THEN
  ASM_SIMP_TAC[] THEN MATCH_MP_TAC HIGHER_PARTIAL_1_INTEGRAL_SMUL_COMP THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC SMOOTH_ON_HIGHER_PARTIAL THEN
    ASM_REWRITE_TAC[ALL_MAP; o_DEF; DIMINDEX_FINITE_SUM] THEN
    UNDISCH_TAC `ALL (\i. 1 <= i /\ i <= dimindex(:P)) t` THEN
    MATCH_MP_TAC MONO_ALL THEN REWRITE_TAC[] THEN ARITH_TAC;
    MATCH_MP_TAC COMPACT_SUPPORT_HIGHER_PARTIAL THEN ASM_REWRITE_TAC[]]);;

let CONT_DIFF_INTEGRAL_SMUL_COMP_LEBESGUE = prove
 (`!(w:real^K->real) (c:real^K->real^M) (f:real^(M,P)finite_sum->real^E).
     (lift o w) continuous_on (:real^K) /\ compact(closure{x | ~(w x = &0)}) /\
     c continuous_on (:real^K) /\
     smooth_on (:real^(M,P)finite_sum) f /\
     compact(closure{z | ~(f z = vec 0)})
     ==> smooth_on (:real^P)
           (\p. integral (:real^K) (\x. w x % f(pastecart (c x) p)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[smooth_on] THEN
  X_GEN_TAC `l:num list` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[HIGHER_PARTIAL_INTEGRAL_SMUL_COMP] THEN
  ABBREV_TAC `g = higher_partial (MAP (\i. dimindex(:M) + i) l)
                    (f:real^(M,P)finite_sum->real^E)` THEN
  SUBGOAL_THEN `smooth_on (:real^(M,P)finite_sum)
                  (g:real^(M,P)finite_sum->real^E) /\
                compact(closure{z | ~(g z = vec 0)})` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "g" THEN CONJ_TAC THENL
     [MATCH_MP_TAC SMOOTH_ON_HIGHER_PARTIAL THEN
      ASM_REWRITE_TAC[ALL_MAP; o_DEF; DIMINDEX_FINITE_SUM] THEN
      UNDISCH_TAC `ALL (\i. 1 <= i /\ i <= dimindex(:P)) l` THEN
      MATCH_MP_TAC MONO_ALL THEN REWRITE_TAC[] THEN ARITH_TAC;
      MATCH_MP_TAC COMPACT_SUPPORT_HIGHER_PARTIAL THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\p. integral (:real^K) (\x. w x % (g:real^(M,P)finite_sum->real^E)
                                        (pastecart (c x) p)))
    differentiable_on (:real^P)` ASSUME_TAC THENL
   [SIMP_TAC[DIFFERENTIABLE_ON_EQ_DIFFERENTIABLE_AT; OPEN_UNIV; IN_UNIV] THEN
    REWRITE_TAC[differentiable] THEN
    ASM_SMT_TAC[HAS_DERIVATIVE_INTEGRAL_SMUL_COMP];
    ASM_SIMP_TAC[DIFFERENTIABLE_IMP_CONTINUOUS_ON]]);;


(* ------------------------------------------------------------------------- *)
(* Smoothness by invariant families; the theorems on exp, cexp and log       *)
(* ------------------------------------------------------------------------- *)

(* A function is smooth on the whole space if it lies in a family of         *)
(* everywhere differentiable functions closed under the partials in the      *)
(* basis directions; derivatives of lift(u(p$k)) and lift(u(p$j) * v(p$k))   *)
(* for real functions u, v; then                                             *)
(* ABS_ONE_SUB_EXP_INV_EQ_EXP_NEG_MUL_ABS_ONE_SUB_EXP_AND_CONT_DIFF and      *)
(* NORM_ONE_SUB_INV_EXP_AND_SQ_MUL_LOG_EQ_AND_CONT_DIFF (exp, cexp, log).    *)

let SMOOTH_ON_INVARIANT_FAMILY = prove
 (`!P (f:real^M->real^N).
        P f /\
        (!g. P g ==> !x. g differentiable (at x)) /\
        (!g i. P g /\ 1 <= i /\ i <= dimindex(:M)
               ==> P (\x. frechet_derivative g (at x) (basis i)))
        ==> smooth_on (:real^M) f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!l. ALL (\i:num. 1 <= i /\ i <= dimindex(:M)) l
        ==> P (higher_partial l (f:real^M->real^N))`
  ASSUME_TAC THENL
   [LIST_INDUCT_TAC THEN REWRITE_TAC[ALL; higher_partial] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[smooth_on] THEN REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC DIFFERENTIABLE_AT_IMP_DIFFERENTIABLE_ON;
    MATCH_MP_TAC DIFFERENTIABLE_IMP_CONTINUOUS_ON THEN
    MATCH_MP_TAC DIFFERENTIABLE_AT_IMP_DIFFERENTIABLE_ON] THEN
  ASM_MESON_TAC[]);;

(* Smoothness on an open set s by an invariant family (members               *)
(* differentiable on s, every basis partial equal on s to a member), and     *)
(* closure of smooth_on on open sets under constants, sums, products,        *)
(* composition with real functions, real parts of holomorphic maps and log.  *)

let SMOOTH_ON_INVARIANT_FAMILY_OPEN = prove
 (`!P s (f:real^M->real^N).
      open s /\ P f /\
      (!g. P g ==> g differentiable_on s) /\
      (!g i. P g /\ 1 <= i /\ i <= dimindex(:M)
             ==> ?h. P h /\
                     !x. x IN s ==> frechet_derivative g (at x) (basis i) = h x)
      ==> smooth_on s f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!l. ALL (\i:num. 1 <= i /\ i <= dimindex(:M)) l
        ==> ?h. P h /\ !x. x IN s ==> higher_partial l (f:real^M->real^N) x = h
          x`
  ASSUME_TAC THENL
   [LIST_INDUCT_TAC THEN REWRITE_TAC[ALL; higher_partial] THENL
     [EXISTS_TAC `f:real^M->real^N` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `g:real^M->real^N` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`g:real^M->real^N`; `h:num`]) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `k:real^M->real^N` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `k:real^M->real^N` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `x:real^M` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`s:real^M->bool`; `higher_partial t (f:real^M->real^N)`;
                   `g:real^M->real^N`] HIGHER_PARTIAL_TRANSFORM) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`[h:num]`; `x:real^M`]) THEN
    ASM_SIMP_TAC[higher_partial];
    ALL_TAC] THEN
  REWRITE_TAC[smooth_on] THEN GEN_TAC THEN
  DISCH_THEN(fun th -> FIRST_X_ASSUM(MP_TAC o C MATCH_MP th)) THEN
  DISCH_THEN(X_CHOOSE_THEN `g:real^M->real^N` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(g:real^M->real^N) differentiable_on s` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC DIFFERENTIABLE_ON_EQ THEN EXISTS_TAC `g:real^M->real^N`;
    MATCH_MP_TAC CONTINUOUS_ON_EQ THEN EXISTS_TAC `g:real^M->real^N` THEN
    ASM_SIMP_TAC[DIFFERENTIABLE_IMP_CONTINUOUS_ON]] THEN
  ASM_MESON_TAC[]);;

(* On an open set smoothness depends only on the values there.               *)
let SMOOTH_ON_TRANSFORM = prove
 (`!s (f:real^M->real^N) g.
      open s /\ (!x. x IN s ==> f x = g x) /\ smooth_on s f
      ==> smooth_on s g`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `f:real^M->real^N`; `g:real^M->real^N`]
                HIGHER_PARTIAL_TRANSFORM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  UNDISCH_TAC `smooth_on s (f:real^M->real^N)` THEN
  REWRITE_TAC[smooth_on] THEN DISCH_TAC THEN
  X_GEN_TAC `l:num list` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `l:num list`) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC DIFFERENTIABLE_ON_EQ THEN
    EXISTS_TAC `higher_partial l (f:real^M->real^N)`;
    MATCH_MP_TAC CONTINUOUS_ON_EQ THEN
    EXISTS_TAC `higher_partial l (f:real^M->real^N)`] THEN
  ASM_SIMP_TAC[]);;

(* Constants are smooth on open sets.                                        *)
let SMOOTH_ON_CONST = prove
 (`!s (c:real^N). open s ==> smooth_on s (\x:real^M. c)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_ON_INVARIANT_FAMILY_OPEN THEN
  EXISTS_TAC `\g:real^M->real^N. ?d. g = \x. d` THEN
  BETA_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [EXISTS_TAC `c:real^N` THEN REFL_TAC;
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[DIFFERENTIABLE_ON_CONST];
    REPEAT STRIP_TAC THEN EXISTS_TAC `\x:real^M. vec 0:real^N` THEN
    CONJ_TAC THENL [EXISTS_TAC `vec 0:real^N` THEN REFL_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN BETA_TAC THEN
    REWRITE_TAC[GSYM(MATCH_MP FRECHET_DERIVATIVE_AT
      (ISPECL [`d:real^N`; `at(x:real^M)`] HAS_DERIVATIVE_CONST))]]);;

(* A function smooth on an open set is differentiable at its points.         *)
let SMOOTH_ON_IMP_DIFFERENTIABLE_AT = prove
 (`!s (f:real^M->real^N) x.
      open s /\ smooth_on s f /\ x IN s ==> f differentiable (at x)`,
  REWRITE_TAC[smooth_on] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `[]:num list`) THEN
  REWRITE_TAC[ALL; higher_partial] THEN
  ASM_MESON_TAC[DIFFERENTIABLE_ON_EQ_DIFFERENTIABLE_AT]);;

(* Sums of smooth functions.                                                 *)
let SMOOTH_ON_ADD = prove
 (`!s (f:real^M->real^N) g.
      open s /\ smooth_on s f /\ smooth_on s g
      ==> smooth_on s (\x. f x + g x)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_ON_INVARIANT_FAMILY_OPEN THEN
  EXISTS_TAC `\h:real^M->real^N. ?u v. smooth_on s u /\ smooth_on s v /\
                                   !x. x IN s ==> h x = u x + v x` THEN
  BETA_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MAP_EVERY EXISTS_TAC [`f:real^M->real^N`; `g:real^M->real^N`] THEN
    ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC DIFFERENTIABLE_ON_EQ THEN
    EXISTS_TAC `\x. (u:real^M->real^N) x + v x` THEN
    ASM_SIMP_TAC[] THEN MATCH_MP_TAC DIFFERENTIABLE_ON_ADD THEN
    ASM_SIMP_TAC[DIFFERENTIABLE_ON_EQ_DIFFERENTIABLE_AT] THEN
    ASM_MESON_TAC[SMOOTH_ON_IMP_DIFFERENTIABLE_AT];
    MAP_EVERY X_GEN_TAC [`h:real^M->real^N`; `i:num`] THEN STRIP_TAC THEN
    EXISTS_TAC `\x. higher_partial [i] (u:real^M->real^N) x +
                    higher_partial [i] (v:real^M->real^N) x` THEN
    CONJ_TAC THENL
     [MAP_EVERY EXISTS_TAC [`higher_partial [i] (u:real^M->real^N)`;
                            `higher_partial [i] (v:real^M->real^N)`] THEN
      REWRITE_TAC[] THEN CONJ_TAC THEN
      MATCH_MP_TAC SMOOTH_ON_HIGHER_PARTIAL THEN ASM_REWRITE_TAC[ALL];
      ALL_TAC] THEN
    X_GEN_TAC `x:real^M` THEN DISCH_TAC THEN
    REWRITE_TAC[higher_partial] THEN
    SUBGOAL_THEN
     `frechet_derivative (h:real^M->real^N) (at x) =
      \w. frechet_derivative (u:real^M->real^N) (at x) w +
          frechet_derivative (v:real^M->real^N) (at x) w`
     SUBST1_TAC THENL [ALL_TAC; REWRITE_TAC[]] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC FRECHET_DERIVATIVE_AT THEN
    MATCH_MP_TAC HAS_DERIVATIVE_TRANSFORM_WITHIN_OPEN THEN
    MAP_EVERY EXISTS_TAC [`\x. (u:real^M->real^N) x + v x`;
                          `s:real^M->bool`] THEN
    ASM_SIMP_TAC[] THEN MATCH_MP_TAC HAS_DERIVATIVE_ADD THEN
    REWRITE_TAC[ETA_AX; GSYM FRECHET_DERIVATIVE_WORKS] THEN
    CONJ_TAC THEN MATCH_MP_TAC SMOOTH_ON_IMP_DIFFERENTIABLE_AT THEN
    EXISTS_TAC `s:real^M->bool` THEN ASM_REWRITE_TAC[]]);;

(* The product rule for a finite sum of products of real-valued maps.        *)
let HAS_DERIVATIVE_SUM_PRODUCTS = prove
 (`!n (u:num->real^M->real^1) v u' v' x.
      (!k. (u k has_derivative u' k) (at x) /\ (v k has_derivative v' k) (at x))
      ==> ((\y. lift(sum(0..n) (\k. drop(u k y) * drop(v k y)))) has_derivative
           (\h. lift(sum(0..n) (\k. drop(u' k h) * drop(v k x) +
                                    drop(u k x) * drop(v' k h))))) (at x)`,
  let lemma = prove
   (`!(a:real^M->real^1) b a' b' x.
        (a has_derivative a') (at x) /\ (b has_derivative b') (at x)
        ==> ((\y. lift(drop(a y) * drop(b y))) has_derivative
             (\h. lift(drop(a' h) * drop(b x) + drop(a x) * drop(b' h)))) (at
               x)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(\y. lift(drop((a:real^M->real^1) y) *
                            drop((b:real^M->real^1) y))) =
                  (\y. drop(a y) % b y)` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; GSYM DROP_EQ; DROP_CMUL; LIFT_DROP];
      ALL_TAC] THEN
    SUBGOAL_THEN `(\h. lift(drop((a':real^M->real^1) h) *
                            drop((b:real^M->real^1) x) +
                            drop((a:real^M->real^1) x) *
                            drop((b':real^M->real^1) h))) =
                  (\h. drop(a x) % b' h + drop(a' h) % b x)` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; GSYM DROP_EQ; DROP_ADD; DROP_CMUL; LIFT_DROP] THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC HAS_DERIVATIVE_MUL_AT THEN
    REWRITE_TAC[o_DEF; LIFT_DROP; ETA_AX] THEN ASM_REWRITE_TAC[]) in
  INDUCT_TAC THEN REWRITE_TAC[SUM_CLAUSES_NUMSEG; LE_0] THEN
  REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC lemma THEN ASM_REWRITE_TAC[ETA_AX]; ALL_TAC] THEN
  REWRITE_TAC[LIFT_ADD] THEN MATCH_MP_TAC HAS_DERIVATIVE_ADD THEN
  CONJ_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC;
    REWRITE_TAC[GSYM LIFT_ADD] THEN MATCH_MP_TAC lemma] THEN
  ASM_REWRITE_TAC[ETA_AX]);;

(* Products of smooth real-valued functions (the family of finite sums of    *)
(* products of partials).                                                    *)
let SMOOTH_ON_MUL = prove
 (`!s (f:real^M->real) g.
      open s /\ smooth_on s (\x. lift(f x)) /\ smooth_on s (\x. lift(g x))
      ==> smooth_on s (\x. lift(f x * g x))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_ON_INVARIANT_FAMILY_OPEN THEN
  EXISTS_TAC
   `\h:real^M->real^1. ?n u v.
       (!k:num. smooth_on s (u k:real^M->real^1) /\ smooth_on s (v k)) /\
       !x. x IN s ==> h x = lift(sum(0..n) (\k. drop(u k x) * drop(v k x)))`
         THEN
  SUBGOAL_THEN
   `!n (u:num->real^M->real^1) v x.
      (!k:num. smooth_on s (u k:real^M->real^1) /\ smooth_on s (v k)) /\
      x IN s
      ==> ((\y. lift(sum(0..n) (\k. drop(u k y) * drop(v k y)))) has_derivative
           (\h. lift(sum(0..n) (\k. drop(frechet_derivative (u k) (at x) h) *
                                    drop(v k x) +
                                    drop(u k x) *
                                    drop(frechet_derivative (v k) (at x) h)))))
          (at x)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`n:num`; `u:num->real^M->real^1`; `v:num->real^M->real^1`;
                   `\k:num. frechet_derivative ((u:num->real^M->real^1) k)
                                               (at x)`;
                   `\k:num. frechet_derivative ((v:num->real^M->real^1) k)
                                               (at x)`;
                   `x:real^M`] HAS_DERIVATIVE_SUM_PRODUCTS) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[GSYM FRECHET_DERIVATIVE_WORKS] THEN
    ASM_MESON_TAC[SMOOTH_ON_IMP_DIFFERENTIABLE_AT];
    ALL_TAC] THEN
  BETA_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MAP_EVERY EXISTS_TAC
     [`0`; `\k:num. (\x. lift((f:real^M->real) x))`;
      `\k:num. (\x. lift((g:real^M->real) x))`] THEN
    ASM_REWRITE_TAC[SUM_SING_NUMSEG; LIFT_DROP];
    MAP_EVERY X_GEN_TAC [`h:real^M->real^1`] THEN
    DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `u:num->real^M->real^1`
      (X_CHOOSE_THEN `v:num->real^M->real^1` STRIP_ASSUME_TAC))) THEN
    MATCH_MP_TAC DIFFERENTIABLE_ON_EQ THEN
    EXISTS_TAC `\y. lift(sum(0..n) (\k. drop((u:num->real^M->real^1) k y) *
                                       drop((v:num->real^M->real^1) k y)))` THEN
    ASM_SIMP_TAC[DIFFERENTIABLE_ON_EQ_DIFFERENTIABLE_AT] THEN
    REPEAT STRIP_TAC THEN REWRITE_TAC[differentiable] THEN
    ASM_SMT_TAC[];
    MAP_EVERY X_GEN_TAC [`h:real^M->real^1`; `i:num`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN
      `u:num->real^M->real^1` (X_CHOOSE_THEN `v:num->real^M->real^1`
      STRIP_ASSUME_TAC))) STRIP_ASSUME_TAC) THEN
    EXISTS_TAC
     `\x. lift(sum(0..2 * n + 1)
            (\j. drop((if EVEN j then higher_partial [i] (u(j DIV 2))
                       else (u:num->real^M->real^1)(j DIV 2)) x) *
                 drop((if EVEN j then (v:num->real^M->real^1)(j DIV 2)
                       else higher_partial [i] (v(j DIV 2))) x)))` THEN
    CONJ_TAC THENL
     [MAP_EVERY EXISTS_TAC
       [`2 * n + 1`;
        `\j. if EVEN j then higher_partial [i] (u(j DIV 2))
             else (u:num->real^M->real^1)(j DIV 2)`;
        `\j. if EVEN j then (v:num->real^M->real^1)(j DIV 2)
             else higher_partial [i] (v(j DIV 2))`] THEN
      REWRITE_TAC[] THEN GEN_TAC THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC SMOOTH_ON_HIGHER_PARTIAL THEN ASM_REWRITE_TAC[ALL];
      ALL_TAC] THEN
    X_GEN_TAC `x:real^M` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `frechet_derivative (h:real^M->real^1) (at x) =
      (\h. lift(sum(0..n) (\k. drop(frechet_derivative (u k) (at x) h) *
                               drop((v:num->real^M->real^1) k x) +
                               drop((u:num->real^M->real^1) k x) *
                               drop(frechet_derivative (v k) (at x) h))))`
    SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC FRECHET_DERIVATIVE_AT THEN
      MATCH_MP_TAC HAS_DERIVATIVE_TRANSFORM_WITHIN_OPEN THEN
      EXISTS_TAC `\y. lift(sum(0..n) (\k. drop((u:num->real^M->real^1) k y) *
                                         drop((v:num->real^M->real^1) k y)))`
                                           THEN
      EXISTS_TAC `s:real^M->bool` THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`\j. drop((if EVEN j then higher_partial [i] (u(j DIV 2))
                       else (u:num->real^M->real^1)(j DIV 2)) x) *
                 drop((if EVEN j then (v:num->real^M->real^1)(j DIV 2)
                       else higher_partial [i] (v(j DIV 2))) (x:real^M))`;
                   `0`; `n:num`] SUM_PAIR) THEN
    REWRITE_TAC[MULT_CLAUSES] THEN DISCH_THEN SUBST1_TAC THEN
    AP_TERM_TAC THEN MATCH_MP_TAC SUM_EQ_NUMSEG THEN
    X_GEN_TAC `k:num` THEN STRIP_TAC THEN
    REWRITE_TAC[EVEN_ADD; EVEN_MULT; ARITH_EVEN] THEN
    REWRITE_TAC[ARITH_RULE `(2 * k) DIV 2 = k /\ (2 * k + 1) DIV 2 = k`] THEN
    REWRITE_TAC[higher_partial]]);;

(* Composition with a real function D 0 on t whose successive derivatives    *)
(* are D 1, D 2, ... (local let: the chain rule for lift(g(f y))).           *)
let SMOOTH_ON_COMPOSE_REAL =
  let HAS_DERIVATIVE_LIFT_REAL_COMPOSE = prove
   (`!g g' (f:real^M->real) f' x.
        (g has_real_derivative g') (atreal (f x)) /\
        ((\y. lift(f y)) has_derivative f') (at x)
        ==> ((\y. lift(g(f y))) has_derivative (\h. g' % f' h)) (at x)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(\y:real^M. lift(g(f y))) = (lift o g o drop) o (\y. lift(f
      y))`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM; LIFT_DROP]; ALL_TAC] THEN
    SUBGOAL_THEN `(\h:real^M. g' % (f':real^M->real^1) h) = (\y. g' % y) o f'`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC DIFF_CHAIN_AT THEN ASM_REWRITE_TAC[] THEN
    ASM_REWRITE_TAC[GSYM HAS_REAL_FRECHET_DERIVATIVE_AT]) in
  prove
   (`!s t (f:real^M->real) D.
        open s /\ (!x. x IN s ==> f x IN t) /\ smooth_on s (\x. lift(f x)) /\
        (!m y. y IN t ==> (D m has_real_derivative D (SUC m) y) (atreal y))
        ==> smooth_on s (\x. lift(D 0 (f x)))`,
    REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_ON_INVARIANT_FAMILY_OPEN THEN
    EXISTS_TAC
     `\h:real^M->real^1. ?n m H.
         (!k:num. smooth_on s (H k:real^M->real^1)) /\
         !x. x IN s ==> h x = lift(sum(0..n) (\k. (D:num->real->real) (m k) (f
           x) * drop(H k x)))` THEN
    SUBGOAL_THEN
     `!n m (H:num->real^M->real^1) x.
        (!k:num. smooth_on s (H k:real^M->real^1)) /\ x IN s
        ==> ((\y. lift(sum(0..n) (\k. (D:num->real->real) (m k)
          ((f:real^M->real) y) *
                                      drop(H k y)))) has_derivative
             (\h. lift(sum(0..n) (\k.
                ((D:num->real->real) (SUC(m k)) (f x) *
                 drop(frechet_derivative (\x. lift(f x)) (at x) h)) *
                drop(H k x) +
                (D:num->real->real) (m k) (f x) * drop(frechet_derivative (H k)
                  (at x) h)))))
            (at x)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`n:num`;
                     `\k:num y:real^M. lift((D:num->real->real) ((m:num->num) k)
                       ((f:real^M->real) y))`;
                     `H:num->real^M->real^1`;
                     `\k:num h:real^M. (D:num->real->real) (SUC((m:num->num) k))
                       ((f:real^M->real) x) %
                        frechet_derivative (\x. lift(f x)) (at x) h`;
                     `\k:num. frechet_derivative ((H:num->real^M->real^1) k)
                                                 (at x)`;
                     `x:real^M`] HAS_DERIVATIVE_SUM_PRODUCTS) THEN
      REWRITE_TAC[LIFT_DROP; DROP_CMUL] THEN DISCH_THEN MATCH_MP_TAC THEN
      X_GEN_TAC `k:num` THEN CONJ_TAC THENL
       [MATCH_MP_TAC HAS_DERIVATIVE_LIFT_REAL_COMPOSE THEN
        ASM_SIMP_TAC[] THEN REWRITE_TAC[GSYM FRECHET_DERIVATIVE_WORKS];
        REWRITE_TAC[ETA_AX; GSYM FRECHET_DERIVATIVE_WORKS]] THEN
      ASM_SMT_TAC[SMOOTH_ON_IMP_DIFFERENTIABLE_AT];
      ALL_TAC] THEN
    BETA_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MAP_EVERY EXISTS_TAC
       [`0`; `\k:num. 0`; `\k:num. (\x:real^M. lift(&1))`] THEN
      ASM_SIMP_TAC[SUM_SING_NUMSEG; LIFT_DROP; REAL_MUL_RID; SMOOTH_ON_CONST];
      X_GEN_TAC `h:real^M->real^1` THEN
      DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `m:num->num`
        (X_CHOOSE_THEN `H:num->real^M->real^1` STRIP_ASSUME_TAC))) THEN
      MATCH_MP_TAC DIFFERENTIABLE_ON_EQ THEN
      EXISTS_TAC `\y. lift(sum(0..n) (\k. (D:num->real->real) ((m:num->num) k)
        ((f:real^M->real) y) *
                                         drop((H:num->real^M->real^1) k y)))`
                                           THEN
      ASM_SIMP_TAC[DIFFERENTIABLE_ON_EQ_DIFFERENTIABLE_AT] THEN
      REPEAT STRIP_TAC THEN REWRITE_TAC[differentiable] THEN
      ASM_SMT_TAC[];
      MAP_EVERY X_GEN_TAC [`h:real^M->real^1`; `i:num`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN
        `m:num->num` (X_CHOOSE_THEN `H:num->real^M->real^1`
        STRIP_ASSUME_TAC))) STRIP_ASSUME_TAC) THEN
      EXISTS_TAC
       `\x. lift(sum(0..2 * n + 1)
              (\j. (D:num->real->real) (if EVEN j then SUC((m:num->num)(j DIV
                2)) else m(j DIV 2))
                     ((f:real^M->real) x) *
                   drop((if EVEN j
                         then (\y. lift(drop(higher_partial [i] (\x. lift(f x))
                           y) *
                                        drop((H:num->real^M->real^1)(j DIV 2)
                                          y)))
                         else higher_partial [i] (H(j DIV 2))) x)))` THEN
      CONJ_TAC THENL
       [MAP_EVERY EXISTS_TAC
         [`2 * n + 1`;
          `\j. if EVEN j then SUC((m:num->num)(j DIV 2)) else m(j DIV 2)`;
          `\j. if EVEN j
               then (\y. lift(drop(higher_partial [i] (\x. lift((f:real^M->real)
                 x)) y) *
                              drop((H:num->real^M->real^1)(j DIV 2) y)))
               else higher_partial [i] (H(j DIV 2))`] THEN
        REWRITE_TAC[] THEN GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[] THENL
         [MATCH_MP_TAC SMOOTH_ON_MUL THEN
          ASM_REWRITE_TAC[LIFT_DROP; ETA_AX] THEN
          MATCH_MP_TAC SMOOTH_ON_HIGHER_PARTIAL THEN ASM_REWRITE_TAC[ALL];
          MATCH_MP_TAC SMOOTH_ON_HIGHER_PARTIAL THEN ASM_REWRITE_TAC[ALL]];
        ALL_TAC] THEN
      X_GEN_TAC `x:real^M` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `frechet_derivative (h:real^M->real^1) (at x) =
        (\h. lift(sum(0..n) (\k.
                ((D:num->real->real) (SUC((m:num->num) k)) ((f:real^M->real) x)
                  *
                 drop(frechet_derivative (\x. lift(f x)) (at x) h)) *
                drop((H:num->real^M->real^1) k x) +
                (D:num->real->real) (m k) (f x) * drop(frechet_derivative (H k)
                  (at x) h))))`
      SUBST1_TAC THENL
       [CONV_TAC SYM_CONV THEN MATCH_MP_TAC FRECHET_DERIVATIVE_AT THEN
        MATCH_MP_TAC HAS_DERIVATIVE_TRANSFORM_WITHIN_OPEN THEN
        EXISTS_TAC `\y. lift(sum(0..n) (\k. (D:num->real->real) ((m:num->num) k)
          ((f:real^M->real) y) *
                                           drop((H:num->real^M->real^1) k y)))`
                                             THEN
        EXISTS_TAC `s:real^M->bool` THEN ASM_SIMP_TAC[];
        ALL_TAC] THEN
      REWRITE_TAC[] THEN
      MP_TAC(ISPECL
       [`\j. (D:num->real->real) (if EVEN j then SUC((m:num->num)(j DIV 2)) else
         m(j DIV 2))
               ((f:real^M->real) x) *
             drop((if EVEN j
                   then (\y. lift(drop(higher_partial [i] (\x. lift(f x)) y) *
                                  drop((H:num->real^M->real^1)(j DIV 2) y)))
                   else higher_partial [i] (H(j DIV 2))) (x:real^M))`;
        `0`; `n:num`] SUM_PAIR) THEN
      REWRITE_TAC[MULT_CLAUSES] THEN DISCH_THEN SUBST1_TAC THEN
      AP_TERM_TAC THEN MATCH_MP_TAC SUM_EQ_NUMSEG THEN
      X_GEN_TAC `k:num` THEN STRIP_TAC THEN
      REWRITE_TAC[EVEN_ADD; EVEN_MULT; ARITH_EVEN] THEN
      REWRITE_TAC[ARITH_RULE `(2 * k) DIV 2 = k /\ (2 * k + 1) DIV 2 = k`] THEN
      REWRITE_TAC[higher_partial; LIFT_DROP; REAL_MUL_ASSOC]]);;

(* The logarithm of a positive smooth function.                              *)
let SMOOTH_ON_LOG = prove
 (`!s (f:real^M->real).
      open s /\ (!x. x IN s ==> &0 < f x) /\ smooth_on s (\x. lift(f x))
      ==> smooth_on s (\x. lift(log(f x)))`,
  let lemma = prove
   (`!m y. &0 < y
           ==> ((\y. if m = 0 then log y
                     else --(&1) pow (m - 1) * &(FACT(m - 1)) / y pow m)
                has_real_derivative
                (if SUC m = 0 then log y
                 else --(&1) pow (SUC m - 1) * &(FACT(SUC m - 1)) /
                      y pow (SUC m))) (atreal y)`,
    REWRITE_TAC[NOT_SUC; SUC_SUB1] THEN GEN_TAC THEN
    DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_THEN `k:num` SUBST1_TAC)
     (SPEC `m:num` num_CASES) THEN
    REWRITE_TAC[NOT_SUC; SUC_SUB1; ETA_AX] THEN REPEAT STRIP_TAC THENL
     [REWRITE_TAC[real_pow; FACT; REAL_MUL_LID; REAL_MUL_RID] THEN
      REWRITE_TAC[real_div; REAL_MUL_LID] THEN
      ASM_SIMP_TAC[HAS_REAL_DERIVATIVE_LOG];
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 < (y:real) pow k` ASSUME_TAC THENL
     [ASM_SIMP_TAC[REAL_POW_LT]; ALL_TAC] THEN
    REAL_DIFF_TAC THEN REWRITE_TAC[SUC_SUB1] THEN
    REWRITE_TAC[real_pow; FACT; GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_SUC] THEN
    REPEAT(POP_ASSUM MP_TAC) THEN CONV_TAC REAL_FIELD) in
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`s:real^M->bool`; `{y:real | &0 < y}`; `f:real^M->real`;
    `\m y. if m = 0 then log y
           else --(&1) pow (m - 1) * &(FACT(m - 1)) / y pow m`]
   SMOOTH_ON_COMPOSE_REAL) THEN
  ASM_SIMP_TAC[IN_ELIM_THM; lemma]);;

let HAS_DERIVATIVE_LIFT_COMPONENT_COMPOSE = prove
 (`!u u' k (p:real^N).
      (u has_real_derivative u') (atreal (p$k))
      ==> ((\p:real^N. lift(u(p$k))) has_derivative
           (\h. lift(u' * h$k))) (at p)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\p:real^N. lift(u(p$k))) = (lift o u o drop) o (\p. lift(p$k))`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM; LIFT_DROP]; ALL_TAC] THEN
  SUBGOAL_THEN `(\h:real^N. lift(u' * h$k)) = (\y. u' % y) o (\h. lift(h$k))`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM; LIFT_CMUL]; ALL_TAC] THEN
  MATCH_MP_TAC DIFF_CHAIN_AT THEN REWRITE_TAC[HAS_DERIVATIVE_LIFT_COMPONENT]
      THEN
  ASM_REWRITE_TAC[GSYM HAS_REAL_FRECHET_DERIVATIVE_AT]);;

let HAS_DERIVATIVE_LIFT_COMPONENT_MUL = prove
 (`!u u' v v' j k (p:real^N).
      (u has_real_derivative u') (atreal (p$j)) /\
      (v has_real_derivative v') (atreal (p$k))
      ==> ((\p:real^N. lift(u(p$j) * v(p$k))) has_derivative
           (\h. lift(u(p$j) * v' * h$k + u' * h$j * v(p$k)))) (at p)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\p:real^N. u((p:real^N)$j):real`; `\h:real^N. u' * h$j`;
                 `\p:real^N. lift(v((p:real^N)$k))`; `\h:real^N. lift(v' *
                     h$k)`;
                 `p:real^N`] HAS_DERIVATIVE_MUL_AT) THEN
  ASM_SIMP_TAC[o_DEF; HAS_DERIVATIVE_LIFT_COMPONENT_COMPOSE] THEN
  REWRITE_TAC[GSYM LIFT_CMUL; GSYM LIFT_ADD] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN AP_TERM_TAC THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* A smooth radial bump function                                             *)
(* ------------------------------------------------------------------------- *)

(* For t > 0, inv t pow k * exp(--inv t) <= &(k + 1) pow (k + 1) * t: exp s  *)
(* is at least (s / (k + 1)) pow (k + 1) for s = inv t (REAL_EXP_LE_X and    *)
(* REAL_EXP_N).                                                              *)
let POW_MUL_EXP_NEG_INV_LE = prove
 (`!k t. &0 < t ==> inv t pow k * exp(--inv t) <= &(k + 1) pow (k + 1) * t`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(&0:real) < &(k + 1)` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LT] THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < inv(t:real) / &(k + 1)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_DIV; REAL_LT_INV]; ALL_TAC] THEN
  SUBGOAL_THEN `(inv t / &(k + 1)) pow (k + 1) <= exp(inv t)` ASSUME_TAC THENL
   [SUBGOAL_THEN `exp(inv t) = exp(inv t / &(k + 1)) pow (k + 1)`
    SUBST1_TAC THENL
     [REWRITE_TAC[GSYM REAL_EXP_N] THEN AP_TERM_TAC THEN
      UNDISCH_TAC `(&0:real) < &(k + 1)` THEN CONV_TAC REAL_FIELD;
      ALL_TAC] THEN
    MATCH_MP_TAC REAL_POW_LE2 THEN
    MP_TAC(SPEC `inv(t:real) / &(k + 1)` REAL_EXP_LE_X) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `inv(t:real) pow k * inv((inv t / &(k + 1)) pow (k + 1))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_SIMP_TAC[REAL_POW_LE; REAL_LE_INV_EQ; REAL_LT_IMP_LE; REAL_EXP_NEG] THEN
    MATCH_MP_TAC REAL_LE_INV2 THEN ASM_SIMP_TAC[REAL_POW_LT];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_EQ_IMP_LE THEN
  REWRITE_TAC[REAL_POW_ADD; REAL_POW_1; REAL_POW_DIV; REAL_POW_INV] THEN
  MP_TAC(SPECL [`t:real`; `k:num`] REAL_POW_NZ) THEN
  MP_TAC(SPECL [`&(k + 1):real`; `k:num`] REAL_POW_NZ) THEN
  UNDISCH_TAC `&0 < (t:real)` THEN UNDISCH_TAC `(&0:real) < &(k + 1)` THEN
  CONV_TAC REAL_FIELD);;

(* For t > 0 the real derivative of inv t pow k * exp(--inv t) is inv t pow  *)
(* (k + 2) * exp(--inv t) - &k * inv t pow (k + 1) * exp(--inv t).           *)
let HAS_REAL_DERIVATIVE_POW_INV_MUL_EXP_NEG_INV = prove
 (`!k t. &0 < t
         ==> ((\t. inv t pow k * exp(--inv t)) has_real_derivative
              (inv t pow (k + 2) * exp(--inv t) -
               &k * inv t pow (k + 1) * exp(--inv t))) (atreal t)`,
  REPEAT STRIP_TAC THEN REAL_DIFF_TAC THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  STRUCT_CASES_TAC(SPEC `k:num` num_CASES) THEN
  REWRITE_TAC[SUC_SUB1; REAL_POW_ADD; real_pow; REAL_POW_1; REAL_MUL_LZERO;
              REAL_ADD_RID; REAL_SUB_RZERO; GSYM REAL_OF_NUM_SUC] THEN
  UNDISCH_TAC `&0 < (t:real)` THEN CONV_TAC REAL_FIELD);;

(* The function equal to inv t pow k * exp(--inv t) for t > 0 and to 0       *)
(* otherwise has a real derivative everywhere, of the same shape: with F k   *)
(* for this function, the derivative of F k is F (k + 2) - &k * F (k + 1);   *)
(* at t = 0 the derivative is 0 by POW_MUL_EXP_NEG_INV_LE.                   *)
let HAS_REAL_DERIVATIVE_POW_INV_MUL_EXP_NEG_INV_STEP = prove
 (`!k t. ((\t. if &0 < t then inv t pow k * exp(--inv t) else &0)
          has_real_derivative
          (if &0 < t then inv t pow (k + 2) * exp(--inv t) -
                          &k * inv t pow (k + 1) * exp(--inv t)
           else &0)) (atreal t)`,
  REPEAT GEN_TAC THEN
  REPEAT_TCL DISJ_CASES_THEN ASSUME_TAC
   (REAL_ARITH `&0 < t \/ t < &0 \/ t = (&0:real)`) THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HAS_REAL_DERIVATIVE_TRANSFORM_ATREAL
     THEN
    MAP_EVERY EXISTS_TAC [`\t. inv t pow k * exp(--inv t)`; `t:real`] THEN
    ASM_SIMP_TAC[HAS_REAL_DERIVATIVE_POW_INV_MUL_EXP_NEG_INV] THEN
    X_GEN_TAC `y:real` THEN DISCH_TAC THEN
    SUBGOAL_THEN `&0 < (y:real)` (fun th -> REWRITE_TAC[th]) THEN
      ASM_REAL_ARITH_TAC;
    ASM_SIMP_TAC[REAL_ARITH `t < &0 ==> ~(&0 < (t:real))`] THEN
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_TRANSFORM_ATREAL THEN
    MAP_EVERY EXISTS_TAC [`\t:real. (&0:real)`; `--t:real`] THEN
    REWRITE_TAC[HAS_REAL_DERIVATIVE_CONST] THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    X_GEN_TAC `y:real` THEN DISCH_TAC THEN
    SUBGOAL_THEN `~(&0 < (y:real))` (fun th -> REWRITE_TAC[th]) THEN
      ASM_REAL_ARITH_TAC;
    ASM_REWRITE_TAC[REAL_LT_REFL; HAS_REAL_DERIVATIVE_ATREAL] THEN
    REWRITE_TAC[REAL_SUB_RZERO] THEN
    MATCH_MP_TAC REALLIM_NULL_COMPARISON THEN
    EXISTS_TAC `\x:real. (&(k + 2):real) pow (k + 2) * abs x` THEN CONJ_TAC
      THENL
     [REWRITE_TAC[EVENTUALLY_ATREAL; REAL_SUB_RZERO] THEN
      EXISTS_TAC `&1:real` THEN REWRITE_TAC[REAL_LT_01] THEN
      X_GEN_TAC `y:real` THEN STRIP_TAC THEN COND_CASES_TAC THENL
       [SUBGOAL_THEN `(inv y pow k * exp(--inv y)) / y =
                      inv y pow (k + 1) * exp(--inv y)` SUBST1_TAC THENL
         [REWRITE_TAC[REAL_POW_ADD; REAL_POW_1; real_div] THEN
          CONV_TAC REAL_RING;
          ALL_TAC] THEN
        MP_TAC(SPECL [`k + 1`; `y:real`] POW_MUL_EXP_NEG_INV_LE) THEN
        ASM_REWRITE_TAC[ARITH_RULE `(k + 1) + 1 = k + 2`] THEN
        MATCH_MP_TAC(REAL_ARITH
         `&0 <= b /\ &0 < y ==> b <= c * y ==> abs b <= c * abs(y:real)`) THEN
        ASM_SIMP_TAC[REAL_LE_MUL; REAL_POW_LE; REAL_LE_INV_EQ; REAL_LT_IMP_LE;
                     REAL_EXP_POS_LE];
        REWRITE_TAC[real_div; REAL_MUL_LZERO; REAL_ABS_0] THEN
        MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
        MATCH_MP_TAC REAL_POW_LE THEN REAL_ARITH_TAC];
      MP_TAC(ISPECL [`atreal(&0)`; `\x:real. abs x`; `(&(k + 2):real) pow (k +
        2)`]
                    REALLIM_NULL_LMUL) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      MP_TAC(MATCH_MP REALLIM_ABS (INST [`&0:real`,`a:real`]
        REALLIM_ATREAL_ID)) THEN
      REWRITE_TAC[REAL_ABS_0]]]);;

(* Chain rule for Cx(u(v x)), u real differentiable at v x and v : real^N -> *)
(* real differentiable at x (in lifted form).                                *)
let HAS_DERIVATIVE_CX_REAL_COMPOSE = prove
 (`!u u' (v:real^N->real) v' x.
      (u has_real_derivative u') (atreal (v x)) /\
      ((\x. lift(v x)) has_derivative (\h. lift(v' h))) (at x)
      ==> ((\x. Cx(u(v x))) has_derivative (\h. Cx(u' * v' h))) (at x)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\x:real^N. Cx(u(v x))) =
                (Cx o drop) o (lift o u o drop) o (\x. lift(v x))`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM; LIFT_DROP]; ALL_TAC] THEN
  SUBGOAL_THEN `(\h:real^N. Cx(u' * v' h)) =
                (Cx o drop) o (\y. u' % y) o (\h. lift(v' h))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; DROP_CMUL; LIFT_DROP]; ALL_TAC] THEN
  MATCH_MP_TAC DIFF_CHAIN_AT THEN CONJ_TAC THENL
   [MATCH_MP_TAC DIFF_CHAIN_AT THEN ASM_REWRITE_TAC[] THEN
    ASM_REWRITE_TAC[GSYM HAS_REAL_FRECHET_DERIVATIVE_AT];
    MATCH_MP_TAC HAS_DERIVATIVE_LINEAR THEN
    REWRITE_TAC[linear; o_THM; DROP_ADD; DROP_CMUL; CX_ADD; CX_MUL;
                COMPLEX_CMUL]]);;

(* The derivative of lift(a + b * (x dot x)) at x is the map h -> lift(b *   *)
(* &2 * (x dot h)).                                                          *)
let HAS_DERIVATIVE_LIFT_AFFINE_DOT_SELF = prove
 (`!a b x:real^N.
      ((\x. lift(a + b * (x dot x))) has_derivative
       (\h. lift(b * &2 * (x dot h)))) (at x)`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `(\h:real^N. lift(b * &2 * (x dot h))) =
                (\h. vec 0 + b % (lift(x dot h) + lift(h dot x)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; GSYM LIFT_ADD; GSYM LIFT_CMUL; VECTOR_ADD_LID;
                LIFT_EQ; DOT_SYM] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[LIFT_ADD; LIFT_CMUL] THEN
  MATCH_MP_TAC HAS_DERIVATIVE_ADD THEN REWRITE_TAC[HAS_DERIVATIVE_CONST] THEN
  MATCH_MP_TAC HAS_DERIVATIVE_CMUL THEN
  MP_TAC(ISPECL [`\x y:real^N. lift(x dot y)`; `\x:real^N. x`; `\x:real^N. x`;
                 `\h:real^N. h`; `\h:real^N. h`; `x:real^N`]
                HAS_DERIVATIVE_BILINEAR_AT) THEN
  REWRITE_TAC[BILINEAR_DOT; HAS_DERIVATIVE_ID]);;

(* The derivative of the complex inverse of a function real^N -> complex at  *)
(* a point where it does not vanish.                                         *)
let HAS_DERIVATIVE_COMPLEX_INV_COMPOSE = prove
 (`!f:real^N->complex f' x.
      (f has_derivative f') (at x) /\ ~(f x = Cx(&0))
      ==> ((\x. inv(f x)) has_derivative
           (\h. --inv(f x pow 2) * f' h)) (at x)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\x:real^N. inv(f x)) = complex_inv o f` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `(\h:real^N. --inv((f:real^N->complex) (x:real^N) pow 2) * f'
    h) =
                (\z. --inv(f x pow 2) * z) o f'` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC DIFF_CHAIN_AT THEN ASM_REWRITE_TAC[GSYM has_complex_derivative]
    THEN
  MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_INV_BASIC THEN ASM_REWRITE_TAC[]);;

(* Smoothness by an inductive class: if e k has the real derivative e (k +   *)
(* 2) - &k * e (k + 1) everywhere, then every member of the smallest class P *)
(* of functions real^N -> complex that contains the coordinates Cx(x$i), the *)
(* constants and the functions Cx(e k (a + b * (x dot x))) and is closed     *)
(* under +, -, * and inverses of non-vanishing members is smooth             *)
(* (SMOOTH_ON_INVARIANT_FAMILY; by rule induction the class is closed under  *)
(* the partials in the basis directions).                                    *)
let SMOOTH_ON_DOT_SELF_CLASS = prove
 (`!e (P:(real^N->complex)->bool).
      (!k t. (e k has_real_derivative (e (k + 2) t - &k * e (k + 1) t))
             (atreal t)) /\
      (!f. P f <=>
           !Q. (!i. Q (\x. Cx(x$i))) /\
               (!c. Q (\x. c)) /\
               (!k a b. Q (\x. Cx(e k (a + b * (x dot x))))) /\
               (!f g. Q f /\ Q g ==> Q (\x. f x + g x)) /\
               (!f g. Q f /\ Q g ==> Q (\x. f x - g x)) /\
               (!f g. Q f /\ Q g ==> Q (\x. f x * g x)) /\
               (!f. Q f /\ (!x. ~(f x = Cx(&0))) ==> Q (\x. inv(f x)))
               ==> Q f)
      ==> !f. P f ==> smooth_on (:real^N) f`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "P"))
    THEN
  SUBGOAL_THEN
   `(!i. P (\x:real^N. Cx(x$i))) /\
    (!c. P (\x:real^N. c)) /\
    (!k a b. P (\x:real^N. Cx((e:num->real->real) k (a + b * (x dot x))))) /\
    (!f g. P f /\ P g ==> P (\x:real^N. f x + g x)) /\
    (!f g. P f /\ P g ==> P (\x:real^N. f x - g x)) /\
    (!f g. P f /\ P g ==> P (\x:real^N. f x * g x)) /\
    (!f. P f /\ (!x:real^N. ~(f x = Cx(&0))) ==> P (\x. inv(f x)))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN USE_THEN "P" (fun th -> REWRITE_TAC[th]) THENL
     [SMT_TAC[]; MESON_TAC[]; MESON_TAC[];
      REPEAT GEN_TAC THEN
     DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "hf") (LABEL_TAC "hg")) THEN
     X_GEN_TAC `Q:(real^N->complex)->bool` THEN DISCH_TAC THEN
     REMOVE_THEN "hf" (MP_TAC o SPEC `Q:(real^N->complex)->bool`) THEN
     REMOVE_THEN "hg" (MP_TAC o SPEC `Q:(real^N->complex)->bool`) THEN
     ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN ASM_SIMP_TAC[];
      REPEAT GEN_TAC THEN
     DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "hf") (LABEL_TAC "hg")) THEN
     X_GEN_TAC `Q:(real^N->complex)->bool` THEN DISCH_TAC THEN
     REMOVE_THEN "hf" (MP_TAC o SPEC `Q:(real^N->complex)->bool`) THEN
     REMOVE_THEN "hg" (MP_TAC o SPEC `Q:(real^N->complex)->bool`) THEN
     ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN ASM_SIMP_TAC[];
      REPEAT GEN_TAC THEN
     DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "hf") (LABEL_TAC "hg")) THEN
     X_GEN_TAC `Q:(real^N->complex)->bool` THEN DISCH_TAC THEN
     REMOVE_THEN "hf" (MP_TAC o SPEC `Q:(real^N->complex)->bool`) THEN
     REMOVE_THEN "hg" (MP_TAC o SPEC `Q:(real^N->complex)->bool`) THEN
     ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN ASM_SIMP_TAC[];
      REPEAT GEN_TAC THEN
     DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "hf") ASSUME_TAC) THEN
     X_GEN_TAC `Q:(real^N->complex)->bool` THEN DISCH_TAC THEN
     REMOVE_THEN "hf" (MP_TAC o SPEC `Q:(real^N->complex)->bool`) THEN
     ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f:real^N->complex. P f ==>
      P f /\
      ?f'. (!x. (f has_derivative f' x) (at x)) /\
           (!i. 1 <= i /\ i <= dimindex(:N) ==> P (\x. f' x (basis i)))`
  ASSUME_TAC THENL
   [REMOVE_THEN "P" (fun th -> GEN_REWRITE_TAC (BINDER_CONV o LAND_CONV) [th])
     THEN
    GEN_TAC THEN
    DISCH_THEN(MP_TAC o SPEC
     `\f:real^N->complex. P f /\
      ?f'. (!x. (f has_derivative f' x) (at x)) /\
           (!i. 1 <= i /\ i <= dimindex(:N) ==> P (\x. f' x (basis i)))`) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
     [X_GEN_TAC `i:num` THEN ASM_REWRITE_TAC[] THEN
      EXISTS_TAC `\x:real^N h:real^N. Cx(h$i)` THEN ASM_REWRITE_TAC[] THEN
      GEN_TAC THEN MATCH_MP_TAC HAS_DERIVATIVE_LINEAR THEN
      REWRITE_TAC[linear; VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT; CX_ADD;
                  CX_MUL; COMPLEX_CMUL];
      X_GEN_TAC `c:complex` THEN ASM_REWRITE_TAC[] THEN
      EXISTS_TAC `\x:real^N h:real^N. vec 0:complex` THEN
      ASM_REWRITE_TAC[HAS_DERIVATIVE_CONST];
      MAP_EVERY X_GEN_TAC [`k:num`; `a:real`; `b:real`] THEN ASM_REWRITE_TAC[]
        THEN
      EXISTS_TAC
       `\x:real^N h:real^N.
          Cx((e (k + 2) (a + b * (x dot x)) - &k * e (k + 1) (a + b * (x dot
            x))) *
             (b * &2 * (x dot h)))` THEN
      REWRITE_TAC[] THEN CONJ_TAC THENL
       [X_GEN_TAC `x:real^N` THEN
        MP_TAC(ISPECL
         [`(e:num->real->real) k`;
          `(e:num->real->real) (k + 2) (a + b * ((x:real^N) dot x)) -
           &k * e (k + 1) (a + b * (x dot x))`;
          `\x:real^N. a + b * (x dot x)`; `\h:real^N. b * &2 * ((x:real^N) dot
            h)`;
          `x:real^N`] HAS_DERIVATIVE_CX_REAL_COMPOSE) THEN
        ASM_REWRITE_TAC[HAS_DERIVATIVE_LIFT_AFFINE_DOT_SELF];
        X_GEN_TAC `j:num` THEN STRIP_TAC THEN
        SUBGOAL_THEN `!x:real^N. x dot basis j = x$j` (fun th ->
          REWRITE_TAC[th])
        THENL [ASM_SIMP_TAC[DOT_BASIS]; ALL_TAC] THEN
        REWRITE_TAC[CX_MUL; CX_SUB] THEN
        REPEAT((FIRST_ASSUM MATCH_ACCEPT_TAC ORELSE FIRST_ASSUM MATCH_MP_TAC)
          THEN
               REPEAT CONJ_TAC)];
      MAP_EVERY X_GEN_TAC [`f:real^N->complex`; `g:real^N->complex`] THEN
      DISCH_THEN(CONJUNCTS_THEN2
       (CONJUNCTS_THEN2 ASSUME_TAC
         (X_CHOOSE_THEN `f':real^N->real^N->complex` STRIP_ASSUME_TAC))
       (CONJUNCTS_THEN2 ASSUME_TAC
         (X_CHOOSE_THEN `g':real^N->real^N->complex` STRIP_ASSUME_TAC))) THEN
      CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      EXISTS_TAC `\x:real^N h:real^N.
                 (f':real^N->real^N->complex) x h + g' x h` THEN REWRITE_TAC[]
                   THEN
      CONJ_TAC THENL
       [GEN_TAC THEN MATCH_MP_TAC HAS_DERIVATIVE_ADD THEN
         ASM_REWRITE_TAC[ETA_AX];
        REPEAT STRIP_TAC THEN
        REPEAT((FIRST_ASSUM MATCH_ACCEPT_TAC ORELSE FIRST_ASSUM MATCH_MP_TAC)
          THEN
               REPEAT CONJ_TAC)];
      MAP_EVERY X_GEN_TAC [`f:real^N->complex`; `g:real^N->complex`] THEN
      DISCH_THEN(CONJUNCTS_THEN2
       (CONJUNCTS_THEN2 ASSUME_TAC
         (X_CHOOSE_THEN `f':real^N->real^N->complex` STRIP_ASSUME_TAC))
       (CONJUNCTS_THEN2 ASSUME_TAC
         (X_CHOOSE_THEN `g':real^N->real^N->complex` STRIP_ASSUME_TAC))) THEN
      CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      EXISTS_TAC `\x:real^N h:real^N.
                 (f':real^N->real^N->complex) x h - g' x h` THEN REWRITE_TAC[]
                   THEN
      CONJ_TAC THENL
       [GEN_TAC THEN MATCH_MP_TAC HAS_DERIVATIVE_SUB THEN
         ASM_REWRITE_TAC[ETA_AX];
        REPEAT STRIP_TAC THEN
        REPEAT((FIRST_ASSUM MATCH_ACCEPT_TAC ORELSE FIRST_ASSUM MATCH_MP_TAC)
          THEN
               REPEAT CONJ_TAC)];
      MAP_EVERY X_GEN_TAC [`f:real^N->complex`; `g:real^N->complex`] THEN
      DISCH_THEN(CONJUNCTS_THEN2
       (CONJUNCTS_THEN2 ASSUME_TAC
         (X_CHOOSE_THEN `f':real^N->real^N->complex` STRIP_ASSUME_TAC))
       (CONJUNCTS_THEN2 ASSUME_TAC
         (X_CHOOSE_THEN `g':real^N->real^N->complex` STRIP_ASSUME_TAC))) THEN
      CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      EXISTS_TAC `\x:real^N h:real^N.
                 (f:real^N->complex) x * g' x h + f' x h * g x` THEN
      REWRITE_TAC[] THEN CONJ_TAC THENL
       [X_GEN_TAC `x:real^N` THEN
        MP_TAC(ISPECL [`( * ):complex->complex->complex`; `f:real^N->complex`;
                       `g:real^N->complex`; `(f':real^N->real^N->complex) x`;
                       `(g':real^N->real^N->complex) x`; `x:real^N`]
                      HAS_DERIVATIVE_BILINEAR_AT) THEN
        ASM_REWRITE_TAC[BILINEAR_COMPLEX_MUL];
        REPEAT STRIP_TAC THEN
        REPEAT((FIRST_ASSUM MATCH_ACCEPT_TAC ORELSE FIRST_ASSUM MATCH_MP_TAC)
          THEN
               REPEAT CONJ_TAC)];
      X_GEN_TAC `f:real^N->complex` THEN
      DISCH_THEN(CONJUNCTS_THEN2
       (CONJUNCTS_THEN2 ASSUME_TAC
         (X_CHOOSE_THEN `f':real^N->real^N->complex` STRIP_ASSUME_TAC))
       ASSUME_TAC) THEN
      CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      EXISTS_TAC
       `\x:real^N h:real^N. (Cx(&0) - inv(f x) * inv(f x)) * f' x h` THEN
      REWRITE_TAC[] THEN CONJ_TAC THENL
       [X_GEN_TAC `x:real^N` THEN
        MP_TAC(ISPECL [`f:real^N->complex`; `(f':real^N->real^N->complex) x`;
                       `x:real^N`] HAS_DERIVATIVE_COMPLEX_INV_COMPOSE) THEN
        ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EQ_IMP THEN
        AP_THM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
        GEN_TAC THEN REWRITE_TAC[COMPLEX_POW_2; COMPLEX_INV_MUL] THEN
        CONV_TAC COMPLEX_RING;
        REPEAT STRIP_TAC THEN
        REPEAT((FIRST_ASSUM MATCH_ACCEPT_TAC ORELSE FIRST_ASSUM MATCH_MP_TAC)
          THEN
               REPEAT CONJ_TAC)]];
    ALL_TAC] THEN
  X_GEN_TAC `f:real^N->complex` THEN DISCH_TAC THEN
  MATCH_MP_TAC SMOOTH_ON_INVARIANT_FAMILY THEN
  EXISTS_TAC `P:(real^N->complex)->bool` THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `g:real^N->complex` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `g:real^N->complex`) THEN
    ASM_REWRITE_TAC[differentiable] THEN SMT_TAC[];
    MAP_EVERY X_GEN_TAC [`g:real^N->complex`; `i:num`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `g:real^N->complex`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `g':real^N->real^N->complex` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `!x:real^N. frechet_derivative (g:real^N->complex) (at x) =
      g' x`
     (fun th -> REWRITE_TAC[th])
    THENL
     [GEN_TAC THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC FRECHET_DERIVATIVE_AT
       THEN
      ASM_REWRITE_TAC[];
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]]);;

(* With e as in the previous lemma, Cx(e 0 (&4 - x dot x)) * inv(Cx(e 0 (&4  *)
(* - x dot x)) + Cx(e 0 (x dot x - &1))) is smooth on the whole space if the *)
(* denominator never vanishes.                                               *)
let SMOOTH_ON_RADIAL_BUMP_QUOTIENT = prove
 (`!e. (!k t. (e k has_real_derivative (e (k + 2) t - &k * e (k + 1) t))
              (atreal t)) /\
       (!x:real^N. ~(Cx(e 0 (&4 - x dot x)) + Cx(e 0 (x dot x - &1)) = Cx(&0)))
       ==> smooth_on (:real^N)
            (\x. Cx(e 0 (&4 - x dot x)) *
                 inv(Cx(e 0 (&4 - x dot x)) + Cx(e 0 (x dot x - &1))))`,
  GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!x:real^N. &4 - x dot x = &4 + -- &1 * (x dot x) /\
               x dot x - &1 = -- &1 + &1 * (x dot x)`
   (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN REWRITE_TAC[th])
  THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`e:num->real->real`;
    `\f:real^N->complex.
       !Q. (!i. Q (\x. Cx(x$i))) /\
           (!c. Q (\x. c)) /\
           (!k a b. Q (\x. Cx((e:num->real->real) k (a + b * (x dot x))))) /\
           (!f g. Q f /\ Q g ==> Q (\x. f x + g x)) /\
           (!f g. Q f /\ Q g ==> Q (\x. f x - g x)) /\
           (!f g. Q f /\ Q g ==> Q (\x. f x * g x)) /\
           (!f. Q f /\ (!x. ~(f x = Cx(&0))) ==> Q (\x. inv(f x)))
           ==> Q f`] SMOOTH_ON_DOT_SELF_CLASS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  X_GEN_TAC `Q:(real^N->complex)->bool` THEN STRIP_TAC THEN
  REPEAT((FIRST_ASSUM MATCH_ACCEPT_TAC ORELSE FIRST_ASSUM MATCH_MP_TAC) THEN
         REPEAT CONJ_TAC));;

(* For a, b >= 0 with a + b > 0: a * inv(a + b) lies in [0,1], is 1 if b = 0 *)
(* and 0 if a = 0.                                                           *)
let REAL_MUL_INV_ADD_BOUNDS = prove
 (`!a b:real. &0 <= a /\ &0 <= b /\ &0 < a + b
         ==> &0 <= a * inv(a + b) /\ a * inv(a + b) <= &1 /\
             (b = &0 ==> a * inv(a + b) = &1) /\
             (a = &0 ==> a * inv(a + b) = &0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LE_INV; REAL_LT_IMP_LE];
    ASM_SIMP_TAC[GSYM real_div; REAL_LE_LDIV_EQ] THEN ASM_REAL_ARITH_TAC;
    DISCH_TAC THEN ASM_REWRITE_TAC[REAL_ADD_RID] THEN
    MATCH_MP_TAC REAL_MUL_RINV THEN ASM_REAL_ARITH_TAC;
    DISCH_TAC THEN ASM_REWRITE_TAC[REAL_MUL_LZERO]]);;

(* A smooth radial bump function: g x = Cx(h(x dot x)) with h r = E(4 - r) / *)
(* (E(4 - r) + E(r - 1)) and E t = exp(--inv t) for t > 0, E t = 0           *)
(* otherwise. g is smooth with compact support, real with values in [0,1],   *)
(* equal to 1 on the closed unit ball and 0 for norm x >= 2. The space is    *)
(* real^N, smooth is smooth_on (:real^N), compact support is a compact       *)
(* closure of the support.                                                   *)
let EXISTS_HAS_COMPACT_SUPPORT_RE_NONNEG_APPLY_EQ_ONE_OF_NORM_LE_ONE = prove
 (`?g:real^N->complex.
        smooth_on (:real^N) g /\ compact(closure{x | ~(g x = Cx(&0))}) /\
        (!x. &0 <= Re(g x) /\ Im(g x) = &0) /\ (!x. norm(g x) <= &1) /\
        (!x. norm x <= &1 ==> g x = Cx(&1)) /\
        (!x. &2 <= norm x ==> g x = Cx(&0))`,
  MP_TAC(ISPEC `\k t. if &0 < t then inv t pow k * exp(--inv t) else &0`
    SMOOTH_ON_RADIAL_BUMP_QUOTIENT) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [REPEAT GEN_TAC THEN
      MP_TAC(SPECL [`k:num`; `t:real`]
        HAS_REAL_DERIVATIVE_POW_INV_MUL_EXP_NEG_INV_STEP) THEN
      MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      COND_CASES_TAC THEN REAL_ARITH_TAC;
      X_GEN_TAC `x:real^N` THEN
      REWRITE_TAC[GSYM CX_ADD; CX_INJ; real_pow; REAL_MUL_LID] THEN
      MP_TAC(SPEC `--inv(&4 - (x:real^N) dot x)` REAL_EXP_POS_LT) THEN
      MP_TAC(SPEC `--inv((x:real^N) dot x - &1)` REAL_EXP_POS_LT) THEN
      REPEAT COND_CASES_TAC THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[real_pow; REAL_MUL_LID] THEN DISCH_TAC THEN
  EXISTS_TAC
   `\x:real^N.
      Cx(if &0 < &4 - x dot x then exp(--inv(&4 - x dot x)) else &0) *
      inv(Cx(if &0 < &4 - x dot x then exp(--inv(&4 - x dot x)) else &0) +
          Cx(if &0 < x dot x - &1 then exp(--inv(x dot x - &1)) else &0))` THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  REWRITE_TAC[GSYM CX_ADD; GSYM CX_INV; GSYM CX_MUL; RE_CX; IM_CX;
              COMPLEX_NORM_CX; CX_INJ] THEN
  SUBGOAL_THEN
   `!x:real^N.
      &0 <= (if &0 < &4 - x dot x then exp(--inv(&4 - x dot x)) else &0) /\
      &0 <= (if &0 < x dot x - &1 then exp(--inv(x dot x - &1)) else &0) /\
      &0 < (if &0 < &4 - x dot x then exp(--inv(&4 - x dot x)) else &0) +
           (if &0 < x dot x - &1 then exp(--inv(x dot x - &1)) else &0) /\
      (norm x <= &1
       ==> (if &0 < x dot x - &1 then exp(--inv(x dot x - &1)) else &0) =
           &0) /\
      (&2 <= norm x
       ==> (if &0 < &4 - x dot x then exp(--inv(&4 - x dot x)) else &0) =
           &0)`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:real^N` THEN
    SUBGOAL_THEN `(norm(x:real^N) <= &1 ==> norm x pow 2 <= &1) /\
                  (&2 <= norm x ==> &4 <= norm x pow 2)` MP_TAC THENL
     [CONJ_TAC THEN DISCH_TAC THENL
       [MATCH_MP_TAC REAL_POW_1_LE THEN ASM_REWRITE_TAC[NORM_POS_LE];
        MP_TAC(SPECL [`2`; `&2:real`; `norm(x:real^N)`] REAL_POW_LE2) THEN
        ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC];
      ALL_TAC] THEN
    MP_TAC(SPEC `--inv(&4 - (x:real^N) dot x)` REAL_EXP_POS_LT) THEN
    MP_TAC(SPEC `--inv((x:real^N) dot x - &1)` REAL_EXP_POS_LT) THEN
    REWRITE_TAC[GSYM NORM_POW_2] THEN
    REPEAT COND_CASES_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[COMPACT_EQ_BOUNDED_CLOSED; CLOSED_CLOSURE] THEN
    MATCH_MP_TAC BOUNDED_SUBSET THEN EXISTS_TAC `cball(vec 0:real^N,&2)` THEN
    REWRITE_TAC[BOUNDED_CBALL] THEN MATCH_MP_TAC CLOSURE_MINIMAL THEN
    REWRITE_TAC[CLOSED_CBALL; SUBSET; IN_ELIM_THM; IN_CBALL_0] THEN
    X_GEN_TAC `x:real^N` THEN FIRST_ASSUM(STRIP_ASSUME_TAC o SPEC `x:real^N`)
      THEN
    ASM_CASES_TAC `&2 <= norm(x:real^N)` THENL
     [ASM_SMT_TAC[REAL_MUL_INV_ADD_BOUNDS]; ASM_REAL_ARITH_TAC];
    X_GEN_TAC `x:real^N` THEN FIRST_ASSUM(STRIP_ASSUME_TAC o SPEC `x:real^N`)
      THEN
    ASM_SMT_TAC[REAL_MUL_INV_ADD_BOUNDS];
    X_GEN_TAC `x:real^N` THEN FIRST_ASSUM(STRIP_ASSUME_TAC o SPEC `x:real^N`)
      THEN
    MATCH_MP_TAC(REAL_ARITH `&0 <= y /\ y <= &1 ==> abs(y:real) <= &1`) THEN
    ASM_SMT_TAC[REAL_MUL_INV_ADD_BOUNDS];
    X_GEN_TAC `x:real^N` THEN FIRST_ASSUM(STRIP_ASSUME_TAC o SPEC `x:real^N`)
      THEN
    DISCH_TAC THEN ASM_SMT_TAC[REAL_MUL_INV_ADD_BOUNDS];
    X_GEN_TAC `x:real^N` THEN FIRST_ASSUM(STRIP_ASSUME_TAC o SPEC `x:real^N`)
      THEN
    DISCH_TAC THEN ASM_SMT_TAC[REAL_MUL_INV_ADD_BOUNDS]]);;
