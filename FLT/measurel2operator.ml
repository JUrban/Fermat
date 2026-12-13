(* ========================================================================= *)
(* Bounded operators on the Lebesgue L2 space of an abstract measure space   *)
(* with complex values: the complex pairing via real dot products, closures  *)
(* of subspaces, orthogonal projection onto a closed complex subspace,       *)
(* extension of bounded a.e.-linear maps from a dense subspace to its        *)
(* closure and then to all of L2 (through the projection), and the transfer  *)
(* of an adjoint relation from the dense subspace.                           *)
(* All lemmas are general top-level theorems.                                *)
(*                                                                           *)
(* No new definitions, overloads or infix. Numeral priority: the             *)
(* interface is saved right after the needs block, the real priority is      *)
(* pinned, and the saved interface is restored at the end.                   *)
(* ========================================================================= *)
(* Pruned for this repository: 5 of the 31 theorems of this file are kept.   *)

needs "FLT/measurel2hilbert.ml";;

let measurel2operator_saved_interface = !the_interface;;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* Complex functions as real^2 functions: the complex pairing, scalar        *)
(* multiples, limits, closures, the orthogonal projection onto a closed      *)
(* complex subspace.                                                         *)
(* ------------------------------------------------------------------------- *)

let COMPLEX_CNJ_MUL_DOT = prove
 (`!a b:complex.
     Re(cnj a * b) = a dot b /\ Im(cnj a * b) = a dot (--ii * b) /\
     (cnj a * b)$1 = a dot b /\ (cnj a * b)$2 = a dot (--ii * b)`,
  REWRITE_TAC[GSYM RE_DEF; GSYM IM_DEF; DOT_2] THEN
  REWRITE_TAC[RE_DEF; IM_DEF] THEN
  REWRITE_TAC[complex_mul; cnj; complex_neg; ii; RE; IM; GSYM RE_DEF;
              GSYM IM_DEF; DOT_2] THEN
  REWRITE_TAC[RE_DEF; IM_DEF; DOT_2] THEN
  SIMP_TAC[complex; VECTOR_2; RE_DEF; IM_DEF] THEN REAL_ARITH_TAC);;

let MEASURE_LP_2_COMPLEX_LMUL = prove
 (`!(m:A measure_space) (f:A->complex) (a:complex).
     f IN measure_lp m (&2)
     ==> (\x. a * f x) IN measure_lp m (&2) /\
         measure_lnorm m (&2) (\x. a * f x) =
         norm a * measure_lnorm m (&2) f`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[MEASURE_LP_2_POW]) THEN
  SUBGOAL_THEN `(\x. (a:complex) * (f:A->complex) x) IN measure_lp m (&2)`
  ASSUME_TAC THENL
   [REWRITE_TAC[MEASURE_LP_2_POW; COMPLEX_NORM_MUL; REAL_POW_MUL] THEN
    ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_LMUL] THEN
    MP_TAC(ISPECL [`m:A measure_space`; `f:A->complex`; `\z:complex. a * z`]
      MEASURE_MEASURABLE_COMPOSE_CONTINUOUS) THEN
    ASM_REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
    GEN_TAC THEN MATCH_MP_TAC CONTINUOUS_COMPLEX_LMUL THEN
    REWRITE_TAC[CONTINUOUS_AT_ID];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[MEASURE_LNORM_2_SQRT; COMPLEX_NORM_MUL; REAL_POW_MUL;
               MEASURE_REAL_INTEGRAL_LMUL] THEN
  ASM_SIMP_TAC[SQRT_MUL; REAL_LE_POW_2; POW_2_SQRT; NORM_POS_LE;
               MEASURE_LNORM_2_SQRT]);;

let MEASURE_LP_2_CNJ_MUL_INTEGRAL = prove
 (`!(m:A measure_space) (f:A->complex) g.
     f IN measure_lp m (&2) /\ g IN measure_lp m (&2)
     ==> measure_integrable m (\x. cnj(f x) * g x) /\
         Re(measure_integral m (\x. cnj(f x) * g x)) =
         measure_real_integral m (\x. f x dot g x) /\
         Im(measure_integral m (\x. cnj(f x) * g x)) =
         measure_real_integral m (\x. f x dot (--ii * g x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(\x. --ii * (g:A->complex) x) IN measure_lp m (&2)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[MEASURE_LP_2_COMPLEX_LMUL]; ALL_TAC] THEN
  SUBGOAL_THEN `measure_integrable m (\x. cnj((f:A->complex) x) *
                                          (g:A->complex) x)` ASSUME_TAC THENL
   [REWRITE_TAC[measure_integrable; DIMINDEX_2;
                ARITH_RULE `1 <= i /\ i <= 2 <=> i = 1 \/ i = 2`] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[COMPLEX_CNJ_MUL_DOT] THEN
    ASM_SIMP_TAC[MEASURE_LP_2_DOT_INTEGRABLE];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[RE_DEF; IM_DEF] THEN
  ASM_SIMP_TAC[MEASURE_INTEGRAL_COMPONENT; DIMINDEX_2; ARITH] THEN
  REWRITE_TAC[COMPLEX_CNJ_MUL_DOT]);;

let MEASURE_LP_2_DOT_INTEGRAL_ABS_LE = prove
 (`!(m:A measure_space) (f:A->real^N) g.
     f IN measure_lp m (&2) /\ g IN measure_lp m (&2)
     ==> abs(measure_real_integral m (\x. f x dot g x)) <=
         measure_lnorm m (&2) f * measure_lnorm m (&2) g`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`m:A measure_space`; `f:A->real^N`; `g:A->real^N`]
    MEASURE_LP_2_NORM_MUL_CAUCHY_SCHWARZ) THEN
  MP_TAC(ISPECL [`m:A measure_space`; `f:A->real^N`; `g:A->real^N`]
    MEASURE_LP_2_DOT_INTEGRABLE) THEN
  ASM_SIMP_TAC[MEASURE_LNORM_2_SQRT] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `abs(measure_real_integral m (\x. (f:A->real^N) x dot g x)) <=
    measure_real_integral m (\x. norm(f x) * norm(g x))`
  ASSUME_TAC THENL
   [REWRITE_TAC[REAL_ABS_BOUNDS] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`m:A measure_space`;
        `\x:A. --(norm((f:A->real^N) x) * norm((g:A->real^N) x))`;
        `\x:A. (f:A->real^N) x dot g x`] MEASURE_REAL_INTEGRAL_LE_AE) THEN
      ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_NEG] THEN
      DISCH_THEN MATCH_MP_TAC THEN MATCH_MP_TAC MEASURE_AE_TRIVIAL THEN
      REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`(f:A->real^N) x`; `(g:A->real^N) x`]
        NORM_CAUCHY_SCHWARZ_ABS) THEN REAL_ARITH_TAC;
      MP_TAC(ISPECL [`m:A measure_space`; `\x:A. (f:A->real^N) x dot g x`;
        `\x:A. norm((f:A->real^N) x) * norm((g:A->real^N) x)`]
        MEASURE_REAL_INTEGRAL_LE_AE) THEN
      ASM_SIMP_TAC[] THEN
      DISCH_THEN MATCH_MP_TAC THEN MATCH_MP_TAC MEASURE_AE_TRIVIAL THEN
      REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`(f:A->real^N) x`; `(g:A->real^N) x`]
        NORM_CAUCHY_SCHWARZ_ABS) THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REAL_ARITH
   `(a:real) <= c ==> c <= d ==> a <= d`)) THEN
  ASM_SIMP_TAC[GSYM SQRT_MUL] THEN MATCH_MP_TAC REAL_LE_RSQRT THEN
  ASM_REWRITE_TAC[]);;

let MEASURE_LNORM_2_POS_LE = prove
 (`!(m:A measure_space) (f:A->real^N).
     f IN measure_lp m (&2) ==> &0 <= measure_lnorm m (&2) f`,
  SIMP_TAC[MEASURE_LNORM_2_SQRT; SQRT_POS_LE]);;

(* ------------------------------------------------------------------------- *)
(* Bounded a.e.-linear maps: extension from a dense subspace to its          *)
(* closure, linearity of the extension, continuity of the real pairing,      *)
(* extension of an adjoint relation, composition with the projection.        *)
(* ------------------------------------------------------------------------- *)

the_interface := measurel2operator_saved_interface;;
