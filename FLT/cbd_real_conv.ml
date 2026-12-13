(* ========================================================================= *)
(* cbd_real_conv.ml -- the place C over R (cyclic base change for GL2,       *)
(* Langlands-Tunnell): convolution of the function classes of the            *)
(* archimedean matching.                                                     *)
(*                                                                           *)
(* (K1) CR_CONV_CLASS_R, CR_CONV_CLASS_C: the smooth compactly supported     *)
(*      functions on GL2(R) and GL2(C) are closed under the convolution      *)
(*      (f * g)(z) = INT f(y) g(y^-1 z) d mu(y) for a Haar measure mu, and   *)
(*      so are the bi-weights for SO(2), the support in det > 0 and the      *)
(*      bi-invariance under U(2).                                            *)
(* (K2) CR_CONV_WEIGHTS_ZERO: functions of different bi-weights have         *)
(*      convolution 0.                                                       *)
(* (K3) CR_SPLIT_CONVOLUTION, CR_TWISTED_SPLIT_CONVOLUTION: the constant     *)
(*      term (split transform, twisted split transform) of a convolution is  *)
(*      the multiplicative convolution of the constant terms, with the       *)
(*      constants mu(box_r) and mu(box_c) / 4.                               *)
(* (H)  CR_BC_CONVOLUTION: b_m (ph * ps) = kap * (b_m ph * b_m ps), and      *)
(*      CR_BC_CONVOLUTION_CROSS: b0 ph * b1 ps = b1 ph * b0 ps = 0.          *)
(*                                                                           *)
(* Method. Smoothness of a convolution: differentiation under the integral   *)
(* sign for a finite measure on a compact space (Part I, A and B), applied   *)
(* to the restriction of the Haar measure to a compact set that carries f;   *)
(* no density of the Haar measure is needed. Weights and invariance: left    *)
(* and right translation of the variable of integration. Constant terms:     *)
(* the Haar measure in Iwasawa form with exponential coordinates on the      *)
(* diagonal (GL2(R): from the split chart of archorbsplit.ml; GL2(C): from   *)
(* cbd_real_iwasawa.ml), Fubini for continuous functions with bounded        *)
(* support (Part I, C; Part IV, G) and the substitution b = e^q, b = e^(2q). *)
(* (H): by the uniqueness of b_m (CR_BC_UNIQUE).                             *)
(*                                                                           *)
(* From cbd_real_abel.ml: CR_BC_CLASS, CR_BC_UNIQUE, CR_ABEL_SMOOTH_COMPACT_ *)
(* CMUL; from cbd_real_twisted.ml: CR_U2_IMP_SU2_BI_INVARIANT, CR_SU2_       *)
(* AVERAGE_U2; from cbd_real_iwasawa.ml and cbd_real_twistedorb.ml: the Haar *)
(* measure of GL2(C) in Iwasawa form and general lemmas.                     *)
(* ========================================================================= *)
(* Pruned for this repository: 79 of the 80 theorems of this file are kept.  *)

let cbd_real_conv_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/cbd_real_defs.ml";;
type_invention_error := false;;
needs "FLT/gl2_unimodular.ml";;
type_invention_error := false;;
needs "FLT/cbd_real_iwasawa.ml";;
type_invention_error := false;;
needs "FLT/cbd_real_twisted.ml";;
type_invention_error := false;;
needs "FLT/cbd_real_twistedorb.ml";;
type_invention_error := false;;
needs "FLT/cbd_real_abel.ml";;
type_invention_error := cbd_real_conv_saved_tie;;

let cbd_real_conv_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* Part I. General lemmas.                                                   *)
(*                                                                           *)
(* A. Differentiation under the integral sign for a finite measure: the      *)
(* analogues, for measure_integral, of HAS_DERIVATIVE_INTEGRAL_INTERVAL_     *)
(* PARAMETER, HAS_DERIVATIVE_INTEGRAL_SMUL_COMP and CONT_DIFF_INTEGRAL_SMUL_ *)
(* COMP_LEBESGUE of cinfinity.ml (same proofs).                              *)
(* ------------------------------------------------------------------------- *)

(* Differentiation under the integral sign: the derivative in the parameter  *)
(* is integrable and uniformly continuous in the parameter, uniformly on the *)
(* carrier.                                                                  *)
let MEASURE_INTEGRAL_HAS_DERIVATIVE_PARAMETER = prove
 (`!(m:A measure_space) (f:A->real^P->complex)
    (f':A->real^P->real^P->complex).
     measure_carrier m IN measure_finite m /\
     (!x p. x IN measure_carrier m ==> (f x has_derivative f' x p) (at p)) /\
     (!p. measure_integrable m (\x. f x p)) /\
     (!p u. measure_integrable m (\x. f' x p u)) /\
     (!e. &0 < e
          ==> ?d. &0 < d /\
                  !x p q u. x IN measure_carrier m /\ norm(q - p) < d
                            ==> norm(f' x q u - f' x p u) <= e * norm u)
     ==> !p. ((\p. measure_integral m (\x. f x p)) has_derivative
              (\u. measure_integral m (\x. f' x p u))) (at p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `p:real^P` THEN
  SUBGOAL_THEN
   `!x p. x IN measure_carrier m
          ==> linear((f':A->real^P->real^P->complex) x p)`
  ASSUME_TAC THENL [ASM_SMT_TAC[has_derivative]; ALL_TAC] THEN
  REWRITE_TAC[HAS_DERIVATIVE_AT_ALT] THEN CONJ_TAC THENL
   [REWRITE_TAC[linear] THEN CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`u1:real^P`; `u2:real^P`] THEN
      MP_TAC(ISPECL
       [`m:A measure_space`;
        `\z:A. (f':A->real^P->real^P->complex) z p (u1 + u2)`;
        `\z:A. (f':A->real^P->real^P->complex) z p u1 + f' z p u2`]
       MEASURE_INTEGRAL_EQ_ON) THEN
      REWRITE_TAC[] THEN ANTS_TAC THENL
       [ASM_SMT_TAC[LINEAR_ADD]; DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
      MP_TAC(ISPECL
       [`m:A measure_space`;
        `\z:A. (f':A->real^P->real^P->complex) z p u1`;
        `\z:A. (f':A->real^P->real^P->complex) z p u2`]
       MEASURE_INTEGRAL_ADD) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]);
      MAP_EVERY X_GEN_TAC [`c:real`; `u1:real^P`] THEN
      MP_TAC(ISPECL
       [`m:A measure_space`;
        `\z:A. (f':A->real^P->real^P->complex) z p (c % u1)`;
        `\z:A. c % (f':A->real^P->real^P->complex) z p u1`]
       MEASURE_INTEGRAL_EQ_ON) THEN
      REWRITE_TAC[] THEN ANTS_TAC THENL
       [ASM_SMT_TAC[LINEAR_CMUL]; DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
      MP_TAC(ISPECL
       [`m:A measure_space`;
        `\z:A. (f':A->real^P->real^P->complex) z p u1`; `c:real`]
       MEASURE_INTEGRAL_CMUL) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th])];
    ALL_TAC] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  ABBREV_TAC `V = measure_value (m:A measure_space) (measure_carrier m)` THEN
  SUBGOAL_THEN `&0 <= V` ASSUME_TAC THENL
   [EXPAND_TAC "V" THEN REWRITE_TAC[MEASURE_VALUE_POS]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `e / (&2 * V + &1)`) THEN
  ASM_SIMP_TAC[REAL_LT_DIV; REAL_ARITH `&0 <= V ==> &0 < &2 * V + &1`] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `d:real` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `q:real^P` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`m:A measure_space`;
    `\x:A. (f:A->real^P->complex) x q`;
    `\x:A. (f:A->real^P->complex) x p`]
   MEASURE_INTEGRAL_SUB) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`m:A measure_space`;
    `\x:A. (f:A->real^P->complex) x q - f x p`;
    `\x:A. (f':A->real^P->real^P->complex) x p (q - p)`]
   MEASURE_INTEGRAL_SUB) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL
   [`m:A measure_space`;
    `\x:A. ((f:A->real^P->complex) x q - f x p) - f' x p (q - p)`;
    `e / (&2 * V + &1) * norm(q - p:real^P)`]
   MEASURE_INTEGRAL_NORM_BOUND) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    MATCH_MP_TAC DIFFERENTIABLE_BOUND_SEGMENT_LINEAR THEN
    EXISTS_TAC `(f':A->real^P->real^P->complex) x` THEN
    ASM_SIMP_TAC[] THEN REPEAT STRIP_TAC THEN REWRITE_TAC[ETA_AX] THEN
    ASM_SIMP_TAC[] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    TRANS_TAC REAL_LET_TRANS `norm(q - p:real^P)` THEN
    ASM_SMT_TAC[SEGMENT_BOUND];
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `b <= c ==> a <= b ==> a <= c`) THEN
  SUBGOAL_THEN
   `&2 * (e / (&2 * V + &1) * norm(q - p:real^P)) * V =
    (e * norm(q - p)) * ((&2 * V) / (&2 * V + &1))`
  SUBST1_TAC THENL
   [REWRITE_TAC[real_div] THEN CONV_TAC REAL_RING; ALL_TAC] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN
  ASM_SIMP_TAC[REAL_LE_MUL; REAL_LT_IMP_LE; NORM_POS_LE; REAL_LE_LDIV_EQ;
               REAL_ARITH `&0 <= V ==> &0 < &2 * V + &1`] THEN
  ASM_REAL_ARITH_TAC);;

(* The case of x |-> a(x) f(c(x),p) with f smooth of compact support and a,  *)
(* c continuous on a compact space that carries the measure.                 *)
let MEASURE_INTEGRAL_HAS_DERIVATIVE_SMUL_COMP = prove
 (`!(top:A topology) (m:A measure_space) k (a:A->complex) (c:A->real^M)
    (f:real^(M,P)finite_sum->complex) p.
     compact_in top k /\ measure_carrier m SUBSET k /\
     measure_carrier m IN measure_finite m /\
     (!u. open_in top u
          ==> {x | x IN measure_carrier m /\ x IN u} IN measure_sets m) /\
     continuous_map (top,euclidean) a /\
     continuous_map (top,euclidean) c /\
     smooth_on (:real^(M,P)finite_sum) f /\
     compact(closure{z | ~(f z = vec 0)})
     ==> ((\p. measure_integral m (\x. a x * f(pastecart (c x) p)))
          has_derivative
          (\u. measure_integral m
                 (\x. a x * frechet_derivative f (at (pastecart (c x) p))
                                (pastecart (vec 0) u)))) (at p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!z. (f:real^(M,P)finite_sum->complex) differentiable (at z)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `smooth_on (:real^(M,P)finite_sum)
                           (f:real^(M,P)finite_sum->complex)` THEN
    REWRITE_TAC[smooth_on] THEN DISCH_THEN(MP_TAC o SPEC `[]:num list`) THEN
    SIMP_TAC[ALL; higher_partial; DIFFERENTIABLE_ON_EQ_DIFFERENTIABLE_AT;
             OPEN_UNIV; IN_UNIV];
    ALL_TAC] THEN
  SUBGOAL_THEN `(f:real^(M,P)finite_sum->complex) continuous_on
                (:real^(M,P)finite_sum)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[DIFFERENTIABLE_IMP_CONTINUOUS_ON;
                 DIFFERENTIABLE_ON_EQ_DIFFERENTIABLE_AT; OPEN_UNIV];
    ALL_TAC] THEN
  SUBGOAL_THEN `?B. &0 < B /\ !x:A. x IN k ==> norm((a:A->complex) x) <= B`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`top:A topology`; `euclidean:(complex)topology`;
                   `a:A->complex`; `k:A->bool`] IMAGE_COMPACT_IN) THEN
    ASM_REWRITE_TAC[COMPACT_IN_EUCLIDEAN] THEN
    DISCH_THEN(MP_TAC o MATCH_MP COMPACT_IMP_BOUNDED) THEN
    REWRITE_TAC[BOUNDED_POS; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(g:real^(M,P)finite_sum->complex) (q:real^P).
       g continuous_on (:real^(M,P)finite_sum)
       ==> measure_integrable m
             (\x:A. (a:A->complex) x * g(pastecart ((c:A->real^M) x) q))`
  (LABEL_TAC "int") THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC MEASURE_INTEGRABLE_CONTINUOUS_MAP_COMPACT THEN
    MAP_EVERY EXISTS_TAC [`top:A topology`; `k:A->bool`] THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(\x:A. (g:real^(M,P)finite_sum->complex)
               (pastecart ((c:A->real^M) x) (q:real^P))) =
      g o (\x. pastecart (c x) q)` SUBST1_TAC THENL
     [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC `euclidean:(real^(M,P)finite_sum)topology` THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_EUCLIDEAN_EUCLIDEAN] THEN
    REWRITE_TAC[CONTINUOUS_MAP_COMPONENTWISE_REAL] THEN
    SIMP_TAC[pastecart; LAMBDA_BETA] THEN X_GEN_TAC `i:num` THEN
    STRIP_TAC THEN ASM_CASES_TAC `i <= dimindex(:M)` THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_REAL_CONST] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_EUCLIDEAN_COMPONENT THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`m:A measure_space`;
    `\(x:A) (q:real^P). (a:A->complex) x *
        (f:real^(M,P)finite_sum->complex)(pastecart ((c:A->real^M) x) q)`;
    `\(x:A) (q:real^P) (u:real^P). (a:A->complex) x *
        frechet_derivative (f:real^(M,P)finite_sum->complex)
          (at (pastecart ((c:A->real^M) x) q)) (pastecart (vec 0) u)`]
   MEASURE_INTEGRAL_HAS_DERIVATIVE_PARAMETER) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`x:A`; `q:real^P`] THEN DISCH_TAC THEN
      MP_TAC(ISPECL
       [`\q:real^P. (f:real^(M,P)finite_sum->complex)
                      (pastecart ((c:A->real^M) x) q)`;
        `\z:complex. (a:A->complex) x * z`;
        `\u:real^P. frechet_derivative (f:real^(M,P)finite_sum->complex)
                     (at (pastecart ((c:A->real^M) x) q))
                     (pastecart (vec 0) u)`;
        `\z:complex. (a:A->complex) x * z`; `q:real^P`] DIFF_CHAIN_AT) THEN
      REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
       [MATCH_MP_TAC HAS_DERIVATIVE_PASTECART_RIGHT_COMP THEN
        ASM_REWRITE_TAC[];
        MATCH_MP_TAC HAS_DERIVATIVE_LINEAR THEN
        REWRITE_TAC[LINEAR_COMPLEX_MUL]];
      GEN_TAC THEN USE_THEN "int" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      MAP_EVERY X_GEN_TAC [`q:real^P`; `u:real^P`] THEN
      USE_THEN "int" (MP_TAC o SPECL
       [`\z. frechet_derivative (f:real^(M,P)finite_sum->complex) (at z)
               (pastecart (vec 0) (u:real^P))`; `q:real^P`]) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_SIMP_TAC[CONTINUOUS_ON_FRECHET_DERIVATIVE_SMOOTH_ON];
      X_GEN_TAC `e:real` THEN DISCH_TAC THEN
      MP_TAC(ISPEC `f:real^(M,P)finite_sum->complex`
        FRECHET_DERIVATIVE_UNIFORM_SMOOTH_ON) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `(e:real) / B`) THEN
      ASM_SIMP_TAC[REAL_LT_DIV] THEN MATCH_MP_TAC MONO_EXISTS THEN
      X_GEN_TAC `d:real` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      MAP_EVERY X_GEN_TAC [`x:A`; `p1:real^P`; `q1:real^P`; `u:real^P`] THEN
      STRIP_TAC THEN
      REWRITE_TAC[GSYM COMPLEX_SUB_LDISTRIB; COMPLEX_NORM_MUL] THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `B * e / B * norm(u:real^P)` THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC[NORM_POS_LE] THEN
        CONJ_TAC THENL
         [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM SET_TAC[]; ALL_TAC] THEN
        FIRST_X_ASSUM(MP_TAC o SPECL
         [`pastecart ((c:A->real^M) x) (p1:real^P):real^(M,P)finite_sum`;
          `pastecart ((c:A->real^M) x) (q1:real^P):real^(M,P)finite_sum`;
          `pastecart (vec 0:real^M) (u:real^P)`]) THEN
        REWRITE_TAC[NORM_PASTECART_0; dist; PASTECART_SUB; VECTOR_SUB_REFL]
        THEN ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[REAL_FIELD `&0 < (B:real) ==> B * e / B * n = e * n`;
                     REAL_LE_REFL]]];
    DISCH_THEN(MP_TAC o SPEC `p:real^P`) THEN REWRITE_TAC[]]);;

(* The partial derivatives of the parameter integral, of first and of every  *)
(* order.                                                                    *)
let MEASURE_INTEGRAL_HIGHER_PARTIAL_1_SMUL_COMP = prove
 (`!(top:A topology) (m:A measure_space) k (a:A->complex) (c:A->real^M)
    (f:real^(M,P)finite_sum->complex) i.
     compact_in top k /\ measure_carrier m SUBSET k /\
     measure_carrier m IN measure_finite m /\
     (!u. open_in top u
          ==> {x | x IN measure_carrier m /\ x IN u} IN measure_sets m) /\
     continuous_map (top,euclidean) a /\
     continuous_map (top,euclidean) c /\
     smooth_on (:real^(M,P)finite_sum) f /\
     compact(closure{z | ~(f z = vec 0)}) /\
     1 <= i /\ i <= dimindex(:P)
     ==> higher_partial [i]
           (\p. measure_integral m (\x. a x * f(pastecart (c x) p))) =
         (\p. measure_integral m
                (\x. a x * higher_partial [dimindex(:M) + i] f
                             (pastecart (c x) p)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `p:real^P` THEN
  REWRITE_TAC[higher_partial] THEN
  MP_TAC(ISPECL [`top:A topology`; `m:A measure_space`; `k:A->bool`;
                 `a:A->complex`; `c:A->real^M`;
                 `f:real^(M,P)finite_sum->complex`; `p:real^P`]
    MEASURE_INTEGRAL_HAS_DERIVATIVE_SMUL_COMP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM o MATCH_MP FRECHET_DERIVATIVE_AT) THEN
  ASM_SIMP_TAC[PASTECART_VEC_0_BASIS]);;

let MEASURE_INTEGRAL_HIGHER_PARTIAL_SMUL_COMP = prove
 (`!(top:A topology) (m:A measure_space) k (a:A->complex) (c:A->real^M)
    (f:real^(M,P)finite_sum->complex) l.
     compact_in top k /\ measure_carrier m SUBSET k /\
     measure_carrier m IN measure_finite m /\
     (!u. open_in top u
          ==> {x | x IN measure_carrier m /\ x IN u} IN measure_sets m) /\
     continuous_map (top,euclidean) a /\
     continuous_map (top,euclidean) c /\
     smooth_on (:real^(M,P)finite_sum) f /\
     compact(closure{z | ~(f z = vec 0)}) /\
     ALL (\i. 1 <= i /\ i <= dimindex(:P)) l
     ==> higher_partial l
           (\p. measure_integral m (\x. a x * f(pastecart (c x) p))) =
         (\p. measure_integral m
                (\x. a x * higher_partial (MAP (\i. dimindex(:M) + i) l) f
                             (pastecart (c x) p)))`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[MAP; higher_partial]; ALL_TAC] THEN
  REWRITE_TAC[ALL; MAP] THEN STRIP_TAC THEN
  ONCE_REWRITE_TAC[GEN_ALL(REWRITE_RULE[APPEND]
    (SPEC `[h:num]` HIGHER_PARTIAL_APPEND))] THEN
  ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC MEASURE_INTEGRAL_HIGHER_PARTIAL_1_SMUL_COMP THEN
  MAP_EVERY EXISTS_TAC [`top:A topology`; `k:A->bool`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC SMOOTH_ON_HIGHER_PARTIAL THEN
    ASM_REWRITE_TAC[ALL_MAP; o_DEF; DIMINDEX_FINITE_SUM] THEN
    UNDISCH_TAC `ALL (\i. 1 <= i /\ i <= dimindex(:P)) t` THEN
    MATCH_MP_TAC MONO_ALL THEN REWRITE_TAC[] THEN ARITH_TAC;
    MATCH_MP_TAC COMPACT_SUPPORT_HIGHER_PARTIAL THEN ASM_REWRITE_TAC[]]);;

(* The parameter integral is smooth.                                         *)
let MEASURE_INTEGRAL_SMOOTH_SMUL_COMP = prove
 (`!(top:A topology) (m:A measure_space) k (a:A->complex) (c:A->real^M)
    (f:real^(M,P)finite_sum->complex).
     compact_in top k /\ measure_carrier m SUBSET k /\
     measure_carrier m IN measure_finite m /\
     (!u. open_in top u
          ==> {x | x IN measure_carrier m /\ x IN u} IN measure_sets m) /\
     continuous_map (top,euclidean) a /\
     continuous_map (top,euclidean) c /\
     smooth_on (:real^(M,P)finite_sum) f /\
     compact(closure{z | ~(f z = vec 0)})
     ==> smooth_on (:real^P)
           (\p. measure_integral m (\x. a x * f(pastecart (c x) p)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[smooth_on] THEN
  X_GEN_TAC `l:num list` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`top:A topology`; `m:A measure_space`; `k:A->bool`;
                 `a:A->complex`; `c:A->real^M`;
                 `f:real^(M,P)finite_sum->complex`; `l:num list`]
    MEASURE_INTEGRAL_HIGHER_PARTIAL_SMUL_COMP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ABBREV_TAC `g = higher_partial (MAP (\i. dimindex(:M) + i) l)
                    (f:real^(M,P)finite_sum->complex)` THEN
  SUBGOAL_THEN `smooth_on (:real^(M,P)finite_sum)
                  (g:real^(M,P)finite_sum->complex) /\
                compact(closure{z | ~(g z = vec 0)})` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "g" THEN CONJ_TAC THENL
     [MATCH_MP_TAC SMOOTH_ON_HIGHER_PARTIAL THEN
      ASM_REWRITE_TAC[ALL_MAP; o_DEF; DIMINDEX_FINITE_SUM] THEN
      UNDISCH_TAC `ALL (\i. 1 <= i /\ i <= dimindex(:P)) l` THEN
      MATCH_MP_TAC MONO_ALL THEN REWRITE_TAC[] THEN ARITH_TAC;
      MATCH_MP_TAC COMPACT_SUPPORT_HIGHER_PARTIAL THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\p. measure_integral m
           (\x:A. (a:A->complex) x *
                  (g:real^(M,P)finite_sum->complex)
                    (pastecart ((c:A->real^M) x) p)))
    differentiable_on (:real^P)` ASSUME_TAC THENL
   [SIMP_TAC[DIFFERENTIABLE_ON_EQ_DIFFERENTIABLE_AT; OPEN_UNIV; IN_UNIV] THEN
    REWRITE_TAC[differentiable] THEN X_GEN_TAC `p:real^P` THEN
    EXISTS_TAC
     `\u:real^P. measure_integral m
        (\x:A. (a:A->complex) x *
               frechet_derivative (g:real^(M,P)finite_sum->complex)
                 (at (pastecart ((c:A->real^M) x) p))
                 (pastecart (vec 0) u))` THEN
    MATCH_MP_TAC MEASURE_INTEGRAL_HAS_DERIVATIVE_SMUL_COMP THEN
    MAP_EVERY EXISTS_TAC [`top:A topology`; `k:A->bool`] THEN
    ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[DIFFERENTIABLE_IMP_CONTINUOUS_ON]]);;

(* ------------------------------------------------------------------------- *)
(* B. Smoothness is local; bilinear maps are smooth; the parameter integral  *)
(* of a smooth function of a bilinear expression against a finite measure on *)
(* a compact space is smooth; restriction of a Radon measure to a compact    *)
(* set.                                                                      *)
(* ------------------------------------------------------------------------- *)

(* A function that is smooth on every ball is smooth on the whole space.     *)
let SMOOTH_ON_UNIV_BALLS = prove
 (`!f:real^M->real^N.
     (!r. &0 < r ==> smooth_on (ball(vec 0,r)) f) ==> smooth_on (:real^M) f`,
  GEN_TAC THEN REWRITE_TAC[smooth_on] THEN DISCH_TAC THEN
  X_GEN_TAC `l:num list` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!x:real^M. higher_partial l (f:real^M->real^N) differentiable (at x) /\
               higher_partial l f continuous (at x)`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:real^M` THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `norm(x:real^M) + &1`) THEN
    ANTS_TAC THENL
     [MP_TAC(ISPEC `x:real^M` NORM_POS_LE) THEN REAL_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `l:num list`) THEN ASM_REWRITE_TAC[] THEN
    SIMP_TAC[DIFFERENTIABLE_ON_EQ_DIFFERENTIABLE_AT;
             CONTINUOUS_ON_EQ_CONTINUOUS_AT; OPEN_BALL] THEN
    DISCH_THEN(CONJUNCTS_THEN (MP_TAC o SPEC `x:real^M`)) THEN
    REWRITE_TAC[IN_BALL_0; REAL_ARITH `n < n + &1`] THEN SIMP_TAC[];
    ASM_SIMP_TAC[DIFFERENTIABLE_ON_EQ_DIFFERENTIABLE_AT;
                 CONTINUOUS_ON_EQ_CONTINUOUS_AT; OPEN_UNIV]]);;

(* A bilinear map is smooth as a function of the pair.                       *)
let SMOOTH_ON_BILINEAR_UNIV = prove
 (`!h:real^M->real^N->real^P.
     bilinear h
     ==> smooth_on (:real^(M,N)finite_sum) (\z. h (fstcart z) (sndcart z))`,
  GEN_TAC THEN REWRITE_TAC[bilinear] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(\z:real^(M,N)finite_sum.
        (h:real^M->real^N->real^P) (fstcart z) (sndcart z)) =
    (\z. vsum (1..dimindex(:M)) (\i. z$i % h (basis i) (sndcart z)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `z:real^(M,N)finite_sum` THEN
    MP_TAC(ISPECL
     [`\x:real^M. (h:real^M->real^N->real^P) x
                    (sndcart(z:real^(M,N)finite_sum))`;
      `1..dimindex(:M)`;
      `\i. (fstcart(z:real^(M,N)finite_sum):real^M)$i`;
      `\i. basis i:real^M`] LINEAR_VSUM_MUL) THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG; BASIS_EXPANSION] THEN
    DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC VSUM_EQ_NUMSEG THEN
    SIMP_TAC[fstcart; LAMBDA_BETA];
    ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_ON_VSUM_UNIV THEN REWRITE_TAC[FINITE_NUMSEG] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`\z:real^(M,N)finite_sum.
        (h:real^M->real^N->real^P) (basis i) (sndcart z)`; `i:num`]
   SMOOTH_ON_COMPONENT_MUL_UNIV) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  MATCH_MP_TAC ARL_SMOOTH_LINEAR THEN REWRITE_TAC[OPEN_UNIV] THEN
  MP_TAC(ISPECL
   [`sndcart:real^(M,N)finite_sum->real^N`;
    `\y:real^N. (h:real^M->real^N->real^P) (basis i) y`] LINEAR_COMPOSE) THEN
  ASM_REWRITE_TAC[LINEAR_SNDCART; o_DEF]);;

(* The parameter integral of a(x) g(h (c x) p) with h bilinear and g smooth  *)
(* (no condition on the support of g: for p in a ball a bump function makes  *)
(* the integrand a compactly supported function of (c x,p)).                 *)
let MEASURE_INTEGRAL_SMOOTH_BILINEAR_COMP = prove
 (`!(top:A topology) (m:A measure_space) k (a:A->complex) (c:A->real^M)
    (h:real^M->real^P->real^N) (g:real^N->complex).
     compact_in top k /\ measure_carrier m SUBSET k /\
     measure_carrier m IN measure_finite m /\
     (!u. open_in top u
          ==> {x | x IN measure_carrier m /\ x IN u} IN measure_sets m) /\
     continuous_map (top,euclidean) a /\
     continuous_map (top,euclidean) c /\
     bilinear h /\ smooth_on (:real^N) g
     ==> smooth_on (:real^P)
           (\p. measure_integral m (\x. a x * g(h (c x) p)))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_ON_UNIV_BALLS THEN
  X_GEN_TAC `r:real` THEN DISCH_TAC THEN
  SUBGOAL_THEN `?B. &0 < B /\ !x:A. x IN k ==> norm((c:A->real^M) x) <= B`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`top:A topology`; `euclidean:(real^M)topology`;
                   `c:A->real^M`; `k:A->bool`] IMAGE_COMPACT_IN) THEN
    ASM_REWRITE_TAC[COMPACT_IN_EUCLIDEAN] THEN
    DISCH_THEN(MP_TAC o MATCH_MP COMPACT_IMP_BOUNDED) THEN
    REWRITE_TAC[BOUNDED_POS; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  X_CHOOSE_THEN `b0:real^(M,P)finite_sum->complex` STRIP_ASSUME_TAC
   (INST_TYPE [`:(M,P)finite_sum`,`:N`]
      EXISTS_HAS_COMPACT_SUPPORT_RE_NONNEG_APPLY_EQ_ONE_OF_NORM_LE_ONE) THEN
  ABBREV_TAC `R = B + r` THEN
  SUBGOAL_THEN `&0 < R` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC
   `ff = \z:real^(M,P)finite_sum.
            Re((b0:real^(M,P)finite_sum->complex)(inv R % z)) %
            (g:real^N->complex)
              ((h:real^M->real^P->real^N) (fstcart z) (sndcart z))` THEN
  SUBGOAL_THEN
   `smooth_on (:real^(M,P)finite_sum) (ff:real^(M,P)finite_sum->complex)`
  ASSUME_TAC THENL
   [EXPAND_TAC "ff" THEN
    MP_TAC(ISPECL
     [`\z:real^(M,P)finite_sum.
          lift(Re((b0:real^(M,P)finite_sum->complex)(inv R % z)))`;
      `\z:real^(M,P)finite_sum.
          (g:real^N->complex)
            ((h:real^M->real^P->real^N) (fstcart z) (sndcart z))`]
     SMOOTH_ON_DROP_MUL_UNIV) THEN
    REWRITE_TAC[LIFT_DROP] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`\z:real^(M,P)finite_sum.
            (b0:real^(M,P)finite_sum->complex)(inv R % z)`;
        `\w:complex. lift(Re w)`] SMOOTH_ON_LINEAR_COMPOSE_LEFT_UNIV) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
       [MP_TAC(ISPECL
         [`b0:real^(M,P)finite_sum->complex`;
          `\z:real^(M,P)finite_sum. inv R % z`;
          `vec 0:real^(M,P)finite_sum`] SMOOTH_ON_COMPOSE_AFFINE_UNIV) THEN
        ASM_REWRITE_TAC[VECTOR_ADD_LID; LINEAR_SCALING];
        REWRITE_TAC[linear; RE_ADD; LIFT_ADD; COMPLEX_CMUL; RE_MUL_CX;
                    LIFT_CMUL]];
      MP_TAC(ISPECL
       [`\z:real^(M,P)finite_sum.
            (h:real^M->real^P->real^N) (fstcart z) (sndcart z)`;
        `g:real^N->complex`] ARL_SMOOTH_ON_COMPOSE_UNIV) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_SIMP_TAC[SMOOTH_ON_BILINEAR_UNIV]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `compact(closure{z | ~((ff:real^(M,P)finite_sum->complex) z = vec 0)})`
  ASSUME_TAC THENL
   [REWRITE_TAC[COMPACT_CLOSURE] THEN MATCH_MP_TAC BOUNDED_SUBSET THEN
    EXISTS_TAC `cball(vec 0:real^(M,P)finite_sum,&2 * R)` THEN
    REWRITE_TAC[BOUNDED_CBALL; SUBSET; IN_ELIM_THM; IN_CBALL_0] THEN
    X_GEN_TAC `z:real^(M,P)finite_sum` THEN
    ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN
    REWRITE_TAC[REAL_NOT_LE] THEN DISCH_TAC THEN EXPAND_TAC "ff" THEN
    SUBGOAL_THEN
     `(b0:real^(M,P)finite_sum->complex)(inv R % z) = Cx(&0)`
     (fun th -> REWRITE_TAC[th; RE_CX; VECTOR_MUL_LZERO]) THEN
    FIRST_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC[NORM_MUL; REAL_ABS_INV] THEN
    ASM_SIMP_TAC[REAL_ARITH `&0 < R ==> abs R = R`] THEN
    ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN REWRITE_TAC[GSYM real_div] THEN
    ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`top:A topology`; `m:A measure_space`; `k:A->bool`;
                 `a:A->complex`; `c:A->real^M`;
                 `ff:real^(M,P)finite_sum->complex`]
    MEASURE_INTEGRAL_SMOOTH_SMUL_COMP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC SMOOTH_ON_TRANSFORM THEN
  EXISTS_TAC
   `\p:real^P. measure_integral m
      (\x:A. (a:A->complex) x *
             (ff:real^(M,P)finite_sum->complex)
               (pastecart ((c:A->real^M) x) p))` THEN
  REWRITE_TAC[OPEN_BALL] THEN CONJ_TAC THENL
   [X_GEN_TAC `p:real^P` THEN REWRITE_TAC[IN_BALL_0] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`m:A measure_space`;
      `\x:A. (a:A->complex) x *
             (ff:real^(M,P)finite_sum->complex)
               (pastecart ((c:A->real^M) x) (p:real^P))`;
      `\x:A. (a:A->complex) x *
             (g:real^N->complex)
               ((h:real^M->real^P->real^N) ((c:A->real^M) x) p)`]
     MEASURE_INTEGRAL_EQ_ON) THEN
    REWRITE_TAC[] THEN
    MATCH_MP_TAC(TAUT `p ==> (p ==> q /\ r) ==> r`) THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN AP_TERM_TAC THEN
    EXPAND_TAC "ff" THEN
    REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART] THEN
    SUBGOAL_THEN
     `(b0:real^(M,P)finite_sum->complex)
        (inv R % pastecart ((c:A->real^M) x) (p:real^P)) = Cx(&1)`
     (fun th -> REWRITE_TAC[th; RE_CX; VECTOR_MUL_LID]) THEN
    FIRST_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC[NORM_MUL; REAL_ABS_INV] THEN
    ASM_SIMP_TAC[REAL_ARITH `&0 < R ==> abs R = R`] THEN
    ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN REWRITE_TAC[GSYM real_div] THEN
    ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_MUL_LID] THEN
    MP_TAC(ISPECL [`(c:A->real^M) x`; `p:real^P`] NORM_PASTECART_LE) THEN
    SUBGOAL_THEN `norm((c:A->real^M) x) <= B` MP_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM SET_TAC[]; ALL_TAC] THEN
    ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC SMOOTH_ON_SUBSET THEN EXISTS_TAC `(:real^P)` THEN
    ASM_REWRITE_TAC[SUBSET_UNIV]]);;

(* The restriction of a Radon measure to a compact set k: a finite measure   *)
(* carried by k for which the traces of the open sets are measurable, with   *)
(* the same integrals for the functions that vanish off k.                   *)
let RADON_MEASURE_RESTRICT_COMPACT = prove
 (`!(top:A topology) (mu:A measure_space) k.
     radon_measure top mu /\ compact_in top k
     ==> measure_carrier (restrict_measure mu k) = k /\
         measure_carrier (restrict_measure mu k) IN
         measure_finite (restrict_measure mu k) /\
         (!u. open_in top u
              ==> {x | x IN measure_carrier (restrict_measure mu k) /\
                       x IN u} IN measure_sets (restrict_measure mu k)) /\
         (!f:A->real^N.
              (!x. ~(x IN k) ==> f x = vec 0)
              ==> measure_integral (restrict_measure mu k) f =
                  measure_integral mu f)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[radon_measure] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(k:A->bool) IN measure_finite mu` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(k:A->bool) IN measure_sets mu` ASSUME_TAC THENL
   [ASM_MESON_TAC[MEASURE_FINITE_IMP_SETS]; ALL_TAC] THEN
  ASM_SIMP_TAC[RESTRICT_MEASURE; IN_ELIM_THM; SUBSET_REFL] THEN CONJ_TAC THENL
   [X_GEN_TAC `u:A->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN `{x:A | x IN k /\ x IN u} = k INTER u` SUBST1_TAC THENL
     [SET_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[INTER_SUBSET] THEN MATCH_MP_TAC MEASURE_SETS_INTER THEN
    ASM_SIMP_TAC[OPEN_IMP_BOREL_IN];
    X_GEN_TAC `f:A->real^N` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`mu:A measure_space`; `k:A->bool`; `f:A->real^N`]
      RESTRICT_MEASURE_INTEGRAL_EQ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
    AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* C. Integrals of continuous functions with bounded support: absolute       *)
(* integrability, slices, affine substitution over the whole space; the      *)
(* change of variables b = e^(t q) on the positive quadrant.                 *)
(* ------------------------------------------------------------------------- *)

(* A continuous function with bounded support is absolutely integrable, and  *)
(* so are its slices.                                                        *)
let ABSOLUTELY_INTEGRABLE_CONTINUOUS_BOUNDED_SUPPORT = prove
 (`!f:real^M->real^N.
     f continuous_on (:real^M) /\ bounded {x | ~(f x = vec 0)}
     ==> f absolutely_integrable_on (:real^M)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP BOUNDED_SUBSET_CLOSED_INTERVAL_SYMMETRIC) THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_TAC `a:real^M`) THEN
  MP_TAC(ISPECL [`f:real^M->real^N`; `--a:real^M`; `a:real^M`]
    ABSOLUTELY_INTEGRABLE_COMPACT_SUPPORT_INTERVAL) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [ASM_MESON_TAC[CONTINUOUS_ON_SUBSET; SUBSET_UNIV]; ASM_MESON_TAC[]];
    SIMP_TAC[]]);;

let ABSOLUTELY_INTEGRABLE_SLICES_CONTINUOUS_BOUNDED_SUPPORT = prove
 (`!f:real^(M,N)finite_sum->real^P.
     f continuous_on (:real^(M,N)finite_sum) /\ bounded {z | ~(f z = vec 0)}
     ==> (!x. (\y. f(pastecart x y)) absolutely_integrable_on (:real^N)) /\
         (!y. (\x. f(pastecart x y)) absolutely_integrable_on (:real^M))`,
  GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [X_GEN_TAC `x:real^M`; X_GEN_TAC `y:real^N`] THEN
  MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_CONTINUOUS_BOUNDED_SUPPORT THEN
  (CONJ_TAC THENL
    [GEN_REWRITE_TAC LAND_CONV [GSYM o_DEF] THEN
     MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL
      [MATCH_MP_TAC CONTINUOUS_ON_PASTECART THEN
       REWRITE_TAC[CONTINUOUS_ON_CONST; CONTINUOUS_ON_ID];
       ASM_SMT_TAC[CONTINUOUS_ON_SUBSET; SUBSET_UNIV]];
     ALL_TAC]) THEN
  MATCH_MP_TAC BOUNDED_SUBSET THENL
   [EXISTS_TAC `IMAGE (sndcart:real^(M,N)finite_sum->real^N)
                      {z | ~((f:real^(M,N)finite_sum->real^P) z = vec 0)}` THEN
    ASM_SIMP_TAC[BOUNDED_LINEAR_IMAGE; LINEAR_SNDCART] THEN
    REWRITE_TAC[SUBSET; IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `y:real^N` THEN DISCH_TAC THEN
    EXISTS_TAC `pastecart (x:real^M) (y:real^N)` THEN
    ASM_REWRITE_TAC[SNDCART_PASTECART];
    EXISTS_TAC `IMAGE (fstcart:real^(M,N)finite_sum->real^M)
                      {z | ~((f:real^(M,N)finite_sum->real^P) z = vec 0)}` THEN
    ASM_SIMP_TAC[BOUNDED_LINEAR_IMAGE; LINEAR_FSTCART] THEN
    REWRITE_TAC[SUBSET; IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `x:real^M` THEN DISCH_TAC THEN
    EXISTS_TAC `pastecart (x:real^M) (y:real^N)` THEN
    ASM_REWRITE_TAC[FSTCART_PASTECART]]);;

(* Composition of functions that are continuous everywhere.                  *)
let CONTINUOUS_ON_COMPOSE_UNIV = prove
 (`!(f:real^M->real^N) (g:real^N->real^P).
     f continuous_on (:real^M) /\ g continuous_on (:real^N)
     ==> (\x. g(f x)) continuous_on (:real^M)`,
  REPEAT STRIP_TAC THEN GEN_REWRITE_TAC LAND_CONV [GSYM o_DEF] THEN
  MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN
  ASM_MESON_TAC[CONTINUOUS_ON_SUBSET; SUBSET_UNIV]);;

(* An affine substitution x |-> m x + c in an integral over the whole space. *)
let IMAGE_AFFINITY_UNIV = prove
 (`!m (c:real^N). ~(m = &0) ==> IMAGE (\x. m % x + c) (:real^N) = (:real^N)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[EXTENSION; IN_IMAGE; IN_UNIV] THEN
  X_GEN_TAC `y:real^N` THEN EXISTS_TAC `inv m % (y - c):real^N` THEN
  ASM_SIMP_TAC[VECTOR_MUL_ASSOC; REAL_MUL_RINV; VECTOR_MUL_LID] THEN
  VECTOR_ARITH_TAC);;

let HAS_INTEGRAL_AFFINITY_UNIV = prove
 (`!(f:real^M->real^N) i m c.
     (f has_integral i) (:real^M) /\ ~(m = &0)
     ==> ((\x. f(m % x + c)) has_integral
          (inv(abs m pow dimindex(:M)) % i)) (:real^M)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:real^M->real^N`; `i:real^N`; `(:real^M)`; `m:real`;
                 `c:real^M`] HAS_INTEGRAL_AFFINITY) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `IMAGE (\x:real^M. inv m % x + --(inv m % c)) (:real^M) = (:real^M)`
   (fun th -> REWRITE_TAC[th]) THEN
  MATCH_MP_TAC IMAGE_AFFINITY_UNIV THEN ASM_REWRITE_TAC[REAL_INV_EQ_0]);;

(* Integrals over the positive quadrant against db1 db2 / (b1 b2).           *)
let HAS_ABSOLUTE_INTEGRAL_QUADRANT_EXP = prove
 (`!(hh:real^2->real^N) t.
     &0 < t /\
     (\q:real^2. hh(vector[exp(t * q$1); exp(t * q$2)]))
     absolutely_integrable_on (:real^2)
     ==> (\b:real^2. inv(b$1 * b$2) % hh b) absolutely_integrable_on
         {b | &0 < b$1 /\ &0 < b$2} /\
         integral {b:real^2 | &0 < b$1 /\ &0 < b$2}
                  (\b. inv(b$1 * b$2) % hh b) =
         (t pow 2) %
         integral (:real^2) (\q. hh(vector[exp(t * q$1); exp(t * q$2)]))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\b:real^2. inv(b$1 * b$2) % (hh:real^2->real^N) b`;
    `\q:real^2. vector[exp(t * q$1); exp(t * q$2)]:real^2`;
    `\q:real^2. \h:real^2.
        (vector[vector[t * exp(t * q$1); &0];
                vector[&0; t * exp(t * q$2)]]:real^2^2) ** h`;
    `(:real^2)`;
    `(t pow 2) %
     integral (:real^2)
       (\q:real^2. (hh:real^2->real^N)(vector[exp(t * q$1); exp(t * q$2)]))`]
   HAS_ABSOLUTE_INTEGRAL_CHANGE_OF_VARIABLES) THEN
  REWRITE_TAC[LEBESGUE_MEASURABLE_UNIV; WITHIN_UNIV; IN_UNIV] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [X_GEN_TAC `p:real^2` THEN
      ONCE_REWRITE_TAC[HAS_DERIVATIVE_COMPONENTWISE_AT] THEN
      REWRITE_TAC[DIMINDEX_2; FORALL_2; VECTOR_2] THEN
      SIMP_TAC[matrix_vector_mul; LAMBDA_BETA; DIMINDEX_2; ARITH; SUM_2;
               VECTOR_2] THEN
      REPEAT CONJ_TAC THEN CR_DIFF_LIFT_TAC THEN GEN_TAC THEN
      REWRITE_TAC[LIFT_EQ] THEN CONV_TAC REAL_RING;
      SIMP_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2; REAL_EXP_INJ] THEN
      ASM_SIMP_TAC[REAL_EQ_MUL_LCANCEL; REAL_LT_IMP_NZ]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (\q:real^2. vector[exp(t * q$1); exp(t * q$2)]:real^2) (:real^2) =
    {b | &0 < b$1 /\ &0 < b$2}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_UNIV; IN_ELIM_THM] THEN
    X_GEN_TAC `b:real^2` THEN EQ_TAC THENL
     [STRIP_TAC THEN ASM_REWRITE_TAC[VECTOR_2; REAL_EXP_POS_LT];
      STRIP_TAC THEN
      EXISTS_TAC `vector[log((b:real^2)$1) / t; log(b$2) / t]:real^2` THEN
      ASM_SIMP_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2; REAL_DIV_LMUL;
                   REAL_LT_IMP_NZ; EXP_LOG]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o fst o EQ_IMP_RULE) THEN ANTS_TAC THENL
   [REWRITE_TAC[MATRIX_OF_MATRIX_VECTOR_MUL; DET_2; VECTOR_2;
                VECTOR_MUL_ASSOC] THEN
    SUBGOAL_THEN
     `!q:real^2.
        abs((t * exp(t * q$1)) * (t * exp(t * q$2)) - &0 * &0) *
        inv(exp(t * q$1) * exp(t * q$2)) = t pow 2`
     (fun th -> REWRITE_TAC[th])
    THENL
     [GEN_TAC THEN
      SUBGOAL_THEN
       `(t * exp(t * (q:real^2)$1)) * (t * exp(t * q$2)) - &0 * &0 =
        t pow 2 * (exp(t * q$1) * exp(t * q$2))`
      SUBST1_TAC THENL [CONV_TAC REAL_RING; ALL_TAC] THEN
      REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_POW; REAL_ABS_EXP; REAL_POW2_ABS] THEN
      MATCH_MP_TAC(REAL_FIELD `~(e = &0) ==> (tt * e) * inv e = tt`) THEN
      REWRITE_TAC[REAL_ENTIRE; REAL_EXP_NZ];
      ASM_SIMP_TAC[ABSOLUTELY_INTEGRABLE_CMUL; INTEGRAL_CMUL;
                   ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE]];
    DISCH_THEN(fun th -> REWRITE_TAC[th])]);;

(* ------------------------------------------------------------------------- *)
(* Part II. Convolution on GL2(R).                                           *)
(*                                                                           *)
(* D. Rotations, one-sided weights, coordinates; the class of smooth         *)
(* compactly supported functions is closed under convolution (K1).           *)
(* ------------------------------------------------------------------------- *)

(* The unit matrix and the rotations rot t = ring_mat2 (cos t) (sin t)       *)
(* (--(sin t)) (cos t); the one-sided weights of a function of bi-weight m.  *)
let CR_CONV_MAT_1 = prove
 (`mat 1:real^2^2 = ring_mat2 (&1) (&0) (&0) (&1)`,
  REWRITE_TAC[GSYM RING_MATRIX_1_REAL_RING; RING_MATRIX_1_MAT2;
              REAL_RING_CLAUSES]);;

let CR_CONV_ROT = prove
 (`!t. invertible(ring_mat2 (cos t) (sin t) (--(sin t)) (cos t):real^2^2) /\
       matrix_inv(ring_mat2 (cos t) (sin t) (--(sin t)) (cos t):real^2^2) =
       ring_mat2 (cos(--t)) (sin(--t)) (--(sin(--t))) (cos(--t))`,
  GEN_TAC THEN
  SUBGOAL_THEN
   `ring_mat2 (cos t) (sin t) (--(sin t)) (cos t) **
    ring_mat2 (cos(--t)) (sin(--t)) (--(sin(--t))) (cos(--t)) =
    (mat 1:real^2^2) /\
    ring_mat2 (cos(--t)) (sin(--t)) (--(sin(--t))) (cos(--t)) **
    ring_mat2 (cos t) (sin t) (--(sin t)) (cos t) = (mat 1:real^2^2)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[RING_MAT2_MUL_REAL; CR_CONV_MAT_1; RING_MAT2_EQ; COS_NEG;
                SIN_NEG] THEN
    MP_TAC(SPEC `t:real` SIN_CIRCLE) THEN CONV_TAC REAL_RING;
    CONJ_TAC THENL
     [REWRITE_TAC[invertible] THEN ASM_MESON_TAC[];
      MATCH_MP_TAC MATRIX_INV_UNIQUE THEN ASM_REWRITE_TAC[]]]);;

let CR_CONV_WEIGHT_SIDES = prove
 (`!m (f:real^2^2->complex).
     so2_bi_weight m f
     ==> (!s x. f(ring_mat2 (cos s) (sin s) (--(sin s)) (cos s) ** x) =
                cexp(ii * Cx(&m * s)) * f x) /\
         (!t x. f(x ** ring_mat2 (cos t) (sin t) (--(sin t)) (cos t)) =
                cexp(ii * Cx(&m * t)) * f x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[so2_bi_weight] THEN DISCH_TAC THEN
  CONJ_TAC THEN REPEAT GEN_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL [`s:real`; `&0`; `x:real^2^2`]);
    FIRST_X_ASSUM(MP_TAC o SPECL [`&0`; `t:real`; `x:real^2^2`])] THEN
  REWRITE_TAC[COS_0; SIN_0; REAL_NEG_0; GSYM CR_CONV_MAT_1; MATRIX_MUL_RID;
              MATRIX_MUL_LID; REAL_ADD_RID; REAL_ADD_LID]);;

(* The entries of a matrix and of its inverse are continuous on GL2(R).      *)
let CR_CONV_GL2R_ENTRY_CONTINUOUS = prove
 (`!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
         ==> continuous_map
               (general_linear_topology real_ring euclideanreal,euclideanreal)
               (\y:real^2^2. y$i$j) /\
             continuous_map
               (general_linear_topology real_ring euclideanreal,euclideanreal)
               (\y:real^2^2. (matrix_inv y)$i$j)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`real_ring`; `euclideanreal`; `i:num`; `j:num`]
    (INST_TYPE [`:2`,`:N`] CONTINUOUS_MAP_GENERAL_LINEAR_ENTRY)) THEN
  ASM_REWRITE_TAC[TOPSPACE_EUCLIDEANREAL; REAL_RING_CLAUSES; DIMINDEX_2] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
  EXISTS_TAC `\y:real^2^2. (ring_matrix_inv real_ring y)$i$j` THEN
  ASM_REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY;
                  GENERAL_LINEAR_GROUP_REAL_RING; IN_ELIM_THM] THEN
  SIMP_TAC[RING_MATRIX_INV_REAL_RING]);;

let CR_CONV_GL2R_COORDS_CONTINUOUS = prove
 (`continuous_map (general_linear_topology real_ring euclideanreal,euclidean)
     (\y:real^2^2. vector[(matrix_inv y)$1$1; (matrix_inv y)$1$2;
                          (matrix_inv y)$2$1; (matrix_inv y)$2$2]:real^4) /\
   continuous_map (general_linear_topology real_ring euclideanreal,euclidean)
     (\y:real^2^2. vector[y$1$1; y$1$2; y$2$1; y$2$2]:real^4)`,
  REWRITE_TAC[CONTINUOUS_MAP_COMPONENTWISE_REAL; DIMINDEX_4; FORALL_4;
              VECTOR_4] THEN
  SIMP_TAC[CR_CONV_GL2R_ENTRY_CONTINUOUS; ARITH]);;

(* SMOOTH_COMPACT_GL2R_UNIV with continuity, in the form used by the         *)
(* simplifier.                                                               *)
let CR_CONV_GL2R_UNIV_CONTINUOUS = prove
 (`!f:real^2^2->complex.
     smooth_compact_gl2r f
     ==> smooth_on (:real^4)
           (\x:real^4. f(ring_mat2 (x$1) (x$2) (x$3) (x$4))) /\
         (\x:real^4. f(ring_mat2 (x$1) (x$2) (x$3) (x$4))) continuous_on
         (:real^4)`,
  GEN_TAC THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o MATCH_MP SMOOTH_COMPACT_GL2R_UNIV) THEN
  SIMP_TAC[PAIR_SMOOTH_ON_IMP_CONTINUOUS_ON]);;

(* A smooth compactly supported function on GL2(R) is continuous for the     *)
(* general linear topology and vanishes off a compact subset of GL2(R).      *)
let CR_CONV_GL2R_SUPPORT = prove
 (`!f:real^2^2->complex.
     smooth_compact_gl2r f
     ==> continuous_map
           (general_linear_topology real_ring euclideanreal,euclidean) f /\
         ?k. compact_in (general_linear_topology real_ring euclideanreal) k /\
             !x. ~(x IN k) ==> f x = Cx(&0)`,
  GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
   [MP_TAC(SPEC `f:real^2^2->complex` SMOOTH_COMPACT_GL2R_UNIV) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP PAIR_SMOOTH_ON_IMP_CONTINUOUS_ON o
               CONJUNCT1) THEN
    REWRITE_TAC[GSYM CONTINUOUS_MAP_EUCLIDEAN_EUCLIDEAN] THEN DISCH_TAC THEN
    MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
    EXISTS_TAC
     `(\x:real^4. (f:real^2^2->complex)(ring_mat2 (x$1) (x$2) (x$3) (x$4))) o
      (\y:real^2^2. vector[y$1$1; y$1$2; y$2$1; y$2$2]:real^4)` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[o_THM; VECTOR_4; GSYM RING_MAT2_EXPAND];
      MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
      EXISTS_TAC `euclidean:(real^4)topology` THEN
      ASM_REWRITE_TAC[CR_CONV_GL2R_COORDS_CONTINUOUS]];
    FIRST_ASSUM(MP_TAC o CONJUNCT2 o
      GEN_REWRITE_RULE I [smooth_compact_gl2r]) THEN
    DISCH_THEN(X_CHOOSE_THEN `k:real^4->bool` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC
     `IMAGE (\x:real^4. ring_mat2 (x$1) (x$2) (x$3) (x$4):real^2^2) k` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC IMAGE_COMPACT_IN THEN
      EXISTS_TAC `subtopology euclidean (k:real^4->bool)` THEN CONJ_TAC THENL
       [ASM_REWRITE_TAC[COMPACT_IN_SUBTOPOLOGY; SUBSET_REFL;
                        COMPACT_IN_EUCLIDEAN];
        REWRITE_TAC[RING_MAT2_REAL_VECTOR] THEN
        MP_TAC(ISPECL [`subtopology euclidean (k:real^4->bool)`;
                       `\x:real^4. x`] CONTINUOUS_MAP_REAL4_INTO_GL2) THEN
        REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
        SIMP_TAC[CONTINUOUS_MAP_FROM_SUBTOPOLOGY; CONTINUOUS_MAP_ID;
                 TOPSPACE_EUCLIDEAN_SUBTOPOLOGY] THEN
        X_GEN_TAC `x:real^4` THEN DISCH_TAC THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `x:real^4` o
          check (is_neg o snd o dest_imp o snd o dest_forall o concl)) THEN
        ASM_REWRITE_TAC[DET_2; RING_MAT2_COMPONENT]];
      X_GEN_TAC `y:real^2^2` THEN REWRITE_TAC[IN_IMAGE; NOT_EXISTS_THM] THEN
      DISCH_THEN(MP_TAC o SPEC
       `vector[(y:real^2^2)$1$1; y$1$2; y$2$1; y$2$2]:real^4`) THEN
      REWRITE_TAC[VECTOR_4; GSYM RING_MAT2_EXPAND] THEN DISCH_TAC THEN
      UNDISCH_TAC
       `!x:real^4. ~(x IN k)
                   ==> (f:real^2^2->complex)
                         (ring_mat2 (x$1) (x$2) (x$3) (x$4)) = Cx(&0)` THEN
      DISCH_THEN(MP_TAC o SPEC
       `vector[(y:real^2^2)$1$1; y$1$2; y$2$1; y$2$2]:real^4`) THEN
      ASM_REWRITE_TAC[VECTOR_4; GSYM RING_MAT2_EXPAND]]]);;

(* The product of two 2 x 2 matrices in the coordinates of real^4.           *)
let CR_CONV_BILINEAR_MAT4 = prove
 (`bilinear (\(u:real^4) (p:real^4).
      vector[u$1 * p$1 + u$2 * p$3; u$1 * p$2 + u$2 * p$4;
             u$3 * p$1 + u$4 * p$3; u$3 * p$2 + u$4 * p$4]:real^4)`,
  REWRITE_TAC[bilinear; linear; CART_EQ; DIMINDEX_4; FORALL_4; VECTOR_4;
              VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT] THEN
  REPEAT STRIP_TAC THEN REAL_ARITH_TAC);;

(* The convolution is smooth in the entries of its argument.                 *)
let CR_CONV_SMOOTH_R = prove
 (`!(mu:(real^2^2)measure_space) (f:real^2^2->complex)
    (g:real^2^2->complex).
     haar_measure (general_linear_group real_ring)
                  (general_linear_topology real_ring euclideanreal) mu /\
     smooth_compact_gl2r f /\ smooth_compact_gl2r g
     ==> smooth_on (:real^4)
           (\p. cbd_real_gl2r_conv mu f g
                  (ring_mat2 (p$1) (p$2) (p$3) (p$4)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `f:real^2^2->complex` CR_CONV_GL2R_SUPPORT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `K:real^2^2->bool` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL
   [`general_linear_topology real_ring euclideanreal:(real^2^2)topology`;
    `mu:(real^2^2)measure_space`; `K:real^2^2->bool`]
   (INST_TYPE [`:2`,`:N`] RADON_MEASURE_RESTRICT_COMPACT)) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[haar_measure]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "restr")))) THEN
  MP_TAC(ISPECL
   [`general_linear_topology real_ring euclideanreal:(real^2^2)topology`;
    `restrict_measure (mu:(real^2^2)measure_space) K`; `K:real^2^2->bool`;
    `f:real^2^2->complex`;
    `\y:real^2^2. vector[(matrix_inv y)$1$1; (matrix_inv y)$1$2;
                         (matrix_inv y)$2$1; (matrix_inv y)$2$2]:real^4`;
    `\(u:real^4) (p:real^4).
        vector[u$1 * p$1 + u$2 * p$3; u$1 * p$2 + u$2 * p$4;
               u$3 * p$1 + u$4 * p$3; u$3 * p$2 + u$4 * p$4]:real^4`;
    `\x:real^4. (g:real^2^2->complex)(ring_mat2 (x$1) (x$2) (x$3) (x$4))`]
   MEASURE_INTEGRAL_SMOOTH_BILINEAR_COMP) THEN
  ASM_REWRITE_TAC[SUBSET_REFL; CR_CONV_BILINEAR_MAT4;
                  CR_CONV_GL2R_COORDS_CONTINUOUS] THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[CR_CONV_GL2R_UNIV_CONTINUOUS]; ALL_TAC] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; cbd_real_gl2r_conv] THEN X_GEN_TAC `p:real^4` THEN
  USE_THEN "restr" (MP_TAC o SPEC
   `\y:real^2^2. (f:real^2^2->complex) y *
                 g(matrix_inv y **
                   ring_mat2 ((p:real^4)$1) (p$2) (p$3) (p$4))`) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[COMPLEX_VEC_0; COMPLEX_MUL_LZERO];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `y:real^2^2` THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[VECTOR_4] THEN
  GEN_REWRITE_TAC (RAND_CONV o LAND_CONV) [RING_MAT2_EXPAND] THEN
  REWRITE_TAC[RING_MAT2_MUL_REAL]);;

(* The class is closed under convolution.                                    *)
let CR_CONV_SMOOTH_COMPACT_R = prove
 (`!(mu:(real^2^2)measure_space) (f:real^2^2->complex)
    (g:real^2^2->complex).
     haar_measure (general_linear_group real_ring)
                  (general_linear_topology real_ring euclideanreal) mu /\
     smooth_compact_gl2r f /\ smooth_compact_gl2r g
     ==> smooth_compact_gl2r (cbd_real_gl2r_conv mu f g)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`mu:(real^2^2)measure_space`; `f:real^2^2->complex`;
                `g:real^2^2->complex`] CR_CONV_SMOOTH_R) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[smooth_compact_gl2r] THEN CONJ_TAC THENL
   [MATCH_MP_TAC SMOOTH_ON_SUBSET THEN EXISTS_TAC `(:real^4)` THEN
    ASM_REWRITE_TAC[SUBSET_UNIV];
    ALL_TAC] THEN
  MP_TAC(GEN_REWRITE_RULE I [smooth_compact_gl2r]
    (ASSUME `smooth_compact_gl2r (g:real^2^2->complex)`)) THEN
  MP_TAC(GEN_REWRITE_RULE I [smooth_compact_gl2r]
    (ASSUME `smooth_compact_gl2r (f:real^2^2->complex)`)) THEN
  DISCH_THEN(X_CHOOSE_THEN `kf:real^4->bool` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  DISCH_THEN(X_CHOOSE_THEN `kg:real^4->bool` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  ABBREV_TAC
   `h = \(u:real^4) (p:real^4).
          vector[u$1 * p$1 + u$2 * p$3; u$1 * p$2 + u$2 * p$4;
                 u$3 * p$1 + u$4 * p$3; u$3 * p$2 + u$4 * p$4]:real^4` THEN
  SUBGOAL_THEN
   `!(u:real^4) (p:real^4).
       ring_mat2 (u$1) (u$2) (u$3) (u$4) ** ring_mat2 (p$1) (p$2) (p$3) (p$4) =
       ring_mat2 ((h u p:real^4)$1) (h u p$2) (h u p$3) (h u p$4):real^2^2`
  (LABEL_TAC "mul") THENL
   [EXPAND_TAC "h" THEN REWRITE_TAC[VECTOR_4; RING_MAT2_MUL_REAL];
    ALL_TAC] THEN
  EXISTS_TAC
   `IMAGE (\z:real^(4,4)finite_sum.
              (h:real^4->real^4->real^4) (fstcart z) (sndcart z))
          ((kf:real^4->bool) PCROSS (kg:real^4->bool))` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC COMPACT_CONTINUOUS_IMAGE THEN
    ASM_SIMP_TAC[COMPACT_PCROSS] THEN
    MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
    EXISTS_TAC `(:real^(4,4)finite_sum)` THEN REWRITE_TAC[SUBSET_UNIV] THEN
    MATCH_MP_TAC PAIR_SMOOTH_ON_IMP_CONTINUOUS_ON THEN
    MATCH_MP_TAC SMOOTH_ON_BILINEAR_UNIV THEN EXPAND_TAC "h" THEN
    REWRITE_TAC[CR_CONV_BILINEAR_MAT4];
    REWRITE_TAC[FORALL_IN_IMAGE; FORALL_IN_PCROSS; FSTCART_PASTECART;
                SNDCART_PASTECART] THEN
    MAP_EVERY X_GEN_TAC [`a:real^4`; `b:real^4`] THEN STRIP_TAC THEN
    USE_THEN "mul" (fun th -> REWRITE_TAC[GSYM th]) THEN
    REWRITE_TAC[DET_MUL; REAL_ENTIRE] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `x:real^4` THEN ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN
  REWRITE_TAC[cbd_real_gl2r_conv] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `?y:real^2^2.
       ~((f:real^2^2->complex) y *
         g(matrix_inv y ** ring_mat2 ((x:real^4)$1) (x$2) (x$3) (x$4)) =
         Cx(&0))`
  MP_TAC THENL
   [REWRITE_TAC[MESON[] `(?y:real^2^2. ~P y) <=> ~(!y. P y)`] THEN
    DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
    ASM_REWRITE_TAC[GSYM COMPLEX_VEC_0; MEASURE_INTEGRAL_0];
    ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_ENTIRE; DE_MORGAN_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:real^2^2` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `a:real^4 = vector[(y:real^2^2)$1$1; y$1$2; y$2$1; y$2$2]` THEN
  ABBREV_TAC
   `b:real^4 =
    vector[(matrix_inv (y:real^2^2) **
            ring_mat2 ((x:real^4)$1) (x$2) (x$3) (x$4))$1$1;
           (matrix_inv y ** ring_mat2 (x$1) (x$2) (x$3) (x$4))$1$2;
           (matrix_inv y ** ring_mat2 (x$1) (x$2) (x$3) (x$4))$2$1;
           (matrix_inv y ** ring_mat2 (x$1) (x$2) (x$3) (x$4))$2$2]` THEN
  SUBGOAL_THEN
   `ring_mat2 ((a:real^4)$1) (a$2) (a$3) (a$4) = (y:real^2^2) /\
    ring_mat2 ((b:real^4)$1) (b$2) (b$3) (b$4) =
    matrix_inv (y:real^2^2) ** ring_mat2 ((x:real^4)$1) (x$2) (x$3) (x$4)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["a"; "b"] THEN
    REWRITE_TAC[VECTOR_4; GSYM RING_MAT2_EXPAND];
    ALL_TAC] THEN
  SUBGOAL_THEN `(a:real^4) IN kf /\ (b:real^4) IN kg` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
    DISCH_THEN(fun th -> FIRST_X_ASSUM(MP_TAC o C MATCH_MP th)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[IN_IMAGE; EXISTS_PASTECART; PASTECART_IN_PCROSS;
              FSTCART_PASTECART; SNDCART_PASTECART] THEN
  MAP_EVERY EXISTS_TAC [`a:real^4`; `b:real^4`] THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `invertible(y:real^2^2)` ASSUME_TAC THENL
   [REWRITE_TAC[INVERTIBLE_DET_NZ] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check
     (fun th -> is_eq(concl th) && rand(concl th) = `y:real^2^2`)) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "mul" (MP_TAC o SPECL [`a:real^4`; `b:real^4`]) THEN
  ASM_REWRITE_TAC[MATRIX_MUL_ASSOC] THEN
  ASM_SIMP_TAC[MATRIX_INV; MATRIX_MUL_LID] THEN
  REWRITE_TAC[RING_MAT2_EQ] THEN
  SIMP_TAC[CART_EQ; DIMINDEX_4; FORALL_4]);;

(* ------------------------------------------------------------------------- *)
(* E. Translations of the variable of integration; bi-weights of a           *)
(* convolution; functions of different bi-weights have convolution 0 (K2).   *)
(* ------------------------------------------------------------------------- *)

(* The real line is second countable (SECOND_COUNTABLE_EUCLIDEANREAL of      *)
(* idelespart2.ml, a file outside the common block of this family; local     *)
(* lemmas of twistedorbital.ml and adelichaar.ml).                           *)
let CR_CONV_SECOND_COUNTABLE_REAL = prove
 (`second_countable euclideanreal`,
  MATCH_MP_TAC(ISPEC `drop` SECOND_COUNTABLE_OPEN_MAP_IMAGE) THEN
  EXISTS_TAC `euclidean:(real^1)topology` THEN
  REWRITE_TAC[SECOND_COUNTABLE_EUCLIDEAN; CONTINUOUS_MAP_DROP;
              TOPSPACE_EUCLIDEAN; TOPSPACE_EUCLIDEANREAL] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC HOMEOMORPHIC_IMP_OPEN_MAP THEN
    REWRITE_TAC[HOMEOMORPHIC_MAP_MAPS] THEN EXISTS_TAC `lift` THEN
    REWRITE_TAC[homeomorphic_maps; CONTINUOUS_MAP_LIFT;
                CONTINUOUS_MAP_DROP; LIFT_DROP];
    REWRITE_TAC[EXTENSION; IN_IMAGE; IN_UNIV] THEN MESON_TAC[LIFT_DROP]]);;

(* The carrier of a Haar measure of GL2(R); functions that agree on the      *)
(* invertible matrices have the same integral.                               *)
let CR_CONV_HAAR_CARRIER_R = prove
 (`!mu:(real^2^2)measure_space.
     haar_measure (general_linear_group real_ring)
                  (general_linear_topology real_ring euclideanreal) mu
     ==> measure_carrier mu = {m:real^2^2 | invertible m}`,
  GEN_TAC THEN
  REWRITE_TAC[haar_measure; left_invariant_measure;
              GENERAL_LINEAR_GROUP_REAL_RING] THEN
  SIMP_TAC[]);;

let CR_CONV_INTEGRAL_EQ_R = prove
 (`!(mu:(real^2^2)measure_space) (f1:real^2^2->complex) f2.
     haar_measure (general_linear_group real_ring)
                  (general_linear_topology real_ring euclideanreal) mu /\
     (!y. invertible y ==> f1 y = f2 y)
     ==> measure_integral mu f1 = measure_integral mu f2`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`mu:(real^2^2)measure_space`; `f1:real^2^2->complex`;
                 `f2:real^2^2->complex`] MEASURE_INTEGRAL_EQ_ON) THEN
  ASM_SIMP_TAC[CR_CONV_HAAR_CARRIER_R; IN_ELIM_THM]);;

(* (f * g)(a z b) after the substitution y |-> a y (left invariance).        *)
let CR_CONV_TRANSLATE_R = prove
 (`!(mu:(real^2^2)measure_space) (f:real^2^2->complex) (g:real^2^2->complex)
    (a:real^2^2) (b:real^2^2) (z:real^2^2).
     haar_measure (general_linear_group real_ring)
                  (general_linear_topology real_ring euclideanreal) mu /\
     invertible a
     ==> cbd_real_gl2r_conv mu f g (a ** z ** b) =
         measure_integral mu
           (\y. f(a ** y) * g((matrix_inv y ** z) ** b))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[cbd_real_gl2r_conv] THEN
  MP_TAC(ISPECL
   [`general_linear_group real_ring:(real^2^2)group`;
    `general_linear_topology real_ring euclideanreal:(real^2^2)topology`;
    `mu:(real^2^2)measure_space`;
    `\y:real^2^2.
        (f:real^2^2->complex) y *
        (g:real^2^2->complex)
          (matrix_inv y ** (a:real^2^2) ** (z:real^2^2) ** (b:real^2^2))`;
    `a:real^2^2`] HAAR_MEASURE_INTEGRAL_LEFT_TRANSLATE) THEN
  ASM_REWRITE_TAC[GENERAL_LINEAR_GROUP_REAL_RING; IN_ELIM_THM] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC CR_CONV_INTEGRAL_EQ_R THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `y:real^2^2` THEN DISCH_TAC THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN
  ASM_SIMP_TAC[MATRIX_INV_MUL] THEN REWRITE_TAC[MATRIX_MUL_ASSOC] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[GSYM MATRIX_MUL_ASSOC] THEN
  ASM_SIMP_TAC[MATRIX_INV; MATRIX_MUL_RID]);;

(* Right invariance of the Haar measure of GL2(R) (GL2 is unimodular:        *)
(* gl2_unimodular.ml), for integrals.                                        *)
let CR_CONV_RIGHT_TRANSLATE_R = prove
 (`!(mu:(real^2^2)measure_space) (ff:real^2^2->complex) (a:real^2^2).
     haar_measure (general_linear_group real_ring)
                  (general_linear_topology real_ring euclideanreal) mu /\
     invertible a
     ==> measure_integral mu (\y. ff(y ** a)) = measure_integral mu ff`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`real_ring`;
    `general_linear_topology real_ring euclideanreal:(real^2^2)topology`;
    `mu:(real^2^2)measure_space`] FIELD_GL2_HAAR_RIGHT_INV_INVARIANT) THEN
  ASM_REWRITE_TAC[FIELD_REAL_RING] THEN ANTS_TAC THENL
   [MATCH_MP_TAC SECOND_COUNTABLE_GENERAL_LINEAR_TOPOLOGY THEN
    REWRITE_TAC[CR_CONV_SECOND_COUNTABLE_REAL; TOPSPACE_EUCLIDEANREAL;
                REAL_RING_CLAUSES];
    ALL_TAC] THEN
  REWRITE_TAC[right_invariant_measure] THEN
  DISCH_THEN(MP_TAC o SPEC `a:real^2^2` o CONJUNCT2 o CONJUNCT1) THEN
  ASM_REWRITE_TAC[GENERAL_LINEAR_GROUP_REAL_RING; IN_ELIM_THM] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`\x:real^2^2. x ** (a:real^2^2)`; `{m:real^2^2 | invertible m}`;
    `mu:(real^2^2)measure_space`; `ff:real^2^2->complex`]
   MEASURE_INTEGRAL_PUSHFORWARD) THEN
  ASM_REWRITE_TAC[o_DEF] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[CR_CONV_HAAR_CARRIER_R; IN_ELIM_THM; INVERTIBLE_MATRIX_MUL];
    DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN REFL_TAC]);;

(* The bi-weight and the support in det > 0 of a convolution.                *)
let CR_CONV_BI_WEIGHT_R = prove
 (`!(mu:(real^2^2)measure_space) (m:num) (f:real^2^2->complex)
    (g:real^2^2->complex).
     haar_measure (general_linear_group real_ring)
                  (general_linear_topology real_ring euclideanreal) mu /\
     so2_bi_weight m f /\ so2_bi_weight m g
     ==> so2_bi_weight m (cbd_real_gl2r_conv mu f g)`,
  REPEAT STRIP_TAC THEN
  STRIP_ASSUME_TAC(MATCH_MP CR_CONV_WEIGHT_SIDES
    (ASSUME `so2_bi_weight m (f:real^2^2->complex)`)) THEN
  STRIP_ASSUME_TAC(MATCH_MP CR_CONV_WEIGHT_SIDES
    (ASSUME `so2_bi_weight m (g:real^2^2->complex)`)) THEN
  REWRITE_TAC[so2_bi_weight] THEN
  MAP_EVERY X_GEN_TAC [`s:real`; `t:real`; `z:real^2^2`] THEN
  ASM_SIMP_TAC[CR_CONV_TRANSLATE_R; CR_CONV_ROT] THEN
  REWRITE_TAC[cbd_real_gl2r_conv; GSYM MEASURE_INTEGRAL_COMPLEX_LMUL_GEN] THEN
  AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `y:real^2^2` THEN
  REWRITE_TAC[REAL_ADD_LDISTRIB; CX_ADD; COMPLEX_ADD_LDISTRIB; CEXP_ADD] THEN
  CONV_TAC COMPLEX_RING);;

let CR_CONV_DET_SUPPORT_R = prove
 (`!(mu:(real^2^2)measure_space) (f:real^2^2->complex) (g:real^2^2->complex).
     (!x:real^2^2. det x <= &0 ==> f x = Cx(&0)) /\
     (!x:real^2^2. det x <= &0 ==> g x = Cx(&0))
     ==> !x:real^2^2. det x <= &0 ==> cbd_real_gl2r_conv mu f g x = Cx(&0)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[cbd_real_gl2r_conv] THEN
  SUBGOAL_THEN
   `(\y:real^2^2. (f:real^2^2->complex) y * g(matrix_inv y ** (x:real^2^2))) =
    (\y. vec 0)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; COMPLEX_VEC_0; COMPLEX_ENTIRE] THEN
    X_GEN_TAC `y:real^2^2` THEN
    ASM_CASES_TAC `det(y:real^2^2) <= &0` THEN ASM_SIMP_TAC[] THEN
    DISJ2_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC[DET_MUL; DET_MATRIX_INV] THEN
    MATCH_MP_TAC(REAL_ARITH `&0 <= a * --b ==> a * b <= &0`) THEN
    MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_LE_INV_EQ] THEN
    ASM_REAL_ARITH_TAC;
    REWRITE_TAC[MEASURE_INTEGRAL_0; COMPLEX_VEC_0]]);;

(* The statement (K1) on GL2(R).                                             *)
let CR_CONV_CLASS_R = prove
 (`!(mu:(real^2^2)measure_space) (m:num) (f:real^2^2->complex)
    (g:real^2^2->complex).
     haar_measure (general_linear_group real_ring)
                  (general_linear_topology real_ring euclideanreal) mu /\
     smooth_compact_gl2r f /\ smooth_compact_gl2r g
     ==> smooth_compact_gl2r (cbd_real_gl2r_conv mu f g) /\
         (so2_bi_weight m f /\ so2_bi_weight m g
          ==> so2_bi_weight m (cbd_real_gl2r_conv mu f g)) /\
         ((!x:real^2^2. det x <= &0 ==> f x = Cx(&0)) /\
          (!x:real^2^2. det x <= &0 ==> g x = Cx(&0))
          ==> !x:real^2^2. det x <= &0
                           ==> cbd_real_gl2r_conv mu f g x = Cx(&0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC CR_CONV_SMOOTH_COMPACT_R THEN ASM_REWRITE_TAC[];
    STRIP_TAC THEN MATCH_MP_TAC CR_CONV_BI_WEIGHT_R THEN ASM_REWRITE_TAC[];
    MATCH_ACCEPT_TAC CR_CONV_DET_SUPPORT_R]);;

(* The statement (K2).                                                       *)
let CR_CONV_WEIGHTS_ZERO = prove
 (`!(mu:(real^2^2)measure_space) (m:num) (n:num) (f:real^2^2->complex)
    (g:real^2^2->complex).
     haar_measure (general_linear_group real_ring)
                  (general_linear_topology real_ring euclideanreal) mu /\
     smooth_compact_gl2r f /\ smooth_compact_gl2r g /\
     so2_bi_weight m f /\ so2_bi_weight n g /\ ~(m = n)
     ==> cbd_real_gl2r_conv mu f g = (\z. Cx(&0))`,
  REPEAT STRIP_TAC THEN
  STRIP_ASSUME_TAC(MATCH_MP CR_CONV_WEIGHT_SIDES
    (ASSUME `so2_bi_weight m (f:real^2^2->complex)`)) THEN
  STRIP_ASSUME_TAC(MATCH_MP CR_CONV_WEIGHT_SIDES
    (ASSUME `so2_bi_weight n (g:real^2^2->complex)`)) THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `z:real^2^2` THEN
  MATCH_MP_TAC(COMPLEX_FIELD `x = --x ==> x = Cx(&0)`) THEN
  REWRITE_TAC[cbd_real_gl2r_conv] THEN
  ABBREV_TAC `t = pi / (&m - &n)` THEN
  MP_TAC(ISPECL
   [`mu:(real^2^2)measure_space`;
    `\y:real^2^2. (f:real^2^2->complex) y * g(matrix_inv y ** (z:real^2^2))`;
    `ring_mat2 (cos t) (sin t) (--(sin t)) (cos t):real^2^2`]
   CR_CONV_RIGHT_TRANSLATE_R) THEN
  ASM_REWRITE_TAC[CR_CONV_ROT] THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC LAND_CONV [SYM th]) THEN
  GEN_REWRITE_TAC RAND_CONV [COMPLEX_RING `--x = --Cx(&1) * x`] THEN
  REWRITE_TAC[GSYM MEASURE_INTEGRAL_COMPLEX_LMUL_GEN] THEN
  MATCH_MP_TAC CR_CONV_INTEGRAL_EQ_R THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `y:real^2^2` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[MATRIX_INV_MUL; CR_CONV_ROT] THEN
  REWRITE_TAC[GSYM MATRIX_MUL_ASSOC] THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `cexp(ii * Cx(&m * t)) * cexp(ii * Cx(&n * --t)) = --Cx(&1)`
  MP_TAC THENL
   [REWRITE_TAC[GSYM CEXP_ADD; GSYM COMPLEX_ADD_LDISTRIB; GSYM CX_ADD] THEN
    SUBGOAL_THEN `&m * t + &n * --t = pi`
     (fun th -> REWRITE_TAC[th; CEXP_II_PI]) THEN
    EXPAND_TAC "t" THEN
    SUBGOAL_THEN `~(&m - &n = &0)` MP_TAC THENL
     [ASM_REWRITE_TAC[REAL_SUB_0; REAL_OF_NUM_EQ]; CONV_TAC REAL_FIELD];
    CONV_TAC COMPLEX_RING]);;

(* ------------------------------------------------------------------------- *)
(* Part III. Convolution on GL2(C).                                          *)
(*                                                                           *)
(* F. Coordinates; the class of smooth compactly supported functions and the *)
(* class of bi-U(2)-invariant ones are closed under convolution (K1).        *)
(* ------------------------------------------------------------------------- *)

(* The entries of the inverse matrix, and their real and imaginary parts,    *)
(* are continuous on GL2(C).                                                 *)
let CR_CONV_GL2C_INV_ENTRY_CONTINUOUS = prove
 (`!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
         ==> continuous_map
               (general_linear_topology complex_ring euclidean,euclidean)
               (\y:complex^2^2. (ring_matrix_inv complex_ring y)$i$j)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`complex_ring`; `euclidean:(complex)topology`; `i:num`;
                 `j:num`]
    (INST_TYPE [`:2`,`:N`] CONTINUOUS_MAP_GENERAL_LINEAR_ENTRY)) THEN
  ASM_REWRITE_TAC[TOPSPACE_EUCLIDEAN; COMPLEX_RING_CLAUSES; DIMINDEX_2] THEN
  SIMP_TAC[]);;

let CR_CONV_GL2C_COORDS_CONTINUOUS = prove
 (`continuous_map (general_linear_topology complex_ring euclidean,euclidean)
     (\y:complex^2^2.
        vector[Re((ring_matrix_inv complex_ring y)$1$1);
               Im((ring_matrix_inv complex_ring y)$1$1);
               Re((ring_matrix_inv complex_ring y)$1$2);
               Im((ring_matrix_inv complex_ring y)$1$2);
               Re((ring_matrix_inv complex_ring y)$2$1);
               Im((ring_matrix_inv complex_ring y)$2$1);
               Re((ring_matrix_inv complex_ring y)$2$2);
               Im((ring_matrix_inv complex_ring y)$2$2)]:real^8)`,
  REWRITE_TAC[CONTINUOUS_MAP_COMPONENTWISE_REAL; DIMINDEX_8_LOCAL;
              FORALL_8_LOCAL; VECTOR_8_LOCAL] THEN
  REWRITE_TAC[RE_DEF; IM_DEF] THEN REPEAT CONJ_TAC THEN
  MATCH_MP_TAC CONTINUOUS_MAP_EUCLIDEAN_COMPONENT THEN
  SIMP_TAC[CR_CONV_GL2C_INV_ENTRY_CONTINUOUS; ARITH]);;

(* SMOOTH_COMPACT_GL2C_UNIV with continuity, in the form used by the         *)
(* simplifier.                                                               *)
let CR_CONV_GL2C_UNIV_CONTINUOUS = prove
 (`!ph:complex^2^2->complex.
     smooth_compact_gl2c ph
     ==> smooth_on (:real^8)
           (\x:real^8. ph(ring_mat2 (complex(x$1,x$2)) (complex(x$3,x$4))
                                    (complex(x$5,x$6)) (complex(x$7,x$8)))) /\
         (\x:real^8. ph(ring_mat2 (complex(x$1,x$2)) (complex(x$3,x$4))
                                  (complex(x$5,x$6)) (complex(x$7,x$8))))
         continuous_on (:real^8)`,
  GEN_TAC THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o MATCH_MP SMOOTH_COMPACT_GL2C_UNIV) THEN
  SIMP_TAC[PAIR_SMOOTH_ON_IMP_CONTINUOUS_ON]);;

(* A smooth compactly supported function on GL2(C) is continuous for the     *)
(* general linear topology and vanishes off a compact subset of GL2(C).      *)
let CR_CONV_GL2C_SUPPORT = prove
 (`!ph:complex^2^2->complex.
     smooth_compact_gl2c ph
     ==> continuous_map
           (general_linear_topology complex_ring euclidean,euclidean) ph /\
         ?k. compact_in (general_linear_topology complex_ring euclidean) k /\
             !x. ~(x IN k) ==> ph x = Cx(&0)`,
  GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
   [ASM_MESON_TAC[CR_SMOOTH_COMPACT_GL2C_CONTINUOUS_MAP]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [smooth_compact_gl2c]) THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  CONV_TAC(TOP_DEPTH_CONV BETA_CONV) THEN
  REWRITE_TAC[COMPLEX_RING_MATRIX_DET_MAT2] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:real^8->bool` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  EXISTS_TAC
   `IMAGE (\x:real^8. ring_mat2 (complex(x$1,x$2)) (complex(x$3,x$4))
              (complex(x$5,x$6)) (complex(x$7,x$8)):complex^2^2) k` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC IMAGE_COMPACT_IN THEN
    EXISTS_TAC `subtopology euclidean (k:real^8->bool)` THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[COMPACT_IN_SUBTOPOLOGY; SUBSET_REFL;
                      COMPACT_IN_EUCLIDEAN];
      MATCH_MP_TAC CONTINUOUS_MAP_INTO_GENERAL_LINEAR_COMPLEX_MAT2 THEN
      ASM_REWRITE_TAC[TOPSPACE_EUCLIDEAN_SUBTOPOLOGY] THEN
      SUBGOAL_THEN
       `!i j. continuous_map (subtopology euclidean (k:real^8->bool),euclidean)
                (\x:real^8. complex(x$i,x$j))`
       (fun th -> REWRITE_TAC[th]) THEN
      REPEAT GEN_TAC THEN MATCH_MP_TAC CONTINUOUS_MAP_FROM_SUBTOPOLOGY THEN
      REWRITE_TAC[CONTINUOUS_MAP_COMPONENTWISE_REAL; DIMINDEX_2; FORALL_2] THEN
      REWRITE_TAC[GSYM RE_DEF; GSYM IM_DEF; RE; IM] THEN CONJ_TAC THEN
      MATCH_MP_TAC CONTINUOUS_MAP_EUCLIDEAN_COMPONENT THEN
      REWRITE_TAC[CONTINUOUS_MAP_ID]];
    X_GEN_TAC `y:complex^2^2` THEN REWRITE_TAC[IN_IMAGE; NOT_EXISTS_THM] THEN
    DISCH_THEN(MP_TAC o SPEC
     `vector[Re((y:complex^2^2)$1$1); Im(y$1$1); Re(y$1$2); Im(y$1$2);
             Re(y$2$1); Im(y$2$1); Re(y$2$2); Im(y$2$2)]:real^8`) THEN
    REWRITE_TAC[VECTOR_8_LOCAL; COMPLEX; GSYM RING_MAT2_EXPAND] THEN
    DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC
     `vector[Re((y:complex^2^2)$1$1); Im(y$1$1); Re(y$1$2); Im(y$1$2);
             Re(y$2$1); Im(y$2$1); Re(y$2$2); Im(y$2$2)]:real^8` o
     check (is_neg o lhand o snd o dest_forall o concl)) THEN
    ASM_REWRITE_TAC[VECTOR_8_LOCAL; COMPLEX; GSYM RING_MAT2_EXPAND]]);;

(* The product of two complex 2 x 2 matrices in the coordinates of real^8.   *)
let CR_CONV_BILINEAR_MAT8 = prove
 (`bilinear (\(u:real^8) (p:real^8).
      vector[Re(complex(u$1,u$2) * complex(p$1,p$2) +
                complex(u$3,u$4) * complex(p$5,p$6));
             Im(complex(u$1,u$2) * complex(p$1,p$2) +
                complex(u$3,u$4) * complex(p$5,p$6));
             Re(complex(u$1,u$2) * complex(p$3,p$4) +
                complex(u$3,u$4) * complex(p$7,p$8));
             Im(complex(u$1,u$2) * complex(p$3,p$4) +
                complex(u$3,u$4) * complex(p$7,p$8));
             Re(complex(u$5,u$6) * complex(p$1,p$2) +
                complex(u$7,u$8) * complex(p$5,p$6));
             Im(complex(u$5,u$6) * complex(p$1,p$2) +
                complex(u$7,u$8) * complex(p$5,p$6));
             Re(complex(u$5,u$6) * complex(p$3,p$4) +
                complex(u$7,u$8) * complex(p$7,p$8));
             Im(complex(u$5,u$6) * complex(p$3,p$4) +
                complex(u$7,u$8) * complex(p$7,p$8))]:real^8)`,
  REWRITE_TAC[bilinear; linear; CART_EQ; DIMINDEX_8_LOCAL; FORALL_8_LOCAL;
              VECTOR_8_LOCAL; VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT;
              RE_ADD; IM_ADD; complex_mul; RE; IM] THEN
  REPEAT STRIP_TAC THEN REAL_ARITH_TAC);;

(* The convolution is smooth in the real coordinates of its argument.        *)
let CR_CONV_SMOOTH_C = prove
 (`!(mu:(complex^2^2)measure_space) (ph:complex^2^2->complex)
    (ps:complex^2^2->complex).
     haar_measure (general_linear_group complex_ring)
                  (general_linear_topology complex_ring euclidean) mu /\
     smooth_compact_gl2c ph /\ smooth_compact_gl2c ps
     ==> smooth_on (:real^8)
           (\p. cbd_real_gl2c_conv mu ph ps
                  (ring_mat2 (complex(p$1,p$2)) (complex(p$3,p$4))
                             (complex(p$5,p$6)) (complex(p$7,p$8))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `ph:complex^2^2->complex` CR_CONV_GL2C_SUPPORT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `K:complex^2^2->bool` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL
   [`general_linear_topology complex_ring euclidean:(complex^2^2)topology`;
    `mu:(complex^2^2)measure_space`; `K:complex^2^2->bool`]
   (INST_TYPE [`:2`,`:N`] RADON_MEASURE_RESTRICT_COMPACT)) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[haar_measure]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "restr")))) THEN
  MP_TAC(ISPECL
   [`general_linear_topology complex_ring euclidean:(complex^2^2)topology`;
    `restrict_measure (mu:(complex^2^2)measure_space) K`;
    `K:complex^2^2->bool`; `ph:complex^2^2->complex`;
    `\y:complex^2^2.
        vector[Re((ring_matrix_inv complex_ring y)$1$1);
               Im((ring_matrix_inv complex_ring y)$1$1);
               Re((ring_matrix_inv complex_ring y)$1$2);
               Im((ring_matrix_inv complex_ring y)$1$2);
               Re((ring_matrix_inv complex_ring y)$2$1);
               Im((ring_matrix_inv complex_ring y)$2$1);
               Re((ring_matrix_inv complex_ring y)$2$2);
               Im((ring_matrix_inv complex_ring y)$2$2)]:real^8`;
    `\(u:real^8) (p:real^8).
      vector[Re(complex(u$1,u$2) * complex(p$1,p$2) +
                complex(u$3,u$4) * complex(p$5,p$6));
             Im(complex(u$1,u$2) * complex(p$1,p$2) +
                complex(u$3,u$4) * complex(p$5,p$6));
             Re(complex(u$1,u$2) * complex(p$3,p$4) +
                complex(u$3,u$4) * complex(p$7,p$8));
             Im(complex(u$1,u$2) * complex(p$3,p$4) +
                complex(u$3,u$4) * complex(p$7,p$8));
             Re(complex(u$5,u$6) * complex(p$1,p$2) +
                complex(u$7,u$8) * complex(p$5,p$6));
             Im(complex(u$5,u$6) * complex(p$1,p$2) +
                complex(u$7,u$8) * complex(p$5,p$6));
             Re(complex(u$5,u$6) * complex(p$3,p$4) +
                complex(u$7,u$8) * complex(p$7,p$8));
             Im(complex(u$5,u$6) * complex(p$3,p$4) +
                complex(u$7,u$8) * complex(p$7,p$8))]:real^8`;
    `\x:real^8. (ps:complex^2^2->complex)
                  (ring_mat2 (complex(x$1,x$2)) (complex(x$3,x$4))
                             (complex(x$5,x$6)) (complex(x$7,x$8)))`]
   MEASURE_INTEGRAL_SMOOTH_BILINEAR_COMP) THEN
  ASM_REWRITE_TAC[SUBSET_REFL; CR_CONV_BILINEAR_MAT8;
                  CR_CONV_GL2C_COORDS_CONTINUOUS] THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[CR_CONV_GL2C_UNIV_CONTINUOUS]; ALL_TAC] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; cbd_real_gl2c_conv] THEN X_GEN_TAC `p:real^8` THEN
  USE_THEN "restr" (MP_TAC o SPEC
   `\y:complex^2^2. (ph:complex^2^2->complex) y *
       ps(ring_matrix_mul complex_ring (ring_matrix_inv complex_ring y)
            (ring_mat2 (complex((p:real^8)$1,p$2)) (complex(p$3,p$4))
                       (complex(p$5,p$6)) (complex(p$7,p$8))))`) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[COMPLEX_VEC_0; COMPLEX_MUL_LZERO];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `y:complex^2^2` THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[VECTOR_8_LOCAL; COMPLEX] THEN
  GEN_REWRITE_TAC (RAND_CONV o LAND_CONV) [RING_MAT2_EXPAND] THEN
  REWRITE_TAC[COMPLEX_RING_MATRIX_MUL_MAT2]);;

(* Membership in GL2(C) by the determinant.                                  *)
let CR_CONV_GL2C_IN_CARRIER = prove
 (`!m:complex^2^2.
     m IN group_carrier(general_linear_group complex_ring) <=>
     ~(ring_matrix_det complex_ring m = Cx(&0))`,
  REWRITE_TAC[FORALL_RING_MAT2; IN_GENERAL_LINEAR_GROUP_COMPLEX_MAT2;
              COMPLEX_RING_MATRIX_DET_MAT2]);;

(* The class is closed under convolution.                                    *)
let CR_CONV_SMOOTH_COMPACT_C = prove
 (`!(mu:(complex^2^2)measure_space) (ph:complex^2^2->complex)
    (ps:complex^2^2->complex).
     haar_measure (general_linear_group complex_ring)
                  (general_linear_topology complex_ring euclidean) mu /\
     smooth_compact_gl2c ph /\ smooth_compact_gl2c ps
     ==> smooth_compact_gl2c (cbd_real_gl2c_conv mu ph ps)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`mu:(complex^2^2)measure_space`; `ph:complex^2^2->complex`;
                `ps:complex^2^2->complex`] CR_CONV_SMOOTH_C) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(GEN_REWRITE_RULE I [smooth_compact_gl2c]
    (ASSUME `smooth_compact_gl2c (ps:complex^2^2->complex)`)) THEN
  MP_TAC(GEN_REWRITE_RULE I [smooth_compact_gl2c]
    (ASSUME `smooth_compact_gl2c (ph:complex^2^2->complex)`)) THEN
  REWRITE_TAC[smooth_compact_gl2c] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  CONV_TAC(TOP_DEPTH_CONV BETA_CONV) THEN
  DISCH_THEN(X_CHOOSE_THEN `kf:real^8->bool` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  DISCH_THEN(X_CHOOSE_THEN `kg:real^8->bool` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SMOOTH_ON_SUBSET THEN EXISTS_TAC `(:real^8)` THEN
    ASM_REWRITE_TAC[SUBSET_UNIV];
    ALL_TAC] THEN
  ABBREV_TAC
   `h = \(u:real^8) (p:real^8).
      vector[Re(complex(u$1,u$2) * complex(p$1,p$2) +
                complex(u$3,u$4) * complex(p$5,p$6));
             Im(complex(u$1,u$2) * complex(p$1,p$2) +
                complex(u$3,u$4) * complex(p$5,p$6));
             Re(complex(u$1,u$2) * complex(p$3,p$4) +
                complex(u$3,u$4) * complex(p$7,p$8));
             Im(complex(u$1,u$2) * complex(p$3,p$4) +
                complex(u$3,u$4) * complex(p$7,p$8));
             Re(complex(u$5,u$6) * complex(p$1,p$2) +
                complex(u$7,u$8) * complex(p$5,p$6));
             Im(complex(u$5,u$6) * complex(p$1,p$2) +
                complex(u$7,u$8) * complex(p$5,p$6));
             Re(complex(u$5,u$6) * complex(p$3,p$4) +
                complex(u$7,u$8) * complex(p$7,p$8));
             Im(complex(u$5,u$6) * complex(p$3,p$4) +
                complex(u$7,u$8) * complex(p$7,p$8))]:real^8` THEN
  ABBREV_TAC
   `c8 = \x:real^8.
            ring_mat2 (complex(x$1,x$2)) (complex(x$3,x$4))
                      (complex(x$5,x$6)) (complex(x$7,x$8)):complex^2^2`
  THEN
  SUBGOAL_THEN
   `!(u:real^8) (p:real^8).
       ring_matrix_mul complex_ring (c8 u) (c8 p) =
       (c8:real^8->complex^2^2) ((h:real^8->real^8->real^8) u p)`
  (LABEL_TAC "mul") THENL
   [MAP_EVERY EXPAND_TAC ["c8"; "h"] THEN
    REWRITE_TAC[VECTOR_8_LOCAL; COMPLEX; COMPLEX_RING_MATRIX_MUL_MAT2];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m:complex^2^2.
      (c8:real^8->complex^2^2)
        (vector[Re(m$1$1); Im(m$1$1); Re(m$1$2); Im(m$1$2);
                Re(m$2$1); Im(m$2$1); Re(m$2$2); Im(m$2$2)]) = m`
  (LABEL_TAC "sec") THENL
   [EXPAND_TAC "c8" THEN
    REWRITE_TAC[VECTOR_8_LOCAL; COMPLEX; GSYM RING_MAT2_EXPAND];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(x:real^8) (x':real^8).
      (c8:real^8->complex^2^2) x = c8 x' ==> x = x'`
  (LABEL_TAC "inj") THENL
   [EXPAND_TAC "c8" THEN
    REWRITE_TAC[RING_MAT2_EQ; COMPLEX_EQ; RE; IM] THEN
    SIMP_TAC[CART_EQ; DIMINDEX_8_LOCAL; FORALL_8_LOCAL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:real^8. ring_mat2 (complex(x$1,x$2)) (complex(x$3,x$4))
                         (complex(x$5,x$6)) (complex(x$7,x$8)) =
               (c8:real^8->complex^2^2) x`
   (fun th -> REWRITE_TAC[th] THEN
              RULE_ASSUM_TAC(fun a ->
                if is_forall(concl a) then REWRITE_RULE[th] a else a))
  THENL [EXPAND_TAC "c8" THEN REWRITE_TAC[]; ALL_TAC] THEN
  EXISTS_TAC
   `IMAGE (\z:real^(8,8)finite_sum.
              (h:real^8->real^8->real^8) (fstcart z) (sndcart z))
          ((kf:real^8->bool) PCROSS (kg:real^8->bool))` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC COMPACT_CONTINUOUS_IMAGE THEN
    ASM_SIMP_TAC[COMPACT_PCROSS] THEN
    MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
    EXISTS_TAC `(:real^(8,8)finite_sum)` THEN REWRITE_TAC[SUBSET_UNIV] THEN
    MATCH_MP_TAC PAIR_SMOOTH_ON_IMP_CONTINUOUS_ON THEN
    MATCH_MP_TAC SMOOTH_ON_BILINEAR_UNIV THEN EXPAND_TAC "h" THEN
    REWRITE_TAC[CR_CONV_BILINEAR_MAT8];
    REWRITE_TAC[FORALL_IN_IMAGE; FORALL_IN_PCROSS; FSTCART_PASTECART;
                SNDCART_PASTECART] THEN
    MAP_EVERY X_GEN_TAC [`a:real^8`; `b:real^8`] THEN STRIP_TAC THEN
    USE_THEN "mul" (fun th -> REWRITE_TAC[GSYM th]) THEN
    REWRITE_TAC[COMPLEX_RING_MATRIX_DET_MUL_2; COMPLEX_ENTIRE] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `x:real^8` THEN ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN
  REWRITE_TAC[cbd_real_gl2c_conv] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `?y:complex^2^2.
       ~((ph:complex^2^2->complex) y *
         ps(ring_matrix_mul complex_ring (ring_matrix_inv complex_ring y)
              ((c8:real^8->complex^2^2) x)) = Cx(&0))`
  MP_TAC THENL
   [REWRITE_TAC[GSYM NOT_FORALL_THM] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
    ASM_REWRITE_TAC[GSYM COMPLEX_VEC_0; MEASURE_INTEGRAL_0];
    ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_ENTIRE; DE_MORGAN_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:complex^2^2` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC
   `a:real^8 =
    vector[Re((y:complex^2^2)$1$1); Im(y$1$1); Re(y$1$2); Im(y$1$2);
           Re(y$2$1); Im(y$2$1); Re(y$2$2); Im(y$2$2)]` THEN
  ABBREV_TAC
   `w:complex^2^2 =
    ring_matrix_mul complex_ring (ring_matrix_inv complex_ring y)
      ((c8:real^8->complex^2^2) x)` THEN
  ABBREV_TAC
   `b:real^8 =
    vector[Re((w:complex^2^2)$1$1); Im(w$1$1); Re(w$1$2); Im(w$1$2);
           Re(w$2$1); Im(w$2$1); Re(w$2$2); Im(w$2$2)]` THEN
  SUBGOAL_THEN
   `(c8:real^8->complex^2^2) a = y /\ c8 (b:real^8) = (w:complex^2^2)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["a"; "b"] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(a:real^8) IN kf /\ (b:real^8) IN kg` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
    DISCH_THEN(fun th -> FIRST_X_ASSUM(MP_TAC o C MATCH_MP th)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[IN_IMAGE; EXISTS_PASTECART; PASTECART_IN_PCROSS;
              FSTCART_PASTECART; SNDCART_PASTECART] THEN
  MAP_EVERY EXISTS_TAC [`a:real^8`; `b:real^8`] THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(y:complex^2^2) IN group_carrier(general_linear_group complex_ring)`
  ASSUME_TAC THENL
   [REWRITE_TAC[CR_CONV_GL2C_IN_CARRIER] THEN
    FIRST_ASSUM(SUBST1_TAC o SYM o check
     (fun th -> is_eq(concl th) && rand(concl th) = `y:complex^2^2`)) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "inj" MATCH_MP_TAC THEN
  REMOVE_THEN "mul" (fun th -> REWRITE_TAC[GSYM th]) THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_THEN
   `ring_matrix_mul complex_ring
      (ring_matrix_inv complex_ring (y:complex^2^2))
      ((c8:real^8->complex^2^2) x) = (w:complex^2^2)`
   (SUBST1_TAC o SYM) THEN
  REWRITE_TAC[COMPLEX_RING_MATRIX_MUL_ASSOC_2] THEN
  ASM_SIMP_TAC[CR_GL2C_MUL_LINV; CR_GL2C_MUL_LID]);;

(* Translations of the variable of integration; bi-invariance under U(2).    *)
let CR_CONV_INTEGRAL_EQ_C = prove
 (`!(mu:(complex^2^2)measure_space) (f1:complex^2^2->complex) f2.
     haar_measure (general_linear_group complex_ring)
                  (general_linear_topology complex_ring euclidean) mu /\
     (!y. y IN group_carrier(general_linear_group complex_ring)
          ==> f1 y = f2 y)
     ==> measure_integral mu f1 = measure_integral mu f2`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`mu:(complex^2^2)measure_space`; `f1:complex^2^2->complex`;
                 `f2:complex^2^2->complex`] MEASURE_INTEGRAL_EQ_ON) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CR_HAAR_MEASURE_GL2C_FACTS) THEN
  ASM_SIMP_TAC[]);;

let CR_CONV_TRANSLATE_C = prove
 (`!(mu:(complex^2^2)measure_space) (ph:complex^2^2->complex)
    (ps:complex^2^2->complex) (a:complex^2^2) (b:complex^2^2)
    (z:complex^2^2).
     haar_measure (general_linear_group complex_ring)
                  (general_linear_topology complex_ring euclidean) mu /\
     a IN group_carrier(general_linear_group complex_ring)
     ==> cbd_real_gl2c_conv mu ph ps
           (ring_matrix_mul complex_ring
              (ring_matrix_mul complex_ring a z) b) =
         measure_integral mu
           (\y. ph(ring_matrix_mul complex_ring a y) *
                ps(ring_matrix_mul complex_ring
                     (ring_matrix_mul complex_ring
                        (ring_matrix_inv complex_ring y) z) b))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[cbd_real_gl2c_conv] THEN
  MP_TAC(ISPECL
   [`general_linear_group complex_ring:(complex^2^2)group`;
    `general_linear_topology complex_ring euclidean:(complex^2^2)topology`;
    `mu:(complex^2^2)measure_space`;
    `\y:complex^2^2.
        (ph:complex^2^2->complex) y *
        (ps:complex^2^2->complex)
          (ring_matrix_mul complex_ring (ring_matrix_inv complex_ring y)
             (ring_matrix_mul complex_ring
                (ring_matrix_mul complex_ring (a:complex^2^2)
                                              (z:complex^2^2))
                (b:complex^2^2)))`;
    `a:complex^2^2`] HAAR_MEASURE_INTEGRAL_LEFT_TRANSLATE) THEN
  ASM_REWRITE_TAC[CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP))] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC CR_CONV_INTEGRAL_EQ_C THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `y:complex^2^2` THEN DISCH_TAC THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN
  ASM_SIMP_TAC[CR_GL2C_INV_MUL] THEN
  REWRITE_TAC[COMPLEX_RING_MATRIX_MUL_ASSOC_2] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[GSYM COMPLEX_RING_MATRIX_MUL_ASSOC_2] THEN
  ASM_SIMP_TAC[CR_GL2C_MUL_LINV; CR_GL2C_MUL_LID]);;

let CR_CONV_U2_BI_INVARIANT_C = prove
 (`!(mu:(complex^2^2)measure_space) (ph:complex^2^2->complex)
    (ps:complex^2^2->complex).
     haar_measure (general_linear_group complex_ring)
                  (general_linear_topology complex_ring euclidean) mu /\
     cbd_real_u2_bi_invariant ph /\ cbd_real_u2_bi_invariant ps
     ==> cbd_real_u2_bi_invariant (cbd_real_gl2c_conv mu ph ps)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[cbd_real_u2_bi_invariant] THEN
  MAP_EVERY X_GEN_TAC
   [`k1:complex^2^2`; `k2:complex^2^2`; `z:complex^2^2`] THEN
  STRIP_TAC THEN
  ASM_SIMP_TAC[CR_CONV_TRANSLATE_C;
               COMPLEX_ROW_ISOMETRY_IN_GENERAL_LINEAR_GROUP] THEN
  REWRITE_TAC[cbd_real_gl2c_conv] THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `y:complex^2^2` THEN
  BINOP_TAC THENL
   [MP_TAC(SPECL
     [`k1:complex^2^2`; `ring_matrix_1 complex_ring:complex^2^2`;
      `y:complex^2^2`]
     (REWRITE_RULE[cbd_real_u2_bi_invariant]
       (ASSUME `cbd_real_u2_bi_invariant (ph:complex^2^2->complex)`))) THEN
    ASM_REWRITE_TAC[COMPLEX_ROW_ISOMETRY_1; CR_GL2C_MUL_LID];
    MP_TAC(SPECL
     [`ring_matrix_1 complex_ring:complex^2^2`; `k2:complex^2^2`;
      `ring_matrix_mul complex_ring (ring_matrix_inv complex_ring y)
                       (z:complex^2^2)`]
     (REWRITE_RULE[cbd_real_u2_bi_invariant]
       (ASSUME `cbd_real_u2_bi_invariant (ps:complex^2^2->complex)`))) THEN
    ASM_REWRITE_TAC[COMPLEX_ROW_ISOMETRY_1; CR_GL2C_MUL_LID]]);;

(* The statement (K1) on GL2(C).                                             *)
let CR_CONV_CLASS_C = prove
 (`!(mu:(complex^2^2)measure_space) (ph:complex^2^2->complex)
    (ps:complex^2^2->complex).
     haar_measure (general_linear_group complex_ring)
                  (general_linear_topology complex_ring euclidean) mu /\
     smooth_compact_gl2c ph /\ smooth_compact_gl2c ps
     ==> smooth_compact_gl2c (cbd_real_gl2c_conv mu ph ps) /\
         (cbd_real_u2_bi_invariant ph /\ cbd_real_u2_bi_invariant ps
          ==> cbd_real_u2_bi_invariant (cbd_real_gl2c_conv mu ph ps))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC CR_CONV_SMOOTH_COMPACT_C THEN ASM_REWRITE_TAC[];
    STRIP_TAC THEN MATCH_MP_TAC CR_CONV_U2_BI_INVARIANT_C THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Part IV. Constant terms of convolutions and (H).                          *)
(*                                                                           *)
(* G. The Fubini computation behind the constant term of a convolution: for  *)
(* A, B continuous with bounded support on real^2 x real^N,                  *)
(*   INT du INT d(q,x) A(q,x) B(q, lam(q) u + c(q) x)                        *)
(*     = INT dq lam(q)^-N (INT A(q,x) dx) (INT B(q,y) dy).                   *)
(* ------------------------------------------------------------------------- *)

let CR_CONV_FUBINI_CORE = prove
 (`!(A:real^(2,N)finite_sum->complex) (B:real^(2,N)finite_sum->complex)
    (lam:real^2->real) (cc:real^2->real).
     A continuous_on (:real^(2,N)finite_sum) /\
     bounded {z | ~(A z = Cx(&0))} /\
     B continuous_on (:real^(2,N)finite_sum) /\
     bounded {z | ~(B z = Cx(&0))} /\
     (\q. lift(lam q)) continuous_on (:real^2) /\ (!q. &0 < lam q) /\
     (\q. lift(cc q)) continuous_on (:real^2)
     ==> (!u. (\z. A z *
                   B(pastecart (fstcart z)
                       (lam(fstcart z) % u + cc(fstcart z) % sndcart z)))
              absolutely_integrable_on (:real^(2,N)finite_sum)) /\
         (\u:real^N.
            integral (:real^(2,N)finite_sum)
              (\z. A z *
                   B(pastecart (fstcart z)
                       (lam(fstcart z) % u + cc(fstcart z) % sndcart z))))
         absolutely_integrable_on (:real^N) /\
         (\q:real^2.
            Cx(inv(lam q pow dimindex(:N))) *
            integral (:real^N) (\x. A(pastecart q x)) *
            integral (:real^N) (\y. B(pastecart q y)))
         absolutely_integrable_on (:real^2) /\
         integral (:real^N)
           (\u. integral (:real^(2,N)finite_sum)
              (\z. A z *
                   B(pastecart (fstcart z)
                       (lam(fstcart z) % u + cc(fstcart z) % sndcart z)))) =
         integral (:real^2)
           (\q. Cx(inv(lam q pow dimindex(:N))) *
                integral (:real^N) (\x. A(pastecart q x)) *
                integral (:real^N) (\y. B(pastecart q y)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC
   `psi = \w:real^((2,N)finite_sum,N)finite_sum.
            (A:real^(2,N)finite_sum->complex) (fstcart w) *
            B(pastecart (fstcart(fstcart w))
                (lam(fstcart(fstcart w)) % sndcart w +
                 cc(fstcart(fstcart w)) % sndcart(fstcart w)))` THEN
  SUBGOAL_THEN
   `!z u. (psi:real^((2,N)finite_sum,N)finite_sum->complex) (pastecart z u) =
          A z * B(pastecart (fstcart z)
                    (lam(fstcart z) % u + cc(fstcart z) % sndcart z))`
  (LABEL_TAC "psi") THENL
   [EXPAND_TAC "psi" THEN REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(fstcart:real^((2,N)finite_sum,N)finite_sum->real^(2,N)finite_sum)
    continuous_on UNIV /\
    (sndcart:real^((2,N)finite_sum,N)finite_sum->real^N)
    continuous_on UNIV /\
    (\w:real^((2,N)finite_sum,N)finite_sum. fstcart(fstcart w):real^2)
    continuous_on UNIV /\
    (\w:real^((2,N)finite_sum,N)finite_sum. sndcart(fstcart w):real^N)
    continuous_on UNIV`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC LINEAR_CONTINUOUS_ON THEN
    REWRITE_TAC[LINEAR_FSTCART; LINEAR_SNDCART] THEN
    REWRITE_TAC[linear; FSTCART_ADD; FSTCART_CMUL; SNDCART_ADD; SNDCART_CMUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(psi:real^((2,N)finite_sum,N)finite_sum->complex) continuous_on UNIV`
  ASSUME_TAC THENL
   [EXPAND_TAC "psi" THEN MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_MUL THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`fstcart:real^((2,N)finite_sum,N)finite_sum->real^(2,N)finite_sum`;
        `A:real^(2,N)finite_sum->complex`] CONTINUOUS_ON_COMPOSE_UNIV) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`\w:real^((2,N)finite_sum,N)finite_sum.
          pastecart (fstcart(fstcart w):real^2)
            ((lam:real^2->real)(fstcart(fstcart w)) % sndcart w +
             (cc:real^2->real)(fstcart(fstcart w)) %
             sndcart(fstcart w):real^N)`;
      `B:real^(2,N)finite_sum->complex`] CONTINUOUS_ON_COMPOSE_UNIV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC CONTINUOUS_ON_PASTECART THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CONTINUOUS_ON_ADD THEN CONJ_TAC THEN
    MATCH_MP_TAC CONTINUOUS_ON_MUL THEN ASM_REWRITE_TAC[o_DEF; ETA_AX] THENL
     [MP_TAC(ISPECL
       [`\w:real^((2,N)finite_sum,N)finite_sum. fstcart(fstcart w):real^2`;
        `\q:real^2. lift((lam:real^2->real) q)`] CONTINUOUS_ON_COMPOSE_UNIV);
      MP_TAC(ISPECL
       [`\w:real^((2,N)finite_sum,N)finite_sum. fstcart(fstcart w):real^2`;
        `\q:real^2. lift((cc:real^2->real) q)`]
       CONTINUOUS_ON_COMPOSE_UNIV)] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `bounded {w | ~((psi:real^((2,N)finite_sum,N)finite_sum->complex) w =
                   vec 0)}`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `bounded {z | ~((A:real^(2,N)finite_sum->complex) z = Cx(&0))}` THEN
    UNDISCH_TAC
     `bounded {z | ~((B:real^(2,N)finite_sum->complex) z = Cx(&0))}` THEN
    REWRITE_TAC[BOUNDED_POS; IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `Rb:real` STRIP_ASSUME_TAC) THEN
    DISCH_THEN(X_CHOOSE_THEN `Ra:real` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`lam:real^2->real`; `cball(vec 0:real^2,Ra)`]
      CONTINUOUS_ATTAINS_INF) THEN
    REWRITE_TAC[COMPACT_CBALL; CBALL_EQ_EMPTY; o_DEF; REAL_NOT_LT] THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
      MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `(:real^2)` THEN
      ASM_REWRITE_TAC[SUBSET_UNIV];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `q0:real^2`
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "lmin"))) THEN
    MP_TAC(ISPECL [`\q:real^2. lift((cc:real^2->real) q)`;
                   `cball(vec 0:real^2,Ra)`] COMPACT_CONTINUOUS_IMAGE) THEN
    REWRITE_TAC[COMPACT_CBALL] THEN ANTS_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `(:real^2)` THEN
      ASM_REWRITE_TAC[SUBSET_UNIV];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o MATCH_MP COMPACT_IMP_BOUNDED) THEN
    REWRITE_TAC[BOUNDED_POS; FORALL_IN_IMAGE; NORM_LIFT; IN_CBALL_0] THEN
    DISCH_THEN(X_CHOOSE_THEN `C:real` (CONJUNCTS_THEN2 ASSUME_TAC
      (LABEL_TAC "cmax"))) THEN
    SUBGOAL_THEN `&0 < (lam:real^2->real) q0` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    EXISTS_TAC `Ra + (Rb + C * Ra) / (lam:real^2->real) q0 + &1` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC(REAL_ARITH
       `&0 < a /\ &0 <= b ==> &0 < a + b + &1`) THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_DIV THEN
      ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN MATCH_MP_TAC REAL_LE_ADD THEN
      ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_LE_MUL];
      ALL_TAC] THEN
    X_GEN_TAC `w:real^((2,N)finite_sum,N)finite_sum` THEN
    EXPAND_TAC "psi" THEN
    REWRITE_TAC[COMPLEX_VEC_0; COMPLEX_ENTIRE; DE_MORGAN_THM] THEN
    ABBREV_TAC `q:real^2 = fstcart(fstcart
                  (w:real^((2,N)finite_sum,N)finite_sum))` THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `norm(fstcart(w:real^((2,N)finite_sum,N)finite_sum):
           real^(2,N)finite_sum) <= Ra /\
      norm(pastecart (q:real^2)
            (lam q % sndcart(w:real^((2,N)finite_sum,N)finite_sum) +
             cc q % sndcart(fstcart w):real^N):real^(2,N)finite_sum) <= Rb`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `norm(q:real^2) <= Ra` ASSUME_TAC THENL
     [EXPAND_TAC "q" THEN
      TRANS_TAC REAL_LE_TRANS
       `norm(fstcart(w:real^((2,N)finite_sum,N)finite_sum):
             real^(2,N)finite_sum)` THEN
      ASM_REWRITE_TAC[NORM_FSTCART];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `norm(sndcart(fstcart(w:real^((2,N)finite_sum,N)finite_sum)):real^N)
      <= Ra`
    ASSUME_TAC THENL
     [TRANS_TAC REAL_LE_TRANS
       `norm(fstcart(w:real^((2,N)finite_sum,N)finite_sum):
             real^(2,N)finite_sum)` THEN
      ASM_REWRITE_TAC[NORM_SNDCART];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `norm(lam(q:real^2) % sndcart(w:real^((2,N)finite_sum,N)finite_sum) +
           cc q % sndcart(fstcart w):real^N) <= Rb`
    ASSUME_TAC THENL
     [MP_TAC(ISPEC
       `pastecart (q:real^2)
          (lam q % sndcart(w:real^((2,N)finite_sum,N)finite_sum) +
           cc q % sndcart(fstcart w):real^N):real^(2,N)finite_sum`
       NORM_SNDCART) THEN
      REWRITE_TAC[SNDCART_PASTECART] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(lam:real^2->real) q0 <= lam(q:real^2) /\ abs(cc q) <= C /\
      &0 < lam q`
    STRIP_ASSUME_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [USE_THEN "lmin" MATCH_MP_TAC THEN ASM_REWRITE_TAC[IN_CBALL_0];
        USE_THEN "cmax" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `norm(sndcart(w:real^((2,N)finite_sum,N)finite_sum):real^N) <=
      (Rb + C * Ra) / (lam:real^2->real) q0`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN
      TRANS_TAC REAL_LE_TRANS
       `norm(sndcart(w:real^((2,N)finite_sum,N)finite_sum):real^N) *
        lam(q:real^2)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[NORM_POS_LE];
        ALL_TAC] THEN
      TRANS_TAC REAL_LE_TRANS
       `norm(lam(q:real^2) %
             sndcart(w:real^((2,N)finite_sum,N)finite_sum) +
             cc q % sndcart(fstcart w):real^N) +
        abs(cc q) * norm(sndcart(fstcart w):real^N)` THEN
      CONJ_TAC THENL
       [MP_TAC(ISPECL
         [`lam(q:real^2) %
           sndcart(w:real^((2,N)finite_sum,N)finite_sum):real^N`;
          `cc(q:real^2) %
           sndcart(fstcart(w:real^((2,N)finite_sum,N)finite_sum)):real^N`]
         (NORM_ARITH `!a b:real^N. norm a <= norm(a + b) + norm b`)) THEN
        REWRITE_TAC[NORM_MUL] THEN
        ASM_SIMP_TAC[REAL_ARITH `&0 < l ==> abs l = l`] THEN
        REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_LE_ADD2 THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC REAL_LE_MUL2 THEN
        ASM_REWRITE_TAC[REAL_ABS_POS; NORM_POS_LE]];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`fstcart(w:real^((2,N)finite_sum,N)finite_sum):real^(2,N)finite_sum`;
      `sndcart(w:real^((2,N)finite_sum,N)finite_sum):real^N`]
     NORM_PASTECART_LE) THEN
    REWRITE_TAC[PASTECART_FST_SND] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(psi:real^((2,N)finite_sum,N)finite_sum->complex)
    absolutely_integrable_on UNIV`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[ABSOLUTELY_INTEGRABLE_CONTINUOUS_BOUNDED_SUPPORT];
    ALL_TAC] THEN
  MP_TAC(ISPEC `psi:real^((2,N)finite_sum,N)finite_sum->complex`
    ABSOLUTELY_INTEGRABLE_SLICES_CONTINUOUS_BOUNDED_SUPPORT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(ISPEC `psi:real^((2,N)finite_sum,N)finite_sum->complex`
    FUBINI_HAS_ABSOLUTE_INTEGRAL_ALT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(ISPEC `psi:real^((2,N)finite_sum,N)finite_sum->complex`
    FUBINI_HAS_ABSOLUTE_INTEGRAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  MP_TAC(ISPEC `A:real^(2,N)finite_sum->complex`
    ABSOLUTELY_INTEGRABLE_SLICES_CONTINUOUS_BOUNDED_SUPPORT) THEN
  MP_TAC(ISPEC `B:real^(2,N)finite_sum->complex`
    ABSOLUTELY_INTEGRABLE_SLICES_CONTINUOUS_BOUNDED_SUPPORT) THEN
  ASM_REWRITE_TAC[COMPLEX_VEC_0] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `!z. integral (:real^N)
          (\u. (A:real^(2,N)finite_sum->complex) z *
               B(pastecart (fstcart z)
                   (lam(fstcart z) % u + cc(fstcart z) % sndcart z))) =
        A z * Cx(inv(lam(fstcart z) pow dimindex(:N))) *
        integral (:real^N) (\y. B(pastecart (fstcart z) y))`
   (fun th -> REWRITE_TAC[th])
  THENL
   [X_GEN_TAC `z:real^(2,N)finite_sum` THEN
    MP_TAC(ISPECL
     [`\y:real^N. (B:real^(2,N)finite_sum->complex)
                    (pastecart (fstcart(z:real^(2,N)finite_sum)) y)`;
      `integral (:real^N)
         (\y. (B:real^(2,N)finite_sum->complex)
                (pastecart (fstcart(z:real^(2,N)finite_sum)) y))`;
      `(lam:real^2->real) (fstcart(z:real^(2,N)finite_sum))`;
      `(cc:real^2->real) (fstcart(z:real^(2,N)finite_sum)) %
       sndcart z:real^N`] HAS_INTEGRAL_AFFINITY_UNIV) THEN
    ASM_SIMP_TAC[GSYM HAS_INTEGRAL_INTEGRAL; REAL_LT_IMP_NZ;
                 ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE] THEN
    DISCH_THEN(MP_TAC o SPEC
      `(A:real^(2,N)finite_sum->complex) z` o
      MATCH_MP HAS_INTEGRAL_COMPLEX_LMUL) THEN
    BETA_TAC THEN DISCH_THEN(SUBST1_TAC o MATCH_MP INTEGRAL_UNIQUE) THEN
    REWRITE_TAC[COMPLEX_CMUL] THEN
    ASM_SIMP_TAC[REAL_ARITH `&0 < l ==> abs l = l`];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP FUBINI_HAS_ABSOLUTE_INTEGRAL) THEN
  REWRITE_TAC[FSTCART_PASTECART] THEN
  SUBGOAL_THEN
   `!q. integral (:real^N)
          (\x. (A:real^(2,N)finite_sum->complex) (pastecart q x) *
               Cx(inv(lam q pow dimindex(:N))) *
               integral (:real^N)
                 (\y. (B:real^(2,N)finite_sum->complex) (pastecart q y))) =
        Cx(inv(lam q pow dimindex(:N))) *
        integral (:real^N) (\x. A(pastecart q x)) *
        integral (:real^N) (\y. B(pastecart q y))`
   (fun th -> REWRITE_TAC[th])
  THENL
   [X_GEN_TAC `q:real^2` THEN
    MP_TAC(ISPECL
     [`\x:real^N. (A:real^(2,N)finite_sum->complex) (pastecart (q:real^2) x)`;
      `(:real^N)`;
      `Cx(inv(lam(q:real^2) pow dimindex(:N))) *
       integral (:real^N)
         (\y. (B:real^(2,N)finite_sum->complex) (pastecart q y))`]
     INTEGRAL_COMPLEX_RMUL) THEN
    ASM_SIMP_TAC[ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE] THEN
    DISCH_THEN SUBST1_TAC THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT2) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* H. The Haar measure of GL2(R) in Iwasawa form, in the coordinates         *)
(* q |-> [[e^q1, e^q1 q3],[0, e^q2]], for functions that vanish on det < 0   *)
(* and are right invariant under SO(2): from the split chart of              *)
(* archorbsplit.ml (GL2_REAL_HAAR_INTEGRAL_SPLIT_CHART; the chart has the    *)
(* diagonal entries of both signs and half of the circle).                   *)
(* ------------------------------------------------------------------------- *)

(* The domain of the split chart and the strip 0 < r1 < pi are open.         *)
let CR_CONV_SPLIT_CHART_DOMAIN_OPEN = prove
 (`open {p:real^4 | ~(p$1 * p$2 = &0) /\ &0 < p$3 /\ p$3 < pi} /\
   open {r:real^4 | &0 < r$1 /\ r$1 < pi}`,
  SUBGOAL_THEN
   `{p:real^4 | ~(p$1 * p$2 = &0) /\ &0 < p$3 /\ p$3 < pi} =
    ((:real^4) DIFF ({p | p$1 = &0} UNION {p | p$2 = &0})) INTER
    {p | p$3 > &0} INTER {p | p$3 < pi} /\
    {r:real^4 | &0 < r$1 /\ r$1 < pi} = {r | r$1 > &0} INTER {r | r$1 < pi}`
   (CONJUNCTS_THEN SUBST1_TAC)
  THENL
   [REWRITE_TAC[EXTENSION; IN_INTER; IN_DIFF; IN_UNION; IN_UNIV; IN_ELIM_THM;
                REAL_ENTIRE; real_gt; DE_MORGAN_THM];
    SIMP_TAC[OPEN_INTER; OPEN_DIFF; OPEN_UNIV; CLOSED_UNION;
             CLOSED_STANDARD_HYPERPLANE; OPEN_HALFSPACE_COMPONENT_GT;
             OPEN_HALFSPACE_COMPONENT_LT]]);;

(* The element of the split chart at diagonal entries s a, s b (s a sign) is *)
(* the Iwasawa element of a, b times a rotation.                             *)
let CR_CONV_SPLIT_CHART_ELT = prove
 (`!s a b x t.
     s = &1 \/ s = -- &1
     ==> ?th. vector[vector[(s * a) * cos t + (s * a) * x * sin t;
                            (s * a) * x * cos t - (s * a) * sin t];
                     vector[(s * b) * sin t; (s * b) * cos t]]:real^2^2 =
              ring_mat2 a (a * x) (&0) b **
              ring_mat2 (cos th) (sin th) (--(sin th)) (cos th)`,
  REPEAT GEN_TAC THEN STRIP_TAC THENL
   [EXISTS_TAC `--t:real`; EXISTS_TAC `pi - t`] THEN
  ASM_REWRITE_TAC[GSYM RING_MAT2_REAL_VECTOR; RING_MAT2_MUL_REAL;
                  RING_MAT2_EQ; COS_NEG; SIN_NEG; COS_SUB; SIN_SUB; COS_PI;
                  SIN_PI] THEN
  CONV_TAC REAL_RING);;

(* Integration over the angle: a function on the strip that does not depend  *)
(* on the angle.                                                             *)
let CR_CONV_ANGLE_STRIP_HAS_INTEGRAL = prove
 (`!h:real^3->real^P.
     h absolutely_integrable_on (:real^3)
     ==> ((\r:real^4. h(vector[r$2; r$3; r$4])) has_integral
          (pi % integral (:real^3) h)) {r | &0 < r$1 /\ r$1 < pi}`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(\x:real^1. lift(if x IN interval(lift(&0),lift pi) then &1 else &0))
    absolutely_integrable_on (:real^1) /\
    integral (:real^1)
      (\x:real^1. lift(if x IN interval(lift(&0),lift pi) then &1 else &0)) =
    lift pi`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[COND_RAND; LIFT_NUM] THEN
    REWRITE_TAC[ABSOLUTELY_INTEGRABLE_RESTRICT_UNIV; INTEGRAL_RESTRICT_UNIV;
                ABSOLUTELY_INTEGRABLE_ON_OPEN_INTERVAL; INTEGRAL_OPEN_INTERVAL;
                ABSOLUTELY_INTEGRABLE_CONST; INTEGRAL_CONST] THEN
    SIMP_TAC[CONTENT_1; LIFT_DROP; DROP_VEC; PI_POS_LE] THEN
    REWRITE_TAC[GSYM DROP_EQ; DROP_CMUL; DROP_VEC; LIFT_DROP] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\x:real^1. if x IN interval(lift(&0),lift pi) then &1 else &0`;
    `h:real^3->real^P`] REAL4_HAS_INTEGRAL_PRODUCT_1_3) THEN
  REWRITE_TAC[] THEN ASM_REWRITE_TAC[LIFT_DROP; IN_INTERVAL_1] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM HAS_INTEGRAL_RESTRICT_UNIV] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; IN_ELIM_THM] THEN GEN_TAC THEN
  COND_CASES_TAC THEN REWRITE_TAC[VECTOR_MUL_LID; VECTOR_MUL_LZERO]);;

let CR_CONV_ANGLE_STRIP_INTEGRAL = prove
 (`!W:real^3->complex.
     W absolutely_integrable_on (:real^3)
     ==> (\r:real^4. W(vector[r$2; r$3; r$4])) absolutely_integrable_on
         {r | &0 < r$1 /\ r$1 < pi} /\
         integral {r | &0 < r$1 /\ r$1 < pi}
                  (\r:real^4. W(vector[r$2; r$3; r$4])) =
         pi % integral (:real^3) W`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CR_CONV_ANGLE_STRIP_HAS_INTEGRAL) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP CR_CONV_ANGLE_STRIP_HAS_INTEGRAL o
              MATCH_MP ABSOLUTELY_INTEGRABLE_NORM) THEN
  REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[absolutely_integrable_on] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[integrable_on] THEN
    EXISTS_TAC `pi % integral (:real^3) (W:real^3->complex)` THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[integrable_on] THEN
    EXISTS_TAC
     `pi % integral (:real^3) (\x. lift(norm((W:real^3->complex) x)))` THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC INTEGRAL_UNIQUE THEN ASM_REWRITE_TAC[]]);;

(* The change of variables p = (s e^r2, s e^r3, r1, r4) of the chart.        *)
let CR_CONV_SPLIT_CHART_EXP_CHANGE = prove
 (`!(fv:real^4->real^N) s b.
     s = &1 \/ s = -- &1
     ==> ((\r:real^4. fv(vector[s * exp(r$2); s * exp(r$3); r$1; r$4]))
          absolutely_integrable_on {r | &0 < r$1 /\ r$1 < pi} /\
          integral {r | &0 < r$1 /\ r$1 < pi}
            (\r:real^4. fv(vector[s * exp(r$2); s * exp(r$3); r$1; r$4])) =
          b <=>
          (\p:real^4. inv(abs(p$1 * p$2)) % fv p) absolutely_integrable_on
          {p | &0 < s * p$1 /\ &0 < s * p$2 /\ &0 < p$3 /\ p$3 < pi} /\
          integral
            {p | &0 < s * p$1 /\ &0 < s * p$2 /\ &0 < p$3 /\ p$3 < pi}
            (\p:real^4. inv(abs(p$1 * p$2)) % fv p) = b)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `s * s = &1 /\ ~(s = &0)` STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC) THEN
    CONV_TAC REAL_RAT_REDUCE_CONV;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\p:real^4. inv(abs(p$1 * p$2)) % (fv:real^4->real^N) p`;
    `\r:real^4. vector[s * exp(r$2); s * exp(r$3); r$1; r$4]:real^4`;
    `\r:real^4. \h:real^4.
        (vector[vector[&0; s * exp(r$2); &0; &0];
                vector[&0; &0; s * exp(r$3); &0];
                vector[&1; &0; &0; &0];
                vector[&0; &0; &0; &1]]:real^4^4) ** h`;
    `{r:real^4 | &0 < r$1 /\ r$1 < pi}`; `b:real^N`]
   HAS_ABSOLUTE_INTEGRAL_CHANGE_OF_VARIABLES) THEN
  ANTS_TAC THENL
   [SIMP_TAC[LEBESGUE_MEASURABLE_OPEN; CR_CONV_SPLIT_CHART_DOMAIN_OPEN] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `r:real^4` THEN DISCH_TAC THEN
      MATCH_MP_TAC HAS_DERIVATIVE_AT_WITHIN THEN
      ONCE_REWRITE_TAC[HAS_DERIVATIVE_COMPONENTWISE_AT] THEN
      REWRITE_TAC[DIMINDEX_4; FORALL_4; VECTOR_4] THEN
      SIMP_TAC[matrix_vector_mul; LAMBDA_BETA; DIMINDEX_4; ARITH; SUM_4;
               VECTOR_4] THEN
      REPEAT CONJ_TAC THEN CR_DIFF_LIFT_TAC THEN GEN_TAC THEN
      REWRITE_TAC[LIFT_EQ] THEN CONV_TAC REAL_RING;
      SIMP_TAC[CART_EQ; DIMINDEX_4; FORALL_4; VECTOR_4] THEN
      ASM_REWRITE_TAC[REAL_EQ_MUL_LCANCEL; REAL_EXP_INJ] THEN SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (\r:real^4. vector[s * exp(r$2); s * exp(r$3); r$1; r$4]:real^4)
          {r | &0 < r$1 /\ r$1 < pi} =
    {p | &0 < s * p$1 /\ &0 < s * p$2 /\ &0 < p$3 /\ p$3 < pi}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `p:real^4` THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `r:real^4` STRIP_ASSUME_TAC) THEN
      ASM_REWRITE_TAC[VECTOR_4; REAL_MUL_ASSOC; REAL_MUL_LID;
                      REAL_EXP_POS_LT];
      STRIP_TAC THEN
      EXISTS_TAC
       `vector[(p:real^4)$3; log(s * p$1); log(s * p$2); p$4]:real^4` THEN
      ASM_SIMP_TAC[CART_EQ; DIMINDEX_4; FORALL_4; VECTOR_4; EXP_LOG] THEN
      ASM_REWRITE_TAC[REAL_MUL_ASSOC; REAL_MUL_LID]];
    ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
  SUBGOAL_THEN
   `!r:real^4.
      abs(det(vector[vector[&0; s * exp(r$2); &0; &0];
                     vector[&0; &0; s * exp(r$3); &0];
                     vector[&1; &0; &0; &0];
                     vector[&0; &0; &0; &1]]:real^4^4)) *
      inv(abs((s * exp(r$2)) * (s * exp(r$3)))) = &1`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    SUBGOAL_THEN
     `det(vector[vector[&0; s * exp((r:real^4)$2); &0; &0];
                 vector[&0; &0; s * exp(r$3); &0];
                 vector[&1; &0; &0; &0];
                 vector[&0; &0; &0; &1]]:real^4^4) =
      (s * exp(r$2)) * (s * exp(r$3))`
    SUBST1_TAC THENL
     [REWRITE_TAC[DET_4; VECTOR_4] THEN CONV_TAC REAL_RING; ALL_TAC] THEN
    MATCH_MP_TAC REAL_MUL_RINV THEN
    ASM_REWRITE_TAC[REAL_ABS_ZERO; REAL_ENTIRE; REAL_EXP_NZ];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[MATRIX_OF_MATRIX_VECTOR_MUL; VECTOR_4; VECTOR_MUL_ASSOC;
                  VECTOR_MUL_LID]);;

(* The Haar integral of GL2(R) in Iwasawa form, with the constant mu(box_r): *)
(* both sign quadrants of the split chart contribute pi times the same       *)
(* integral, and the box has measure 2 pi c.                                 *)
let CR_CONV_GL2R_HAAR_IWASAWA_EXP = prove
 (`!mu:(real^2^2)measure_space.
     haar_measure (general_linear_group real_ring)
                  (general_linear_topology real_ring euclideanreal) mu
     ==> &0 < measure_value mu cbd_real_box_r /\
         !fq:real^2^2->complex.
           borel_measurable_map
             (general_linear_topology real_ring euclideanreal,euclidean) fq /\
           (!x. invertible x /\ det x < &0 ==> fq x = Cx(&0)) /\
           (!x t. invertible x
                  ==> fq(x ** ring_mat2 (cos t) (sin t) (--(sin t)) (cos t)) =
                      fq x) /\
           (\q:real^3. fq(ring_mat2 (exp(q$1)) (exp(q$1) * q$3) (&0)
                                    (exp(q$2))))
           absolutely_integrable_on (:real^3)
           ==> measure_integral mu fq =
               Cx(measure_value mu cbd_real_box_r) *
               integral (:real^3)
                 (\q. fq(ring_mat2 (exp(q$1)) (exp(q$1) * q$3) (&0)
                                   (exp(q$2))))`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP
    (INST_TYPE [`:2`,`:N`] GL2_REAL_HAAR_INTEGRAL_SPLIT_CHART)) THEN
  DISCH_THEN(X_CHOOSE_THEN `c:real`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "chart"))) THEN
  MP_TAC(ISPECL [`mu:(real^2^2)measure_space`; `c:real`]
    (REWRITE_RULE[GSYM cbd_real_box_r]
      (INST_TYPE [`:2`,`:N`] GL2_REAL_HAAR_SPLIT_BOX_MEASURE_N))) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN USE_THEN "chart" MATCH_ACCEPT_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN REWRITE_TAC[REAL_OF_NUM_LT; ARITH] THEN
    MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[PI_POS];
    ALL_TAC] THEN
  X_GEN_TAC `fq:real^2^2->complex` THEN STRIP_TAC THEN
  REMOVE_THEN "chart" (MP_TAC o SPEC `fq:real^2^2->complex`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  ABBREV_TAC
   `W = \q:real^3. (fq:real^2^2->complex)
                     (ring_mat2 (exp(q$1)) (exp(q$1) * q$3) (&0)
                                (exp(q$2)))` THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CR_CONV_ANGLE_STRIP_INTEGRAL) THEN
  SUBGOAL_THEN
   `!s. s = &1 \/ s = -- &1
        ==> (\p:real^4.
               inv(abs(p$1 * p$2)) %
               (fq:real^2^2->complex)
                 (vector[vector[p$1 * cos(p$3) + p$1 * p$4 * sin(p$3);
                                p$1 * p$4 * cos(p$3) - p$1 * sin(p$3)];
                         vector[p$2 * sin(p$3); p$2 * cos(p$3)]]))
            absolutely_integrable_on
            {p | &0 < s * p$1 /\ &0 < s * p$2 /\ &0 < p$3 /\ p$3 < pi} /\
            integral
              {p | &0 < s * p$1 /\ &0 < s * p$2 /\ &0 < p$3 /\ p$3 < pi}
              (\p:real^4.
                 inv(abs(p$1 * p$2)) %
                 (fq:real^2^2->complex)
                   (vector[vector[p$1 * cos(p$3) + p$1 * p$4 * sin(p$3);
                                  p$1 * p$4 * cos(p$3) - p$1 * sin(p$3)];
                           vector[p$2 * sin(p$3); p$2 * cos(p$3)]])) =
            pi % integral (:real^3) (W:real^3->complex)`
  (LABEL_TAC "sign") THENL
   [X_GEN_TAC `s:real` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`\p:real^4.
         (fq:real^2^2->complex)
           (vector[vector[p$1 * cos(p$3) + p$1 * p$4 * sin(p$3);
                          p$1 * p$4 * cos(p$3) - p$1 * sin(p$3)];
                   vector[p$2 * sin(p$3); p$2 * cos(p$3)]])`;
      `s:real`; `pi % integral (:real^3) (W:real^3->complex)`]
     CR_CONV_SPLIT_CHART_EXP_CHANGE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC(MESON[]
     `!f g s b. (f:real^4->complex) = g /\ g absolutely_integrable_on s /\
                integral s g = b
                ==> f absolutely_integrable_on s /\ integral s f = b`) THEN
    EXISTS_TAC `\r:real^4. (W:real^3->complex)(vector[r$2; r$3; r$4])` THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[FUN_EQ_THM; VECTOR_4] THEN
    X_GEN_TAC `r:real^4` THEN EXPAND_TAC "W" THEN REWRITE_TAC[VECTOR_3] THEN
    MP_TAC(SPECL [`s:real`; `exp((r:real^4)$2)`; `exp((r:real^4)$3)`;
                  `(r:real^4)$4`; `(r:real^4)$1`] CR_CONV_SPLIT_CHART_ELT) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `th:real` SUBST1_TAC) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC[INVERTIBLE_DET_NZ; DET_2; RING_MAT2_COMPONENT;
                REAL_MUL_RZERO; REAL_SUB_RZERO; REAL_ENTIRE; REAL_EXP_NZ];
    ALL_TAC] THEN
  ABBREV_TAC
   `F4 = \p:real^4.
           inv(abs(p$1 * p$2)) %
           (fq:real^2^2->complex)
             (vector[vector[p$1 * cos(p$3) + p$1 * p$4 * sin(p$3);
                            p$1 * p$4 * cos(p$3) - p$1 * sin(p$3)];
                     vector[p$2 * sin(p$3); p$2 * cos(p$3)]])` THEN
  USE_THEN "sign" (MP_TAC o SPEC `&1`) THEN
  REMOVE_THEN "sign" (MP_TAC o SPEC `-- &1`) THEN
  REWRITE_TAC[REAL_MUL_LID; REAL_ARITH `&0 < -- &1 * x <=> x < &0`] THEN
  STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!p:real^4.
      (if p IN {p | ~(p$1 * p$2 = &0) /\ &0 < p$3 /\ p$3 < pi}
       then (F4:real^4->complex) p else vec 0) =
      (if p IN {p | &0 < p$1 /\ &0 < p$2 /\ &0 < p$3 /\ p$3 < pi}
       then F4 p else vec 0) +
      (if p IN {p | p$1 < &0 /\ p$2 < &0 /\ &0 < p$3 /\ p$3 < pi}
       then F4 p else vec 0)`
  ASSUME_TAC THENL
   [X_GEN_TAC `p:real^4` THEN REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_CASES_TAC `&0 < (p:real^4)$3 /\ p$3 < pi` THEN
    ASM_REWRITE_TAC[VECTOR_ADD_LID] THEN
    ASM_CASES_TAC `&0 < (p:real^4)$1 /\ &0 < p$2` THENL
     [FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC) THEN
      ASM_SIMP_TAC[REAL_ENTIRE; REAL_LT_IMP_NZ; VECTOR_ADD_RID;
                   REAL_ARITH `&0 < x ==> ~(x < &0)`];
      ALL_TAC] THEN
    ASM_CASES_TAC `(p:real^4)$1 < &0 /\ p$2 < &0` THENL
     [FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC) THEN
      ASM_SIMP_TAC[REAL_ENTIRE; REAL_LT_IMP_NE; VECTOR_ADD_LID;
                   REAL_ARITH `x < &0 ==> ~(&0 < x)`];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[VECTOR_ADD_LID] THEN COND_CASES_TAC THEN
    REWRITE_TAC[] THEN EXPAND_TAC "F4" THEN
    REWRITE_TAC[VECTOR_MUL_EQ_0] THEN DISJ2_TAC THEN
    REWRITE_TAC[COMPLEX_VEC_0] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC[INVERTIBLE_DET_NZ; DET_2; VECTOR_2] THEN
    SUBGOAL_THEN
     `(p$1 * cos(p$3) + p$1 * p$4 * sin(p$3)) * p$2 * cos(p$3) -
      (p$1 * p$4 * cos(p$3) - p$1 * sin(p$3)) * p$2 * sin(p$3) =
      (p:real^4)$1 * p$2`
    SUBST1_TAC THENL
     [MP_TAC(SPEC `(p:real^4)$3` SIN_CIRCLE) THEN CONV_TAC REAL_RING;
      ALL_TAC] THEN
    MP_TAC(SPECL [`(p:real^4)$1`; `(p:real^4)$2`] REAL_MUL_POS_LT) THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(F4:real^4->complex) absolutely_integrable_on
    {p | ~(p$1 * p$2 = &0) /\ &0 < p$3 /\ p$3 < pi} /\
    integral {p | ~(p$1 * p$2 = &0) /\ &0 < p$3 /\ p$3 < pi} F4 =
    (&2 * pi) % integral (:real^3) (W:real^3->complex)`
  STRIP_ASSUME_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [GSYM ABSOLUTELY_INTEGRABLE_RESTRICT_UNIV] THEN
    GEN_REWRITE_TAC (RAND_CONV o LAND_CONV) [GSYM INTEGRAL_RESTRICT_UNIV] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_ADD THEN
      ASM_REWRITE_TAC[ABSOLUTELY_INTEGRABLE_RESTRICT_UNIV];
      MP_TAC(ISPECL
       [`\p:real^4.
           if p IN {p | &0 < p$1 /\ &0 < p$2 /\ &0 < p$3 /\ p$3 < pi}
           then (F4:real^4->complex) p else vec 0`;
        `\p:real^4.
           if p IN {p | p$1 < &0 /\ p$2 < &0 /\ &0 < p$3 /\ p$3 < pi}
           then (F4:real^4->complex) p else vec 0`;
        `(:real^4)`] INTEGRAL_ADD) THEN
      REWRITE_TAC[] THEN ANTS_TAC THENL
       [CONJ_TAC THEN MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE THEN
        ASM_REWRITE_TAC[ABSOLUTELY_INTEGRABLE_RESTRICT_UNIV];
        DISCH_THEN SUBST1_TAC] THEN
      ASM_REWRITE_TAC[INTEGRAL_RESTRICT_UNIV] THEN VECTOR_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`{p:real^4 | ~(p$1 * p$2 = &0) /\ &0 < p$3 /\ p$3 < pi}`;
    `F4:real^4->complex`] MEASURE_INTEGRAL_RESTRICT_LEBESGUE) THEN
  SIMP_TAC[LEBESGUE_MEASURABLE_OPEN; CR_CONV_SPLIT_CHART_DOMAIN_OPEN] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  REWRITE_TAC[COMPLEX_CMUL; CX_MUL] THEN CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* I. The constant term of a convolution on GL2(R) (K3).                     *)
(* ------------------------------------------------------------------------- *)

(* Continuity of real functions built from coordinates, + - * -- and exp.    *)
let CR_CONV_COMPONENT_CONTINUOUS = prove
 (`(!i. continuous_map (euclidean,euclideanreal) (\x:real^N. x$i)) /\
   (!i. continuous_map (euclidean,euclideanreal)
          (\z:real^(M,N)finite_sum. (fstcart z:real^M)$i)) /\
   (!i. continuous_map (euclidean,euclideanreal)
          (\z:real^(M,N)finite_sum. (sndcart z:real^N)$i))`,
  REPEAT CONJ_TAC THEN GEN_TAC THEN
  MATCH_MP_TAC CONTINUOUS_MAP_EUCLIDEAN_COMPONENT THEN
  REWRITE_TAC[CONTINUOUS_MAP_ID; CONTINUOUS_MAP_EUCLIDEAN_EUCLIDEAN;
              ETA_AX] THEN
  SIMP_TAC[LINEAR_CONTINUOUS_ON; LINEAR_FSTCART; LINEAR_SNDCART;
           LINEAR_ID]);;

let CR_CONV_CONT_TAC =
  REPEAT(FIRST
   [MATCH_ACCEPT_TAC CONTINUOUS_MAP_REAL_CONST;
    MATCH_ACCEPT_TAC(CONJUNCT1 CR_CONV_COMPONENT_CONTINUOUS);
    MATCH_ACCEPT_TAC(CONJUNCT1(CONJUNCT2 CR_CONV_COMPONENT_CONTINUOUS));
    MATCH_ACCEPT_TAC(CONJUNCT2(CONJUNCT2 CR_CONV_COMPONENT_CONTINUOUS));
    CONJ_TAC;
    MATCH_MP_TAC CONTINUOUS_MAP_REAL_ADD;
    MATCH_MP_TAC CONTINUOUS_MAP_REAL_SUB;
    MATCH_MP_TAC CONTINUOUS_MAP_REAL_MUL;
    MATCH_MP_TAC CONTINUOUS_MAP_REAL_NEG;
    MATCH_MP_TAC CR_CONTINUOUS_MAP_REAL_EXP]);;

(* Inverses of upper triangular matrices; y^-1 z for the Iwasawa element y   *)
(* and the triangular element z.                                             *)
let CR_CONV_TRIANGULAR_INV = prove
 (`!a n d.
     ~(a = &0) /\ ~(d = &0)
     ==> invertible(ring_mat2 a n (&0) d:real^2^2) /\
         matrix_inv(ring_mat2 a n (&0) d:real^2^2) =
         ring_mat2 (inv a) (--(n * inv a * inv d)) (&0) (inv d)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_mat2 a n (&0) d **
    ring_mat2 (inv a) (--(n * inv a * inv d)) (&0) (inv d) =
    (mat 1:real^2^2) /\
    ring_mat2 (inv a) (--(n * inv a * inv d)) (&0) (inv d) **
    ring_mat2 a n (&0) d = (mat 1:real^2^2)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[RING_MAT2_MUL_REAL; CR_CONV_MAT_1; RING_MAT2_EQ] THEN
    MAP_EVERY UNDISCH_TAC [`~(a = &0)`; `~(d = &0)`] THEN
    CONV_TAC REAL_FIELD;
    CONJ_TAC THENL
     [REWRITE_TAC[invertible] THEN ASM_MESON_TAC[];
      MATCH_MP_TAC MATRIX_INV_UNIQUE THEN ASM_REWRITE_TAC[]]]);;

let CR_CONV_TRIANGULAR_INV_MUL = prove
 (`!q1 q2 x a1 u a2.
     matrix_inv(ring_mat2 (exp q1) (exp q1 * x) (&0) (exp q2):real^2^2) **
     ring_mat2 a1 u (&0) a2 =
     ring_mat2 (a1 * exp(--q1)) (exp(--q1) * u + --(a2 * exp(--q2)) * x)
               (&0) (a2 * exp(--q2))`,
  REPEAT GEN_TAC THEN
  SIMP_TAC[CR_CONV_TRIANGULAR_INV; REAL_EXP_NZ; RING_MAT2_MUL_REAL;
           RING_MAT2_EQ; REAL_EXP_NEG] THEN
  MP_TAC(SPEC `q1:real` REAL_EXP_NZ) THEN
  MP_TAC(SPEC `q2:real` REAL_EXP_NZ) THEN
  CONV_TAC REAL_FIELD);;

(* t is bounded when s e^t and its inverse are.                              *)
let CR_CONV_EXP_BOUND = prove
 (`!s M t. &0 < s /\ s * exp t <= M /\ inv(s * exp t) <= M
           ==> abs t <= abs(log(M / s)) + abs(log(M * s))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `t <= log(M / s) /\ --t <= log(M * s)` MP_TAC THENL
   [ALL_TAC; REAL_ARITH_TAC] THEN
  CONJ_TAC THEN GEN_REWRITE_TAC LAND_CONV [GSYM LOG_EXP] THEN
  MATCH_MP_TAC LOG_MONO_LE_IMP THEN REWRITE_TAC[REAL_EXP_POS_LT] THENL
   [ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN ASM_REAL_ARITH_TAC;
    REWRITE_TAC[REAL_EXP_NEG] THEN
    UNDISCH_TAC `inv(s * exp t) <= M` THEN REWRITE_TAC[REAL_INV_MUL] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `inv(exp t) = s * (inv s * inv(exp t))` SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < s` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    GEN_REWRITE_TAC RAND_CONV [REAL_MUL_SYM] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]]);;

(* Bounds for the entries of a matrix where a test function does not vanish, *)
(* and for the entries of its inverse.                                       *)
let CR_CONV_GL2R_ENTRY_BOUNDS = prove
 (`!f:real^2^2->complex.
     smooth_compact_gl2r f
     ==> ?M. &0 < M /\
             !y:real^2^2.
                ~(f y = Cx(&0))
                ==> invertible y /\
                    abs(y$1$1) <= M /\ abs(y$1$2) <= M /\
                    abs(y$2$1) <= M /\ abs(y$2$2) <= M /\
                    abs((matrix_inv y)$1$1) <= M /\
                    abs((matrix_inv y)$1$2) <= M /\
                    abs((matrix_inv y)$2$1) <= M /\
                    abs((matrix_inv y)$2$2) <= M`,
  GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP CR_CONV_GL2R_SUPPORT) THEN
  DISCH_THEN(X_CHOOSE_THEN `K:real^2^2->bool` STRIP_ASSUME_TAC o
    CONJUNCT2) THEN
  MP_TAC(ISPECL
   [`general_linear_topology real_ring euclideanreal:(real^2^2)topology`;
    `euclidean:(real^4)topology`;
    `\y:real^2^2. vector[(matrix_inv y)$1$1; (matrix_inv y)$1$2;
                         (matrix_inv y)$2$1; (matrix_inv y)$2$2]:real^4`;
    `K:real^2^2->bool`] IMAGE_COMPACT_IN) THEN
  MP_TAC(ISPECL
   [`general_linear_topology real_ring euclideanreal:(real^2^2)topology`;
    `euclidean:(real^4)topology`;
    `\y:real^2^2. vector[y$1$1; y$1$2; y$2$1; y$2$2]:real^4`;
    `K:real^2^2->bool`] IMAGE_COMPACT_IN) THEN
  ASM_REWRITE_TAC[CR_CONV_GL2R_COORDS_CONTINUOUS; COMPACT_IN_EUCLIDEAN] THEN
  DISCH_THEN(MP_TAC o MATCH_MP COMPACT_IMP_BOUNDED) THEN
  REWRITE_TAC[BOUNDED_POS; FORALL_IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `B1:real` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(MP_TAC o MATCH_MP COMPACT_IMP_BOUNDED) THEN
  REWRITE_TAC[BOUNDED_POS; FORALL_IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `B2:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `B1 + B2:real` THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `y:real^2^2` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(y:real^2^2) IN K` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP COMPACT_IN_SUBSET_TOPSPACE) THEN
    REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY;
                GENERAL_LINEAR_GROUP_REAL_RING; SUBSET; IN_ELIM_THM] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o SPEC `y:real^2^2` o
    check (is_imp o snd o dest_forall o concl))) THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY (fun i -> MP_TAC(ISPECL
    [`vector[(y:real^2^2)$1$1; y$1$2; y$2$1; y$2$2]:real^4`; i]
    COMPONENT_LE_NORM)) [`1`; `2`; `3`; `4`] THEN
  MAP_EVERY (fun i -> MP_TAC(ISPECL
    [`vector[(matrix_inv (y:real^2^2))$1$1; (matrix_inv y)$1$2;
             (matrix_inv y)$2$1; (matrix_inv y)$2$2]:real^4`; i]
    COMPONENT_LE_NORM)) [`1`; `2`; `3`; `4`] THEN
  REWRITE_TAC[VECTOR_4] THEN ASM_REAL_ARITH_TAC);;

(* Integrals over real^3 as integrals over real^2 x real^1.                  *)
let CR_CONV_REAL3_PASTECART = prove
 (`!h:real^3->real^P.
     (h absolutely_integrable_on (:real^3) <=>
      (\z:real^(2,1)finite_sum.
          h(vector[(fstcart z)$1; (fstcart z)$2; drop(sndcart z)]))
      absolutely_integrable_on (:real^(2,1)finite_sum)) /\
     integral (:real^3) h =
     integral (:real^(2,1)finite_sum)
       (\z. h(vector[(fstcart z)$1; (fstcart z)$2; drop(sndcart z)]))`,
  GEN_TAC THEN
  SUBGOAL_THEN
   `!z:real^(2,1)finite_sum.
      (lambda i. z$I i):real^3 =
      vector[(fstcart z)$1; (fstcart z)$2; drop(sndcart z)]`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    SIMP_TAC[CART_EQ; DIMINDEX_3; FORALL_3; LAMBDA_BETA; VECTOR_3; ARITH;
             I_THM; fstcart; sndcart; DIMINDEX_FINITE_SUM; DIMINDEX_1;
             DIMINDEX_2; drop] THEN
    CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN `dimindex(:(2,1)finite_sum) = dimindex(:3)` ASSUME_TAC THENL
   [REWRITE_TAC[DIMINDEX_FINITE_SUM; DIMINDEX_1; DIMINDEX_2; DIMINDEX_3] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (\x:real^(2,1)finite_sum. (lambda i. x$I i):real^3) UNIV = UNIV`
  ASSUME_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_UNIV; I_THM] THEN
    X_GEN_TAC `y:real^3` THEN
    EXISTS_TAC `(lambda i. (y:real^3)$i):real^(2,1)finite_sum` THEN
    SIMP_TAC[CART_EQ; LAMBDA_BETA; DIMINDEX_FINITE_SUM; DIMINDEX_1;
             DIMINDEX_2; DIMINDEX_3; ARITH];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real^3->real^P`; `(:real^(2,1)finite_sum)`;
                 `I:num->num`] ABSOLUTELY_INTEGRABLE_TWIZZLE_EQ) THEN
  MP_TAC(ISPECL [`h:real^3->real^P`; `(:real^(2,1)finite_sum)`;
                 `I:num->num`] INTEGRAL_TWIZZLE_EQ) THEN
  ASM_REWRITE_TAC[PERMUTES_I] THEN SIMP_TAC[]);;

(* The Iwasawa form of the Haar integral on real^2 x real^1; continuity of   *)
(* the integrand y |-> f(y) g(y^-1 z) of a convolution.                      *)
let CR_CONV_GL2R_HAAR_IWASAWA_PASTECART = prove
 (`!mu:(real^2^2)measure_space.
     haar_measure (general_linear_group real_ring)
                  (general_linear_topology real_ring euclideanreal) mu
     ==> &0 < measure_value mu cbd_real_box_r /\
         !fq:real^2^2->complex.
           borel_measurable_map
             (general_linear_topology real_ring euclideanreal,euclidean) fq /\
           (!x. invertible x /\ det x < &0 ==> fq x = Cx(&0)) /\
           (!x t. invertible x
                  ==> fq(x ** ring_mat2 (cos t) (sin t) (--(sin t)) (cos t)) =
                      fq x) /\
           (\z:real^(2,1)finite_sum.
               fq(ring_mat2 (exp((fstcart z)$1))
                            (exp((fstcart z)$1) * drop(sndcart z)) (&0)
                            (exp((fstcart z)$2))))
           absolutely_integrable_on (:real^(2,1)finite_sum)
           ==> measure_integral mu fq =
               Cx(measure_value mu cbd_real_box_r) *
               integral (:real^(2,1)finite_sum)
                 (\z. fq(ring_mat2 (exp((fstcart z)$1))
                                   (exp((fstcart z)$1) * drop(sndcart z)) (&0)
                                   (exp((fstcart z)$2))))`,
  GEN_TAC THEN
  DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP CR_CONV_GL2R_HAAR_IWASAWA_EXP) THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `fq:real^2^2->complex` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `fq:real^2^2->complex`) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPEC
   `\q:real^3. (fq:real^2^2->complex)
                 (ring_mat2 (exp(q$1)) (exp(q$1) * q$3) (&0) (exp(q$2)))`
   CR_CONV_REAL3_PASTECART) THEN
  REWRITE_TAC[VECTOR_3] THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC SUBST1_TAC) THEN ASM_REWRITE_TAC[]);;

let CR_CONV_INTEGRAND_CONTINUOUS_R = prove
 (`!(f:real^2^2->complex) (g:real^2^2->complex) (z:real^2^2).
     smooth_compact_gl2r f /\ smooth_compact_gl2r g
     ==> continuous_map
           (general_linear_topology real_ring euclideanreal,euclidean)
           (\y. f y * g(matrix_inv y ** z))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL THEN
  CONJ_TAC THENL [ASM_MESON_TAC[CR_CONV_GL2R_SUPPORT]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
  EXISTS_TAC
   `(\x:real^4. (g:real^2^2->complex)(ring_mat2 (x$1) (x$2) (x$3) (x$4))) o
    (\y:real^2^2. vector[(matrix_inv y ** (z:real^2^2))$1$1;
                         (matrix_inv y ** z)$1$2;
                         (matrix_inv y ** z)$2$1;
                         (matrix_inv y ** z)$2$2]:real^4)` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[o_THM; VECTOR_4; GSYM RING_MAT2_EXPAND]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
  EXISTS_TAC `euclidean:(real^4)topology` THEN CONJ_TAC THENL
   [REWRITE_TAC[CONTINUOUS_MAP_COMPONENTWISE_REAL; DIMINDEX_4; FORALL_4;
                VECTOR_4] THEN
    SIMP_TAC[matrix_mul; LAMBDA_BETA; DIMINDEX_2; ARITH; SUM_2] THEN
    REPEAT CONJ_TAC THEN MATCH_MP_TAC CONTINUOUS_MAP_REAL_ADD THEN
    CONJ_TAC THEN MATCH_MP_TAC CONTINUOUS_MAP_REAL_MUL THEN
    SIMP_TAC[CONTINUOUS_MAP_REAL_CONST; CR_CONV_GL2R_ENTRY_CONTINUOUS; ARITH];
    REWRITE_TAC[CONTINUOUS_MAP_EUCLIDEAN_EUCLIDEAN] THEN
    ASM_SIMP_TAC[CR_CONV_GL2R_UNIV_CONTINUOUS]]);;

(* The two functions of the Fubini computation are continuous with bounded   *)
(* support.                                                                  *)
let CR_CONV_SLICE_A_R = prove
 (`!f:real^2^2->complex.
     smooth_compact_gl2r f
     ==> (\z:real^(2,1)finite_sum.
            f(ring_mat2 (exp((fstcart z)$1))
                        (exp((fstcart z)$1) * drop(sndcart z)) (&0)
                        (exp((fstcart z)$2))))
         continuous_on (:real^(2,1)finite_sum) /\
         bounded {z:real^(2,1)finite_sum |
                  ~(f(ring_mat2 (exp((fstcart z)$1))
                                (exp((fstcart z)$1) * drop(sndcart z)) (&0)
                                (exp((fstcart z)$2))) = Cx(&0))}`,
  GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`\z:real^(2,1)finite_sum.
          vector[exp((fstcart z)$1); exp((fstcart z)$1) * drop(sndcart z);
                 &0; exp((fstcart z)$2)]:real^4`;
      `\x:real^4. (f:real^2^2->complex)(ring_mat2 (x$1) (x$2) (x$3) (x$4))`]
     CONTINUOUS_ON_COMPOSE_UNIV) THEN
    REWRITE_TAC[VECTOR_4] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [REWRITE_TAC[GSYM CONTINUOUS_MAP_EUCLIDEAN_EUCLIDEAN;
                  CONTINUOUS_MAP_COMPONENTWISE_REAL; DIMINDEX_4; FORALL_4;
                  VECTOR_4; drop] THEN
      CR_CONV_CONT_TAC;
      ASM_SIMP_TAC[CR_CONV_GL2R_UNIV_CONTINUOUS]];
    ALL_TAC] THEN
  FIRST_ASSUM(X_CHOOSE_THEN `M:real` STRIP_ASSUME_TAC o
    MATCH_MP CR_CONV_GL2R_ENTRY_BOUNDS) THEN
  REWRITE_TAC[BOUNDED_POS; IN_ELIM_THM] THEN
  EXISTS_TAC
   `&2 * (abs(log(M / &1)) + abs(log(M * &1))) + M * M + &1` THEN
  CONJ_TAC THENL
   [MP_TAC(SPEC `M:real` REAL_LE_SQUARE) THEN REAL_ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `z:real^(2,1)finite_sum` THEN
  DISCH_THEN(fun th -> FIRST_X_ASSUM(MP_TAC o C MATCH_MP th)) THEN
  SIMP_TAC[CR_CONV_TRIANGULAR_INV; REAL_EXP_NZ; RING_MAT2_COMPONENT] THEN
  REWRITE_TAC[REAL_ABS_EXP; REAL_ABS_INV; REAL_ABS_MUL] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`&1`; `M:real`;
                 `(fstcart(z:real^(2,1)finite_sum):real^2)$1`]
    CR_CONV_EXP_BOUND) THEN
  MP_TAC(ISPECL [`&1`; `M:real`;
                 `(fstcart(z:real^(2,1)finite_sum):real^2)$2`]
    CR_CONV_EXP_BOUND) THEN
  ASM_REWRITE_TAC[REAL_MUL_LID; REAL_LT_01] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `abs(drop(sndcart(z:real^(2,1)finite_sum))) <= M * M`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `abs(drop(sndcart(z:real^(2,1)finite_sum))) =
      inv(exp((fstcart z:real^2)$1)) *
      (exp((fstcart z:real^2)$1) * abs(drop(sndcart z)))`
    SUBST1_TAC THENL
     [MP_TAC(SPEC `(fstcart(z:real^(2,1)finite_sum):real^2)$1`
        REAL_EXP_NZ) THEN CONV_TAC REAL_FIELD;
      ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_LE_INV_EQ] THEN
    ASM_SIMP_TAC[REAL_LE_MUL; REAL_EXP_POS_LE; REAL_ABS_POS];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`fstcart(z:real^(2,1)finite_sum):real^2`;
                 `sndcart(z:real^(2,1)finite_sum):real^1`]
    NORM_PASTECART_LE) THEN
  REWRITE_TAC[PASTECART_FST_SND] THEN
  MP_TAC(ISPEC `fstcart(z:real^(2,1)finite_sum):real^2` NORM_LE_L1) THEN
  REWRITE_TAC[DIMINDEX_2; SUM_2; NORM_1] THEN ASM_REAL_ARITH_TAC);;

let CR_CONV_SLICE_B_R = prove
 (`!(g:real^2^2->complex) a1 a2.
     smooth_compact_gl2r g /\ &0 < a1 /\ &0 < a2
     ==> (\z:real^(2,1)finite_sum.
            g(ring_mat2 (a1 * exp(--((fstcart z)$1))) (drop(sndcart z)) (&0)
                        (a2 * exp(--((fstcart z)$2)))))
         continuous_on (:real^(2,1)finite_sum) /\
         bounded {z:real^(2,1)finite_sum |
                  ~(g(ring_mat2 (a1 * exp(--((fstcart z)$1)))
                                (drop(sndcart z)) (&0)
                                (a2 * exp(--((fstcart z)$2)))) = Cx(&0))}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`\z:real^(2,1)finite_sum.
          vector[a1 * exp(--((fstcart z)$1)); drop(sndcart z);
                 &0; a2 * exp(--((fstcart z)$2))]:real^4`;
      `\x:real^4. (g:real^2^2->complex)(ring_mat2 (x$1) (x$2) (x$3) (x$4))`]
     CONTINUOUS_ON_COMPOSE_UNIV) THEN
    REWRITE_TAC[VECTOR_4] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [REWRITE_TAC[GSYM CONTINUOUS_MAP_EUCLIDEAN_EUCLIDEAN;
                  CONTINUOUS_MAP_COMPONENTWISE_REAL; DIMINDEX_4; FORALL_4;
                  VECTOR_4; drop] THEN
      CR_CONV_CONT_TAC;
      ASM_SIMP_TAC[CR_CONV_GL2R_UNIV_CONTINUOUS]];
    ALL_TAC] THEN
  FIRST_ASSUM(X_CHOOSE_THEN `M:real` STRIP_ASSUME_TAC o
    MATCH_MP CR_CONV_GL2R_ENTRY_BOUNDS) THEN
  REWRITE_TAC[BOUNDED_POS; IN_ELIM_THM] THEN
  EXISTS_TAC
   `(abs(log(M / a1)) + abs(log(M * a1))) +
    (abs(log(M / a2)) + abs(log(M * a2))) + M + &1` THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `z:real^(2,1)finite_sum` THEN
  DISCH_THEN(fun th -> FIRST_X_ASSUM(MP_TAC o C MATCH_MP th)) THEN
  ASM_SIMP_TAC[CR_CONV_TRIANGULAR_INV; REAL_EXP_NZ; RING_MAT2_COMPONENT;
               REAL_ENTIRE; REAL_LT_IMP_NZ] THEN
  REWRITE_TAC[REAL_ABS_EXP; REAL_ABS_INV; REAL_ABS_MUL] THEN
  ASM_SIMP_TAC[REAL_ARITH `&0 < a ==> abs a = a`] THEN
  REWRITE_TAC[GSYM REAL_INV_MUL] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`a1:real`; `M:real`;
                 `--((fstcart(z:real^(2,1)finite_sum):real^2)$1)`]
    CR_CONV_EXP_BOUND) THEN
  MP_TAC(ISPECL [`a2:real`; `M:real`;
                 `--((fstcart(z:real^(2,1)finite_sum):real^2)$2)`]
    CR_CONV_EXP_BOUND) THEN
  ASM_REWRITE_TAC[REAL_ABS_NEG] THEN REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL [`fstcart(z:real^(2,1)finite_sum):real^2`;
                 `sndcart(z:real^(2,1)finite_sum):real^1`]
    NORM_PASTECART_LE) THEN
  REWRITE_TAC[PASTECART_FST_SND] THEN
  MP_TAC(ISPEC `fstcart(z:real^(2,1)finite_sum):real^2` NORM_LE_L1) THEN
  REWRITE_TAC[DIMINDEX_2; SUM_2; NORM_1] THEN ASM_REAL_ARITH_TAC);;

(* (K3) on GL2(R), with the integrability that the later sections need.      *)
let CR_CONV_SPLIT_CONVOLUTION_INTEGRAL = prove
 (`!(mu:(real^2^2)measure_space) (m:num) (f:real^2^2->complex)
    (g:real^2^2->complex) a1 a2.
     haar_measure (general_linear_group real_ring)
                  (general_linear_topology real_ring euclideanreal) mu /\
     smooth_compact_gl2r f /\ so2_bi_weight m f /\
     (!x:real^2^2. det x <= &0 ==> f x = Cx(&0)) /\
     smooth_compact_gl2r g /\ so2_bi_weight m g /\
     (!x:real^2^2. det x <= &0 ==> g x = Cx(&0)) /\
     &0 < a1 /\ &0 < a2
     ==> (\b:real^2. Cx(inv(b$1 * b$2)) * split_transform f (b$1) (b$2) *
                     split_transform g (a1 / b$1) (a2 / b$2))
         absolutely_integrable_on {b | &0 < b$1 /\ &0 < b$2} /\
         ((\u:real^1. cbd_real_gl2r_conv mu f g
                        (ring_mat2 a1 (drop u) (&0) a2))
          has_integral
          (Cx(measure_value mu cbd_real_box_r) *
           integral {b:real^2 | &0 < b$1 /\ &0 < b$2}
             (\b. Cx(inv(b$1 * b$2)) * split_transform f (b$1) (b$2) *
                  split_transform g (a1 / b$1) (a2 / b$2)))) (:real^1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  STRIP_ASSUME_TAC(MATCH_MP CR_CONV_WEIGHT_SIDES
    (ASSUME `so2_bi_weight m (f:real^2^2->complex)`)) THEN
  STRIP_ASSUME_TAC(MATCH_MP CR_CONV_WEIGHT_SIDES
    (ASSUME `so2_bi_weight m (g:real^2^2->complex)`)) THEN
  SUBGOAL_THEN
   `(!b1 b2. &0 < b1 /\ &0 < b2
             ==> split_transform (f:real^2^2->complex) b1 b2 =
                 integral (:real^1) (\u. f(ring_mat2 b1 (drop u) (&0) b2))) /\
    (!b1 b2. &0 < b1 /\ &0 < b2
             ==> split_transform (g:real^2^2->complex) b1 b2 =
                 integral (:real^1) (\u. g(ring_mat2 b1 (drop u) (&0) b2)))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC SPLIT_TRANSFORM_SO2_CONJ_INVARIANT THEN
    ASM_SIMP_TAC[REAL_ENTIRE; REAL_LT_IMP_NZ] THEN
    ASM_SMT_TAC[SO2_BI_WEIGHT_CONJ_INVARIANT];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\z:real^(2,1)finite_sum.
        (f:real^2^2->complex)
          (ring_mat2 (exp((fstcart z)$1))
                     (exp((fstcart z)$1) * drop(sndcart z)) (&0)
                     (exp((fstcart z)$2)))`;
    `\z:real^(2,1)finite_sum.
        (g:real^2^2->complex)
          (ring_mat2 (a1 * exp(--((fstcart z)$1))) (drop(sndcart z)) (&0)
                     (a2 * exp(--((fstcart z)$2))))`;
    `\q:real^2. exp(--(q$1))`; `\q:real^2. --(a2 * exp(--(q$2)))`]
   CR_CONV_FUBINI_CORE) THEN
  REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART; DIMINDEX_1; REAL_POW_1;
              REAL_EXP_POS_LT; DROP_ADD; DROP_CMUL] THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[CR_CONV_SLICE_A_R; CR_CONV_SLICE_B_R] THEN
    REWRITE_TAC[GSYM CONTINUOUS_MAP_EUCLIDEAN_EUCLIDEAN;
                CONTINUOUS_MAP_COMPONENTWISE_REAL; DIMINDEX_1; FORALL_1;
                GSYM drop; LIFT_DROP] THEN
    CR_CONV_CONT_TAC;
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "c1") (CONJUNCTS_THEN2
   (LABEL_TAC "c2") (CONJUNCTS_THEN2 (LABEL_TAC "c3") (LABEL_TAC "c4")))) THEN
  SUBGOAL_THEN
   `!u:real^1.
      cbd_real_gl2r_conv mu f g (ring_mat2 a1 (drop u) (&0) a2) =
      Cx(measure_value mu cbd_real_box_r) *
      integral (:real^(2,1)finite_sum)
        (\z. (f:real^2^2->complex)
               (ring_mat2 (exp((fstcart z)$1))
                          (exp((fstcart z)$1) * drop(sndcart z)) (&0)
                          (exp((fstcart z)$2))) *
             g(ring_mat2 (a1 * exp(--((fstcart z)$1)))
                         (exp(--((fstcart z)$1)) * drop u +
                          --(a2 * exp(--((fstcart z)$2))) * drop(sndcart z))
                         (&0) (a2 * exp(--((fstcart z)$2)))))`
  (LABEL_TAC "s1") THENL
   [X_GEN_TAC `u:real^1` THEN REWRITE_TAC[cbd_real_gl2r_conv] THEN
    FIRST_ASSUM(MP_TAC o SPEC
     `\y:real^2^2. (f:real^2^2->complex) y *
                   g(matrix_inv y ** ring_mat2 a1 (drop(u:real^1)) (&0) a2)` o
     CONJUNCT2 o MATCH_MP CR_CONV_GL2R_HAAR_IWASAWA_PASTECART) THEN
    REWRITE_TAC[CR_CONV_TRIANGULAR_INV_MUL] THEN
    DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_IMP_BOREL_MEASURABLE_MAP THEN
      MATCH_MP_TAC CR_CONV_INTEGRAND_CONTINUOUS_R THEN ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[REAL_LT_IMP_LE; COMPLEX_MUL_LZERO];
      MAP_EVERY X_GEN_TAC [`y:real^2^2`; `t:real`] THEN DISCH_TAC THEN
      ASM_SIMP_TAC[MATRIX_INV_MUL; CR_CONV_ROT] THEN
      REWRITE_TAC[GSYM MATRIX_MUL_ASSOC] THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `cexp(ii * Cx(&m * t)) * cexp(ii * Cx(&m * --t)) = Cx(&1)`
      MP_TAC THENL
       [REWRITE_TAC[GSYM CEXP_ADD; GSYM COMPLEX_ADD_LDISTRIB; GSYM CX_ADD;
                    REAL_ARITH `m * t + m * --t = &0`; COMPLEX_MUL_RZERO;
                    CEXP_0];
        CONV_TAC COMPLEX_RING];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!q:real^2.
      Cx(inv(exp(--(q$1)))) *
      integral (:real^1)
        (\x. (f:real^2^2->complex)
               (ring_mat2 (exp(q$1)) (exp(q$1) * drop x) (&0) (exp(q$2)))) *
      integral (:real^1)
        (\y. (g:real^2^2->complex)
               (ring_mat2 (a1 * exp(--(q$1))) (drop y) (&0)
                          (a2 * exp(--(q$2))))) =
      split_transform f (exp(q$1)) (exp(q$2)) *
      split_transform g (a1 / exp(q$1)) (a2 / exp(q$2))`
  (LABEL_TAC "s3") THENL
   [X_GEN_TAC `q:real^2` THEN
    ASM_SIMP_TAC[REAL_EXP_POS_LT; REAL_LT_DIV] THEN
    REWRITE_TAC[real_div; GSYM REAL_EXP_NEG; REAL_NEG_NEG] THEN
    SUBGOAL_THEN
     `integral (:real^1)
        (\x. (f:real^2^2->complex)
               (ring_mat2 (exp((q:real^2)$1)) (exp(q$1) * drop x) (&0)
                          (exp(q$2)))) =
      Cx(inv(exp(q$1))) *
      integral (:real^1)
        (\u. f(ring_mat2 (exp(q$1)) (drop u) (&0) (exp(q$2))))`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL
       [`\u:real^1. (f:real^2^2->complex)
                      (ring_mat2 (exp((q:real^2)$1)) (drop u) (&0)
                                 (exp(q$2)))`;
        `integral (:real^1)
           (\u:real^1. (f:real^2^2->complex)
                         (ring_mat2 (exp((q:real^2)$1)) (drop u) (&0)
                                    (exp(q$2))))`;
        `exp((q:real^2)$1)`; `vec 0:real^1`] HAS_INTEGRAL_AFFINITY_UNIV) THEN
      REWRITE_TAC[REAL_EXP_NZ; GSYM HAS_INTEGRAL_INTEGRAL; DIMINDEX_1;
                  REAL_POW_1; REAL_ABS_EXP; DROP_ADD; DROP_CMUL; DROP_VEC;
                  REAL_ADD_RID; COMPLEX_CMUL] THEN
      ANTS_TAC THENL
       [MP_TAC(ISPECL
         [`\x:real^4. (f:real^2^2->complex)
                        (ring_mat2 (x$1) (x$2) (x$3) (x$4))`;
          `exp((q:real^2)$1)`; `exp((q:real^2)$2)`]
         SLICE_INTEGRABLE_SMOOTH_COMPACT_4) THEN
        REWRITE_TAC[VECTOR_4] THEN DISCH_THEN MATCH_MP_TAC THEN
        ASM_SIMP_TAC[SMOOTH_COMPACT_GL2R_UNIV];
        DISCH_THEN(SUBST1_TAC o MATCH_MP INTEGRAL_UNIQUE) THEN REFL_TAC];
      ALL_TAC] THEN
    REWRITE_TAC[COMPLEX_MUL_ASSOC; GSYM CX_MUL] THEN
    SIMP_TAC[REAL_MUL_RINV; REAL_EXP_NZ; COMPLEX_MUL_LID];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\b:real^2. split_transform (f:real^2^2->complex) (b$1) (b$2) *
                split_transform (g:real^2^2->complex) (a1 / b$1) (a2 / b$2)`;
    `&1`] HAS_ABSOLUTE_INTEGRAL_QUADRANT_EXP) THEN
  REWRITE_TAC[REAL_LT_01; REAL_MUL_LID; VECTOR_2; REAL_POW_ONE; COMPLEX_CMUL;
              COMPLEX_MUL_LID] THEN
  ANTS_TAC THENL
   [USE_THEN "s3" (fun th ->
      USE_THEN "c3" (ACCEPT_TAC o REWRITE_RULE[th]));
    STRIP_TAC] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HAS_INTEGRAL_COMPLEX_LMUL THEN
  USE_THEN "s3" (fun th ->
    USE_THEN "c4" (SUBST1_TAC o SYM o REWRITE_RULE[th])) THEN
  REWRITE_TAC[GSYM HAS_INTEGRAL_INTEGRAL] THEN
  MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE THEN
  USE_THEN "c2" ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* J. The twisted constant term of a convolution on GL2(C) (K3).             *)
(* ------------------------------------------------------------------------- *)

(* Complex numbers from their components; the entries of a product; y^-1 z   *)
(* for the Iwasawa element y and the triangular element z.                   *)
let CR_CONV_COMPLEX_COMPONENTS = prove
 (`(!v:complex. complex(v$1,v$2) = v) /\
   (!c (v:complex). complex(c * v$1,c * v$2) = Cx c * v)`,
  REWRITE_TAC[COMPLEX_EQ; RE; IM; RE_MUL_CX; IM_MUL_CX] THEN
  REWRITE_TAC[RE_DEF; IM_DEF]);;

let CR_CONV_MATRIX_MUL_ENTRIES = prove
 (`!(x:complex^2^2) (z:complex^2^2).
     ring_matrix_mul complex_ring x z =
     ring_mat2 (x$1$1 * z$1$1 + x$1$2 * z$2$1)
               (x$1$1 * z$1$2 + x$1$2 * z$2$2)
               (x$2$1 * z$1$1 + x$2$2 * z$2$1)
               (x$2$1 * z$1$2 + x$2$2 * z$2$2)`,
  REWRITE_TAC[FORALL_RING_MAT2; COMPLEX_RING_MATRIX_MUL_MAT2;
              RING_MAT2_COMPONENT]);;

let CR_CONV_CHART_INV_MUL = prove
 (`!q1 q2 (v:complex) s1 (w:complex) s2.
     ring_matrix_mul complex_ring
       (ring_matrix_inv complex_ring
          (ring_mat2 (Cx(exp q1)) (Cx(exp q1) * v) (Cx(&0)) (Cx(exp q2))))
       (ring_mat2 (Cx s1) w (Cx(&0)) (Cx s2)) =
     ring_mat2 (Cx(s1 * exp(--q1)))
               (exp(--q1) % w + --(s2 * exp(--q2)) % v)
               (Cx(&0)) (Cx(s2 * exp(--q2)))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[COMPLEX_RING_MATRIX_INV_MAT2; COMPLEX_RING_MATRIX_MUL_MAT2;
              RING_MAT2_EQ; COMPLEX_CMUL; REAL_EXP_NEG; CX_MUL; CX_NEG;
              CX_INV] THEN
  MP_TAC(SPEC `q1:real` REAL_EXP_NZ) THEN
  MP_TAC(SPEC `q2:real` REAL_EXP_NZ) THEN
  REWRITE_TAC[GSYM CX_INJ] THEN CONV_TAC COMPLEX_FIELD);;

(* Integrals over real^4 as integrals over real^2 x real^2.                  *)
let CR_CONV_REAL4_PASTECART = prove
 (`!h:real^4->real^P.
     (h absolutely_integrable_on (:real^4) <=>
      (\z:real^(2,2)finite_sum.
          h(vector[(fstcart z)$1; (fstcart z)$2;
                   (sndcart z)$1; (sndcart z)$2]))
      absolutely_integrable_on (:real^(2,2)finite_sum)) /\
     integral (:real^4) h =
     integral (:real^(2,2)finite_sum)
       (\z. h(vector[(fstcart z)$1; (fstcart z)$2;
                     (sndcart z)$1; (sndcart z)$2]))`,
  GEN_TAC THEN
  SUBGOAL_THEN
   `!z:real^(2,2)finite_sum.
      (lambda i. z$I i):real^4 =
      vector[(fstcart z)$1; (fstcart z)$2; (sndcart z)$1; (sndcart z)$2]`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`fstcart(z:real^(2,2)finite_sum):real^2`;
                   `sndcart(z:real^(2,2)finite_sum):real^2`]
      REAL4_TWIZZLE_PASTECART) THEN
    REWRITE_TAC[PASTECART_FST_SND];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real^4->real^P`; `(:real^(2,2)finite_sum)`;
                 `I:num->num`] ABSOLUTELY_INTEGRABLE_TWIZZLE_EQ) THEN
  MP_TAC(ISPECL [`h:real^4->real^P`; `(:real^(2,2)finite_sum)`;
                 `I:num->num`] INTEGRAL_TWIZZLE_EQ) THEN
  ASM_REWRITE_TAC[PERMUTES_I; DIMINDEX_FINITE_SUM_2_2;
                  REAL4_TWIZZLE_IMAGE_UNIV] THEN
  SIMP_TAC[]);;

(* CR_GL2C_HAAR_IWASAWA_EXP of cbd_real_iwasawa.ml for complex valued        *)
(* functions, as an integral over real^2 x C.                                *)
let CR_CONV_GL2C_HAAR_IWASAWA_PASTECART = prove
 (`!mu:(complex^2^2)measure_space.
     haar_measure (general_linear_group complex_ring)
                  (general_linear_topology complex_ring euclidean) mu
     ==> !fq:complex^2^2->complex.
           borel_measurable_map
             (general_linear_topology complex_ring euclidean,euclidean) fq /\
           (!x k. x IN group_carrier(general_linear_group complex_ring) /\
                  complex_row_isometry k
                  ==> fq(ring_matrix_mul complex_ring x k) = fq x) /\
           (\z:real^(2,2)finite_sum.
               fq(ring_mat2 (Cx(exp((fstcart z)$1)))
                            (Cx(exp((fstcart z)$1)) * sndcart z) (Cx(&0))
                            (Cx(exp((fstcart z)$2)))))
           absolutely_integrable_on (:real^(2,2)finite_sum)
           ==> measure_integral mu fq =
               Cx(measure_value mu cbd_real_box_c) *
               integral (:real^(2,2)finite_sum)
                 (\z. fq(ring_mat2 (Cx(exp((fstcart z)$1)))
                                   (Cx(exp((fstcart z)$1)) * sndcart z)
                                   (Cx(&0)) (Cx(exp((fstcart z)$2)))))`,
  GEN_TAC THEN DISCH_TAC THEN X_GEN_TAC `fq:complex^2^2->complex` THEN
  STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `fq:complex^2^2->complex` o CONJUNCT2 o
    MATCH_MP (INST_TYPE [`:2`,`:N`] CR_GL2C_HAAR_IWASAWA_EXP)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  MP_TAC(ISPEC
   `\q:real^4. (fq:complex^2^2->complex)(cbd_real_iwasawa_chart q)`
   CR_CONV_REAL4_PASTECART) THEN
  REWRITE_TAC[cbd_real_iwasawa_chart; VECTOR_4;
              CR_CONV_COMPLEX_COMPONENTS] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[MEASURE_INTEGRAL_LEBESGUE; MEASURE_INTEGRABLE_LEBESGUE;
               COMPLEX_CMUL]);;

(* Continuity of the integrand y |-> ph(y) ps(y^-1 z) of a convolution.      *)
let CR_CONV_INTEGRAND_CONTINUOUS_C = prove
 (`!(ph:complex^2^2->complex) (ps:complex^2^2->complex) (z:complex^2^2).
     smooth_compact_gl2c ph /\ smooth_compact_gl2c ps
     ==> continuous_map
           (general_linear_topology complex_ring euclidean,euclidean)
           (\y. ph y *
                ps(ring_matrix_mul complex_ring
                     (ring_matrix_inv complex_ring y) z))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL THEN
  CONJ_TAC THENL [ASM_MESON_TAC[CR_CONV_GL2C_SUPPORT]; ALL_TAC] THEN
  REWRITE_TAC[CR_CONV_MATRIX_MUL_ENTRIES] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
  EXISTS_TAC
   `(\x:real^8. (ps:complex^2^2->complex)
                  (ring_mat2 (complex(x$1,x$2)) (complex(x$3,x$4))
                             (complex(x$5,x$6)) (complex(x$7,x$8)))) o
    (\y:complex^2^2.
       vector[Re((ring_matrix_inv complex_ring y)$1$1 * (z:complex^2^2)$1$1 +
                 (ring_matrix_inv complex_ring y)$1$2 * z$2$1);
              Im((ring_matrix_inv complex_ring y)$1$1 * z$1$1 +
                 (ring_matrix_inv complex_ring y)$1$2 * z$2$1);
              Re((ring_matrix_inv complex_ring y)$1$1 * z$1$2 +
                 (ring_matrix_inv complex_ring y)$1$2 * z$2$2);
              Im((ring_matrix_inv complex_ring y)$1$1 * z$1$2 +
                 (ring_matrix_inv complex_ring y)$1$2 * z$2$2);
              Re((ring_matrix_inv complex_ring y)$2$1 * z$1$1 +
                 (ring_matrix_inv complex_ring y)$2$2 * z$2$1);
              Im((ring_matrix_inv complex_ring y)$2$1 * z$1$1 +
                 (ring_matrix_inv complex_ring y)$2$2 * z$2$1);
              Re((ring_matrix_inv complex_ring y)$2$1 * z$1$2 +
                 (ring_matrix_inv complex_ring y)$2$2 * z$2$2);
              Im((ring_matrix_inv complex_ring y)$2$1 * z$1$2 +
                 (ring_matrix_inv complex_ring y)$2$2 * z$2$2)]:real^8)` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[o_THM; VECTOR_8_LOCAL; COMPLEX]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
  EXISTS_TAC `euclidean:(real^8)topology` THEN CONJ_TAC THENL
   [REWRITE_TAC[CONTINUOUS_MAP_COMPONENTWISE_REAL; DIMINDEX_8_LOCAL;
                FORALL_8_LOCAL; VECTOR_8_LOCAL] THEN
    REWRITE_TAC[RE_DEF; IM_DEF] THEN REPEAT CONJ_TAC THEN
    MATCH_MP_TAC CONTINUOUS_MAP_EUCLIDEAN_COMPONENT THEN
    MATCH_MP_TAC CONTINUOUS_MAP_VECTOR_ADD THEN CONJ_TAC THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL THEN
    SIMP_TAC[CONTINUOUS_MAP_VECTOR_CONST; CR_CONV_GL2C_INV_ENTRY_CONTINUOUS;
             ARITH];
    REWRITE_TAC[CONTINUOUS_MAP_EUCLIDEAN_EUCLIDEAN] THEN
    ASM_SIMP_TAC[CR_CONV_GL2C_UNIV_CONTINUOUS]]);;

(* The two functions of the Fubini computation are continuous with bounded   *)
(* support.                                                                  *)
let CR_CONV_SLICE_A_C = prove
 (`!ph:complex^2^2->complex.
     smooth_compact_gl2c ph
     ==> (\z:real^(2,2)finite_sum.
            ph(ring_mat2 (Cx(exp((fstcart z)$1)))
                         (Cx(exp((fstcart z)$1)) * sndcart z) (Cx(&0))
                         (Cx(exp((fstcart z)$2)))))
         continuous_on (:real^(2,2)finite_sum) /\
         bounded {z:real^(2,2)finite_sum |
                  ~(ph(ring_mat2 (Cx(exp((fstcart z)$1)))
                                 (Cx(exp((fstcart z)$1)) * sndcart z)
                                 (Cx(&0)) (Cx(exp((fstcart z)$2)))) =
                    Cx(&0))}`,
  GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`\z:real^(2,2)finite_sum.
          vector[exp((fstcart z)$1); &0;
                 exp((fstcart z)$1) * (sndcart z)$1;
                 exp((fstcart z)$1) * (sndcart z)$2;
                 &0; &0; exp((fstcart z)$2); &0]:real^8`;
      `\x:real^8. (ph:complex^2^2->complex)
                    (ring_mat2 (complex(x$1,x$2)) (complex(x$3,x$4))
                               (complex(x$5,x$6)) (complex(x$7,x$8)))`]
     CONTINUOUS_ON_COMPOSE_UNIV) THEN
    REWRITE_TAC[VECTOR_8_LOCAL; GSYM CX_DEF; CR_CONV_COMPLEX_COMPONENTS] THEN
    DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [REWRITE_TAC[GSYM CONTINUOUS_MAP_EUCLIDEAN_EUCLIDEAN;
                  CONTINUOUS_MAP_COMPONENTWISE_REAL; DIMINDEX_8_LOCAL;
                  FORALL_8_LOCAL; VECTOR_8_LOCAL] THEN
      CR_CONV_CONT_TAC;
      ASM_SIMP_TAC[CR_CONV_GL2C_UNIV_CONTINUOUS]];
    ALL_TAC] THEN
  FIRST_ASSUM(X_CHOOSE_THEN `K:complex^2^2->bool` STRIP_ASSUME_TAC o
    CONJUNCT2 o MATCH_MP CR_CONV_GL2C_SUPPORT) THEN
  MP_TAC(ISPECL
   [`general_linear_topology complex_ring euclidean:(complex^2^2)topology`;
    `euclidean:(real^4)topology`; `cbd_real_iwasawa_coords`;
    `K:complex^2^2->bool`] IMAGE_COMPACT_IN) THEN
  ASM_REWRITE_TAC[CR_CONTINUOUS_MAP_IWASAWA_COORDS; COMPACT_IN_EUCLIDEAN] THEN
  DISCH_THEN(MP_TAC o MATCH_MP COMPACT_IMP_BOUNDED) THEN
  REWRITE_TAC[BOUNDED_POS; FORALL_IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `Bc:real` STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN EXISTS_TAC `&4 * Bc` THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `z:real^(2,2)finite_sum` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
   `cbd_real_iwasawa_chart
      (vector[(fstcart(z:real^(2,2)finite_sum):real^2)$1; (fstcart z)$2;
              (sndcart z:real^2)$1; (sndcart z)$2])` o
   check (is_imp o snd o dest_forall o concl)) THEN
  REWRITE_TAC[CR_IWASAWA_COORDS_CHART] THEN ANTS_TAC THENL
   [REWRITE_TAC[cbd_real_iwasawa_chart; VECTOR_4;
                CR_CONV_COMPLEX_COMPONENTS] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  MAP_EVERY (fun i -> MP_TAC(ISPECL
    [`vector[(fstcart(z:real^(2,2)finite_sum):real^2)$1; (fstcart z)$2;
             (sndcart z:real^2)$1; (sndcart z)$2]:real^4`; i]
    COMPONENT_LE_NORM)) [`1`; `2`; `3`; `4`] THEN
  REWRITE_TAC[VECTOR_4] THEN
  MP_TAC(ISPECL [`fstcart(z:real^(2,2)finite_sum):real^2`;
                 `sndcart(z:real^(2,2)finite_sum):real^2`]
    NORM_PASTECART_LE) THEN
  REWRITE_TAC[PASTECART_FST_SND] THEN
  MP_TAC(ISPEC `fstcart(z:real^(2,2)finite_sum):real^2` NORM_LE_L1) THEN
  MP_TAC(ISPEC `sndcart(z:real^(2,2)finite_sum):real^2` NORM_LE_L1) THEN
  REWRITE_TAC[DIMINDEX_2; SUM_2] THEN REAL_ARITH_TAC);;

let CR_CONV_SLICE_B_C = prove
 (`!(ps:complex^2^2->complex) s1 s2.
     smooth_compact_gl2c ps /\ &0 < s1 /\ &0 < s2
     ==> (\z:real^(2,2)finite_sum.
            ps(ring_mat2 (Cx(s1 * exp(--((fstcart z)$1)))) (sndcart z)
                         (Cx(&0)) (Cx(s2 * exp(--((fstcart z)$2))))))
         continuous_on (:real^(2,2)finite_sum) /\
         bounded {z:real^(2,2)finite_sum |
                  ~(ps(ring_mat2 (Cx(s1 * exp(--((fstcart z)$1))))
                                 (sndcart z) (Cx(&0))
                                 (Cx(s2 * exp(--((fstcart z)$2))))) =
                    Cx(&0))}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`\z:real^(2,2)finite_sum.
          vector[s1 * exp(--((fstcart z)$1)); &0;
                 (sndcart z)$1; (sndcart z)$2;
                 &0; &0; s2 * exp(--((fstcart z)$2)); &0]:real^8`;
      `\x:real^8. (ps:complex^2^2->complex)
                    (ring_mat2 (complex(x$1,x$2)) (complex(x$3,x$4))
                               (complex(x$5,x$6)) (complex(x$7,x$8)))`]
     CONTINUOUS_ON_COMPOSE_UNIV) THEN
    REWRITE_TAC[VECTOR_8_LOCAL; GSYM CX_DEF; CR_CONV_COMPLEX_COMPONENTS] THEN
    DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [REWRITE_TAC[GSYM CONTINUOUS_MAP_EUCLIDEAN_EUCLIDEAN;
                  CONTINUOUS_MAP_COMPONENTWISE_REAL; DIMINDEX_8_LOCAL;
                  FORALL_8_LOCAL; VECTOR_8_LOCAL] THEN
      CR_CONV_CONT_TAC;
      ASM_SIMP_TAC[CR_CONV_GL2C_UNIV_CONTINUOUS]];
    ALL_TAC] THEN
  FIRST_ASSUM(X_CHOOSE_THEN `K:complex^2^2->bool` STRIP_ASSUME_TAC o
    CONJUNCT2 o MATCH_MP CR_CONV_GL2C_SUPPORT) THEN
  MP_TAC(ISPECL
   [`general_linear_topology complex_ring euclidean:(complex^2^2)topology`;
    `euclidean:(real^4)topology`; `cbd_real_iwasawa_coords`;
    `K:complex^2^2->bool`] IMAGE_COMPACT_IN) THEN
  ASM_REWRITE_TAC[CR_CONTINUOUS_MAP_IWASAWA_COORDS; COMPACT_IN_EUCLIDEAN] THEN
  DISCH_THEN(MP_TAC o MATCH_MP COMPACT_IMP_BOUNDED) THEN
  REWRITE_TAC[BOUNDED_POS; FORALL_IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `Bc:real` (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "coords"))) THEN
  FIRST_ASSUM(X_CHOOSE_THEN `Be:real` (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "entries")) o MATCH_MP CR_COMPACT_ENTRY_BOUND) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  EXISTS_TAC `&2 * Bc + abs(log s1) + abs(log s2) + Be + &1` THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `z:real^(2,2)finite_sum` THEN DISCH_TAC THEN
  ABBREV_TAC
   `mm:complex^2^2 =
    ring_mat2 (Cx(s1 * exp(--((fstcart(z:real^(2,2)finite_sum):real^2)$1))))
              (sndcart z) (Cx(&0))
              (Cx(s2 * exp(--((fstcart z:real^2)$2))))` THEN
  SUBGOAL_THEN `(mm:complex^2^2) IN K` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `norm(sndcart(z:real^(2,2)finite_sum):real^2) <= Be`
  ASSUME_TAC THENL
   [REMOVE_THEN "entries" (MP_TAC o SPEC `mm:complex^2^2`) THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "mm" THEN
    SIMP_TAC[RING_MAT2_COMPONENT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. exp(log s1 - t) = s1 * exp(--t) /\ exp(log s2 - t) = s2 * exp(--t)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_EXP_SUB; EXP_LOG; real_div; REAL_EXP_NEG]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(mm:complex^2^2) =
    cbd_real_iwasawa_chart
      (vector[log s1 - (fstcart(z:real^(2,2)finite_sum):real^2)$1;
              log s2 - (fstcart z:real^2)$2;
              Re(sndcart z / Cx(s1 * exp(--((fstcart z:real^2)$1))));
              Im(sndcart z / Cx(s1 * exp(--((fstcart z:real^2)$1))))])`
  ASSUME_TAC THENL
   [EXPAND_TAC "mm" THEN
    REWRITE_TAC[cbd_real_iwasawa_chart; VECTOR_4; RING_MAT2_EQ; COMPLEX] THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(COMPLEX_FIELD `~(e = Cx(&0)) ==> y = e * y / e`) THEN
    REWRITE_TAC[CX_INJ; REAL_ENTIRE; REAL_EXP_NZ] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REMOVE_THEN "coords" (MP_TAC o SPEC `mm:complex^2^2`) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(SUBST1_TAC o check
   (fun th -> is_eq(concl th) &&
              lhand(concl th) = `mm:complex^2^2`)) THEN
  REWRITE_TAC[CR_IWASAWA_COORDS_CHART; CR_IWASAWA_CHART_IN_GL] THEN
  DISCH_THEN(fun th ->
    MP_TAC(MATCH_MP (REAL_ARITH `abs x <= n /\ n <= b ==> abs x <= b`)
      (CONJ (ISPECL [rand(lhand(concl th)); `1`] COMPONENT_LE_NORM)
            th)) THEN
    MP_TAC(MATCH_MP (REAL_ARITH `abs x <= n /\ n <= b ==> abs x <= b`)
      (CONJ (ISPECL [rand(lhand(concl th)); `2`] COMPONENT_LE_NORM)
            th))) THEN
  REWRITE_TAC[VECTOR_4] THEN
  MP_TAC(ISPECL [`fstcart(z:real^(2,2)finite_sum):real^2`;
                 `sndcart(z:real^(2,2)finite_sum):real^2`]
    NORM_PASTECART_LE) THEN
  REWRITE_TAC[PASTECART_FST_SND] THEN
  MP_TAC(ISPEC `fstcart(z:real^(2,2)finite_sum):real^2` NORM_LE_L1) THEN
  REWRITE_TAC[DIMINDEX_2; SUM_2] THEN ASM_REAL_ARITH_TAC);;

(* The slice v |-> ph [[e1,v],[0,e2]] is absolutely integrable.              *)
let CR_CONV_TWISTED_SLICE_INTEGRABLE = prove
 (`!(ph:complex^2^2->complex) e1 e2.
     smooth_compact_gl2c ph /\ &0 < e1 /\ &0 < e2
     ==> (\v:complex. ph(ring_mat2 (Cx e1) v (Cx(&0)) (Cx e2)))
         absolutely_integrable_on (:complex)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC
   `\z:real^(2,2)finite_sum.
      (ph:complex^2^2->complex)
        (ring_mat2 (Cx(e1 * exp(--((fstcart z)$1)))) (sndcart z) (Cx(&0))
                   (Cx(e2 * exp(--((fstcart z)$2)))))`
   ABSOLUTELY_INTEGRABLE_SLICES_CONTINUOUS_BOUNDED_SUPPORT) THEN
  REWRITE_TAC[COMPLEX_VEC_0] THEN ASM_SIMP_TAC[CR_CONV_SLICE_B_C] THEN
  DISCH_THEN(MP_TAC o SPEC `vec 0:real^2` o CONJUNCT1) THEN
  REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART; VEC_COMPONENT;
              REAL_NEG_0; REAL_EXP_0; REAL_MUL_RID]);;

(* The twisted split transform of a bi-U(2)-invariant function (with the     *)
(* statement CR_SU2_AVERAGE_U2).                                             *)
let CR_CONV_TWISTED_SPLIT_U2 = prove
 (`!(ph:complex^2^2->complex) a1 a2.
     cbd_real_u2_bi_invariant ph /\ &0 < a1 /\ &0 < a2
     ==> twisted_split_transform ph a1 a2 =
         integral (:complex)
           (\v. ph(ring_mat2 (Cx(sqrt a1)) v (Cx(&0)) (Cx(sqrt a2))))`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[twisted_split_transform] THEN
  ASM_SIMP_TAC[CR_SU2_AVERAGE_U2]);;

(* (K3) on GL2(C), with the integrability that the later sections need.      *)
let CR_CONV_TWISTED_SPLIT_CONVOLUTION_INTEGRAL = prove
 (`!(mu:(complex^2^2)measure_space) (ph:complex^2^2->complex)
    (ps:complex^2^2->complex) a1 a2.
     haar_measure (general_linear_group complex_ring)
                  (general_linear_topology complex_ring euclidean) mu /\
     smooth_compact_gl2c ph /\ cbd_real_u2_bi_invariant ph /\
     smooth_compact_gl2c ps /\ cbd_real_u2_bi_invariant ps /\
     &0 < a1 /\ &0 < a2
     ==> (\b:real^2. Cx(inv(b$1 * b$2)) *
                     twisted_split_transform ph (b$1) (b$2) *
                     twisted_split_transform ps (a1 / b$1) (a2 / b$2))
         absolutely_integrable_on {b | &0 < b$1 /\ &0 < b$2} /\
         twisted_split_transform (cbd_real_gl2c_conv mu ph ps) a1 a2 =
         Cx(measure_value mu cbd_real_box_c / &4) *
         integral {b:real^2 | &0 < b$1 /\ &0 < b$2}
           (\b. Cx(inv(b$1 * b$2)) *
                twisted_split_transform ph (b$1) (b$2) *
                twisted_split_transform ps (a1 / b$1) (a2 / b$2))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < sqrt a1 /\ &0 < sqrt a2` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[SQRT_POS_LT]; ALL_TAC] THEN
  SUBGOAL_THEN
   `twisted_split_transform (cbd_real_gl2c_conv mu ph ps) a1 a2 =
    integral (:complex)
      (\w. cbd_real_gl2c_conv mu ph ps
             (ring_mat2 (Cx(sqrt a1)) w (Cx(&0)) (Cx(sqrt a2))))`
  (LABEL_TAC "t0") THENL
   [MATCH_MP_TAC CR_CONV_TWISTED_SPLIT_U2 THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CR_CONV_U2_BI_INVARIANT_C THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\z:real^(2,2)finite_sum.
        (ph:complex^2^2->complex)
          (ring_mat2 (Cx(exp((fstcart z)$1)))
                     (Cx(exp((fstcart z)$1)) * sndcart z) (Cx(&0))
                     (Cx(exp((fstcart z)$2))))`;
    `\z:real^(2,2)finite_sum.
        (ps:complex^2^2->complex)
          (ring_mat2 (Cx(sqrt a1 * exp(--((fstcart z)$1)))) (sndcart z)
                     (Cx(&0)) (Cx(sqrt a2 * exp(--((fstcart z)$2)))))`;
    `\q:real^2. exp(--(q$1))`; `\q:real^2. --(sqrt a2 * exp(--(q$2)))`]
   CR_CONV_FUBINI_CORE) THEN
  REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART; DIMINDEX_2;
              REAL_EXP_POS_LT] THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[CR_CONV_SLICE_A_C; CR_CONV_SLICE_B_C] THEN
    REWRITE_TAC[GSYM CONTINUOUS_MAP_EUCLIDEAN_EUCLIDEAN;
                CONTINUOUS_MAP_COMPONENTWISE_REAL; DIMINDEX_1; FORALL_1;
                GSYM drop; LIFT_DROP] THEN
    CR_CONV_CONT_TAC;
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "c1") (CONJUNCTS_THEN2
   (LABEL_TAC "c2") (CONJUNCTS_THEN2 (LABEL_TAC "c3") (LABEL_TAC "c4")))) THEN
  SUBGOAL_THEN
   `!w:complex.
      cbd_real_gl2c_conv mu ph ps
        (ring_mat2 (Cx(sqrt a1)) w (Cx(&0)) (Cx(sqrt a2))) =
      Cx(measure_value mu cbd_real_box_c) *
      integral (:real^(2,2)finite_sum)
        (\z. (ph:complex^2^2->complex)
               (ring_mat2 (Cx(exp((fstcart z)$1)))
                          (Cx(exp((fstcart z)$1)) * sndcart z) (Cx(&0))
                          (Cx(exp((fstcart z)$2)))) *
             ps(ring_mat2 (Cx(sqrt a1 * exp(--((fstcart z)$1))))
                          (exp(--((fstcart z)$1)) % w +
                           --(sqrt a2 * exp(--((fstcart z)$2))) % sndcart z)
                          (Cx(&0)) (Cx(sqrt a2 * exp(--((fstcart z)$2))))))`
  (LABEL_TAC "s1") THENL
   [X_GEN_TAC `w:complex` THEN REWRITE_TAC[cbd_real_gl2c_conv] THEN
    FIRST_ASSUM(MP_TAC o SPEC
     `\y:complex^2^2. (ph:complex^2^2->complex) y *
         ps(ring_matrix_mul complex_ring (ring_matrix_inv complex_ring y)
              (ring_mat2 (Cx(sqrt a1)) (w:complex) (Cx(&0)) (Cx(sqrt a2))))` o
     MATCH_MP CR_CONV_GL2C_HAAR_IWASAWA_PASTECART) THEN
    REWRITE_TAC[CR_CONV_CHART_INV_MUL] THEN
    DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_IMP_BOREL_MEASURABLE_MAP THEN
      MATCH_MP_TAC CR_CONV_INTEGRAND_CONTINUOUS_C THEN ASM_REWRITE_TAC[];
      MAP_EVERY X_GEN_TAC [`y:complex^2^2`; `k:complex^2^2`] THEN
      STRIP_TAC THEN
      FIRST_ASSUM(ASSUME_TAC o
        MATCH_MP COMPLEX_ROW_ISOMETRY_IN_GENERAL_LINEAR_GROUP) THEN
      ASM_SIMP_TAC[CR_GL2C_INV_MUL] THEN
      REWRITE_TAC[GSYM COMPLEX_RING_MATRIX_MUL_ASSOC_2] THEN
      BINOP_TAC THENL
       [MP_TAC(SPECL
         [`ring_matrix_1 complex_ring:complex^2^2`; `k:complex^2^2`;
          `y:complex^2^2`]
         (REWRITE_RULE[cbd_real_u2_bi_invariant]
           (ASSUME `cbd_real_u2_bi_invariant
                      (ph:complex^2^2->complex)`))) THEN
        ASM_REWRITE_TAC[COMPLEX_ROW_ISOMETRY_1; CR_GL2C_MUL_LID];
        MP_TAC(SPECL
         [`ring_matrix_inv complex_ring (k:complex^2^2)`;
          `ring_matrix_1 complex_ring:complex^2^2`;
          `ring_matrix_mul complex_ring (ring_matrix_inv complex_ring y)
             (ring_mat2 (Cx(sqrt a1)) (w:complex) (Cx(&0)) (Cx(sqrt a2)))`]
         (REWRITE_RULE[cbd_real_u2_bi_invariant]
           (ASSUME `cbd_real_u2_bi_invariant
                      (ps:complex^2^2->complex)`))) THEN
        ASM_SIMP_TAC[COMPLEX_ROW_ISOMETRY_1; COMPLEX_ROW_ISOMETRY_INV;
                     CR_GL2C_MUL_LID]];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!q:real^2.
      Cx(inv(exp(--(q$1)) pow 2)) *
      integral (:complex)
        (\x. (ph:complex^2^2->complex)
               (ring_mat2 (Cx(exp(q$1))) (Cx(exp(q$1)) * x) (Cx(&0))
                          (Cx(exp(q$2))))) *
      integral (:complex)
        (\y. (ps:complex^2^2->complex)
               (ring_mat2 (Cx(sqrt a1 * exp(--(q$1)))) y (Cx(&0))
                          (Cx(sqrt a2 * exp(--(q$2)))))) =
      twisted_split_transform ph (exp(q$1) pow 2) (exp(q$2) pow 2) *
      twisted_split_transform ps (a1 / exp(q$1) pow 2) (a2 / exp(q$2) pow 2)`
  (LABEL_TAC "s3") THENL
   [X_GEN_TAC `q:real^2` THEN
    SUBGOAL_THEN
     `&0 < exp((q:real^2)$1) pow 2 /\ &0 < exp(q$2) pow 2 /\
      &0 < a1 / exp(q$1) pow 2 /\ &0 < a2 / exp(q$2) pow 2`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[REAL_LT_DIV; REAL_POW_LT; REAL_EXP_POS_LT]; ALL_TAC] THEN
    ASM_SIMP_TAC[CR_CONV_TWISTED_SPLIT_U2] THEN
    SUBGOAL_THEN
     `sqrt(exp((q:real^2)$1) pow 2) = exp(q$1) /\
      sqrt(exp(q$2) pow 2) = exp(q$2) /\
      sqrt(a1 / exp(q$1) pow 2) = sqrt a1 * exp(--(q$1)) /\
      sqrt(a2 / exp(q$2) pow 2) = sqrt a2 * exp(--(q$2))`
     (fun th -> REWRITE_TAC[th])
    THENL
     [REWRITE_TAC[SQRT_DIV] THEN
      SIMP_TAC[POW_2_SQRT; REAL_EXP_POS_LE] THEN
      REWRITE_TAC[real_div; REAL_EXP_NEG];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `integral (:complex)
        (\x. (ph:complex^2^2->complex)
               (ring_mat2 (Cx(exp((q:real^2)$1))) (Cx(exp(q$1)) * x) (Cx(&0))
                          (Cx(exp(q$2))))) =
      Cx(inv(exp(q$1) pow 2)) *
      integral (:complex)
        (\v. ph(ring_mat2 (Cx(exp(q$1))) v (Cx(&0)) (Cx(exp(q$2)))))`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL
       [`\v:complex. (ph:complex^2^2->complex)
                       (ring_mat2 (Cx(exp((q:real^2)$1))) v (Cx(&0))
                                  (Cx(exp(q$2))))`;
        `integral (:complex)
           (\v:complex. (ph:complex^2^2->complex)
                          (ring_mat2 (Cx(exp((q:real^2)$1))) v (Cx(&0))
                                     (Cx(exp(q$2)))))`;
        `exp((q:real^2)$1)`; `vec 0:complex`] HAS_INTEGRAL_AFFINITY_UNIV) THEN
      REWRITE_TAC[REAL_EXP_NZ; GSYM HAS_INTEGRAL_INTEGRAL; DIMINDEX_2;
                  REAL_ABS_EXP; VECTOR_ADD_RID; COMPLEX_CMUL] THEN
      ANTS_TAC THENL
       [MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE THEN
        MATCH_MP_TAC CR_CONV_TWISTED_SLICE_INTEGRABLE THEN
        ASM_REWRITE_TAC[REAL_EXP_POS_LT];
        DISCH_THEN(SUBST1_TAC o MATCH_MP INTEGRAL_UNIQUE) THEN REFL_TAC];
      ALL_TAC] THEN
    REWRITE_TAC[REAL_EXP_NEG; REAL_POW_INV; REAL_INV_INV; COMPLEX_MUL_ASSOC;
                GSYM CX_MUL] THEN
    SIMP_TAC[REAL_MUL_RINV; REAL_POW_EQ_0; REAL_EXP_NZ; COMPLEX_MUL_LID];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\b:real^2. twisted_split_transform (ph:complex^2^2->complex)
                  (b$1) (b$2) *
                twisted_split_transform (ps:complex^2^2->complex)
                  (a1 / b$1) (a2 / b$2)`;
    `&2`] HAS_ABSOLUTE_INTEGRAL_QUADRANT_EXP) THEN
  REWRITE_TAC[VECTOR_2; REAL_EXP_N; COMPLEX_CMUL] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [USE_THEN "s3" (fun th ->
      USE_THEN "c3" (ACCEPT_TAC o REWRITE_RULE[th]));
    STRIP_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[COMPLEX_MUL_ASSOC; GSYM CX_MUL;
              REAL_ARITH `m / &4 * &4 = m`] THEN
  MATCH_MP_TAC INTEGRAL_UNIQUE THEN
  MATCH_MP_TAC HAS_INTEGRAL_COMPLEX_LMUL THEN
  USE_THEN "s3" (fun th ->
    USE_THEN "c4" (SUBST1_TAC o SYM o REWRITE_RULE[th])) THEN
  REWRITE_TAC[GSYM HAS_INTEGRAL_INTEGRAL] THEN
  MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE THEN
  USE_THEN "c2" ACCEPT_TAC);;

(* The statement (K3) on GL2(C).                                             *)
let CR_TWISTED_SPLIT_CONVOLUTION = prove
 (`!(mu:(complex^2^2)measure_space) (ph:complex^2^2->complex)
    (ps:complex^2^2->complex).
     haar_measure (general_linear_group complex_ring)
                  (general_linear_topology complex_ring euclidean) mu /\
     smooth_compact_gl2c ph /\ cbd_real_u2_bi_invariant ph /\
     smooth_compact_gl2c ps /\ cbd_real_u2_bi_invariant ps
     ==> !a1 a2:real.
           &0 < a1 /\ &0 < a2
           ==> twisted_split_transform (cbd_real_gl2c_conv mu ph ps) a1 a2 =
               Cx(measure_value mu cbd_real_box_c / &4) *
               integral {b:real^2 | &0 < b$1 /\ &0 < b$2}
                 (\b. Cx(inv(b$1 * b$2)) *
                      twisted_split_transform ph (b$1) (b$2) *
                      twisted_split_transform ps (a1 / b$1) (a2 / b$2))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL
   [`mu:(complex^2^2)measure_space`; `ph:complex^2^2->complex`;
    `ps:complex^2^2->complex`; `a1:real`; `a2:real`]
   CR_CONV_TWISTED_SPLIT_CONVOLUTION_INTEGRAL) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* K. (H): a multiple of the map b_m is multiplicative; the cross terms.     *)
(* ------------------------------------------------------------------------- *)

(* The class and the constant term of a multiple of a convolution.           *)
let CR_CONV_SPLIT_CONVOLUTION_LMUL = prove
 (`!(mu:(real^2^2)measure_space) (m:num) (f:real^2^2->complex)
    (g:real^2^2->complex) (c:complex).
     haar_measure (general_linear_group real_ring)
                  (general_linear_topology real_ring euclideanreal) mu /\
     smooth_compact_gl2r f /\ so2_bi_weight m f /\
     (!x:real^2^2. det x <= &0 ==> f x = Cx(&0)) /\
     smooth_compact_gl2r g /\ so2_bi_weight m g /\
     (!x:real^2^2. det x <= &0 ==> g x = Cx(&0))
     ==> smooth_compact_gl2r (\x. c * cbd_real_gl2r_conv mu f g x) /\
         so2_bi_weight m (\x. c * cbd_real_gl2r_conv mu f g x) /\
         (!x:real^2^2. det x <= &0
                       ==> c * cbd_real_gl2r_conv mu f g x = Cx(&0)) /\
         (!a1 a2. &0 < a1 /\ &0 < a2
                  ==> split_transform
                        (\x. c * cbd_real_gl2r_conv mu f g x) a1 a2 =
                      c * Cx(measure_value mu cbd_real_box_r) *
                      integral {b:real^2 | &0 < b$1 /\ &0 < b$2}
                        (\b. Cx(inv(b$1 * b$2)) *
                             split_transform f (b$1) (b$2) *
                             split_transform g (a1 / b$1) (a2 / b$2)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL
   [`mu:(real^2^2)measure_space`; `m:num`; `f:real^2^2->complex`;
    `g:real^2^2->complex`] CR_CONV_CLASS_R) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `so2_bi_weight m (\x. (c:complex) * cbd_real_gl2r_conv mu f g x)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `so2_bi_weight m (cbd_real_gl2r_conv mu f g)` THEN
    REWRITE_TAC[so2_bi_weight] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    REPEAT GEN_TAC THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  ASM_SIMP_TAC[COMPLEX_MUL_RZERO] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`cbd_real_gl2r_conv mu f g`; `c:complex`]
      CR_ABEL_SMOOTH_COMPACT_CMUL) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a1:real`; `a2:real`] THEN STRIP_TAC THEN
  MP_TAC(SPECL
   [`mu:(real^2^2)measure_space`; `m:num`; `f:real^2^2->complex`;
    `g:real^2^2->complex`; `a1:real`; `a2:real`]
   CR_CONV_SPLIT_CONVOLUTION_INTEGRAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `c:complex` o
    MATCH_MP HAS_INTEGRAL_COMPLEX_LMUL o CONJUNCT2) THEN
  REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM o MATCH_MP INTEGRAL_UNIQUE) THEN
  MP_TAC(ISPECL
   [`\x:real^2^2. (c:complex) * cbd_real_gl2r_conv mu f g x`;
    `a1:real`; `a2:real`] SPLIT_TRANSFORM_SO2_CONJ_INVARIANT) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[REAL_ENTIRE; REAL_LT_IMP_NZ] THEN
  MATCH_MP_TAC SO2_BI_WEIGHT_CONJ_INVARIANT THEN EXISTS_TAC `m:num` THEN
  ASM_REWRITE_TAC[]);;

(* The statement (H).                                                        *)
let CR_BC_CONVOLUTION = prove
 (`!(muR:(real^2^2)measure_space) (muC:(complex^2^2)measure_space) (m:num)
    (ph:complex^2^2->complex) (ps:complex^2^2->complex).
     haar_measure (general_linear_group real_ring)
                  (general_linear_topology real_ring euclideanreal) muR /\
     haar_measure (general_linear_group complex_ring)
                  (general_linear_topology complex_ring euclidean) muC /\
     (m = 0 \/ m = 1) /\
     smooth_compact_gl2c ph /\ cbd_real_u2_bi_invariant ph /\
     smooth_compact_gl2c ps /\ cbd_real_u2_bi_invariant ps
     ==> cbd_real_bc m (cbd_real_gl2c_conv muC ph ps) =
         (\x. Cx(cbd_real_kappa muR muC) *
              cbd_real_gl2r_conv muR (cbd_real_bc m ph) (cbd_real_bc m ps) x)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN
   `su2_bi_invariant (ph:complex^2^2->complex) /\
    su2_bi_invariant (ps:complex^2^2->complex)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[CR_U2_IMP_SU2_BI_INVARIANT]; ALL_TAC] THEN
  MP_TAC(SPECL [`m:num`; `ph:complex^2^2->complex`] CR_BC_CLASS) THEN
  MP_TAC(SPECL [`m:num`; `ps:complex^2^2->complex`] CR_BC_CLASS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "sps")))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "sph")))) THEN
  MP_TAC(SPECL
   [`muC:(complex^2^2)measure_space`; `ph:complex^2^2->complex`;
    `ps:complex^2^2->complex`] CR_CONV_CLASS_C) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL
   [`muR:(real^2^2)measure_space`; `m:num`;
    `cbd_real_bc m (ph:complex^2^2->complex)`;
    `cbd_real_bc m (ps:complex^2^2->complex)`;
    `Cx(cbd_real_kappa muR muC)`] CR_CONV_SPLIT_CONVOLUTION_LMUL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "split")))) THEN
  MATCH_MP_TAC CR_BC_UNIQUE THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`a1:real`; `a2:real`] THEN STRIP_TAC THEN
  USE_THEN "split" (fun th -> ASM_SIMP_TAC[th]) THEN
  MP_TAC(SPECL
   [`muC:(complex^2^2)measure_space`; `ph:complex^2^2->complex`;
    `ps:complex^2^2->complex`; `a1:real`; `a2:real`]
   CR_CONV_TWISTED_SPLIT_CONVOLUTION_INTEGRAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
  SUBGOAL_THEN
   `integral {b:real^2 | &0 < b$1 /\ &0 < b$2}
      (\b. Cx(inv(b$1 * b$2)) *
           split_transform (cbd_real_bc m (ph:complex^2^2->complex))
             (b$1) (b$2) *
           split_transform (cbd_real_bc m (ps:complex^2^2->complex))
             (a1 / b$1) (a2 / b$2)) =
    Cx(&1 / &4) *
    integral {b:real^2 | &0 < b$1 /\ &0 < b$2}
      (\b. Cx(inv(b$1 * b$2)) *
           twisted_split_transform ph (b$1) (b$2) *
           twisted_split_transform ps (a1 / b$1) (a2 / b$2))`
  SUBST1_TAC THENL
   [TRANS_TAC EQ_TRANS
     `integral {b:real^2 | &0 < b$1 /\ &0 < b$2}
        (\b. Cx(&1 / &4) *
             Cx(inv(b$1 * b$2)) *
             twisted_split_transform (ph:complex^2^2->complex)
               (b$1) (b$2) *
             twisted_split_transform (ps:complex^2^2->complex)
               (a1 / b$1) (a2 / b$2))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC INTEGRAL_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC `b:real^2` THEN STRIP_TAC THEN
      ASM_SIMP_TAC[REAL_LT_DIV] THEN REWRITE_TAC[CX_DIV] THEN
      CONV_TAC COMPLEX_FIELD;
      MATCH_MP_TAC INTEGRAL_COMPLEX_LMUL THEN
      MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(Cx(measure_value muR cbd_real_box_r) = Cx(&0))` MP_TAC
  THENL
   [REWRITE_TAC[CX_INJ] THEN MATCH_MP_TAC REAL_LT_IMP_NZ THEN
    FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o
      MATCH_MP CR_CONV_GL2R_HAAR_IWASAWA_EXP);
    ALL_TAC] THEN
  REWRITE_TAC[cbd_real_kappa; CX_DIV; CX_MUL] THEN
  MATCH_ACCEPT_TAC(COMPLEX_FIELD
   `~(r = Cx(&0))
    ==> u / (Cx(&2) * r) * r * Cx(&1) / Cx(&4) * i =
        (u / Cx(&4) * i) / Cx(&2)`));;

(* The statement on the cross terms.                                         *)
let CR_BC_CONVOLUTION_CROSS = prove
 (`!(muR:(real^2^2)measure_space) (ph:complex^2^2->complex)
    (ps:complex^2^2->complex).
     haar_measure (general_linear_group real_ring)
                  (general_linear_topology real_ring euclideanreal) muR /\
     smooth_compact_gl2c ph /\ cbd_real_u2_bi_invariant ph /\
     smooth_compact_gl2c ps /\ cbd_real_u2_bi_invariant ps
     ==> cbd_real_gl2r_conv muR (cbd_real_bc 0 ph) (cbd_real_bc 1 ps) =
         (\z. Cx(&0)) /\
         cbd_real_gl2r_conv muR (cbd_real_bc 1 ph) (cbd_real_bc 0 ps) =
         (\z. Cx(&0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `su2_bi_invariant (ph:complex^2^2->complex) /\
    su2_bi_invariant (ps:complex^2^2->complex)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[CR_U2_IMP_SU2_BI_INVARIANT]; ALL_TAC] THEN
  CONJ_TAC THEN MATCH_MP_TAC CR_CONV_WEIGHTS_ZERO THENL
   [MAP_EVERY EXISTS_TAC [`0`; `1`]; MAP_EVERY EXISTS_TAC [`1`; `0`]] THEN
  ASM_SIMP_TAC[CR_BC_CLASS; ARITH_EQ]);;

the_interface := cbd_real_conv_saved_interface;;
