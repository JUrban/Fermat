(* ========================================================================= *)
(* Matching at the place C over R for GL2: the elliptic clause               *)
(* (Langlands-Tunnell).                                                      *)
(*                                                                           *)
(* The two main statements of this file:                                     *)
(*                                                                           *)
(*   CR_SPLIT_IMP_ELLIPTIC  (H5) Let ph on GL2(C) be smooth_compact_gl2c and *)
(*     su2_bi_invariant, and f0, f1 on GL2(R) smooth_compact_gl2r of         *)
(*     so2_bi_weight 0 and 1. If                                             *)
(*       split_transform (f0 + f1) a1 a2 = twisted_split_transform ph a1 a2  *)
(*     for all a1, a2 whose product is not 0, then                           *)
(*       elliptic_transform (f0 + f1) r th =                                 *)
(*       twisted_elliptic_transform ph r th                                  *)
(*     for all r > 0 and 0 < th < pi.                                        *)
(*   CR_BC_ELLIPTIC  the elliptic clause of the transform identities (T) of  *)
(*     the base change cbd_real_bc: for the same ph, r and th,               *)
(*       elliptic_transform (cbd_real_bc 0 ph + cbd_real_bc 1 ph) r th =     *)
(*       twisted_elliptic_transform ph r th                                  *)
(*     (H5 with CR_BC_CLASS and CR_BC_SPLIT_SUM).                            *)
(*                                                                           *)
(* The argument is that of RT2_K5_V_ELLIPTIC_HALF (archcasimirmatch.ml)      *)
(* without the Casimir operators. For h a function of                        *)
(* (a1,a2) and e a function of (r,th), and U_j(cos th) = sin((j + 1) th) /   *)
(* sin th the Chebyshev polynomials of the second kind,                      *)
(*                                                                           *)
(*   discrete_series_pairing k h e r =                                       *)
(*     INT_0^pi e(r,th) U_(k-2)(cos th) dth -                                *)
(*     (2 pi / r) INT_R exp(-(k-1)|t|) (h(r e^t, r e^-t) +                   *)
(*                                      (-1)^k h(-r e^t, -r e^-t)) dt.       *)
(*                                                                           *)
(*  (1) For f on GL2(R) of bi-weight m the pairing of split_transform f and  *)
(*      elliptic_transform f vanishes for k >= m + 2, and for k >= 2 of the  *)
(*      parity opposite to that of m (DISCRETE_SERIES_PAIRING_ENTRY_SLICE_   *)
(*      EQ_ZERO_OF_WEIGHT, archpairing.ml): for m = 0 and for m = 1 it       *)
(*      vanishes for every k >= 2. The pairing is additive in f              *)
(*      (CR_ELLIPTIC_PAIRING_ADD; additivity of the two transforms needs     *)
(*      integrability, HOL integrals of non-integrable functions being       *)
(*      unspecified), so it vanishes for f0 + f1 (CR_ELLIPTIC_PAIRING_ZERO). *)
(*  (2) The pairing of twisted_split_transform ph and                        *)
(*      twisted_elliptic_transform ph vanishes for every k >= 2              *)
(*      (RT2_K5_I_PAIRING_ZERO, archcasimir.ml).                             *)
(*  (3) If the split transforms agree at all (a1,a2) with product not 0,     *)
(*      then the second integrals of the two pairings agree (the arguments   *)
(*      have the product r^2), hence so do the first: for fixed r > 0 the    *)
(*      functions                                                            *)
(*        th |-> elliptic_transform (f0 + f1) r th,                          *)
(*        th |-> twisted_elliptic_transform ph r th                          *)
(*      have the same Chebyshev moments INT_0^pi . U_j(cos th) dth, j >= 0.  *)
(*  (4) Both functions are continuous and bounded on the open interval       *)
(*      (0,pi) (CR_ELLIPTIC_TRANSFORM_REGULAR_ADD, CR_ELLIPTIC_TWISTED_      *)
(*      TRANSFORM_REGULAR), and a continuous absolutely integrable function  *)
(*      on (0,pi) all of whose Chebyshev moments vanish is zero (EQ_ZERO_ON_ *)
(*      IOO_OF_FORALL_INTERVALINTEGRAL_MUL_U_EQ_ZERO, archgl2.ml). So the    *)
(*      two functions are equal (CR_ELLIPTIC_CHEBYSHEV_MOMENTS_EQ).          *)
(*                                                                           *)
(* The lemmas. The tree has (2) and the two theorems named in (1) and (4) at *)
(* top level; the rest of the argument is proved in archcasimirmatch.ml by   *)
(* local lemmas inside the proof of RT2_K5_V_ELLIPTIC_HALF, which are not    *)
(* bound at top level. The twelve local lemmas that the argument needs are   *)
(* stated again under new names and proved again (eleven here, one in        *)
(* cbd_real_abel.ml), with the statements and the proof texts of             *)
(* archcasimirmatch.ml:                                                      *)
(*                                                                           *)
(*   CR_ELLIPTIC_ABSOLUTELY_INTEGRABLE            MATCH_ABS_INT_PI           *)
(*   CR_ELLIPTIC_CHEBYSHEV_ABSOLUTELY_INTEGRABLE  MATCH_ABS_INT_U            *)
(*   CR_ELLIPTIC_CHEBYSHEV_MOMENTS_EQ             MATCH_E6                   *)
(*   CR_ABEL_SPLIT_ADD (in cbd_real_abel.ml)      MATCH_SPLIT_ADD            *)
(*   CR_ELLIPTIC_CONJUGATE_PROFILE                MATCH_ELL_PROFILE          *)
(*   CR_ELLIPTIC_TRANSFORM_ADD                    MATCH_ELL_ADD              *)
(*   CR_ELLIPTIC_TRANSFORM_REGULAR                MATCH_ELL_REG              *)
(*   CR_ELLIPTIC_TRANSFORM_REGULAR_ADD            MATCH_ELL_REG_ADD          *)
(*   CR_ELLIPTIC_PAIRING_ADD                      MATCH_DSP_ADD              *)
(*   CR_ELLIPTIC_FIBRE_SIDE_REGULAR               MATCH_FIBRE_REG            *)
(*   CR_ELLIPTIC_TWISTED_REGULAR_OF_PROFILE       MATCH_TW_ASSEMBLY          *)
(*   CR_ELLIPTIC_TWISTED_TRANSFORM_REGULAR        MATCH_TW_REG               *)
(*                                                                           *)
(* The statements are those of the local lemmas up to the names of bound     *)
(* variables (the sum of f0 and f1 is written \x. f0 x + f1 x as in the two  *)
(* main statements, and ph stands for phi). The proof texts are the same,    *)
(* except that the first lemma of the table is derived from the general      *)
(* lemma of the first section, the second uses REAL_ABS_SIN_MULTIPLE_LE      *)
(* directly, and one term got type annotations so that it reads the same     *)
(* under every numeral priority. CR_ELLIPTIC_PAIRING_ZERO is new (on the     *)
(* pattern of the local MATCH_PK_ZERO, which is the same statement for the   *)
(* Casimir defects), and so are the two general lemmas of the first          *)
(* section.                                                                  *)
(*                                                                           *)
(* What the proofs take from the tree (FLT): for GL2(R) the profile          *)
(* calculus of archpairing.ml (PAIR_ELLIPTIC_INTEGRAND_FORMULA, PAIR_        *)
(* HYPERBOLIC_PLANE_INTEGRAL, PAIR_ELLIPTIC_SLICE_FORMULA with the           *)
(* continuity and the bound of its kernel, PAIR_SPLIT_SIDE_INTEGRABLE) and   *)
(* SPLIT_TRANSFORM_SO2_CONJ_INVARIANT of archcasimir.ml; for GL2(C) the      *)
(* fibre calculus of archcasimir.ml (FIBRE_TWISTED_AVERAGE_PROFILE, FIBRE_   *)
(* TWISTED_AVERAGE_NEG_DET, FIBRE_ELLIPTIC_TRANSFORM_PROFILE, FIBRE_         *)
(* ELLIPTIC_SIDE_ZERO_ZERO, FIBRE_ELL_CONT2, FIBRE_ELL_HBOUND); and          *)
(* PARAMETRIC_INTEGRAL_CONTINUOUS_ON of paramintegral.ml.                    *)
(*                                                                           *)
(* Loading: FLT/cbd_real_defs.ml (the definitions and the common block       *)
(* of the files on the place C over R), then cbd_real_abel.ml (CR_BC_CLASS   *)
(* and CR_BC_SPLIT_SUM for CR_BC_ELLIPTIC, CR_ABEL_SPLIT_ADD for the         *)
(* additivity of the split transform).                                       *)
(* ========================================================================= *)

let cbd_real_elliptic_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/cbd_real_defs.ml";;
type_invention_error := false;;
needs "FLT/cbd_real_abel.ml";;
type_invention_error := cbd_real_elliptic_saved_tie;;

let cbd_real_elliptic_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* ========================================================================= *)
(* A bounded measurable function, in particular a bounded continuous one,    *)
(* on a set of finite measure is absolutely integrable.                      *)
(* ========================================================================= *)

let ABSOLUTELY_INTEGRABLE_BOUNDED_MEASURABLE = prove
 (`!(f:real^M->real^N) s.
        f measurable_on s /\ bounded(IMAGE f s) /\ measurable s
        ==> f absolutely_integrable_on s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[BOUNDED_POS; FORALL_IN_IMAGE] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
   (X_CHOOSE_THEN `B:real` STRIP_ASSUME_TAC) ASSUME_TAC)) THEN
  MATCH_MP_TAC MEASURABLE_BOUNDED_BY_INTEGRABLE_IMP_ABSOLUTELY_INTEGRABLE THEN
  EXISTS_TAC `\x:real^M. lift B` THEN
  ASM_REWRITE_TAC[LIFT_DROP; INTEGRABLE_ON_CONST]);;

let ABSOLUTELY_INTEGRABLE_BOUNDED_CONTINUOUS = prove
 (`!(f:real^M->real^N) s.
        f continuous_on s /\ bounded(IMAGE f s) /\ measurable s
        ==> f absolutely_integrable_on s`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_BOUNDED_MEASURABLE THEN
  ASM_SIMP_TAC[CONTINUOUS_IMP_MEASURABLE_ON_LEBESGUE_MEASURABLE_SUBSET;
               MEASURABLE_IMP_LEBESGUE_MEASURABLE]);;

(* ========================================================================= *)
(* Functions on the open interval (0,pi) and their Chebyshev moments.        *)
(* ========================================================================= *)

(* A function that is continuous and bounded on (0,pi) is absolutely         *)
(* integrable on [0,pi].                                                     *)

let CR_ELLIPTIC_ABSOLUTELY_INTEGRABLE = prove
 (`!g:real->complex.
     (\th:real^1. g(drop th)) continuous_on interval(lift(&0),lift pi) /\
     (?B. !th. &0 < th /\ th < pi ==> norm(g th) <= B)
     ==> (\th:real^1. g(drop th)) absolutely_integrable_on
         interval[lift(&0),lift pi]`,
  REPEAT STRIP_TAC THEN
  ONCE_REWRITE_TAC[GSYM ABSOLUTELY_INTEGRABLE_ON_OPEN_INTERVAL] THEN
  MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_BOUNDED_CONTINUOUS THEN
  ASM_REWRITE_TAC[MEASURABLE_INTERVAL; bounded; FORALL_IN_IMAGE] THEN
  EXISTS_TAC `B:real` THEN
  REWRITE_TAC[IN_INTERVAL_1; LIFT_DROP] THEN ASM_SIMP_TAC[]);;

(* So is its product with U_(n-1)(cos th) = sin(n th) / sin th, which is     *)
(* bounded by n.                                                             *)

let CR_ELLIPTIC_CHEBYSHEV_ABSOLUTELY_INTEGRABLE = prove
 (`!(g:real->complex) (n:num).
     (\th:real^1. g(drop th)) continuous_on interval(lift(&0),lift pi) /\
     (?B:real. !th:real. &0 < th /\ th < pi ==> norm(g th) <= B)
     ==> (\th:real^1. g(drop th) * Cx(sin(&n * drop th) / sin(drop th)))
         absolutely_integrable_on interval[lift(&0),lift pi]`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `B:real`)) THEN
  MP_TAC(ISPEC `\th:real. (g:real->complex) th * Cx(sin(&n * th) / sin th)`
    CR_ELLIPTIC_ABSOLUTELY_INTEGRABLE) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_MUL THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `!c:real. (\th:real^1. csin(Cx(c * drop th))) continuous_on
               interval(lift(&0),lift pi)`
    ASSUME_TAC THENL
     [X_GEN_TAC `c:real` THEN
      SUBGOAL_THEN `(\th:real^1. csin(Cx(c * drop th))) =
                    csin o (\th:real^1. Cx(c) * Cx(drop th))`
      SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM; o_DEF; CX_MUL]; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN
      REWRITE_TAC[CONTINUOUS_ON_CSIN] THEN
      MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_LMUL THEN
      MP_TAC(ISPECL [`\x:real^1. x`; `interval(lift(&0),lift pi)`]
        CONTINUOUS_ON_CX_DROP) THEN
      REWRITE_TAC[CONTINUOUS_ON_ID];
      ALL_TAC] THEN
    REWRITE_TAC[CX_DIV; CX_SIN] THEN
    MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_DIV THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `&1:real`) THEN REWRITE_TAC[REAL_MUL_LID];
      REWRITE_TAC[IN_INTERVAL_1; LIFT_DROP; GSYM CX_SIN; CX_INJ] THEN
      X_GEN_TAC `x:real^1` THEN STRIP_TAC THEN
      MP_TAC(SPEC `drop(x:real^1)` SIN_POS_PI) THEN ASM_REAL_ARITH_TAC];
    EXISTS_TAC `(B:real) * &n` THEN X_GEN_TAC `th:real` THEN STRIP_TAC THEN
    REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN
    ASM_SIMP_TAC[NORM_POS_LE; REAL_ABS_POS] THEN
    SUBGOAL_THEN `&0 < sin th` ASSUME_TAC THENL
     [MATCH_MP_TAC SIN_POS_PI THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_ABS_DIV; REAL_ARITH `&0 < (x:real) ==> abs x = x`;
                 REAL_LE_LDIV_EQ] THEN
    MP_TAC(SPECL [`n:num`; `th:real`] REAL_ABS_SIN_MULTIPLE_LE) THEN
    ASM_SIMP_TAC[REAL_ARITH `&0 < (x:real) ==> abs x = x`]]);;

(* Two continuous bounded functions on (0,pi) with the same integrals        *)
(* against U_(k-2)(cos th) = sin((k - 1) th) / sin th for all k >= 2 are     *)
(* equal: the completeness of the Chebyshev polynomials of the second kind.  *)

let CR_ELLIPTIC_CHEBYSHEV_MOMENTS_EQ = prove
 (`!(A:real->complex) (B:real->complex).
     (\th:real^1. A(drop th)) continuous_on interval(lift(&0),lift pi) /\
     (?CA:real. !th:real. &0 < th /\ th < pi ==> norm(A th) <= CA) /\
     (\th:real^1. B(drop th)) continuous_on interval(lift(&0),lift pi) /\
     (?CB:real. !th:real. &0 < th /\ th < pi ==> norm(B th) <= CB) /\
     (!k:num. 2 <= k
              ==> integral (interval[lift(&0),lift pi])
                    (\th:real^1. A(drop th) *
                       Cx(sin((&k - &1) * drop th) / sin(drop th))) =
                  integral (interval[lift(&0),lift pi])
                    (\th:real^1. B(drop th) *
                       Cx(sin((&k - &1) * drop th) / sin(drop th))))
     ==> !th:real. &0 < th /\ th < pi ==> A th = B th`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ONCE_REWRITE_TAC[GSYM COMPLEX_SUB_0] THEN
  MP_TAC(ISPEC `\th:real. (A:real->complex) th - B th`
    EQ_ZERO_ON_IOO_OF_FORALL_INTERVALINTEGRAL_MUL_U_EQ_ZERO) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  SUBGOAL_THEN `(\th:real^1. (A:real->complex)(drop th) - B(drop th))
                continuous_on interval(lift(&0),lift pi)` ASSUME_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_ON_SUB THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(ISPEC `\th:real. (A:real->complex) th - B th`
      CR_ELLIPTIC_ABSOLUTELY_INTEGRABLE) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `CA + CB:real` THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(NORM_ARITH
     `norm(a:complex) <= x /\ norm(b:complex) <= y ==> norm(a - b) <= x + y`)
    THEN ASM_SIMP_TAC[];
    X_GEN_TAC `j:num` THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `j + 2`) THEN
    REWRITE_TAC[ARITH_RULE `2 <= j + 2`; GSYM REAL_OF_NUM_ADD;
                REAL_ARITH `(&j + &2) - &1:real = &j + &1`] THEN
    DISCH_TAC THEN
    MP_TAC(SPECL [`A:real->complex`; `j + 1`]
      CR_ELLIPTIC_CHEBYSHEV_ABSOLUTELY_INTEGRABLE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN EXISTS_TAC `CA:real` THEN ASM_REWRITE_TAC[];
      DISCH_TAC] THEN
    MP_TAC(SPECL [`B:real->complex`; `j + 1`]
      CR_ELLIPTIC_CHEBYSHEV_ABSOLUTELY_INTEGRABLE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN EXISTS_TAC `CB:real` THEN ASM_REWRITE_TAC[];
      DISCH_TAC] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[GSYM REAL_OF_NUM_ADD]) THEN
    REWRITE_TAC[COMPLEX_SUB_RDISTRIB] THEN
    ASM_SIMP_TAC[INTEGRAL_SUB; ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE;
                 COMPLEX_SUB_0]]);;

(* ========================================================================= *)
(* Additivity of the split and elliptic transforms on GL2(R).                *)
(* ========================================================================= *)

(* The additivity of the split transform on smooth compactly supported       *)
(* conjugation invariant functions is CR_ABEL_SPLIT_ADD of cbd_real_abel.ml  *)
(* (the local lemma MATCH_SPLIT_ADD of archcasimirmatch.ml).                 *)

(* For f of bi-weight m the integrand of the elliptic transform, the sum of  *)
(* the values of f at the conjugates by [[y,x],[0,1]] of the rotations by th *)
(* and by -th scaled by r, is a function G of (x^2 + y^2 + 1) / (2 y) (the   *)
(* hyperbolic cosine of the distance from i to x + i y) that is continuous   *)
(* on [1,oo) and vanishes far out.                                           *)

let CR_ELLIPTIC_CONJUGATE_PROFILE = prove
 (`!(m:num) (f:real^2^2->complex) (r:real) (th:real).
     smooth_compact_gl2r f /\ so2_bi_weight m f /\ &0 < r /\ &0 < sin th
     ==> ?G:real->complex.
           (\c. G(drop c)) continuous_on {c:real^1 | &1 <= drop c} /\
           (?C:real. !c:real. C <= c ==> G c = Cx(&0)) /\
           (!x:real y:real. &0 < y
              ==> f(ring_mat2 y x (&0) (&1) **
                    ring_mat2 (r * cos th) (r * sin th) (--(r * sin th))
                              (r * cos th) **
                    matrix_inv(ring_mat2 y x (&0) (&1))) +
                  f(ring_mat2 y x (&0) (&1) **
                    ring_mat2 (r * cos(--th)) (r * sin(--th))
                              (--(r * sin(--th))) (r * cos(--th)) **
                    matrix_inv(ring_mat2 y x (&0) (&1))) =
                  G((x pow 2 + y pow 2 + &1) / (&2 * y)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC
   `H = \w:real. Cx(&2 * Re((complex(cos th,sqrt(sin th pow 2 + w)) /
                             Cx(sqrt(&1 + w))) pow m)) *
                 f(ring_mat2 (r * (sqrt(&1 + w) + sqrt w)) (&0) (&0)
                             (r * (sqrt(&1 + w) - sqrt w))):complex` THEN
  SUBGOAL_THEN `(\v:real^1. (H:real->complex)(drop v)) continuous_on
                {v:real^1 | &0 <= drop v}` ASSUME_TAC THENL
   [EXPAND_TAC "H" THEN ASM_SIMP_TAC[PAIR_ELLIPTIC_PROFILE_CONTINUOUS];
    ALL_TAC] THEN
  MP_TAC(SPECL [`f:real^2^2->complex`; `r:real`]
    PAIR_DIAGONAL_PROFILE_SUPPORT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `V:real`) THEN
  ABBREV_TAC `X0 = &1 + abs V / sin th pow 2` THEN
  SUBGOAL_THEN `&0 < sin th pow 2` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_POW_LT]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!c:real. X0 <= c
             ==> (H:real->complex)
                   (--(sin th pow 2) + sin th pow 2 * c pow 2) = Cx(&0)`
  ASSUME_TAC THENL
   [X_GEN_TAC `c:real` THEN DISCH_TAC THEN EXPAND_TAC "H" THEN
    REWRITE_TAC[COMPLEX_ENTIRE] THEN DISJ2_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    SUBGOAL_THEN `&0 <= abs V / sin th pow 2` ASSUME_TAC THENL
     [ASM_SIMP_TAC[REAL_LE_DIV; REAL_ABS_POS; REAL_LT_IMP_LE]; ALL_TAC] THEN
    SUBGOAL_THEN `abs V <= (c - &1) * sin th pow 2` MP_TAC THENL
     [ASM_SIMP_TAC[GSYM REAL_LE_LDIV_EQ] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 <= sin th pow 2 * c * (c - &1)` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c:real. &0 <= c
       ==> Cx(&2 * Re((complex(cos th,sin th * c) /
                       Cx(sqrt(&1 + sin th pow 2 * (c pow 2 - &1)))) pow m)) *
           f(ring_mat2 (r * (sqrt(&1 + sin th pow 2 * (c pow 2 - &1)) +
                             sqrt(sin th pow 2 * (c pow 2 - &1)))) (&0) (&0)
                       (r * (sqrt(&1 + sin th pow 2 * (c pow 2 - &1)) -
                             sqrt(sin th pow 2 * (c pow 2 - &1))))) =
           (H:real->complex)(--(sin th pow 2) + sin th pow 2 * c pow 2)`
  ASSUME_TAC THENL
   [X_GEN_TAC `c:real` THEN DISCH_TAC THEN EXPAND_TAC "H" THEN
    REWRITE_TAC[REAL_ARITH `--(s:real) + s * c = s * (c - &1)`] THEN
    SUBGOAL_THEN `sqrt(sin th pow 2 + sin th pow 2 * (c pow 2 - &1)) =
                  sin th * c` (fun t -> REWRITE_TAC[t]) THEN
    MATCH_MP_TAC SQRT_UNIQUE THEN
    ASM_SIMP_TAC[REAL_LE_MUL; REAL_LT_IMP_LE] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  EXISTS_TAC `\c:real. (H:real->complex)
                    (--(sin th pow 2) + sin th pow 2 * c pow 2)` THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [SUBGOAL_THEN
     `(\c:real^1. (H:real->complex)
                    (--(sin th pow 2) + sin th pow 2 * drop c pow 2)) =
      (\v:real^1. H(drop v)) o
      (\c:real^1. lift(--(sin th pow 2) + sin th pow 2 * drop c pow 2))`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM; LIFT_DROP]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL
     [REWRITE_TAC[LIFT_ADD; LIFT_CMUL; REAL_POW_2; LIFT_DROP] THEN
      MATCH_MP_TAC CONTINUOUS_ON_ADD THEN
      REWRITE_TAC[CONTINUOUS_ON_CONST] THEN
      MATCH_MP_TAC CONTINUOUS_ON_CMUL THEN
      MATCH_MP_TAC CONTINUOUS_ON_MUL THEN
      REWRITE_TAC[o_DEF; LIFT_DROP; CONTINUOUS_ON_ID];
      FIRST_X_ASSUM(MATCH_MP_TAC o
        MATCH_MP (REWRITE_RULE[IMP_CONJ] CONTINUOUS_ON_SUBSET)) THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; LIFT_DROP] THEN
      X_GEN_TAC `c:real^1` THEN DISCH_TAC THEN
      MATCH_MP_TAC(REAL_ARITH
       `&0 <= (s:real) * ((c - &1) * (c + &1)) ==> &0 <= --s + s * c pow 2`)
      THEN REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
      ASM_REAL_ARITH_TAC];
    EXISTS_TAC `X0:real` THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`x:real`; `y:real`] THEN DISCH_TAC THEN
    MP_TAC(SPECL [`m:num`; `f:real^2^2->complex`; `r:real`; `th:real`;
      `x:real`; `y:real`; `((x:real) pow 2 + y pow 2 + &1) / (&2 * y)`;
      `sin th pow 2 * ((((x:real) pow 2 + y pow 2 + &1) / (&2 * y)) pow 2 -
                       &1)`]
      PAIR_ELLIPTIC_INTEGRAND_FORMULA) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN MATCH_MP_TAC REAL_LE_DIV THEN
    MP_TAC(SPEC `x:real` REAL_LE_POW_2) THEN
    MP_TAC(SPEC `y:real` REAL_LE_POW_2) THEN ASM_REAL_ARITH_TAC]);;

(* Hence the elliptic transform is 8 pi sin^2 th INT_1^oo G(c) dc (the area  *)
(* formula of the hyperbolic plane, PAIR_HYPERBOLIC_PLANE_INTEGRAL), and it  *)
(* is additive.                                                              *)

let CR_ELLIPTIC_TRANSFORM_ADD = prove
 (`!(m0:num) (m1:num) (f0:real^2^2->complex) (f1:real^2^2->complex)
    (r:real) (th:real).
     smooth_compact_gl2r f0 /\ smooth_compact_gl2r f1 /\
     so2_bi_weight m0 f0 /\ so2_bi_weight m1 f1 /\ &0 < r /\ &0 < sin th
     ==> elliptic_transform (\x. f0 x + f1 x) r th =
         elliptic_transform f0 r th + elliptic_transform f1 r th`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!(f:real^2^2->complex) (G:real->complex).
      (!x:real y:real. &0 < y
         ==> f(ring_mat2 y x (&0) (&1) **
               ring_mat2 (r * cos th) (r * sin th) (--(r * sin th))
                         (r * cos th) **
               matrix_inv(ring_mat2 y x (&0) (&1))) +
             f(ring_mat2 y x (&0) (&1) **
               ring_mat2 (r * cos(--th)) (r * sin(--th))
                         (--(r * sin(--th))) (r * cos(--th)) **
               matrix_inv(ring_mat2 y x (&0) (&1))) =
             G((x pow 2 + y pow 2 + &1) / (&2 * y)))
      ==> elliptic_transform f r th =
          Cx(&4 * sin th pow 2) *
          integral {y:real^1 | &0 < drop y}
            (\y. integral (:real^1)
               (\x. G((drop x pow 2 + drop y pow 2 + &1) / (&2 * drop y)) /
                    Cx(drop y) pow 2))`
  (LABEL_TAC "EF") THENL
   [REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "Q") THEN
    REWRITE_TAC[elliptic_transform; ASSUME `&0 < (r:real)`] THEN
    AP_TERM_TAC THEN MATCH_MP_TAC INTEGRAL_EQ THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `y:real^1` THEN DISCH_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:real^1` THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN REMOVE_THEN "Q" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`m0:num`; `f0:real^2^2->complex`; `r:real`; `th:real`]
    CR_ELLIPTIC_CONJUGATE_PROFILE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `G0:real->complex` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (X_CHOOSE_TAC `C0:real`) (LABEL_TAC "P0")))) THEN
  MP_TAC(SPECL [`m1:num`; `f1:real^2^2->complex`; `r:real`; `th:real`]
    CR_ELLIPTIC_CONJUGATE_PROFILE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `G1:real->complex` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (X_CHOOSE_TAC `C1:real`) (LABEL_TAC "P1")))) THEN
  USE_THEN "EF" (MP_TAC o ISPECL
    [`\x:real^2^2. (f0:real^2^2->complex) x + f1 x`;
     `\c:real. (G0:real->complex) c + G1 c`]) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [MAP_EVERY X_GEN_TAC [`x:real`; `y:real`] THEN DISCH_TAC THEN
    USE_THEN "P0" (fun t -> REWRITE_TAC[GSYM(MATCH_MP
      (SPECL [`x:real`; `y:real`] t) (ASSUME `&0 < (y:real)`))]) THEN
    USE_THEN "P1" (fun t -> REWRITE_TAC[GSYM(MATCH_MP
      (SPECL [`x:real`; `y:real`] t) (ASSUME `&0 < (y:real)`))]) THEN
    CONV_TAC COMPLEX_RING;
    DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "P0" (fun p -> USE_THEN "EF" (fun e -> SUBST1_TAC(MATCH_MP e p)))
  THEN
  USE_THEN "P1" (fun p -> USE_THEN "EF" (fun e -> SUBST1_TAC(MATCH_MP e p)))
  THEN
  MP_TAC(ISPECL [`G0:real->complex`; `C0:real`]
    PAIR_HYPERBOLIC_PLANE_INTEGRAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`G1:real->complex`; `C1:real`]
    PAIR_HYPERBOLIC_PLANE_INTEGRAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`\c:real. (G0:real->complex) c + G1 c`; `max C0 C1:real`]
    PAIR_HYPERBOLIC_PLANE_INTEGRAL) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_ON_ADD THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `c:real` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(G0:real->complex) c = Cx(&0) /\
                    (G1:real->complex) c = Cx(&0)`
        (fun t -> REWRITE_TAC[t; COMPLEX_ADD_LID]) THEN
      CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`\c:real^1. (G0:real->complex)(drop c)`;
                 `\c:real^1. (G1:real->complex)(drop c)`;
                 `{c:real^1 | &1 < drop c}`] INTEGRAL_ADD) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE THEN
    MATCH_MP_TAC PAIR_HALFLINE_ABSOLUTELY_INTEGRABLE THEN ASM_SMT_TAC[];
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[COMPLEX_ADD_LDISTRIB]]);;

(* ========================================================================= *)
(* The elliptic transform on GL2(R) as a function of the angle: continuous   *)
(* and bounded on (0,pi), for one function of bi-weight m (from the slice    *)
(* formula PAIR_ELLIPTIC_SLICE_FORMULA and the continuity and the bound of   *)
(* its kernel) and for a sum of two.                                         *)
(* ========================================================================= *)

let CR_ELLIPTIC_TRANSFORM_REGULAR = prove
 (`!(m:num) (f:real^2^2->complex) (r:real).
     smooth_compact_gl2r f /\ so2_bi_weight m f /\ &0 < r
     ==> (\th:real^1. elliptic_transform f r (drop th)) continuous_on
         interval(lift(&0),lift pi) /\
         (?B. !th. &0 < th /\ th < pi
                   ==> norm(elliptic_transform f r th) <= B)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`f:real^2^2->complex`; `r:real`]
    PAIR_DIAGONAL_PROFILE_SUPPORT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `V:real`) THEN
  ABBREV_TAC `(W:real) = abs V + &1` THEN
  SUBGOAL_THEN `&0 < (W:real)` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!v. W <= v
        ==> (f:real^2^2->complex)
              (ring_mat2 (r * (sqrt(&1 + v) + sqrt v)) (&0) (&0)
                         (r * (sqrt(&1 + v) - sqrt v))) = Cx(&0)`
  ASSUME_TAC THENL
   [X_GEN_TAC `v:real` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`f:real^2^2->complex`; `r:real`]
    PAIR_DIAGONAL_PROFILE_CONTINUOUS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `?BD. &0 < BD /\
         !v:real^1. v IN interval[lift(&0),lift W]
                    ==> norm((f:real^2^2->complex)
                               (ring_mat2
                                  (r * (sqrt(&1 + drop v) + sqrt(drop v)))
                                  (&0) (&0)
                                  (r * (sqrt(&1 + drop v) - sqrt(drop v)))))
                        <= BD`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`\v:real^1. (f:real^2^2->complex)
                    (ring_mat2 (r * (sqrt(&1 + drop v) + sqrt(drop v)))
                               (&0) (&0)
                               (r * (sqrt(&1 + drop v) - sqrt(drop v))))`;
      `interval[lift(&0),lift W]`]
      COMPACT_CONTINUOUS_IMAGE) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[COMPACT_INTERVAL] THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP
        (REWRITE_RULE[IMP_CONJ] CONTINUOUS_ON_SUBSET)) THEN
      REWRITE_TAC[SUBSET; IN_INTERVAL_1; IN_ELIM_THM; LIFT_DROP] THEN
      REAL_ARITH_TAC;
      DISCH_THEN(MP_TAC o MATCH_MP COMPACT_IMP_BOUNDED) THEN
      REWRITE_TAC[BOUNDED_POS; FORALL_IN_IMAGE] THEN MESON_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`m:num`; `&1:real`; `W:real`]
    PAIR_ELLIPTIC_KERNEL_CONTINUOUS) THEN
  ABBREV_TAC `KC = \p:real^(1,1)finite_sum.
          Cx(&8 * pi *
             (sin(drop(fstcart p)) *
              Re((complex(cos(drop(fstcart p)),
                          sqrt(sin(drop(fstcart p)) pow 2 +
                               drop(sndcart p))) /
                  Cx(sqrt(&1 + drop(sndcart p)))) pow m) /
              sqrt(sin(drop(fstcart p)) pow 2 + drop(sndcart p))) *
             (sin(&1 * drop(fstcart p)) / sin(drop(fstcart p))))` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `!t:real^1 v:real^1. t IN interval(lift(&0),lift pi) /\
       v IN interval(lift(&0),lift W)
       ==> pastecart t v IN interval(lift(&0),lift pi) PCROSS
                            interval(lift(&0),lift W)`
  ASSUME_TAC THENL [SIMP_TAC[PASTECART_IN_PCROSS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!t:real^1. t IN interval(lift(&0),lift pi)
       ==> integral (interval(lift(&0),lift W))
             (\v. (f:real^2^2->complex)
                    (ring_mat2 (r * (sqrt(&1 + drop v) + sqrt(drop v)))
                               (&0) (&0)
                               (r * (sqrt(&1 + drop v) - sqrt(drop v)))) *
                  (KC:real^(1,1)finite_sum->complex)(pastecart t v)) =
           elliptic_transform f r (drop t)`
  (LABEL_TAC "SL") THENL
   [X_GEN_TAC `t:real^1` THEN REWRITE_TAC[IN_INTERVAL_1; LIFT_DROP] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `&0 < sin(drop t)` ASSUME_TAC THENL
     [MATCH_MP_TAC SIN_POS_PI THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(SPECL [`m:num`; `f:real^2^2->complex`; `r:real`; `drop t`;
                  `W:real`; `&1:real`] PAIR_ELLIPTIC_SLICE_FORMULA) THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE; COMPLEX_MUL_RID; REAL_MUL_RID] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[INTEGRAL_OPEN_INTERVAL] THEN
    MATCH_MP_TAC INTEGRAL_EQ THEN X_GEN_TAC `v:real^1` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN AP_TERM_TAC THEN EXPAND_TAC "KC" THEN
    REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART; REAL_MUL_LID] THEN
    ASM_SIMP_TAC[REAL_DIV_REFL; REAL_LT_IMP_NZ; REAL_MUL_RID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t:real^1 v:real^1. t IN interval(lift(&0),lift pi) /\
       v IN interval(lift(&0),lift W)
       ==> norm((f:real^2^2->complex)
                  (ring_mat2 (r * (sqrt(&1 + drop v) + sqrt(drop v)))
                             (&0) (&0)
                             (r * (sqrt(&1 + drop v) - sqrt(drop v)))) *
                (KC:real^(1,1)finite_sum->complex)(pastecart t v))
           <= drop(lift(BD * &8 * pi))`
  (LABEL_TAC "BN") THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[IN_INTERVAL_1; LIFT_DROP] THEN
    STRIP_TAC THEN REWRITE_TAC[COMPLEX_NORM_MUL] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC[NORM_POS_LE] THEN
    CONJ_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN
      REWRITE_TAC[IN_INTERVAL_1; LIFT_DROP] THEN
      ASM_REAL_ARITH_TAC;
      EXPAND_TAC "KC" THEN
      REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART; COMPLEX_NORM_CX] THEN
      MP_TAC(SPECL [`m:num`; `1`; `drop t`; `drop v`]
        PAIR_ELLIPTIC_KERNEL_BOUND) THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_NUM] THEN
      MP_TAC PI_POS THEN
      SIMP_TAC[REAL_ARITH `&0 < (p:real) ==> abs p = p`] THEN
      REPEAT STRIP_TAC THEN
      MATCH_MP_TAC(REAL_ARITH
       `&0 <= &8 * pi * (&1 - k) ==> &8 * pi * k <= &8 * pi`) THEN
      REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t:real^1. t IN interval(lift(&0),lift pi)
       ==> (\v. (f:real^2^2->complex)
                  (ring_mat2 (r * (sqrt(&1 + drop v) + sqrt(drop v)))
                             (&0) (&0)
                             (r * (sqrt(&1 + drop v) - sqrt(drop v)))) *
                (KC:real^(1,1)finite_sum->complex)(pastecart t v))
           measurable_on interval(lift(&0),lift W)`
  (LABEL_TAC "MS") THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC CONTINUOUS_IMP_MEASURABLE_ON_LEBESGUE_MEASURABLE_SUBSET THEN
    REWRITE_TAC[LEBESGUE_MEASURABLE_INTERVAL] THEN
    MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_MUL THEN CONJ_TAC THENL
     [FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP
        (REWRITE_RULE[IMP_CONJ] CONTINUOUS_ON_SUBSET)) THEN
      REWRITE_TAC[SUBSET; IN_INTERVAL_1; IN_ELIM_THM; LIFT_DROP] THEN
      REAL_ARITH_TAC;
      SUBGOAL_THEN `(\v:real^1. (KC:real^(1,1)finite_sum->complex)
                       (pastecart t v)) = KC o (\v. pastecart t v)`
      SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL
       [MATCH_MP_TAC CONTINUOUS_ON_PASTECART THEN
        REWRITE_TAC[CONTINUOUS_ON_CONST; CONTINUOUS_ON_ID];
        FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP
          (REWRITE_RULE[IMP_CONJ] CONTINUOUS_ON_SUBSET)) THEN
        REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[]]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(\v:real^1. lift(BD * &8 * pi)) integrable_on
                interval(lift(&0),lift W)` (LABEL_TAC "GI") THENL
   [REWRITE_TAC[INTEGRABLE_ON_OPEN_INTERVAL; INTEGRABLE_CONST]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_ON_EQ THEN
    EXISTS_TAC
     `\t:real^1. integral (interval(lift(&0),lift W))
        (\v. (f:real^2^2->complex)
               (ring_mat2 (r * (sqrt(&1 + drop v) + sqrt(drop v)))
                          (&0) (&0)
                          (r * (sqrt(&1 + drop v) - sqrt(drop v)))) *
             (KC:real^(1,1)finite_sum->complex)(pastecart t v))` THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC PARAMETRIC_INTEGRAL_CONTINUOUS_ON THEN
    EXISTS_TAC `\v:real^1. lift(BD * &8 * pi)` THEN
    ASM_SIMP_TAC[] THEN X_GEN_TAC `v:real^1` THEN DISCH_TAC THEN
    MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_LMUL THEN
    SUBGOAL_THEN `(\t:real^1. (KC:real^(1,1)finite_sum->complex)
                     (pastecart t v)) = KC o (\t. pastecart t v)`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_ON_PASTECART THEN
      REWRITE_TAC[CONTINUOUS_ON_CONST; CONTINUOUS_ON_ID];
      FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP
        (REWRITE_RULE[IMP_CONJ] CONTINUOUS_ON_SUBSET)) THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[]];
    EXISTS_TAC `drop(integral (interval(lift(&0),lift W))
                       (\v:real^1. lift(BD * &8 * pi)))` THEN
    X_GEN_TAC `th:real` THEN STRIP_TAC THEN
    REMOVE_THEN "SL" (MP_TAC o SPEC `lift th`) THEN
    REWRITE_TAC[IN_INTERVAL_1; LIFT_DROP] THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC INTEGRAL_NORM_BOUND_INTEGRAL THEN
    SUBGOAL_THEN `lift th IN interval(lift(&0),lift pi)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[IN_INTERVAL_1; LIFT_DROP]; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC MEASURABLE_BOUNDED_BY_INTEGRABLE_IMP_INTEGRABLE THEN
    EXISTS_TAC `\v:real^1. lift(BD * &8 * pi)` THEN ASM_SIMP_TAC[]]);;

let CR_ELLIPTIC_TRANSFORM_REGULAR_ADD = prove
 (`!(m0:num) (m1:num) (f0:real^2^2->complex) (f1:real^2^2->complex) (r:real).
     smooth_compact_gl2r f0 /\ smooth_compact_gl2r f1 /\
     so2_bi_weight m0 f0 /\ so2_bi_weight m1 f1 /\ &0 < r
     ==> (\th:real^1. elliptic_transform (\x. f0 x + f1 x) r (drop th))
         continuous_on interval(lift(&0),lift pi) /\
         (?B:real. !th:real. &0 < th /\ th < pi
                   ==> norm(elliptic_transform (\x. f0 x + f1 x) r th) <= B)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`m0:num`; `f0:real^2^2->complex`; `r:real`]
    CR_ELLIPTIC_TRANSFORM_REGULAR) THEN
  MP_TAC(SPECL [`m1:num`; `f1:real^2^2->complex`; `r:real`]
    CR_ELLIPTIC_TRANSFORM_REGULAR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `B1:real`)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `B0:real`)) THEN
  SUBGOAL_THEN
   `!th:real. &0 < th /\ th < pi
              ==> elliptic_transform (\x:real^2^2. f0 x + f1 x) r th =
                  elliptic_transform f0 r th + elliptic_transform f1 r th`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC CR_ELLIPTIC_TRANSFORM_ADD THEN
    MAP_EVERY EXISTS_TAC [`m0:num`; `m1:num`] THEN ASM_SIMP_TAC[SIN_POS_PI];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_ON_EQ THEN
    EXISTS_TAC `\th:real^1. elliptic_transform f0 r (drop th) +
                            elliptic_transform f1 r (drop th)` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[IN_INTERVAL_1; LIFT_DROP] THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC CONTINUOUS_ON_ADD THEN ASM_REWRITE_TAC[]];
    EXISTS_TAC `B0 + B1:real` THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC(NORM_ARITH
     `norm(a:complex) <= b0 /\ norm(b:complex) <= b1
      ==> norm(a + b) <= b0 + b1`) THEN
    ASM_SIMP_TAC[]]);;

(* ========================================================================= *)
(* The discrete series pairing of the transforms of a sum f0 + f1 of         *)
(* functions of bi-weights m0, m1 is the sum of the pairings; for the        *)
(* weights 0 and 1 it vanishes for all k >= 2.                               *)
(* ========================================================================= *)

let CR_ELLIPTIC_PAIRING_ADD = prove
 (`!(m0:num) (m1:num) (f0:real^2^2->complex) (f1:real^2^2->complex)
    (k:num) (r:real).
     smooth_compact_gl2r f0 /\ smooth_compact_gl2r f1 /\
     so2_bi_weight m0 f0 /\ so2_bi_weight m1 f1 /\ 1 <= k /\ &0 < r
     ==> discrete_series_pairing k (split_transform (\x. f0 x + f1 x))
           (elliptic_transform (\x. f0 x + f1 x)) r =
         discrete_series_pairing k (split_transform f0)
           (elliptic_transform f0) r +
         discrete_series_pairing k (split_transform f1)
           (elliptic_transform f1) r`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[discrete_series_pairing] THEN
  MATCH_MP_TAC(COMPLEX_RING
   `a:complex = a0 + a1 /\ h = h0 + h1
    ==> a - c * h = (a0 - c * h0) + (a1 - c * h1)`) THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN `&k - &1:real = &(k - 1)` SUBST1_TAC THENL
     [ASM_SIMP_TAC[REAL_OF_NUM_SUB]; ALL_TAC] THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC
     `integral (interval[lift(&0),lift pi])
        (\th:real^1.
           elliptic_transform f0 r (drop th) *
           Cx(sin(&(k - 1) * drop th) / sin(drop th)) +
           elliptic_transform f1 r (drop th) *
           Cx(sin(&(k - 1) * drop th) / sin(drop th)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC INTEGRAL_EQ THEN X_GEN_TAC `th:real^1` THEN
      REWRITE_TAC[IN_INTERVAL_1; LIFT_DROP] THEN STRIP_TAC THEN
      ASM_CASES_TAC `sin(drop(th:real^1)) = &0` THENL
       [ASM_REWRITE_TAC[real_div; REAL_INV_0; REAL_MUL_RZERO;
                        COMPLEX_MUL_RZERO; COMPLEX_ADD_RID];
        ALL_TAC] THEN
      REWRITE_TAC[GSYM COMPLEX_ADD_RDISTRIB] THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN
      MATCH_MP_TAC CR_ELLIPTIC_TRANSFORM_ADD THEN
      MAP_EVERY EXISTS_TAC [`m0:num`; `m1:num`] THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(SPEC `drop(th:real^1)` SIN_POS_PI_LE) THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC INTEGRAL_ADD THEN CONJ_TAC THEN
      MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE THEN
      MATCH_MP_TAC CR_ELLIPTIC_CHEBYSHEV_ABSOLUTELY_INTEGRABLE THEN
      ASM_SMT_TAC[CR_ELLIPTIC_TRANSFORM_REGULAR]];
    ALL_TAC] THEN
  SUBGOAL_THEN `so2_conj_invariant (f0:real^2^2->complex) /\
                so2_conj_invariant (f1:real^2^2->complex)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SO2_BI_WEIGHT_CONJ_INVARIANT]; ALL_TAC] THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC
   `integral (:real^1)
      (\t:real^1.
         Cx(exp(--((&k - &1) * abs(drop t)))) *
         (split_transform f0 (r * exp(drop t)) (r * exp(--(drop t))) +
          --Cx(&1) pow k *
          split_transform f0 (--(r * exp(drop t)))
            (--(r * exp(--(drop t))))) +
         Cx(exp(--((&k - &1) * abs(drop t)))) *
         (split_transform f1 (r * exp(drop t)) (r * exp(--(drop t))) +
          --Cx(&1) pow k *
          split_transform f1 (--(r * exp(drop t)))
            (--(r * exp(--(drop t))))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC INTEGRAL_EQ THEN X_GEN_TAC `t:real^1` THEN
    DISCH_THEN(K ALL_TAC) THEN BETA_TAC THEN
    MATCH_MP_TAC(COMPLEX_RING
     `s:complex = s0 + s1 /\ s' = s0' + s1'
      ==> e * (s + c * s') = e * (s0 + c * s0') + e * (s1 + c * s1')`) THEN
    CONJ_TAC THEN MATCH_MP_TAC CR_ABEL_SPLIT_ADD THEN
    ASM_REWRITE_TAC[REAL_ENTIRE; REAL_NEG_EQ_0; REAL_EXP_NZ;
                    REAL_MUL_LNEG; REAL_MUL_RNEG; REAL_NEG_NEG] THEN
    ASM_SIMP_TAC[REAL_LT_IMP_NZ];
    MATCH_MP_TAC INTEGRAL_ADD THEN CONJ_TAC THENL
     [MP_TAC(BETA_RULE(ISPECL [`m0:num`; `f0:real^2^2->complex`; `k:num`;
        `r:real`; `\s:real. exp(--((&k - &1) * s))`]
        PAIR_SPLIT_SIDE_INTEGRABLE));
      MP_TAC(BETA_RULE(ISPECL [`m1:num`; `f1:real^2^2->complex`; `k:num`;
        `r:real`; `\s:real. exp(--((&k - &1) * s))`]
        PAIR_SPLIT_SIDE_INTEGRABLE))] THEN
    ANTS_TAC THEN ASM_REWRITE_TAC[] THEN GEN_TAC THEN
    MATCH_MP_TAC REAL_DIFFERENTIABLE_IMP_CONTINUOUS_ATREAL THEN
    REAL_DIFFERENTIABLE_TAC]);;

let CR_ELLIPTIC_PAIRING_ZERO = prove
 (`!(f0:real^2^2->complex) (f1:real^2^2->complex).
     smooth_compact_gl2r f0 /\ smooth_compact_gl2r f1 /\
     so2_bi_weight 0 f0 /\ so2_bi_weight 1 f1
     ==> !(k:num) (r:real).
           2 <= k /\ &0 < r
           ==> discrete_series_pairing k
                 (split_transform (\x. f0 x + f1 x))
                 (elliptic_transform (\x. f0 x + f1 x)) r = Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`k:num`; `r:real`] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`0:num`; `1:num`; `f0:real^2^2->complex`;
                `f1:real^2^2->complex`; `k:num`; `r:real`]
    CR_ELLIPTIC_PAIRING_ADD) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(SPECL [`0:num`; `f0:real^2^2->complex`]
    DISCRETE_SERIES_PAIRING_ENTRY_SLICE_EQ_ZERO_OF_WEIGHT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`k:num`; `r:real`] o CONJUNCT1) THEN
  ASM_REWRITE_TAC[ADD_CLAUSES] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[COMPLEX_ADD_LID] THEN
  MP_TAC(SPECL [`1:num`; `f1:real^2^2->complex`]
    DISCRETE_SERIES_PAIRING_ENTRY_SLICE_EQ_ZERO_OF_WEIGHT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "c1") (LABEL_TAC "c2")) THEN
  ASM_CASES_TAC `(k:num) = 2` THENL
   [REMOVE_THEN "c2" (MP_TAC o SPECL [`k:num`; `r:real`]) THEN
    ASM_REWRITE_TAC[LE_REFL] THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[];
    REMOVE_THEN "c1" (MP_TAC o SPECL [`k:num`; `r:real`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; REWRITE_TAC[]]]);;

(* ========================================================================= *)
(* The twisted elliptic transform on GL2(C) as a function of the angle:      *)
(* continuous and bounded on (0,pi).                                         *)
(* ========================================================================= *)

(* The elliptic fibre side of a continuous profile c with bounded support,   *)
(* in its closed form (FIBRE_ELL_POINT)                                      *)
(*   elliptic_fibre_side 0 0 c r th = INT_(2r)^oo c(x) (4 pi sin th / r)     *)
(*     acs((2 r - x cos th) / (x - 2 r cos th)) dx,                          *)
(* is continuous and bounded in th on (0,pi).                                *)

let CR_ELLIPTIC_FIBRE_SIDE_REGULAR = prove
 (`!(c:real->complex) (b:real) (r:real).
     (\t:real^1. c(drop t)) continuous_on (:real^1) /\
     (!t. b <= abs t ==> c t = Cx(&0)) /\ &0 < r
     ==> (\th:real^1. elliptic_fibre_side 0 0 c r (drop th)) continuous_on
         interval(lift(&0),lift pi) /\
         (?B. !th. &0 < th /\ th < pi
                   ==> norm(elliptic_fibre_side 0 0 c r th) <= B)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`c:real->complex`; `b:real`] FIBRE_C_BOUND) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `M:real` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`c:real->complex`; `2`; `r:real`] FIBRE_ELL_CONT2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC `(Bb:real) = abs b + &2 * r + &1` THEN
  SUBGOAL_THEN `&2 * (r:real) < Bb` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!t:real^1. t IN interval(lift(&0),lift pi)
       ==> integral (interval(lift(&2 * r),lift Bb))
             (\x:real^1. (c:real->complex)(drop x) *
                Cx(&4 * pi / r * sin((&2 - &1) * drop t) *
                   acs((&2 * r - drop x * cos(drop t)) /
                       (drop x - &2 * r * cos(drop t))))) =
           elliptic_fibre_side 0 0 c r (drop t)`
  (LABEL_TAC "SL") THENL
   [X_GEN_TAC `t:real^1` THEN REWRITE_TAC[IN_INTERVAL_1; LIFT_DROP] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `&0 < sin(drop t)` ASSUME_TAC THENL
     [MATCH_MP_TAC SIN_POS_PI THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[elliptic_fibre_side] THEN
    ONCE_REWRITE_TAC[GSYM INTEGRAL_RESTRICT_UNIV] THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:real^1` THEN
    REWRITE_TAC[IN_ELIM_THM; IN_INTERVAL_1; LIFT_DROP] THEN
    ASM_CASES_TAC `&2 * r < drop x` THEN ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `drop x < Bb` THEN ASM_REWRITE_TAC[] THENL
     [MP_TAC(SPECL [`2`; `r:real`; `drop x`; `drop t`] FIBRE_ELL_POINT) THEN
      ASM_SIMP_TAC[REAL_LT_IMP_NZ] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      ASM_SIMP_TAC[REAL_ARITH `(&2 - &1) * (x:real) = x`; REAL_DIV_REFL;
                   REAL_LT_IMP_NZ; COMPLEX_MUL_RID];
      SUBGOAL_THEN `(c:real->complex)(drop x) = Cx(&0)`
        (fun th -> REWRITE_TAC[th; COMPLEX_MUL_LZERO; COMPLEX_VEC_0]) THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t:real^1 x:real^1. t IN interval(lift(&0),lift pi) /\
       x IN interval(lift(&2 * r),lift Bb)
       ==> norm((c:real->complex)(drop x) *
                Cx(&4 * pi / r * sin((&2 - &1) * drop t) *
                   acs((&2 * r - drop x * cos(drop t)) /
                       (drop x - &2 * r * cos(drop t)))))
           <= drop(lift(M * (&4 * pi / r * pi)))`
  (LABEL_TAC "BN") THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[IN_INTERVAL_1; LIFT_DROP] THEN
    STRIP_TAC THEN REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN
    ASM_REWRITE_TAC[NORM_POS_LE; REAL_ABS_POS] THEN
    MATCH_MP_TAC FIBRE_ELL_HBOUND THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t:real^1. t IN interval(lift(&0),lift pi)
       ==> (\x:real^1. (c:real->complex)(drop x) *
              Cx(&4 * pi / r * sin((&2 - &1) * drop t) *
                 acs((&2 * r - drop x * cos(drop t)) /
                     (drop x - &2 * r * cos(drop t)))))
           measurable_on interval(lift(&2 * r),lift Bb)`
  (LABEL_TAC "MS") THENL
   [X_GEN_TAC `t:real^1` THEN REWRITE_TAC[IN_INTERVAL_1; LIFT_DROP] THEN
    STRIP_TAC THEN
    MATCH_MP_TAC CONTINUOUS_IMP_MEASURABLE_ON_LEBESGUE_MEASURABLE_SUBSET THEN
    REWRITE_TAC[LEBESGUE_MEASURABLE_INTERVAL] THEN
    SUBGOAL_THEN
     `(\x:real^1. (c:real->complex)(drop x) *
         Cx(&4 * pi / r * sin((&2 - &1) * drop t) *
            acs((&2 * r - drop x * cos(drop t)) /
                (drop x - &2 * r * cos(drop t))))) =
      (\z:real^(1,1)finite_sum.
         (c:real->complex)(drop(sndcart z)) *
         Cx(&4 * pi / r * sin((&2 - &1) * drop(fstcart z)) *
            acs((&2 * r - drop(sndcart z) * cos(drop(fstcart z))) /
                (drop(sndcart z) - &2 * r * cos(drop(fstcart z)))))) o
      (\x. pastecart t x)`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM; FSTCART_PASTECART; SNDCART_PASTECART];
      ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_ON_PASTECART THEN
      REWRITE_TAC[CONTINUOUS_ON_CONST; CONTINUOUS_ON_ID];
      FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP
        (REWRITE_RULE[IMP_CONJ] CONTINUOUS_ON_SUBSET)) THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; FSTCART_PASTECART;
                  SNDCART_PASTECART; IN_INTERVAL_1; LIFT_DROP] THEN
      REPEAT STRIP_TAC THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:real^1. x IN interval(lift(&2 * r),lift Bb)
       ==> (\t:real^1. (c:real->complex)(drop x) *
              Cx(&4 * pi / r * sin((&2 - &1) * drop t) *
                 acs((&2 * r - drop x * cos(drop t)) /
                     (drop x - &2 * r * cos(drop t)))))
           continuous_on interval(lift(&0),lift pi)`
  (LABEL_TAC "CT") THENL
   [X_GEN_TAC `x:real^1` THEN REWRITE_TAC[IN_INTERVAL_1; LIFT_DROP] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `(\t:real^1. (c:real->complex)(drop x) *
         Cx(&4 * pi / r * sin((&2 - &1) * drop t) *
            acs((&2 * r - drop x * cos(drop t)) /
                (drop x - &2 * r * cos(drop t))))) =
      (\z:real^(1,1)finite_sum.
         (c:real->complex)(drop(sndcart z)) *
         Cx(&4 * pi / r * sin((&2 - &1) * drop(fstcart z)) *
            acs((&2 * r - drop(sndcart z) * cos(drop(fstcart z))) /
                (drop(sndcart z) - &2 * r * cos(drop(fstcart z)))))) o
      (\t. pastecart t x)`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM; FSTCART_PASTECART; SNDCART_PASTECART];
      ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_ON_PASTECART THEN
      REWRITE_TAC[CONTINUOUS_ON_CONST; CONTINUOUS_ON_ID];
      FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP
        (REWRITE_RULE[IMP_CONJ] CONTINUOUS_ON_SUBSET)) THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; FSTCART_PASTECART;
                  SNDCART_PASTECART; IN_INTERVAL_1; LIFT_DROP] THEN
      REPEAT STRIP_TAC THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `(\x:real^1. lift(M * (&4 * pi / r * pi))) integrable_on
                interval(lift(&2 * r),lift Bb)` (LABEL_TAC "GI") THENL
   [REWRITE_TAC[INTEGRABLE_ON_OPEN_INTERVAL; INTEGRABLE_CONST]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_ON_EQ THEN
    EXISTS_TAC
     `\t:real^1. integral (interval(lift(&2 * r),lift Bb))
        (\x:real^1. (c:real->complex)(drop x) *
           Cx(&4 * pi / r * sin((&2 - &1) * drop t) *
              acs((&2 * r - drop x * cos(drop t)) /
                  (drop x - &2 * r * cos(drop t)))))` THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC PARAMETRIC_INTEGRAL_CONTINUOUS_ON THEN
    EXISTS_TAC `\x:real^1. lift(M * (&4 * pi / r * pi))` THEN
    ASM_SIMP_TAC[];
    EXISTS_TAC `drop(integral (interval(lift(&2 * r),lift Bb))
                       (\x:real^1. lift(M * (&4 * pi / r * pi))))` THEN
    X_GEN_TAC `th:real` THEN STRIP_TAC THEN
    SUBGOAL_THEN `lift th IN interval(lift(&0),lift pi)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[IN_INTERVAL_1; LIFT_DROP]; ALL_TAC] THEN
    SUBST1_TAC(SYM(SPEC `th:real` (CONJUNCT2 LIFT_DROP))) THEN
    USE_THEN "SL" (fun t -> REWRITE_TAC[GSYM(MATCH_MP t
      (ASSUME `lift th IN interval(lift(&0),lift pi)`))]) THEN
    MATCH_MP_TAC INTEGRAL_NORM_BOUND_INTEGRAL THEN
    ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC MEASURABLE_BOUNDED_BY_INTEGRABLE_IMP_INTEGRABLE THEN
    EXISTS_TAC `\x:real^1. lift(M * (&4 * pi / r * pi))` THEN
    ASM_SIMP_TAC[]]);;

(* If the twisted averages of f over SU(2) on the matrices of determinant r  *)
(* are a continuous profile c with bounded support in inv_frob_sq, then the  *)
(* twisted elliptic transform of f is the elliptic fibre side of c.          *)

let CR_ELLIPTIC_TWISTED_REGULAR_OF_PROFILE = prove
 (`!(f:complex^2^2->complex) (c:real->complex) (b:real) (r:real).
     su2_bi_invariant f /\
     (\x:real^8. f(ring_mat2 (complex(x$1,x$2)) (complex(x$3,x$4))
                             (complex(x$5,x$6)) (complex(x$7,x$8))))
     continuous_on (:real^8) /\
     (\t:real^1. c(drop t)) continuous_on (:real^1) /\
     (!t. b <= abs t ==> c t = Cx(&0)) /\ &0 < r /\
     (!p q r' s. p * s - q * r' = Cx r
                 ==> su2_average
                       (\k:complex^2^2.
                          f(ring_matrix_mul complex_ring
                              (ring_matrix_mul complex_ring
                                 (ring_matrix_inv complex_ring k)
                                 (ring_mat2 p q r' s))
                              (ring_matrix_map cnj k))) =
                     c(inv_frob_sq(ring_mat2 p q r' s)))
     ==> (\th:real^1. twisted_elliptic_transform f r (drop th)) continuous_on
         interval(lift(&0),lift pi) /\
         (?B. !th. &0 < th /\ th < pi
                   ==> norm(twisted_elliptic_transform f r th) <= B)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`f:complex^2^2->complex`; `c:real->complex`; `r:real`]
         FIBRE_TWISTED_AVERAGE_NEG_DET) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!th. &0 < th /\ th < pi
         ==> twisted_elliptic_transform f r th =
             elliptic_fibre_side 0 0 c r th`
  (LABEL_TAC "TE") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`f:complex^2^2->complex`; `c:real->complex`; `r:real`;
                  `th:real`] FIBRE_ELLIPTIC_TRANSFORM_PROFILE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC FIBRE_ELLIPTIC_SIDE_ZERO_ZERO THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `b:real` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`c:real->complex`; `b:real`; `r:real`]
    CR_ELLIPTIC_FIBRE_SIDE_REGULAR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `B:real`)) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_ON_EQ THEN
    EXISTS_TAC `\th:real^1. elliptic_fibre_side 0 0 c r (drop th)` THEN
    ASM_REWRITE_TAC[IN_INTERVAL_1; LIFT_DROP] THEN REPEAT STRIP_TAC THEN
    CONV_TAC SYM_CONV THEN USE_THEN "TE" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    EXISTS_TAC `B:real` THEN ASM_SIMP_TAC[]]);;

(* For ph smooth with compact support and SU(2) bi-invariant the profile is  *)
(* the mean over the central circle of ph on the positive diagonal matrices  *)
(* (FIBRE_TWISTED_AVERAGE_PROFILE), continuous with bounded support.         *)

let CR_ELLIPTIC_TWISTED_TRANSFORM_REGULAR = prove
 (`!ph:complex^2^2->complex.
     smooth_compact_gl2c ph /\ su2_bi_invariant ph
     ==> !r. &0 < r
             ==> (\th:real^1. twisted_elliptic_transform ph r (drop th))
                 continuous_on interval(lift(&0),lift pi) /\
                 (?B. !th. &0 < th /\ th < pi
                           ==> norm(twisted_elliptic_transform ph r th)
                               <= B)`,
  X_GEN_TAC `f:complex^2^2->complex` THEN STRIP_TAC THEN
  X_GEN_TAC `r:real` THEN STRIP_TAC THEN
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
  MATCH_MP_TAC CR_ELLIPTIC_TWISTED_REGULAR_OF_PROFILE THEN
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
    MP_TAC(ISPECL
     [`\g:complex^2^2. Cx(&1 / (&2 * pi)) *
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

(* ========================================================================= *)
(* The two main statements.                                                  *)
(* ========================================================================= *)

(* H5: split matching implies elliptic matching, in the class of the weights *)
(* 0 and 1.                                                                  *)

let CR_SPLIT_IMP_ELLIPTIC = prove
 (`!(ph:complex^2^2->complex) (f0:real^2^2->complex) (f1:real^2^2->complex).
     smooth_compact_gl2c ph /\ su2_bi_invariant ph /\
     smooth_compact_gl2r f0 /\ smooth_compact_gl2r f1 /\
     so2_bi_weight 0 f0 /\ so2_bi_weight 1 f1 /\
     (!a1 a2:real. ~(a1 * a2 = &0)
          ==> split_transform (\x. f0 x + f1 x) a1 a2 =
              twisted_split_transform ph a1 a2)
     ==> !r th:real. &0 < r /\ &0 < th /\ th < pi
           ==> elliptic_transform (\x. f0 x + f1 x) r th =
               twisted_elliptic_transform ph r th`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`f0:real^2^2->complex`; `f1:real^2^2->complex`]
    CR_ELLIPTIC_PAIRING_ZERO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  X_GEN_TAC `r:real` THEN ASM_CASES_TAC `&0 < (r:real)` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`0:num`; `1:num`; `f0:real^2^2->complex`;
                `f1:real^2^2->complex`; `r:real`]
    CR_ELLIPTIC_TRANSFORM_REGULAR_ADD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(SPEC `ph:complex^2^2->complex`
    CR_ELLIPTIC_TWISTED_TRANSFORM_REGULAR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `r:real`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN
  MATCH_MP_TAC CR_ELLIPTIC_CHEBYSHEV_MOMENTS_EQ THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `k:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`k:num`; `r:real`] o check
    (can (find_term ((=) `discrete_series_pairing`)) o concl)) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC `ph:complex^2^2->complex` RT2_K5_I_PAIRING_ZERO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPECL [`k:num`; `r:real`]) THEN
  ASM_REWRITE_TAC[discrete_series_pairing; COMPLEX_SUB_0] THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
  AP_TERM_TAC THEN MATCH_MP_TAC INTEGRAL_EQ THEN X_GEN_TAC `t:real^1` THEN
  DISCH_THEN(K ALL_TAC) THEN BETA_TAC THEN
  ASM_SIMP_TAC[REAL_ENTIRE; REAL_NEG_EQ_0; REAL_EXP_NZ; REAL_LT_IMP_NZ;
               REAL_MUL_LNEG; REAL_MUL_RNEG; REAL_NEG_NEG]);;

(* The elliptic clause of (T): the elliptic transform of the base change     *)
(* b0 ph + b1 ph is the twisted elliptic transform of ph (with CR_BC_CLASS   *)
(* and CR_BC_SPLIT_SUM of cbd_real_abel.ml).                                 *)

let CR_BC_ELLIPTIC = prove
 (`!(ph:complex^2^2->complex).
     smooth_compact_gl2c ph /\ su2_bi_invariant ph
     ==> !r th:real. &0 < r /\ &0 < th /\ th < pi
           ==> elliptic_transform
                 (\x. cbd_real_bc 0 ph x + cbd_real_bc 1 ph x) r th =
               twisted_elliptic_transform ph r th`,
  GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`ph:complex^2^2->complex`;
                `cbd_real_bc 0 (ph:complex^2^2->complex)`;
                `cbd_real_bc 1 (ph:complex^2^2->complex)`]
    CR_SPLIT_IMP_ELLIPTIC) THEN
  MP_TAC(SPECL [`0:num`; `ph:complex^2^2->complex`] CR_BC_CLASS) THEN
  MP_TAC(SPECL [`1:num`; `ph:complex^2^2->complex`] CR_BC_CLASS) THEN
  MP_TAC(SPEC `ph:complex^2^2->complex` CR_BC_SPLIT_SUM) THEN
  ASM_REWRITE_TAC[ARITH] THEN
  DISCH_TAC THEN STRIP_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[]);;

the_interface := cbd_real_elliptic_saved_interface;;
