(* ========================================================================= *)
(* The modular invariant j.                                                  *)
(*                                                                           *)
(*   klein_j z = eisenstein_e 4 z pow 3 / modular_discriminant z             *)
(*                                                                           *)
(* that is, j = E_4^3 / Delta = 1/q + 744 + ..., with q = nome (&1) z, in    *)
(* the classical normalization.                                              *)
(*                                                                           *)
(* Throughout, g z stands for fractional_linear g z with g in group_carrier  *)
(* modular_group, and stabilizers and orbits are group_stabilizer            *)
(* modular_group fractional_linear z and group_orbit modular_group           *)
(* upper_halfplane fractional_linear z, as in Modular/modular_action.ml; rho *)
(* is written out as Cx(--(&1 / &2)) + ii * Cx(sqrt(&3) / &2).               *)
(*                                                                           *)
(* Main results:                                                             *)
(*   HOLOMORPHIC_ON_KLEIN_J, KLEIN_J_FRACTIONAL_LINEAR (with                 *)
(*     KLEIN_J_PERIODIC, KLEIN_J_INVERSION, KLEIN_J_ORBIT): j is holomorphic *)
(*     on the upper half-plane and invariant under the modular group.        *)
(*   LIM_NOME_MUL_KLEIN_J, KLEIN_J_POLE: q j tends to 1 at +i oo (a simple   *)
(*     pole), so that |j| tends to infinity there.                           *)
(*   KLEIN_J_QSERIES, QCOEFFICIENT_NOME_MUL_KLEIN_J: q j is the sum of a     *)
(*     series in powers of q on the upper half-plane, with the coefficients  *)
(*     qcoefficient (&1) (\z. nome (&1) z * klein_j z) n, of which the first *)
(*     two are 1 and 744.                                                    *)
(*   INV_KLEIN_J_NOME_FACTORIZATION: 1 / j is a holomorphic function p of    *)
(*     the nome on a disc around 0, with p(0) = 0 and derivative 1 at 0.     *)
(*   KLEIN_J_SURJECTIVE: j takes every complex value on the upper            *)
(*     half-plane.                                                           *)
(*   KLEIN_J_DEGREE: for every complex number c, the points of the upper     *)
(*     half-plane where j = c form a single orbit, and at each of them the   *)
(*     order of j - c is half the number of elements of the stabilizer.      *)
(*     Hence:                                                                *)
(*   KLEIN_J_EQ, KLEIN_J_FIBRE: j(z) = j(w) iff z and w are in the same      *)
(*     orbit, and the set of the points where j = c is an orbit, so that j   *)
(*     is a bijection from the orbits to the complex numbers;                *)
(*   ZERO_ORDER_KLEIN_J (and ZERO_ORDER_KLEIN_J_CASES, _II, _RHO): the order *)
(*     of j - j(z) at z is half the order of the stabilizer of z, that is, 2 *)
(*     on the orbit of i, 3 on the orbit of rho and 1 elsewhere;             *)
(*   COMPLEX_DERIVATIVE_KLEIN_J_NONZERO, COMPLEX_DERIVATIVE_KLEIN_J_EQ_0:    *)
(*     the derivative of j is not zero at z iff the stabilizer of z is {I,   *)
(*     -I}, and it vanishes exactly on the orbits of i and rho.              *)
(*   MODULAR_INVARIANT_POLYNOMIAL_KLEIN_J: a holomorphic function f on the   *)
(*     upper half-plane that is invariant under the modular group and such   *)
(*     that q^n f is bounded at +i oo is a polynomial of degree at most n in *)
(*     j.                                                                    *)
(*   LIM_NOME_POW_MUL_POLYFUN_KLEIN_J: q^n times a polynomial of degree at   *)
(*     most n in j tends to the coefficient of j^n at +i oo.                 *)
(*   ZERO_ORDER_COMPOSE_KLEIN_J: the order of f o j at z is the order of f   *)
(*     at j(z) times half the number of elements of the stabilizer of z.     *)
(*   KLEIN_J_REPRESENTATIVES: j is a bijection from any set of               *)
(*     representatives of the orbits onto the complex numbers.               *)
(*                                                                           *)
(* Method. Surjectivity: if j omitted the value c, then 1 / (j - c) would be *)
(* an invariant holomorphic function tending to 0 at +i oo, hence constant   *)
(* (MODULAR_INVARIANT_BOUNDED_CONSTANT) and so identically 0.                *)
(*                                                                           *)
(* The degree theorem is proved without contour integration, by a            *)
(* connectedness argument. Call c good if it has the two properties of       *)
(* KLEIN_J_DEGREE. Near a point z0 the function j takes every value c close  *)
(* to j(z0), other than j(z0) itself, at exactly m points, where m is the    *)
(* order of j - j(z0) at z0 (HOLOMORPHIC_LOCAL_VALENCY_GEN). In an invariant *)
(* neighbourhood of z0 (MODULAR_INVARIANT_NEIGHBOURHOOD) these points are    *)
(* simple, have stabilizer {I, -I}, and fall into orbits of e points each,   *)
(* where e is half the order of the stabilizer of z0                         *)
(* (MODULAR_ORBIT_IN_NEIGHBOURHOOD); so they form a single orbit iff m = e   *)
(* (KLEIN_J_LOCAL_ORBITS). If j = j(z0) only on the orbit of z0, then for c  *)
(* near j(z0) every solution of j = c is equivalent to one near z0, because  *)
(* |j| is large for Im z large and the rest of the fundamental domain is     *)
(* compact. If j = c0 on two different orbits, the same holds for all c near *)
(* c0, by the open mapping theorem and MODULAR_DISJOINT_BALLS. Hence being   *)
(* good is a locally constant property of c, and the complex plane is        *)
(* connected. Finally every c of large modulus is good: 1 / j is an          *)
(* injective function of the nome near 0 (INV_KLEIN_J_NOME_FACTORIZATION,    *)
(* which only uses the simple pole of j), so that for Im z large j(z) = j(w) *)
(* only if w - z is an integer, j is injective near z, and the stabilizer of *)
(* z is {I, -I} (MODULAR_STABILIZER_IM_GT_1); and all solutions of j = c are *)
(* equivalent to such points when |c| exceeds the maximum of |j| on the      *)
(* compact part of the fundamental domain.                                   *)
(*                                                                           *)
(* The coefficient 744 is the derivative at 0 of e4(q)^3 /                   *)
(* euler_function(q)^24, where e4 is the power series of E_4, with           *)
(* derivative 240 at 0, and Euler's function has derivative -1 at 0          *)
(* (HAS_COMPLEX_DERIVATIVE_EULER_FUNCTION_AT_ZERO).                          *)
(*                                                                           *)
(* The polynomials: induction on n. If q^(n+1) f tends to a at +i oo, then   *)
(* the function f - a j^(n+1) is again invariant, and q^n times it is        *)
(* bounded at +i oo (HOLOMORPHIC_PERIODIC_DIV_NOME_BOUNDED); for n = 0 the   *)
(* function is constant.                                                     *)
(* ========================================================================= *)

needs "Modular/discriminant.ml";;
needs "Modular/modular_action.ml";;
needs "Multivariate/cauchy.ml";;

prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* The modular invariant: holomorphy and invariance.                         *)
(* ------------------------------------------------------------------------- *)

let klein_j = new_definition
 `klein_j z = eisenstein_e 4 z pow 3 / modular_discriminant z`;;

let HOLOMORPHIC_ON_KLEIN_J = prove
 (`klein_j holomorphic_on upper_halfplane`,
  SUBGOAL_THEN
   `klein_j = \z. eisenstein_e 4 z pow 3 / modular_discriminant z`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; klein_j]; ALL_TAC] THEN
  MATCH_MP_TAC HOLOMORPHIC_ON_DIV THEN
  SIMP_TAC[HOLOMORPHIC_ON_MODULAR_DISCRIMINANT; ETA_AX; IN_UPPER_HALFPLANE;
           MODULAR_DISCRIMINANT_NONZERO] THEN
  MATCH_MP_TAC HOLOMORPHIC_ON_POW THEN
  REWRITE_TAC[ETA_AX; HOLOMORPHIC_ON_EISENSTEIN_E]);;

let CONTINUOUS_ON_KLEIN_J = prove
 (`!s. s SUBSET upper_halfplane ==> klein_j continuous_on s`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
  EXISTS_TAC `upper_halfplane` THEN
  ASM_SIMP_TAC[HOLOMORPHIC_ON_IMP_CONTINUOUS_ON; HOLOMORPHIC_ON_KLEIN_J]);;

let KLEIN_J_FRACTIONAL_LINEAR = prove
 (`!g z. g IN group_carrier modular_group /\ z IN upper_halfplane
         ==> klein_j(fractional_linear g z) = klein_j z`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[klein_j] THEN
  ASM_SIMP_TAC[MODULAR_DISCRIMINANT_FRACTIONAL_LINEAR] THEN
  MP_TAC(SPEC `4` EISENSTEIN_E_MODULAR_FORM) THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[MODULAR_FORMS_LEVEL_ONE] THEN
  DISCH_THEN(MP_TAC o SPECL [`g:int^2^2`; `z:complex`] o
    CONJUNCT1 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[modular_slash; COMPLEX_ZPOW_NUM] THEN
  SUBGOAL_THEN
   `~(automorphy_factor g z = Cx(&0)) /\ ~(modular_discriminant z = Cx(&0))`
  MP_TAC THENL
   [ASM_SIMP_TAC[AUTOMORPHY_FACTOR_NONZERO_MODULAR;
                 MODULAR_DISCRIMINANT_NONZERO; GSYM IN_UPPER_HALFPLANE];
    CONV_TAC COMPLEX_FIELD]);;

let KLEIN_J_ORBIT = prove
 (`!z w. group_orbit modular_group upper_halfplane fractional_linear z w
         ==> klein_j z = klein_j w`,
  REWRITE_TAC[group_orbit] THEN MESON_TAC[KLEIN_J_FRACTIONAL_LINEAR]);;

let KLEIN_J_NOME_EQ = prove
 (`!w z. nome (&1) w = nome (&1) z ==> klein_j w = klein_j z`,
  SIMP_TAC[klein_j; eisenstein_e; MODULAR_DISCRIMINANT_NOME_CEXP]);;

let KLEIN_J_TRANSLATION = prove
 (`!n z. integer n ==> klein_j(z + Cx n) = klein_j z`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC KLEIN_J_NOME_EQ THEN
  MP_TAC(SPECL [`&1`; `z:complex`; `n:real`] NOME_ADD_INTEGER_PERIOD) THEN
  ASM_REWRITE_TAC[REAL_MUL_RID; REAL_OF_NUM_EQ; ARITH_EQ]);;

let KLEIN_J_PERIODIC = prove
 (`!z. klein_j(z + Cx(&1)) = klein_j z`,
  SIMP_TAC[KLEIN_J_TRANSLATION; INTEGER_CLOSED]);;

let KLEIN_J_INVERSION = prove
 (`!z. z IN upper_halfplane ==> klein_j(--inv z) = klein_j z`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`sl2_s`; `z:complex`] KLEIN_J_FRACTIONAL_LINEAR) THEN
  ASM_REWRITE_TAC[MODULAR_GROUP_GENERATORS; FRACTIONAL_LINEAR_S]);;

(* ------------------------------------------------------------------------- *)
(* The simple pole at +i oo.                                                 *)
(* ------------------------------------------------------------------------- *)

let LIM_NOME_MUL_KLEIN_J = prove
 (`((\z. nome (&1) z * klein_j z) --> Cx(&1)) at_im_posinfinity`,
  SUBGOAL_THEN
   `(\z. nome (&1) z * klein_j z) =
    (\z. eisenstein_e 4 z pow 3 / (modular_discriminant z / nome (&1) z))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; klein_j; complex_div; COMPLEX_INV_MUL;
                COMPLEX_INV_INV] THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`at_im_posinfinity`; `\z. eisenstein_e 4 z pow 3`;
    `\z. modular_discriminant z / nome (&1) z`;
    `Cx(&1) pow 3`; `Cx(&1)`] LIM_COMPLEX_DIV) THEN
  REWRITE_TAC[LIM_MODULAR_DISCRIMINANT_DIV_NOME; COMPLEX_POW_ONE;
              COMPLEX_DIV_1; CX_INJ; REAL_OF_NUM_EQ; ARITH_EQ] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  MP_TAC(ISPECL [`at_im_posinfinity`; `eisenstein_e 4`; `Cx(&1)`; `3`]
    LIM_COMPLEX_POW) THEN
  REWRITE_TAC[LIM_EISENSTEIN_E; COMPLEX_POW_ONE]);;

let KLEIN_J_POLE = prove
 (`!B. eventually (\z. B <= norm(klein_j z)) at_im_posinfinity`,
  GEN_TAC THEN
  MP_TAC(SPEC `Cx(abs B + &1)` (MATCH_MP LIM_COMPLEX_LMUL
   (MATCH_MP LIM_NOME_AT_IM_POSINFINITY REAL_LT_01))) THEN
  MP_TAC LIM_NOME_MUL_KLEIN_J THEN
  REWRITE_TAC[LIM_AT_IM_POSINFINITY; EVENTUALLY_AT_IM_POSINFINITY] THEN
  DISCH_THEN(MP_TAC o SPEC `&1 / &2`) THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN
  DISCH_THEN(X_CHOOSE_TAC `b0:real`) THEN
  DISCH_THEN(MP_TAC o SPEC `&1 / &2`) THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN
  DISCH_THEN(X_CHOOSE_TAC `b1:real`) THEN
  EXISTS_TAC `max b0 b1` THEN X_GEN_TAC `z:complex` THEN
  REWRITE_TAC[REAL_MAX_LE] THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o SPEC `z:complex`)) THEN
  ASM_REWRITE_TAC[COMPLEX_MUL_RZERO; dist; COMPLEX_SUB_RZERO] THEN
  REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX;
              REAL_ARITH `abs(abs x + &1) = abs x + &1`] THEN
  DISCH_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `norm(nome (&1) z) * (abs B + &1) <
    norm(nome (&1) z) * norm(klein_j z)`
  MP_TAC THENL
   [REWRITE_TAC[GSYM COMPLEX_NORM_MUL] THEN
    MATCH_MP_TAC(REAL_ARITH
     `!h. a * q < h /\ h < x ==> q * a < x`) THEN
    EXISTS_TAC `&1 / &2` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPEC `&1` COMPLEX_NORM_CX) THEN
    UNDISCH_TAC `norm(nome (&1) z * klein_j z - Cx(&1)) < &1 / &2` THEN
    REWRITE_TAC[REAL_ABS_NUM] THEN CONV_TAC NORM_ARITH;
    SIMP_TAC[REAL_LT_LMUL_EQ; COMPLEX_NORM_NZ; NOME_NZ] THEN
    REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The expansion in powers of the nome: q j = 1 + 744 q + ...                *)
(* ------------------------------------------------------------------------- *)

let KLEIN_J_QSERIES = prove
 (`!z. z IN upper_halfplane
       ==> ((\n. qcoefficient (&1) (\z. nome (&1) z * klein_j z) n *
                 nome (&1) z pow n)
            sums nome (&1) z * klein_j z) (from 0) /\
           ((\n. qcoefficient (&1) (\z. nome (&1) z * klein_j z) n *
                 nome (&1) z pow n / nome (&1) z)
            sums klein_j z) (from 0)`,
  MP_TAC(ISPECL [`&1`; `klein_j`; `&0`; `1`]
    HOLOMORPHIC_PERIODIC_QSERIES_POLE) THEN
  REWRITE_TAC[REAL_LT_01; GSYM upper_halfplane; HOLOMORPHIC_ON_KLEIN_J;
              KLEIN_J_PERIODIC; COMPLEX_POW_1; IN_UPPER_HALFPLANE] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  MATCH_MP_TAC LIM_IMP_EVENTUALLY_BOUNDED THEN EXISTS_TAC `Cx(&1)` THEN
  REWRITE_TAC[LIM_NOME_MUL_KLEIN_J]);;

let QCOEFFICIENT_NOME_MUL_KLEIN_J = prove
 (`qcoefficient (&1) (\z. nome (&1) z * klein_j z) 0 = Cx(&1) /\
   qcoefficient (&1) (\z. nome (&1) z * klein_j z) 1 = Cx(&744)`,
  MP_TAC(ISPECL
   [`&1`; `eisenstein_e 4`; `qcoefficient (&1) (eisenstein_e 4)`; `&0`]
   QSERIES_POWER_SERIES) THEN
  REWRITE_TAC[REAL_LT_01; real_div; REAL_MUL_LZERO; REAL_MUL_RZERO;
              REAL_NEG_0; REAL_EXP_0] THEN
  ANTS_TAC THENL
   [MP_TAC(ISPECL
     [`&4:int`; `group_carrier modular_group`; `eisenstein_e 4`]
     MODULAR_FORMS_QSERIES) THEN
    SIMP_TAC[MODULAR_GROUP_GENERATORS; EISENSTEIN_E_MODULAR_FORM; ARITH;
             IN_UPPER_HALFPLANE];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:complex->complex`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
     (CONJUNCTS_THEN2 (LABEL_TAC "taylor") ASSUME_TAC)))) THEN
  SUBGOAL_THEN
   `g(Cx(&0)) = Cx(&1) /\
    (g has_complex_derivative Cx(&240)) (at(Cx(&0)))`
  STRIP_ASSUME_TAC THENL
   [REMOVE_THEN "taylor" (fun th ->
      MP_TAC(SPEC `1` th) THEN MP_TAC(SPEC `0` th)) THEN
    REWRITE_TAC[QCOEFFICIENT_EISENSTEIN_E; higher_complex_derivative;
                HIGHER_COMPLEX_DERIVATIVE_1; DIVISOR_SUM_1;
                BERNOULLI_CONV `bernoulli 4 (&0)`] THEN
    CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
    REWRITE_TAC[COMPLEX_DIV_1; CX_NEG; COMPLEX_NEG_NEG; COMPLEX_MUL_RID] THEN
    DISCH_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_REWRITE_TAC[HAS_COMPLEX_DERIVATIVE_DIFFERENTIABLE] THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT THEN
    EXISTS_TAC `ball(Cx(&0),&1)` THEN
    ASM_REWRITE_TAC[OPEN_BALL; CENTRE_IN_BALL; REAL_LT_01];
    ALL_TAC] THEN
  ABBREV_TAC
   `G = \q. (g:complex->complex) q pow 3 / euler_function q pow 24` THEN
  SUBGOAL_THEN `G holomorphic_on ball(Cx(&0),&1)` ASSUME_TAC THENL
   [EXPAND_TAC "G" THEN MATCH_MP_TAC HOLOMORPHIC_ON_DIV THEN
    SIMP_TAC[COMPLEX_POW_EQ_0; COMPLEX_IN_BALL_0;
             EULER_FUNCTION_NONZERO] THEN
    CONJ_TAC THEN MATCH_MP_TAC HOLOMORPHIC_ON_POW THEN
    ASM_REWRITE_TAC[ETA_AX; HOLOMORPHIC_ON_EULER_FUNCTION];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `qcoefficient (&1) (\z. nome (&1) z * klein_j z) =
    \n. higher_complex_derivative n G (Cx(&0)) / Cx(&(FACT n))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC QCOEFFICIENT_UNIQUE THEN EXISTS_TAC `&0` THEN
    REWRITE_TAC[REAL_LT_01] THEN X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`G:complex->complex`; `Cx(&0)`; `nome (&1) z`; `&1`]
     HOLOMORPHIC_POWER_SERIES) THEN
    ASM_SIMP_TAC[COMPLEX_IN_BALL_0; NORM_NOME_LT_1; REAL_LT_01;
                 COMPLEX_SUB_RZERO] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    EXPAND_TAC "G" THEN
    ASM_SIMP_TAC[klein_j; MODULAR_DISCRIMINANT_EULER_FUNCTION] THEN
    SUBGOAL_THEN
     `~(nome (&1) z = Cx(&0)) /\
      ~(euler_function(nome (&1) z) pow 24 = Cx(&0))`
    MP_TAC THENL
     [ASM_SIMP_TAC[NOME_NZ; COMPLEX_POW_EQ_0; EULER_FUNCTION_NONZERO;
                   NORM_NOME_LT_1; REAL_LT_01];
      CONV_TAC COMPLEX_FIELD];
    ALL_TAC] THEN
  REWRITE_TAC[higher_complex_derivative; HIGHER_COMPLEX_DERIVATIVE_1] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[COMPLEX_DIV_1] THEN
  CONJ_TAC THENL
   [EXPAND_TAC "G" THEN
    ASM_REWRITE_TAC[EULER_FUNCTION_0; COMPLEX_POW_ONE; COMPLEX_DIV_1];
    ALL_TAC] THEN
  MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_DERIVATIVE THEN EXPAND_TAC "G" THEN
  MP_TAC(ISPECL
   [`\q. (g:complex->complex) q pow 3`;
    `Cx(&3) * (g:complex->complex) (Cx(&0)) pow (3 - 1) * Cx(&240)`;
    `\q. euler_function q pow 24`;
    `Cx(&24) * euler_function (Cx(&0)) pow (24 - 1) * --Cx(&1)`;
    `Cx(&0)`] HAS_COMPLEX_DERIVATIVE_DIV_AT) THEN
  ASM_SIMP_TAC[HAS_COMPLEX_DERIVATIVE_POW_AT;
               HAS_COMPLEX_DERIVATIVE_EULER_FUNCTION_AT_ZERO] THEN
  REWRITE_TAC[EULER_FUNCTION_0; COMPLEX_POW_ONE; COMPLEX_DIV_1;
              COMPLEX_MUL_LID; COMPLEX_MUL_RID] THEN
  ANTS_TAC THENL [CONV_TAC COMPLEX_RING; ALL_TAC] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* Surjectivity.                                                             *)
(* ------------------------------------------------------------------------- *)

let LIM_INV_KLEIN_J_SUB = prove
 (`!c. ((\z. inv(klein_j z - c)) --> Cx(&0)) at_im_posinfinity`,
  GEN_TAC THEN REWRITE_TAC[LIM_AT_IM_POSINFINITY] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  MP_TAC(SPEC `norm(c:complex) + inv e + &1` KLEIN_J_POLE) THEN
  REWRITE_TAC[EVENTUALLY_AT_IM_POSINFINITY] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `b:real` THEN
  MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `z:complex` THEN
  DISCH_THEN(fun th -> DISCH_TAC THEN MP_TAC th) THEN
  ASM_REWRITE_TAC[dist; COMPLEX_SUB_RZERO; COMPLEX_NORM_INV] THEN
  DISCH_TAC THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM REAL_INV_INV] THEN
  MATCH_MP_TAC REAL_LT_INV2 THEN ASM_REWRITE_TAC[REAL_LT_INV_EQ] THEN
  POP_ASSUM MP_TAC THEN CONV_TAC NORM_ARITH);;

let KLEIN_J_SURJECTIVE = prove
 (`!c. ?z. z IN upper_halfplane /\ klein_j z = c`,
  GEN_TAC THEN MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
  DISCH_THEN(ASSUME_TAC o
    REWRITE_RULE[NOT_EXISTS_THM; TAUT `~(p /\ q) <=> p ==> ~q`]) THEN
  MP_TAC(SPEC `\z. inv(klein_j z - c)`
    MODULAR_INVARIANT_BOUNDED_CONSTANT) THEN
  REWRITE_TAC[NOT_IMP] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC HOLOMORPHIC_ON_INV THEN
    ASM_SIMP_TAC[COMPLEX_SUB_0] THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_SUB THEN
    REWRITE_TAC[HOLOMORPHIC_ON_CONST; ETA_AX; HOLOMORPHIC_ON_KLEIN_J];
    SIMP_TAC[KLEIN_J_FRACTIONAL_LINEAR];
    MATCH_MP_TAC LIM_IMP_EVENTUALLY_BOUNDED THEN EXISTS_TAC `Cx(&0)` THEN
    REWRITE_TAC[LIM_INV_KLEIN_J_SUB];
    DISCH_THEN(X_CHOOSE_TAC `a:complex`) THEN
    SUBGOAL_THEN `a = Cx(&0)` SUBST_ALL_TAC THENL
     [MATCH_MP_TAC(ISPEC `at_im_posinfinity` LIM_UNIQUE) THEN
      EXISTS_TAC `\z. inv(klein_j z - c)` THEN
      REWRITE_TAC[TRIVIAL_LIMIT_AT_IM_POSINFINITY; LIM_INV_KLEIN_J_SUB] THEN
      MATCH_MP_TAC LIM_EVENTUALLY THEN
      MP_TAC EVENTUALLY_AT_IM_POSINFINITY_UPPER_HALFPLANE THEN
      MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
      ASM_SIMP_TAC[];
      FIRST_X_ASSUM(MP_TAC o SPEC `ii`) THEN
      ASM_SIMP_TAC[II_IN_UPPER_HALFPLANE; COMPLEX_INV_EQ_0;
                   COMPLEX_SUB_0]]]);;

let KLEIN_J_SURJECTIVE_FUNDAMENTAL_DOMAIN = prove
 (`!c. ?z. z IN modular_fundamental_domain /\ klein_j z = c`,
  GEN_TAC THEN
  X_CHOOSE_THEN `z:complex` STRIP_ASSUME_TAC
   (SPEC `c:complex` KLEIN_J_SURJECTIVE) THEN
  FIRST_ASSUM(X_CHOOSE_THEN `g:int^2^2` STRIP_ASSUME_TAC o
    MATCH_MP MODULAR_FUNDAMENTAL_DOMAIN_EXISTS) THEN
  EXISTS_TAC `fractional_linear g z` THEN
  ASM_SIMP_TAC[KLEIN_J_FRACTIONAL_LINEAR]);;

let KLEIN_J_NONCONSTANT = prove
 (`!c. ?z. z IN upper_halfplane /\ ~(klein_j z = c)`,
  GEN_TAC THEN MP_TAC(SPEC `c + Cx(&1)` KLEIN_J_SURJECTIVE) THEN
  MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING);;

let KLEIN_J_NOT_EVENTUALLY_CONST = prove
 (`!z c. z IN upper_halfplane
         ==> ~(eventually (\w. klein_j w = c) (at z))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC HOLOMORPHIC_NOT_EVENTUALLY_CONST THEN
  EXISTS_TAC `upper_halfplane` THEN
  ASM_REWRITE_TAC[OPEN_UPPER_HALFPLANE; CONNECTED_UPPER_HALFPLANE;
                  HOLOMORPHIC_ON_KLEIN_J] THEN
  MESON_TAC[KLEIN_J_NONCONSTANT]);;

(* ------------------------------------------------------------------------- *)
(* The reciprocal of j as a function of the nome near 0.                     *)
(* ------------------------------------------------------------------------- *)

let INV_KLEIN_J_NOME_FACTORIZATION = prove
 (`?p r. &0 < r /\ p holomorphic_on ball(Cx(&0),r) /\
         p(Cx(&0)) = Cx(&0) /\
         (p has_complex_derivative Cx(&1)) (at(Cx(&0))) /\
         !z. z IN upper_halfplane /\ nome (&1) z IN ball(Cx(&0),r)
             ==> inv(klein_j z) = p(nome (&1) z)`,
  MP_TAC(SPEC `&1` KLEIN_J_POLE) THEN
  REWRITE_TAC[EVENTUALLY_AT_IM_POSINFINITY] THEN
  DISCH_THEN(X_CHOOSE_TAC `b0:real`) THEN
  ABBREV_TAC `b = max b0 (&0)` THEN
  SUBGOAL_THEN
   `!z. b < Im z ==> z IN upper_halfplane /\ ~(klein_j z = Cx(&0))`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:complex` THEN EXPAND_TAC "b" THEN
    REWRITE_TAC[REAL_MAX_LT; IN_UPPER_HALFPLANE] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `z:complex`) THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE; COMPLEX_NORM_0] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`&1`; `\z. inv(klein_j z)`; `b:real`]
    HOLOMORPHIC_PERIODIC_FACTORIZATION_BOUNDED) THEN
  REWRITE_TAC[REAL_LT_01; KLEIN_J_PERIODIC] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC HOLOMORPHIC_ON_INV THEN
      ASM_SIMP_TAC[IN_ELIM_THM] THEN
      MATCH_MP_TAC HOLOMORPHIC_ON_SUBSET THEN
      EXISTS_TAC `upper_halfplane` THEN
      ASM_SIMP_TAC[HOLOMORPHIC_ON_KLEIN_J; SUBSET; IN_ELIM_THM];
      MATCH_MP_TAC LIM_IMP_EVENTUALLY_BOUNDED THEN EXISTS_TAC `Cx(&0)` THEN
      MP_TAC(SPEC `Cx(&0)` LIM_INV_KLEIN_J_SUB) THEN
      REWRITE_TAC[COMPLEX_SUB_RZERO]];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `p:complex->complex` THEN
  STRIP_TAC THEN EXISTS_TAC `exp(--(&2 * pi * b / &1))` THEN
  ASM_SIMP_TAC[REAL_EXP_POS_LT; NOME_IN_BALL; REAL_LT_01] THEN
  SUBGOAL_THEN `((\q. p q / q) --> Cx(&1)) (at(Cx(&0)))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`&1`; `\q. (p:complex->complex) q / q`; `Cx(&1)`]
      LIM_AT_IM_POSINFINITY_NOME) THEN
    REWRITE_TAC[REAL_LT_01] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC LIM_TRANSFORM_EVENTUALLY THEN
    EXISTS_TAC `\z. inv(nome (&1) z * klein_j z)` THEN CONJ_TAC THENL
     [REWRITE_TAC[EVENTUALLY_AT_IM_POSINFINITY_LT] THEN
      EXISTS_TAC `b:real` THEN X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(fun th ->
        REWRITE_TAC[GSYM(MATCH_MP th (ASSUME `b < Im z`))]) THEN
      REWRITE_TAC[COMPLEX_INV_MUL; complex_div; COMPLEX_MUL_SYM];
      GEN_REWRITE_TAC LAND_CONV [GSYM COMPLEX_INV_1] THEN
      MATCH_MP_TAC LIM_COMPLEX_INV THEN
      REWRITE_TAC[LIM_NOME_MUL_KLEIN_J; CX_INJ; REAL_OF_NUM_EQ; ARITH_EQ]];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [MATCH_MP_TAC(ISPEC `at(Cx(&0))` LIM_UNIQUE) THEN
    EXISTS_TAC `p:complex->complex` THEN
    REWRITE_TAC[TRIVIAL_LIMIT_AT] THEN CONJ_TAC THENL
     [REWRITE_TAC[GSYM CONTINUOUS_AT] THEN
      MATCH_MP_TAC COMPLEX_DIFFERENTIABLE_IMP_CONTINUOUS_AT THEN
      MATCH_MP_TAC HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT THEN
      EXISTS_TAC `ball(Cx(&0),exp(--(&2 * pi * b / &1)))` THEN
      ASM_REWRITE_TAC[OPEN_BALL; CENTRE_IN_BALL; REAL_EXP_POS_LT];
      MP_TAC(ISPECL [`&1`; `p:complex->complex`; `Cx(&0)`]
        LIM_AT_IM_POSINFINITY_NOME) THEN
      REWRITE_TAC[REAL_LT_01] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC LIM_TRANSFORM_EVENTUALLY THEN
      EXISTS_TAC `\z. inv(klein_j z)` THEN CONJ_TAC THENL
       [REWRITE_TAC[EVENTUALLY_AT_IM_POSINFINITY_LT] THEN
        EXISTS_TAC `b:real` THEN ASM_REWRITE_TAC[];
        MP_TAC(SPEC `Cx(&0)` LIM_INV_KLEIN_J_SUB) THEN
        REWRITE_TAC[COMPLEX_SUB_RZERO]]];
    DISCH_TAC THEN
    ASM_REWRITE_TAC[HAS_COMPLEX_DERIVATIVE_AT; COMPLEX_SUB_RZERO]]);;

(* ------------------------------------------------------------------------- *)
(* The orders of the values of j are the same along an orbit, and the local  *)
(* picture: near z0 the function takes each value close to j(z0) at m points *)
(* that fall into orbits of e points each, where m is the order of           *)
(* j - j(z0) at z0 and e is half the order of the stabilizer of z0.          *)
(* ------------------------------------------------------------------------- *)

let ZERO_ORDER_KLEIN_J_ORBIT = prove
 (`!c z w. group_orbit modular_group upper_halfplane fractional_linear z w
           ==> zero_order (\x. klein_j x - c) w =
               zero_order (\x. klein_j x - c) z`,
  REPEAT GEN_TAC THEN REWRITE_TAC[group_orbit] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `g:int^2^2` STRIP_ASSUME_TAC))) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
  MP_TAC(ISPECL
   [`\x. klein_j x - c`; `fractional_linear g`; `upper_halfplane`;
    `upper_halfplane`; `z:complex`] ZERO_ORDER_COMPOSE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[OPEN_UPPER_HALFPLANE;
                 HOLOMORPHIC_ON_FRACTIONAL_LINEAR_MODULAR] THEN
    CONJ_TAC THENL
     [ASM_MESON_TAC[COMPLEX_DERIVATIVE_FRACTIONAL_LINEAR_MODULAR];
      MATCH_MP_TAC HOLOMORPHIC_ON_SUB THEN
      REWRITE_TAC[HOLOMORPHIC_ON_CONST; ETA_AX; HOLOMORPHIC_ON_KLEIN_J]];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC ZERO_ORDER_TRANSFORM THEN EXISTS_TAC `upper_halfplane` THEN
  ASM_SIMP_TAC[OPEN_UPPER_HALFPLANE; o_THM; KLEIN_J_FRACTIONAL_LINEAR]);;

let KLEIN_J_LOCAL_ORBITS = prove
 (`!z0. z0 IN upper_halfplane
        ==> ?u d. open u /\ z0 IN u /\ u SUBSET upper_halfplane /\ &0 < d /\
                  !c. c IN ball(klein_j z0,d) /\ ~(c = klein_j z0)
                      ==> (?z. z IN u /\ klein_j z = c) /\
                          (!z. z IN u /\ klein_j z = c
                               ==> zero_order (\w. klein_j w - c) z = 1 /\
                                   CARD(group_stabilizer modular_group
                                          fractional_linear z) = 2) /\
                          ((!z w. z IN u /\ w IN u /\
                                  klein_j z = c /\ klein_j w = c
                                  ==> group_orbit modular_group
                                        upper_halfplane fractional_linear
                                        z w) <=>
                           zero_order (\w. klein_j w - klein_j z0) z0 =
                           CARD(group_stabilizer modular_group
                                  fractional_linear z0) DIV 2)`,
  X_GEN_TAC `z0:complex` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`klein_j`; `upper_halfplane`; `z0:complex`]
    HOLOMORPHIC_LOCAL_VALENCY_GEN) THEN
  ASM_SIMP_TAC[OPEN_UPPER_HALFPLANE; HOLOMORPHIC_ON_KLEIN_J;
               KLEIN_J_NOT_EVENTUALLY_CONST] THEN
  DISCH_THEN(X_CHOOSE_THEN `u0:complex->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPEC `u0:complex->bool` OPEN_CONTAINS_BALL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `z0:complex`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:real` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`z0:complex`; `e:real`] MODULAR_INVARIANT_NEIGHBOURHOOD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:complex->bool` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `u:complex->bool`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM SET_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`u:complex->bool`; `d:real`] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `c:complex` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `c:complex`) THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `m = zero_order (\z. klein_j z - klein_j z0) z0` THEN
  ABBREV_TAC
   `k = CARD(group_stabilizer modular_group fractional_linear z0) DIV 2` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `~(m = 0)` ASSUME_TAC THENL
   [EXPAND_TAC "m" THEN MATCH_MP_TAC ZERO_ORDER_SUB_NZ THEN
    EXISTS_TAC `upper_halfplane` THEN
    ASM_SIMP_TAC[OPEN_UPPER_HALFPLANE; HOLOMORPHIC_ON_KLEIN_J;
                 KLEIN_J_NOT_EVENTUALLY_CONST];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN u /\ klein_j z = c
        ==> CARD(group_stabilizer modular_group fractional_linear z) = 2 /\
            {w | w IN u /\
                 group_orbit modular_group upper_halfplane fractional_linear
                   z w} HAS_SIZE k /\
            {w | w IN u /\
                 group_orbit modular_group upper_halfplane fractional_linear
                   z w} SUBSET
            {w | w IN u /\ klein_j w = c}`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:complex` THEN STRIP_TAC THEN
    MP_TAC(SPECL [`u:complex->bool`; `z0:complex`; `z:complex`]
      MODULAR_ORBIT_IN_NEIGHBOURHOOD) THEN
    ASM_REWRITE_TAC[] THEN
    ANTS_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN UNDISCH_TAC `~(c = klein_j z0)` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT2)) THEN
    REPEAT CONJ_TAC THENL
     [MP_TAC(SPEC `z:complex` MODULAR_STABILIZER_EQ_TRIVIAL) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM SET_TAC[];
      ASM_REWRITE_TAC[];
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_SMT_TAC[KLEIN_J_ORBIT]];
    ALL_TAC] THEN
  SUBGOAL_THEN `?z. z IN u /\ klein_j z = c` ASSUME_TAC THENL
   [UNDISCH_TAC `{z | z IN u /\ klein_j z = c} HAS_SIZE m` THEN
    ASM_CASES_TAC `{z | z IN u /\ klein_j z = c} = {}` THENL
     [ASM_REWRITE_TAC[HAS_SIZE; CARD_CLAUSES] THEN ASM_MESON_TAC[];
      DISCH_THEN(K ALL_TAC) THEN ASM SET_TAC[]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `z1:complex` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(LABEL_TAC "orb" o check (is_forall o concl)) THEN
  EQ_TAC THENL
   [DISCH_THEN(LABEL_TAC "one") THEN
    USE_THEN "orb" (MP_TAC o SPEC `z1:complex`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2) THEN
    SUBGOAL_THEN
     `{w | w IN u /\
           group_orbit modular_group upper_halfplane fractional_linear
             z1 w} =
      {w | w IN u /\ klein_j w = c}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `w:complex` THEN
      EQ_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
       [ASM_SMT_TAC[KLEIN_J_ORBIT];
        USE_THEN "one" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      UNDISCH_TAC `{z | z IN u /\ klein_j z = c} HAS_SIZE m` THEN
      SIMP_TAC[HAS_SIZE] THEN MESON_TAC[]];
    DISCH_TAC THEN MAP_EVERY X_GEN_TAC [`z:complex`; `w:complex`] THEN
    STRIP_TAC THEN
    USE_THEN "orb" (MP_TAC o SPEC `z:complex`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2) THEN
    UNDISCH_TAC `{z | z IN u /\ klein_j z = c} HAS_SIZE m` THEN
    ASM_REWRITE_TAC[HAS_SIZE] THEN REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`{w | w IN u /\
            group_orbit modular_group upper_halfplane fractional_linear
              z w}`;
      `{w | w IN u /\ klein_j w = c}`] CARD_SUBSET_EQ) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `w:complex`) THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The degree theorem: the points where j takes a given value c form a       *)
(* single orbit (they exist by KLEIN_J_SURJECTIVE), and at each of them the  *)
(* order of j - c is half the order of the stabilizer. This holds for c of   *)
(* large modulus (lemma_large), by the behaviour of j at +i oo (lemma_inf),  *)
(* and it is a locally constant property of c (lemma_local), by the local    *)
(* picture and a compactness argument (lemma_proper); the complex plane is   *)
(* connected (lemma_conn).                                                   *)
(* ------------------------------------------------------------------------- *)

let KLEIN_J_DEGREE = prove
 (`!c. (!z w. z IN upper_halfplane /\ w IN upper_halfplane /\
              klein_j z = c /\ klein_j w = c
              ==> group_orbit modular_group upper_halfplane
                    fractional_linear z w) /\
       (!z. z IN upper_halfplane /\ klein_j z = c
            ==> zero_order (\w. klein_j w - c) z =
                CARD(group_stabilizer modular_group fractional_linear z)
                DIV 2)`,
  let lemma_conn = prove
   (`!P. (?a:complex. P a) /\
         (!a. ?d. &0 < d /\ !c. c IN ball(a,d) ==> (P c <=> P a))
         ==> !c. P c`,
    GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`P:complex->bool`; `(:complex)`]
      CONNECTED_INDUCTION_SIMPLE) THEN
    REWRITE_TAC[CONNECTED_UNIV; IN_UNIV; SUBTOPOLOGY_UNIV; GSYM OPEN_IN] THEN
    ANTS_TAC THENL
     [X_GEN_TAC `c0:complex` THEN
      FIRST_X_ASSUM(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC o
        SPEC `c0:complex`) THEN
      EXISTS_TAC `ball(c0:complex,d)` THEN
      ASM_REWRITE_TAC[OPEN_BALL; CENTRE_IN_BALL] THEN ASM_MESON_TAC[];
      ASM_MESON_TAC[]])
  and lemma_inf = prove
   (`?b. &1 <= b /\
         (!z w. b < Im z /\ b < Im w /\ klein_j z = klein_j w
                ==> ?n. integer n /\ w = z + Cx n) /\
         (!z. b < Im z ==> zero_order (\w. klein_j w - klein_j z) z = 1)`,
    X_CHOOSE_THEN `p:complex->complex` (X_CHOOSE_THEN `r:real`
      STRIP_ASSUME_TAC) INV_KLEIN_J_NOME_FACTORIZATION THEN
    MP_TAC(ISPECL [`p:complex->complex`; `ball(Cx(&0),r)`; `Cx(&0)`]
      HAS_COMPLEX_DERIVATIVE_LOCALLY_INJECTIVE) THEN
    ASM_REWRITE_TAC[OPEN_BALL; CENTRE_IN_BALL] THEN
    ANTS_TAC THENL
     [FIRST_ASSUM(SUBST1_TAC o
        MATCH_MP HAS_COMPLEX_DERIVATIVE_DERIVATIVE) THEN
      REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ; ARITH_EQ];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `t:complex->bool` (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "inj")))) THEN
    MP_TAC(ISPEC `t:complex->bool` OPEN_CONTAINS_BALL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `Cx(&0)`) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `e:real` STRIP_ASSUME_TAC) THEN
    MP_TAC(MATCH_MP LIM_NOME_AT_IM_POSINFINITY REAL_LT_01) THEN
    REWRITE_TAC[LIM_AT_IM_POSINFINITY] THEN
    DISCH_THEN(MP_TAC o SPEC `min e r`) THEN
    ASM_REWRITE_TAC[REAL_LT_MIN] THEN
    DISCH_THEN(X_CHOOSE_THEN `b0:real` (LABEL_TAC "nome")) THEN
    ABBREV_TAC `b = max b0 (&1)` THEN
    SUBGOAL_THEN
     `!z. b < Im z
          ==> z IN upper_halfplane /\ nome (&1) z IN t /\
              inv(klein_j z) = p(nome (&1) z)`
    (LABEL_TAC "fact") THENL
     [X_GEN_TAC `z:complex` THEN EXPAND_TAC "b" THEN
      REWRITE_TAC[REAL_MAX_LT] THEN STRIP_TAC THEN
      REMOVE_THEN "nome" (MP_TAC o SPEC `z:complex`) THEN
      ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN STRIP_TAC THEN
      SUBGOAL_THEN `z IN upper_halfplane` ASSUME_TAC THENL
       [REWRITE_TAC[IN_UPPER_HALFPLANE] THEN ASM_REAL_ARITH_TAC;
        ALL_TAC] THEN
      ASM_SMT_TAC[SUBSET; IN_BALL; DIST_SYM];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!z w. b < Im z /\ b < Im w /\ klein_j z = klein_j w
            ==> ?n. integer n /\ w = z + Cx n`
    (LABEL_TAC "trans") THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(SPECL [`&1`; `w:complex`; `z:complex`] NOME_EQ) THEN
      REWRITE_TAC[REAL_OF_NUM_EQ; ARITH_EQ; REAL_MUL_RID] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      USE_THEN "inj" MATCH_MP_TAC THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    EXISTS_TAC `b:real` THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [EXPAND_TAC "b" THEN REAL_ARITH_TAC; ALL_TAC] THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    MATCH_MP_TAC ZERO_ORDER_INJECTIVE THEN
    EXISTS_TAC `ball(z:complex,&1 / &2) INTER {w | Im w > b}` THEN
    SIMP_TAC[OPEN_INTER; OPEN_BALL; OPEN_HALFSPACE_IM_GT] THEN
    ASM_REWRITE_TAC[IN_INTER; IN_ELIM_THM; CENTRE_IN_BALL; real_gt] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN CONJ_TAC THENL
     [MATCH_MP_TAC HOLOMORPHIC_ON_SUBSET THEN
      EXISTS_TAC `upper_halfplane` THEN
      ASM_SIMP_TAC[HOLOMORPHIC_ON_KLEIN_J; SUBSET; IN_INTER; IN_ELIM_THM];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`w1:complex`; `w2:complex`] THEN
    REWRITE_TAC[IN_BALL] THEN STRIP_TAC THEN
    REMOVE_THEN "trans" (MP_TAC o SPECL [`w1:complex`; `w2:complex`]) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `n:real` STRIP_ASSUME_TAC) THEN
    ASM_CASES_TAC `n = &0` THENL
     [ASM_REWRITE_TAC[COMPLEX_ADD_RID]; ALL_TAC] THEN
    MP_TAC(SPEC `n:real` REAL_ABS_INTEGER_LEMMA) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `abs n = norm(w2 - w1:complex)` SUBST1_TAC THENL
     [ASM_REWRITE_TAC[COMPLEX_ADD_SUB; COMPLEX_NORM_CX]; ALL_TAC] THEN
    MAP_EVERY UNDISCH_TAC
     [`dist(z:complex,w1) < &1 / &2`; `dist(z:complex,w2) < &1 / &2`] THEN
    CONV_TAC NORM_ARITH) in
  let lemma_large = prove
   (`?B. !c. B < norm c
             ==> (!z w. z IN upper_halfplane /\ w IN upper_halfplane /\
                        klein_j z = c /\ klein_j w = c
                        ==> group_orbit modular_group upper_halfplane
                              fractional_linear z w) /\
                 (!z. z IN upper_halfplane /\ klein_j z = c
                      ==> zero_order (\w. klein_j w - c) z =
                          CARD(group_stabilizer modular_group
                                 fractional_linear z) DIV 2)`,
    X_CHOOSE_THEN `b:real` (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
     (LABEL_TAC "trans") (LABEL_TAC "simple"))) lemma_inf THEN
    MP_TAC(ISPECL
     [`klein_j`; `{z | z IN modular_fundamental_domain /\ Im z <= b}`]
     COMPACT_CONTINUOUS_IMAGE) THEN
    REWRITE_TAC[COMPACT_MODULAR_FUNDAMENTAL_DOMAIN_IM_LE] THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_ON_KLEIN_J THEN
      MP_TAC MODULAR_FUNDAMENTAL_DOMAIN_SUBSET_UPPER_HALFPLANE THEN
      SET_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o MATCH_MP COMPACT_IMP_BOUNDED) THEN
    REWRITE_TAC[bounded; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `B:real` THEN
    DISCH_THEN(LABEL_TAC "bound") THEN
    X_GEN_TAC `c:complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `!z. z IN upper_halfplane /\ klein_j z = c
          ==> ?w. group_orbit modular_group upper_halfplane
                    fractional_linear z w /\
                  b < Im w /\ klein_j w = c`
    (LABEL_TAC "red") THENL
     [X_GEN_TAC `z:complex` THEN STRIP_TAC THEN
      MP_TAC(SPEC `z:complex` MODULAR_FUNDAMENTAL_DOMAIN_EXISTS) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `g:int^2^2` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `fractional_linear g z` THEN
      ASM_SIMP_TAC[MODULAR_ORBIT_FRACTIONAL_LINEAR;
                   KLEIN_J_FRACTIONAL_LINEAR] THEN
      REWRITE_TAC[GSYM REAL_NOT_LE] THEN DISCH_TAC THEN
      REMOVE_THEN "bound" (MP_TAC o SPEC `fractional_linear g z`) THEN
      ASM_SIMP_TAC[KLEIN_J_FRACTIONAL_LINEAR] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`z1:complex`; `z2:complex`] THEN STRIP_TAC THEN
      REMOVE_THEN "red" (fun th ->
        MP_TAC(SPEC `z2:complex` th) THEN MP_TAC(SPEC `z1:complex` th)) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `w1:complex` STRIP_ASSUME_TAC) THEN
      DISCH_THEN(X_CHOOSE_THEN `w2:complex` STRIP_ASSUME_TAC) THEN
      SUBGOAL_THEN
       `group_orbit modular_group upper_halfplane fractional_linear w1 w2`
      ASSUME_TAC THENL
       [REMOVE_THEN "trans" (MP_TAC o SPECL [`w1:complex`; `w2:complex`]) THEN
        ASM_REWRITE_TAC[] THEN
        DISCH_THEN(X_CHOOSE_THEN `n:real` STRIP_ASSUME_TAC) THEN
        MP_TAC(SPECL
         [`ring_mat2 (&1) (int_of_real n) (&0) (&1):int^2^2`; `w1:complex`]
         MODULAR_ORBIT_FRACTIONAL_LINEAR) THEN
        ASM_SIMP_TAC[MODULAR_GROUP_TRANSLATION; FRACTIONAL_LINEAR_TRANSLATION;
                     REAL_OF_INT_OF_REAL] THEN
        DISCH_THEN MATCH_MP_TAC THEN ASM_MESON_TAC[GROUP_ORBIT_IN_SET];
        ASM_MESON_TAC[GROUP_ORBIT_SYM; GROUP_ORBIT_TRANS;
                      GROUP_ACTION_FRACTIONAL_LINEAR]];
      X_GEN_TAC `z:complex` THEN STRIP_TAC THEN
      REMOVE_THEN "red" (MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `w:complex` STRIP_ASSUME_TAC) THEN
      MP_TAC(SPECL [`c:complex`; `z:complex`; `w:complex`]
        ZERO_ORDER_KLEIN_J_ORBIT) THEN
      MP_TAC(SPECL [`z:complex`; `w:complex`]
        CARD_MODULAR_STABILIZER_ORBIT) THEN
      ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN(SUBST1_TAC o SYM)) THEN
      SUBGOAL_THEN
       `CARD(group_stabilizer modular_group fractional_linear w) = 2`
      SUBST1_TAC THENL
       [MP_TAC(SPEC `w:complex` MODULAR_STABILIZER_IM_GT_1) THEN
        ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
        MP_TAC(SPEC `w:complex` MODULAR_STABILIZER_EQ_TRIVIAL) THEN
        ANTS_TAC THENL [ASM_MESON_TAC[GROUP_ORBIT_IN_SET]; ALL_TAC] THEN
        DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[];
        ALL_TAC] THEN
      CONV_TAC NUM_REDUCE_CONV THEN
      REMOVE_THEN "simple" (MP_TAC o SPEC `w:complex`) THEN
      ASM_REWRITE_TAC[]])
  and lemma_proper = prove
   (`!z0 u. z0 IN upper_halfplane /\ open u /\ z0 IN u /\
            u SUBSET upper_halfplane /\
            (!z. z IN upper_halfplane /\ klein_j z = klein_j z0
                 ==> group_orbit modular_group upper_halfplane
                       fractional_linear z0 z)
            ==> ?d. &0 < d /\
                    !z. z IN upper_halfplane /\
                        klein_j z IN ball(klein_j z0,d)
                        ==> ?w. w IN u /\
                                group_orbit modular_group upper_halfplane
                                  fractional_linear z w`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (LABEL_TAC "orb"))))) THEN
    MP_TAC(SPEC `norm(klein_j z0) + &1` KLEIN_J_POLE) THEN
    REWRITE_TAC[EVENTUALLY_AT_IM_POSINFINITY] THEN
    DISCH_THEN(X_CHOOSE_THEN `b:real` (LABEL_TAC "pole")) THEN
    ABBREV_TAC
     `v = UNIONS {IMAGE (fractional_linear g) u |
                  g IN group_carrier modular_group}` THEN
    SUBGOAL_THEN `open(v:complex->bool)` ASSUME_TAC THENL
     [EXPAND_TAC "v" THEN MATCH_MP_TAC OPEN_UNIONS THEN
      REWRITE_TAC[FORALL_IN_GSPEC] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC OPEN_IMAGE_FRACTIONAL_LINEAR_MODULAR THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!z. z IN v <=>
          ?g w. g IN group_carrier modular_group /\ w IN u /\
                z = fractional_linear g w`
    (LABEL_TAC "v") THENL
     [EXPAND_TAC "v" THEN
      REWRITE_TAC[IN_UNIONS; EXISTS_IN_GSPEC; IN_IMAGE] THEN MESON_TAC[];
      ALL_TAC] THEN
    ABBREV_TAC
     `k = {z | z IN modular_fundamental_domain /\ Im z <= b} DIFF v` THEN
    SUBGOAL_THEN `compact(k:complex->bool)` ASSUME_TAC THENL
     [EXPAND_TAC "k" THEN MATCH_MP_TAC COMPACT_DIFF THEN
      ASM_REWRITE_TAC[COMPACT_MODULAR_FUNDAMENTAL_DOMAIN_IM_LE];
      ALL_TAC] THEN
    SUBGOAL_THEN `k SUBSET upper_halfplane` ASSUME_TAC THENL
     [EXPAND_TAC "k" THEN
      MP_TAC MODULAR_FUNDAMENTAL_DOMAIN_SUBSET_UPPER_HALFPLANE THEN
      SET_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`IMAGE klein_j k`; `klein_j z0`]
      SEPARATE_POINT_CLOSED) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC COMPACT_IMP_CLOSED THEN
        MATCH_MP_TAC COMPACT_CONTINUOUS_IMAGE THEN
        ASM_SIMP_TAC[CONTINUOUS_ON_KLEIN_J];
        REWRITE_TAC[IN_IMAGE] THEN
        DISCH_THEN(X_CHOOSE_THEN `z:complex` STRIP_ASSUME_TAC) THEN
        SUBGOAL_THEN `(z:complex) IN v` MP_TAC THENL
         [USE_THEN "v" (fun th -> REWRITE_TAC[th]) THEN
          REMOVE_THEN "orb" (MP_TAC o SPEC `z:complex`) THEN
          ANTS_TAC THENL [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
          REWRITE_TAC[group_orbit] THEN ASM_SMT_TAC[];
          UNDISCH_TAC `(z:complex) IN k` THEN EXPAND_TAC "k" THEN
          SET_TAC[]]];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `d:real`
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "sep"))) THEN
    EXISTS_TAC `min d (&1)` THEN
    ASM_REWRITE_TAC[REAL_LT_MIN; REAL_LT_01; IN_BALL] THEN
    X_GEN_TAC `z:complex` THEN STRIP_TAC THEN
    MP_TAC(SPEC `z:complex` MODULAR_FUNDAMENTAL_DOMAIN_EXISTS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `g:int^2^2` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `fractional_linear g z IN v` MP_TAC THENL
     [MATCH_MP_TAC(SET_RULE
       `!s. (z:complex) IN s /\ ~(z IN s DIFF v) ==> z IN v`) THEN
      EXISTS_TAC `{z | z IN modular_fundamental_domain /\ Im z <= b}` THEN
      ASM_REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
       [REWRITE_TAC[GSYM REAL_NOT_LT] THEN DISCH_TAC THEN
        REMOVE_THEN "pole" (MP_TAC o SPEC `fractional_linear g z`) THEN
        ASM_SIMP_TAC[REAL_LT_IMP_LE; KLEIN_J_FRACTIONAL_LINEAR] THEN
        UNDISCH_TAC `dist(klein_j z0,klein_j z) < &1` THEN
        CONV_TAC NORM_ARITH;
        DISCH_TAC THEN
        REMOVE_THEN "sep" (MP_TAC o SPEC `klein_j(fractional_linear g z)`) THEN
        ANTS_TAC THENL
         [MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[];
          ASM_SIMP_TAC[KLEIN_J_FRACTIONAL_LINEAR] THEN
          ASM_REAL_ARITH_TAC]];
      ALL_TAC] THEN
    USE_THEN "v" (fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN(X_CHOOSE_THEN `h:int^2^2`
     (X_CHOOSE_THEN `w:complex` STRIP_ASSUME_TAC)) THEN
    EXISTS_TAC `w:complex` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`g:int^2^2`; `z:complex`]
      MODULAR_ORBIT_FRACTIONAL_LINEAR) THEN
    MP_TAC(SPECL [`h:int^2^2`; `w:complex`]
      MODULAR_ORBIT_FRACTIONAL_LINEAR) THEN
    ASM_REWRITE_TAC[] THEN
    ANTS_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    MESON_TAC[GROUP_ORBIT_SYM; GROUP_ORBIT_TRANS;
              GROUP_ACTION_FRACTIONAL_LINEAR]) in
  let lemma_local = prove
   (`!c0. ?d. &0 < d /\
              !c. c IN ball(c0,d)
                  ==> ((!z w. z IN upper_halfplane /\ w IN upper_halfplane /\
                              klein_j z = c /\ klein_j w = c
                              ==> group_orbit modular_group upper_halfplane
                                    fractional_linear z w) /\
                       (!z. z IN upper_halfplane /\ klein_j z = c
                            ==> zero_order (\w. klein_j w - c) z =
                                CARD(group_stabilizer modular_group
                                       fractional_linear z) DIV 2) <=>
                       (!z w. z IN upper_halfplane /\ w IN upper_halfplane /\
                              klein_j z = c0 /\ klein_j w = c0
                              ==> group_orbit modular_group upper_halfplane
                                    fractional_linear z w) /\
                       (!z. z IN upper_halfplane /\ klein_j z = c0
                            ==> zero_order (\w. klein_j w - c0) z =
                                CARD(group_stabilizer modular_group
                                       fractional_linear z) DIV 2))`,
    X_GEN_TAC `c0:complex` THEN
    X_CHOOSE_THEN `z0:complex` STRIP_ASSUME_TAC
     (SPEC `c0:complex` KLEIN_J_SURJECTIVE) THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
    ASM_CASES_TAC
     `!z w. z IN upper_halfplane /\ w IN upper_halfplane /\
            klein_j z = klein_j z0 /\ klein_j w = klein_j z0
            ==> group_orbit modular_group upper_halfplane
                  fractional_linear z w`
    THENL
     [POP_ASSUM(LABEL_TAC "a0") THEN
      MP_TAC(SPEC `z0:complex` KLEIN_J_LOCAL_ORBITS) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `u:complex->bool` (X_CHOOSE_THEN `d1:real`
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
         (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
           (LABEL_TAC "loc"))))))) THEN
      MP_TAC(SPECL [`z0:complex`; `u:complex->bool`] lemma_proper) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
        USE_THEN "a0" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `d2:real`
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "prop"))) THEN
      EXISTS_TAC `min d1 d2` THEN ASM_REWRITE_TAC[REAL_LT_MIN; IN_BALL] THEN
      X_GEN_TAC `c:complex` THEN STRIP_TAC THEN
      ASM_CASES_TAC `c = klein_j z0` THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      REMOVE_THEN "loc" (MP_TAC o SPEC `c:complex`) THEN
      ASM_REWRITE_TAC[IN_BALL] THEN
      DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
       (CONJUNCTS_THEN2 (LABEL_TAC "simple") (LABEL_TAC "iff"))) THEN
      MATCH_MP_TAC(TAUT `!r. (p <=> r) /\ (q <=> r) ==> (p <=> q)`) THEN
      EXISTS_TAC
       `zero_order (\w. klein_j w - klein_j z0) z0 =
        CARD(group_stabilizer modular_group fractional_linear z0) DIV 2` THEN
      CONJ_TAC THENL
       [USE_THEN "iff" (SUBST1_TAC o SYM) THEN EQ_TAC THENL
         [DISCH_THEN(MP_TAC o CONJUNCT1) THEN
          REPEAT(MATCH_MP_TAC MONO_FORALL THEN GEN_TAC) THEN
          ASM SET_TAC[];
          ALL_TAC] THEN
        DISCH_THEN(LABEL_TAC "one") THEN
        SUBGOAL_THEN
         `!z. z IN upper_halfplane /\ klein_j z = c
              ==> ?w. w IN u /\ klein_j w = c /\
                      group_orbit modular_group upper_halfplane
                        fractional_linear z w`
        (LABEL_TAC "red") THENL
         [X_GEN_TAC `z:complex` THEN STRIP_TAC THEN
          REMOVE_THEN "prop" (MP_TAC o SPEC `z:complex`) THEN
          ASM_REWRITE_TAC[IN_BALL] THEN
          MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `w:complex` THEN
          STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
          ASM_SMT_TAC[KLEIN_J_ORBIT];
          ALL_TAC] THEN
        CONJ_TAC THENL
         [MAP_EVERY X_GEN_TAC [`z:complex`; `z':complex`] THEN STRIP_TAC THEN
          REMOVE_THEN "red" (fun th ->
            MP_TAC(SPEC `z':complex` th) THEN MP_TAC(SPEC `z:complex` th)) THEN
          ASM_REWRITE_TAC[] THEN
          DISCH_THEN(X_CHOOSE_THEN `w:complex` STRIP_ASSUME_TAC) THEN
          DISCH_THEN(X_CHOOSE_THEN `w':complex` STRIP_ASSUME_TAC) THEN
          REMOVE_THEN "one" (MP_TAC o SPECL [`w:complex`; `w':complex`]) THEN
          ASM_REWRITE_TAC[] THEN
          ASM_MESON_TAC[GROUP_ORBIT_SYM; GROUP_ORBIT_TRANS;
                        GROUP_ACTION_FRACTIONAL_LINEAR];
          X_GEN_TAC `z:complex` THEN STRIP_TAC THEN
          REMOVE_THEN "red" (MP_TAC o SPEC `z:complex`) THEN
          ASM_REWRITE_TAC[] THEN
          DISCH_THEN(X_CHOOSE_THEN `w:complex` STRIP_ASSUME_TAC) THEN
          MP_TAC(SPECL [`c:complex`; `z:complex`; `w:complex`]
            ZERO_ORDER_KLEIN_J_ORBIT) THEN
          MP_TAC(SPECL [`z:complex`; `w:complex`]
            CARD_MODULAR_STABILIZER_ORBIT) THEN
          ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN(SUBST1_TAC o SYM)) THEN
          REMOVE_THEN "simple" (MP_TAC o SPEC `w:complex`) THEN
          ASM_REWRITE_TAC[] THEN
          DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
          CONV_TAC NUM_REDUCE_CONV];
        EQ_TAC THENL
         [DISCH_THEN(MP_TAC o SPEC `z0:complex`) THEN ASM_REWRITE_TAC[];
          DISCH_TAC THEN X_GEN_TAC `z:complex` THEN STRIP_TAC THEN
          REMOVE_THEN "a0" (MP_TAC o SPECL [`z0:complex`; `z:complex`]) THEN
          ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
          MP_TAC(SPECL [`klein_j z0`; `z0:complex`; `z:complex`]
            ZERO_ORDER_KLEIN_J_ORBIT) THEN
          MP_TAC(SPECL [`z0:complex`; `z:complex`]
            CARD_MODULAR_STABILIZER_ORBIT) THEN
          ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
          REFL_TAC]];
      POP_ASSUM(MP_TAC o REWRITE_RULE[NOT_FORALL_THM; NOT_IMP]) THEN
      DISCH_THEN(X_CHOOSE_THEN `z1:complex` (X_CHOOSE_THEN `z2:complex`
        STRIP_ASSUME_TAC)) THEN
      MP_TAC(SPECL [`z1:complex`; `z2:complex`] MODULAR_DISJOINT_BALLS) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `r:real` (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
         (LABEL_TAC "disj"))))) THEN
      MP_TAC(ISPECL [`upper_halfplane`; `klein_j`] OPEN_MAPPING_THM) THEN
      REWRITE_TAC[OPEN_UPPER_HALFPLANE; CONNECTED_UPPER_HALFPLANE;
                  HOLOMORPHIC_ON_KLEIN_J] THEN
      ANTS_TAC THENL [MESON_TAC[KLEIN_J_NONCONSTANT]; DISCH_TAC] THEN
      MP_TAC(ISPEC
       `IMAGE klein_j (ball(z1,r)) INTER IMAGE klein_j (ball(z2,r))`
       OPEN_CONTAINS_BALL) THEN
      ASM_SIMP_TAC[OPEN_INTER; OPEN_BALL] THEN
      DISCH_THEN(MP_TAC o SPEC `klein_j z0`) THEN ANTS_TAC THENL
       [REWRITE_TAC[IN_INTER; IN_IMAGE] THEN
        ASM_MESON_TAC[CENTRE_IN_BALL];
        ALL_TAC] THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `d:real` THEN
      REWRITE_TAC[SUBSET; IN_INTER; IN_IMAGE] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "img")) THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `!c. c IN ball(klein_j z0,d)
            ==> ~(!z w. z IN upper_halfplane /\ w IN upper_halfplane /\
                        klein_j z = c /\ klein_j w = c
                        ==> group_orbit modular_group upper_halfplane
                              fractional_linear z w)`
      (LABEL_TAC "bad") THENL
       [X_GEN_TAC `c:complex` THEN DISCH_TAC THEN
        REMOVE_THEN "img" (MP_TAC o SPEC `c:complex`) THEN
        ASM_REWRITE_TAC[] THEN
        DISCH_THEN(CONJUNCTS_THEN2
         (X_CHOOSE_THEN `w1:complex` STRIP_ASSUME_TAC)
         (X_CHOOSE_THEN `w2:complex` STRIP_ASSUME_TAC)) THEN
        DISCH_THEN(MP_TAC o SPECL [`w1:complex`; `w2:complex`]) THEN
        ANTS_TAC THENL [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
        REWRITE_TAC[group_orbit] THEN STRIP_TAC THEN
        REMOVE_THEN "disj" (MP_TAC o SPEC `g:int^2^2`) THEN
        ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
        ALL_TAC] THEN
      X_GEN_TAC `c:complex` THEN DISCH_TAC THEN
      REMOVE_THEN "bad" (fun th ->
        MP_TAC(SPEC `klein_j z0` th) THEN MP_TAC(SPEC `c:complex` th)) THEN
      ASM_REWRITE_TAC[CENTRE_IN_BALL] THEN
      REPEAT(DISCH_THEN(fun th -> REWRITE_TAC[th]))]) in
  MATCH_MP_TAC lemma_conn THEN REWRITE_TAC[lemma_local] THEN
  X_CHOOSE_TAC `B:real` lemma_large THEN
  EXISTS_TAC `Cx(abs B + &1)` THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  REWRITE_TAC[COMPLEX_NORM_CX] THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Consequences: the fibres of j are the orbits, the orders of j - j(z) at   *)
(* the elliptic points, and the zeros of the derivative.                     *)
(* ------------------------------------------------------------------------- *)

let KLEIN_J_EQ = prove
 (`!z w. z IN upper_halfplane /\ w IN upper_halfplane
         ==> (klein_j z = klein_j w <=>
              group_orbit modular_group upper_halfplane fractional_linear
                z w)`,
  REPEAT STRIP_TAC THEN EQ_TAC THEN REWRITE_TAC[KLEIN_J_ORBIT] THEN
  DISCH_TAC THEN
  MP_TAC(CONJUNCT1(SPEC `klein_j w` KLEIN_J_DEGREE)) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let KLEIN_J_FIBRE = prove
 (`!c. ?z. z IN upper_halfplane /\
           {w | w IN upper_halfplane /\ klein_j w = c} =
           group_orbit modular_group upper_halfplane fractional_linear z`,
  GEN_TAC THEN
  X_CHOOSE_THEN `z:complex` STRIP_ASSUME_TAC
   (SPEC `c:complex` KLEIN_J_SURJECTIVE) THEN
  EXISTS_TAC `z:complex` THEN ASM_REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
  X_GEN_TAC `w:complex` THEN GEN_REWRITE_TAC RAND_CONV [IN] THEN
  EQ_TAC THENL
   [STRIP_TAC THEN ASM_SIMP_TAC[GSYM KLEIN_J_EQ];
    DISCH_TAC THEN
    FIRST_ASSUM(SUBST1_TAC o SYM o MATCH_MP KLEIN_J_ORBIT) THEN
    ASM_MESON_TAC[GROUP_ORBIT_IN_SET]]);;

let ZERO_ORDER_KLEIN_J = prove
 (`!z. z IN upper_halfplane
       ==> zero_order (\w. klein_j w - klein_j z) z =
           CARD(group_stabilizer modular_group fractional_linear z) DIV 2`,
  REPEAT STRIP_TAC THEN
  MP_TAC(CONJUNCT2(SPEC `klein_j z` KLEIN_J_DEGREE)) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let ZERO_ORDER_KLEIN_J_CASES = prove
 (`!z. z IN upper_halfplane
       ==> zero_order (\w. klein_j w - klein_j z) z =
           if group_orbit modular_group upper_halfplane fractional_linear
                ii z
           then 2
           else if group_orbit modular_group upper_halfplane
                     fractional_linear
                     (Cx(--(&1 / &2)) + ii * Cx(sqrt(&3) / &2)) z
           then 3
           else 1`,
  SIMP_TAC[ZERO_ORDER_KLEIN_J; CARD_MODULAR_STABILIZER] THEN
  REPEAT STRIP_TAC THEN REPEAT(COND_CASES_TAC THEN REWRITE_TAC[]) THEN
  CONV_TAC NUM_REDUCE_CONV);;

let ZERO_ORDER_KLEIN_J_II = prove
 (`zero_order (\w. klein_j w - klein_j ii) ii = 2`,
  SIMP_TAC[ZERO_ORDER_KLEIN_J; II_IN_UPPER_HALFPLANE] THEN
  MP_TAC HAS_SIZE_MODULAR_STABILIZER_II THEN SIMP_TAC[HAS_SIZE] THEN
  DISCH_THEN(K ALL_TAC) THEN CONV_TAC NUM_REDUCE_CONV);;

let ZERO_ORDER_KLEIN_J_RHO = prove
 (`zero_order
    (\w. klein_j w - klein_j(Cx(--(&1 / &2)) + ii * Cx(sqrt(&3) / &2)))
    (Cx(--(&1 / &2)) + ii * Cx(sqrt(&3) / &2)) = 3`,
  SIMP_TAC[ZERO_ORDER_KLEIN_J; MODULAR_RHO_IN_UPPER_HALFPLANE] THEN
  MP_TAC HAS_SIZE_MODULAR_STABILIZER_RHO THEN SIMP_TAC[HAS_SIZE] THEN
  DISCH_THEN(K ALL_TAC) THEN CONV_TAC NUM_REDUCE_CONV);;

let COMPLEX_DERIVATIVE_KLEIN_J_NONZERO = prove
 (`!z. z IN upper_halfplane
       ==> (~(complex_derivative klein_j z = Cx(&0)) <=>
            group_stabilizer modular_group fractional_linear z =
            {ring_matrix_1 integer_ring,
             ring_mat2 (-- &1) (&0) (&0) (-- &1)})`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[MODULAR_STABILIZER_EQ_TRIVIAL] THEN
  MP_TAC(ISPECL [`\w. klein_j w - klein_j z`; `upper_halfplane`; `z:complex`]
    ZERO_ORDER_EQ_1) THEN
  ASM_SIMP_TAC[OPEN_UPPER_HALFPLANE; ZERO_ORDER_KLEIN_J; COMPLEX_SUB_REFL;
               COMPLEX_SUB_0; KLEIN_J_NOT_EVENTUALLY_CONST] THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC HOLOMORPHIC_ON_SUB THEN
    REWRITE_TAC[HOLOMORPHIC_ON_CONST; ETA_AX; HOLOMORPHIC_ON_KLEIN_J];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `complex_derivative (\w. klein_j w - klein_j z) z =
    complex_derivative klein_j z`
  SUBST1_TAC THENL
   [MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_DERIVATIVE THEN
    GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV) [GSYM COMPLEX_SUB_RZERO] THEN
    MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_SUB THEN
    REWRITE_TAC[HAS_COMPLEX_DERIVATIVE_CONST;
                HAS_COMPLEX_DERIVATIVE_DIFFERENTIABLE] THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT THEN
    EXISTS_TAC `upper_halfplane` THEN
    ASM_REWRITE_TAC[OPEN_UPPER_HALFPLANE; HOLOMORPHIC_ON_KLEIN_J];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MP_TAC(SPEC `z:complex` CARD_MODULAR_STABILIZER_CASES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let COMPLEX_DERIVATIVE_KLEIN_J_EQ_0 = prove
 (`!z. z IN upper_halfplane
       ==> (complex_derivative klein_j z = Cx(&0) <=>
            group_orbit modular_group upper_halfplane fractional_linear
              ii z \/
            group_orbit modular_group upper_halfplane fractional_linear
              (Cx(--(&1 / &2)) + ii * Cx(sqrt(&3) / &2)) z)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP COMPLEX_DERIVATIVE_KLEIN_J_NONZERO) THEN
  ASM_SIMP_TAC[MODULAR_STABILIZER_EQ_TRIVIAL; CARD_MODULAR_STABILIZER_EQ] THEN
  CONV_TAC TAUT);;

(* ------------------------------------------------------------------------- *)
(* Holomorphic functions on the upper half-plane that are invariant under    *)
(* the modular group and have at most a pole at +i oo are polynomials in j.  *)
(* ------------------------------------------------------------------------- *)

let MODULAR_INVARIANT_POLYNOMIAL_KLEIN_J = prove
 (`!f n. f holomorphic_on upper_halfplane /\
         (!g z. g IN group_carrier modular_group /\ z IN upper_halfplane
                ==> f(fractional_linear g z) = f z) /\
         (?B. eventually (\z. norm(nome (&1) z pow n * f z) <= B)
                         at_im_posinfinity)
         ==> ?c. !z. z IN upper_halfplane
                     ==> f z = vsum (0..n) (\i. c i * klein_j z pow i)`,
  ONCE_REWRITE_TAC[SWAP_FORALL_THM] THEN INDUCT_TAC THEN
  X_GEN_TAC `f:complex->complex` THENL
   [REWRITE_TAC[complex_pow; COMPLEX_MUL_LID; VSUM_SING_NUMSEG;
                COMPLEX_MUL_RID] THEN
    DISCH_THEN(X_CHOOSE_TAC `a:complex` o
      MATCH_MP MODULAR_INVARIANT_BOUNDED_CONSTANT) THEN
    EXISTS_TAC `\i:num. a:complex` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "inv") ASSUME_TAC)) THEN
  SUBGOAL_THEN `!z. &0 < Im z ==> (f:complex->complex)(z + Cx(&1)) = f z`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    REMOVE_THEN "inv" (MP_TAC o SPECL [`sl2_t`; `z:complex`]) THEN
    ASM_REWRITE_TAC[MODULAR_GROUP_GENERATORS; FRACTIONAL_LINEAR_T;
                    IN_UPPER_HALFPLANE];
    ALL_TAC] THEN
  ABBREV_TAC `a = qcoefficient (&1) (\z. nome (&1) z pow SUC n * f z) 0` THEN
  SUBGOAL_THEN
   `((\z. nome (&1) z pow SUC n * f z) --> a) at_im_posinfinity`
  ASSUME_TAC THENL
   [EXPAND_TAC "a" THEN MATCH_MP_TAC HOLOMORPHIC_PERIODIC_LIMIT THEN
    EXISTS_TAC `&0` THEN
    ASM_SIMP_TAC[REAL_LT_01; GSYM upper_halfplane; NOME_ADD_PERIOD;
                 REAL_OF_NUM_EQ; ARITH_EQ] THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_POW THEN
    REWRITE_TAC[ETA_AX; HOLOMORPHIC_ON_NOME];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
   `\z. (f:complex->complex) z - a * klein_j z pow SUC n`) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC HOLOMORPHIC_ON_SUB THEN ASM_REWRITE_TAC[ETA_AX] THEN
      MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN
      REWRITE_TAC[HOLOMORPHIC_ON_CONST] THEN
      MATCH_MP_TAC HOLOMORPHIC_ON_POW THEN
      REWRITE_TAC[ETA_AX; HOLOMORPHIC_ON_KLEIN_J];
      ASM_SIMP_TAC[KLEIN_J_FRACTIONAL_LINEAR];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`&1`;
      `\z. nome (&1) z pow SUC n * (f z - a * klein_j z pow SUC n)`;
      `&0`] HOLOMORPHIC_PERIODIC_DIV_NOME_BOUNDED) THEN
    REWRITE_TAC[REAL_LT_01; GSYM upper_halfplane] THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN CONJ_TAC THENL
         [MATCH_MP_TAC HOLOMORPHIC_ON_POW THEN
          REWRITE_TAC[ETA_AX; HOLOMORPHIC_ON_NOME];
          MATCH_MP_TAC HOLOMORPHIC_ON_SUB THEN ASM_REWRITE_TAC[ETA_AX] THEN
          MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN
          REWRITE_TAC[HOLOMORPHIC_ON_CONST] THEN
          MATCH_MP_TAC HOLOMORPHIC_ON_POW THEN
          REWRITE_TAC[ETA_AX; HOLOMORPHIC_ON_KLEIN_J]];
        ASM_SIMP_TAC[NOME_ADD_PERIOD; KLEIN_J_PERIODIC; REAL_OF_NUM_EQ;
                     ARITH_EQ];
        SUBGOAL_THEN
         `(\z. nome (&1) z pow SUC n * (f z - a * klein_j z pow SUC n)) =
          (\z. nome (&1) z pow SUC n * f z -
               a * (nome (&1) z * klein_j z) pow SUC n)`
        SUBST1_TAC THENL
         [REWRITE_TAC[FUN_EQ_THM; COMPLEX_POW_MUL] THEN
          CONV_TAC COMPLEX_RING;
          ALL_TAC] THEN
        SUBGOAL_THEN `Cx(&0) = a - a * Cx(&1) pow SUC n` SUBST1_TAC THENL
         [REWRITE_TAC[COMPLEX_POW_ONE] THEN CONV_TAC COMPLEX_RING;
          ALL_TAC] THEN
        MATCH_MP_TAC LIM_SUB THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC LIM_COMPLEX_LMUL THEN
        MATCH_MP_TAC LIM_COMPLEX_POW THEN
        REWRITE_TAC[LIM_NOME_MUL_KLEIN_J]];
      SUBGOAL_THEN
       `!z. (nome (&1) z pow SUC n * (f z - a * klein_j z pow SUC n)) /
            nome (&1) z =
            nome (&1) z pow n * (f z - a * klein_j z pow SUC n)`
       (fun th -> REWRITE_TAC[th]) THEN
      GEN_TAC THEN REWRITE_TAC[complex_pow] THEN
      MP_TAC(SPECL [`&1`; `z:complex`] NOME_NZ) THEN
      CONV_TAC COMPLEX_FIELD];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `c:num->complex`) THEN
  EXISTS_TAC `\i. if i = SUC n then a else (c:num->complex) i` THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  REWRITE_TAC[VSUM_CLAUSES_NUMSEG; LE_0] THEN
  SUBGOAL_THEN
   `vsum (0..n) (\i. (if i = SUC n then a else c i) * klein_j z pow i) =
    vsum (0..n) (\i. c i * klein_j z pow i)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC VSUM_EQ_NUMSEG THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(i = SUC n)` (fun th -> REWRITE_TAC[th]) THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* At +i oo, q^n times a polynomial of degree at most n in j tends to the    *)
(* coefficient of j^n, since q j tends to 1.                                 *)
(* ------------------------------------------------------------------------- *)

let LIM_NOME_POW_MUL_POLYFUN_KLEIN_J = prove
 (`!c n. ((\z. nome (&1) z pow n * vsum (0..n) (\i. c i * klein_j z pow i))
          --> c n) at_im_posinfinity`,
  GEN_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[VSUM_SING_NUMSEG; complex_pow; COMPLEX_MUL_LID;
                COMPLEX_MUL_RID; LIM_CONST];
    ALL_TAC] THEN
  REWRITE_TAC[VSUM_CLAUSES_NUMSEG; LE_0] THEN
  SUBGOAL_THEN
   `(\z. nome (&1) z pow SUC n *
         (vsum (0..n) (\i. c i * klein_j z pow i) +
          c (SUC n) * klein_j z pow SUC n)) =
    (\z. nome (&1) z *
         nome (&1) z pow n * vsum (0..n) (\i. c i * klein_j z pow i) +
         c (SUC n) * (nome (&1) z * klein_j z) pow SUC n)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; COMPLEX_POW_MUL; complex_pow] THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((\z. nome (&1) z *
          nome (&1) z pow n * vsum (0..n) (\i. c i * klein_j z pow i) +
          c (SUC n) * (nome (&1) z * klein_j z) pow SUC n)
     --> Cx(&0) * c n + c (SUC n) * Cx(&1) pow SUC n) at_im_posinfinity`
  MP_TAC THENL
   [MATCH_MP_TAC LIM_ADD THEN CONJ_TAC THENL
     [MATCH_MP_TAC LIM_COMPLEX_MUL THEN
      ASM_SIMP_TAC[ETA_AX; LIM_NOME_AT_IM_POSINFINITY; REAL_LT_01];
      MATCH_MP_TAC LIM_COMPLEX_LMUL THEN MATCH_MP_TAC LIM_COMPLEX_POW THEN
      REWRITE_TAC[LIM_NOME_MUL_KLEIN_J]];
    REWRITE_TAC[COMPLEX_POW_ONE; COMPLEX_MUL_LZERO; COMPLEX_ADD_LID;
                COMPLEX_MUL_RID]]);;

(* ------------------------------------------------------------------------- *)
(* The order of f o j at z is the order of f at j(z) times half the number   *)
(* of elements of the stabilizer of z.                                       *)
(* ------------------------------------------------------------------------- *)

let ZERO_ORDER_COMPOSE_KLEIN_J = prove
 (`!f t z.
        z IN upper_halfplane /\ open t /\ klein_j z IN t /\
        f holomorphic_on t /\
        ~(eventually (\w. f w = Cx(&0)) (at (klein_j z)))
        ==> zero_order (f o klein_j) z =
            zero_order f (klein_j z) *
            CARD(group_stabilizer modular_group fractional_linear z) DIV 2`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`f:complex->complex`; `klein_j`; `upper_halfplane`; `t:complex->bool`;
    `z:complex`] ZERO_ORDER_COMPOSE_GEN) THEN
  ASM_SIMP_TAC[OPEN_UPPER_HALFPLANE; HOLOMORPHIC_ON_KLEIN_J;
               KLEIN_J_NOT_EVENTUALLY_CONST; ZERO_ORDER_KLEIN_J]);;

(* ------------------------------------------------------------------------- *)
(* j is a bijection from any set of representatives of the orbits of the     *)
(* modular group onto the complex numbers.                                   *)
(* ------------------------------------------------------------------------- *)

let KLEIN_J_REPRESENTATIVES = prove
 (`!r. r SUBSET upper_halfplane /\
       (!z. z IN upper_halfplane
            ==> ?!w. w IN r /\
                     group_orbit modular_group upper_halfplane
                       fractional_linear z w)
       ==> !c. ?!z. z IN r /\ klein_j z = c`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[EXISTS_UNIQUE_THM] THEN CONJ_TAC THENL
   [X_CHOOSE_THEN `z:complex` STRIP_ASSUME_TAC
     (SPEC `c:complex` KLEIN_J_SURJECTIVE) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `z:complex`) THEN
    ASM_REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN MATCH_MP_TAC MONO_EXISTS THEN
    X_GEN_TAC `w:complex` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[KLEIN_J_ORBIT];
    MAP_EVERY X_GEN_TAC [`z:complex`; `w:complex`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `z IN upper_halfplane /\ w IN upper_halfplane`
    STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `z:complex`) THEN
    ASM_REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
    ASM_SIMP_TAC[GSYM KLEIN_J_EQ]]);;
