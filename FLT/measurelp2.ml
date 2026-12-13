(* ========================================================================= *)
(* Godement's lemma: subspaces of L^2 on which the pointwise norm is bounded *)
(* by c times the L^2 norm are finite-dimensional, of dimension at most c^2  *)
(* times the measure.                                                        *)
(*                                                                           *)
(* For m:A measure_space of finite total measure and a set V of              *)
(* complex-valued functions in measure_lp m (&2), closed under addition and  *)
(* complex scalar multiples, with norm(f x) <= c * measure_lnorm m (&2) f    *)
(* almost everywhere for each f in V, T1 gives a finite B SUBSET V, linearly *)
(* independent and spanning V modulo null functions, with                    *)
(* &(CARD B) <= c pow 2 * measure_value m (measure_carrier m). T2 is the     *)
(* pointwise form on a set s of finite measure, for the measure              *)
(* restrict_measure m s: if the functions in V are measurable, are           *)
(* determined by their values on s, and satisfy the bound at every point of  *)
(* s, then V has a finite basis B (pointwise independence and spanning) with *)
(* &(CARD B) <= c pow 2 * measure_value m s.                                 *)
(*                                                                           *)
(* The L^p section of FLT/measurespace.ml defines measure_lp and             *)
(* measure_lnorm; that file is loaded before FLT/measureintegral.ml and      *)
(* FLT/measureproduct.ml, whose integral lemmas (ADD, SUM, LE_AE, POS_EQ_0)  *)
(* these proofs need. This file defines no constants.                        *)
(*                                                                           *)
(* The L^2 layer (L^2 membership, the inner product as the integral of       *)
(* f x * cnj(g x), orthonormal systems, Gram-Schmidt) is kept as indented    *)
(* local GDM_* lets of T1; T2 repeats the three it needs (GDM_LP2,           *)
(* GDM_MEASURABLE_NORM_POW2, GDM_LNORM2) and applies T1 to                   *)
(* restrict_measure m s. General lets: GDM_LP2, GDM_LP2_0, GDM_LP2_ADD,      *)
(* GDM_LP2_CMUL, GDM_LP2_VSUM,                                               *)
(* GDM_LNORM2, GDM_LNORM2_AE_ZERO, GDM_MEASURABLE_MUL_CNJ,                   *)
(* GDM_MEASURABLE_NORM_POW2, GDM_MEASURABLE_COMPONENT,                       *)
(* GDM_INTEGRABLE_MUL_CNJ, GDM_INTEGRAL_CNJ, GDM_INTEGRAL_CX, GDM_AE_ZERO,   *)
(* GDM_INTEGRAL_AE_ZERO, GDM_VSUM_IN, GDM_VSUM_SET_IN and the inner product  *)
(* algebra GDM_IP_SYM, GDM_IP_SELF, GDM_IP_LADD, GDM_IP_LCMUL, GDM_IP_RCMUL, *)
(* GDM_IP_LVSUM. The others (GDM_ON_*, GDM_GS_ORTH, GDM_NORMALIZE,           *)
(* GDM_MAXON, GDM_SPAN, GDM_EPS*, GDM_QSET, GDM_BOUND*, GDM_T2_LP2) are      *)
(* specific to these proofs.                                                 *)
(*                                                                           *)
(* Bessel's inequality in complex L^2 of any measure space                   *)
(* (MEASURE_BESSEL_INEQUALITY): for e 1, ..., e n orthonormal and norm(w x)  *)
(* pow 2 integrable, the squared norms of the integrals of w x * cnj(e j x)  *)
(* sum to at most the integral of norm(w x) pow 2; and its form for w =      *)
(* vsum(1..m) (\j. x j * f j y) with f 1, ..., f m also orthonormal          *)
(* (MEASURE_BESSEL_ORTHONORMAL_COMBINATION); and Parseval's identity for a   *)
(* family e 1, ..., e n orthogonal with weights s and vectors v 1, ..., v n  *)
(* of C^d (MEASURE_PARSEVAL_ORTHOGONAL_COMBINATION; C^d suffices for vectors *)
(* of any complex inner product space, since finitely many vectors span a    *)
(* subspace isometric to some C^d).                                          *)
(*                                                                           *)
(* A Bessel-type L^2 bound on the real line                                  *)
(* (LEBESGUE_LP2_BESSEL_REFLECT_BOUND): if u j (t + tau1) - v j (t + tau1) = *)
(* kappa * (d j (t + tau1) + vsum(1..m) (\i. cnj(c j i t) * e i (--t +       *)
(* tau2))) with d j and e i in L^2 and the coefficients c satisfying a       *)
(* pointwise Bessel bound, then every v j - u j is in L^2 and the integral   *)
(* of the sum of their squared norms is at most 2 * kappa^2 times the sum of *)
(* the L^2 norms squared of the d j and the e i.                             *)
(*                                                                           *)
(* A coefficient bound for definite combinations                             *)
(* (MEASURE_DEFINITE_COMBINATION_COEFF_BOUND): if the products b i * cnj(b   *)
(* j) are integrable and the integral of norm(vsum(1..n) (\j. a j * b j x))  *)
(* pow 2 vanishes only for a = 0 on 1..n, then some C > 0 bounds every       *)
(* norm(a i) pow 2 by C times that integral.                                 *)
(*                                                                           *)
(* A finite L^p net for equicontinuous families                              *)
(* (MEASURE_LP_EQUICONTINUOUS_FINITE_NET): on a Hausdorff space with a       *)
(* tight finite measure in which open sets are measurable, an                *)
(* equicontinuous, pointwise bounded family of functions into real^N, all    *)
(* bounded by C almost everywhere, has for 1 <= p and e > 0 a finite set of  *)
(* indices with every member within L^p distance e of one of them.           *)
(*                                                                           *)
(* An L^2 bound for parameter integrals                                      *)
(* (MEASURE_LP2_PARAMETER_INTEGRAL_BOUND): for a sigma-finite measure m and  *)
(* G measurable on Lebesgue measure on real^1 times m, whose sections G(t,.) *)
(* are in L^2(m) with squared norm integral at most M t >= 0, where (1 +     *)
(* t^2) M t is integrable, the parameter integral of G(t,x) over t is in     *)
(* L^2(m) and its squared norm integral is at most pi times the integral of  *)
(* (1 + t^2) M t.                                                            *)
(*                                                                           *)
(* Continuity of right translation in L^2                                    *)
(* (MEASURE_LP2_RIGHT_TRANSLATION_SMALL): for a Haar measure m on a          *)
(* topological group G that is also right invariant, f in L^2(m) with        *)
(* complex values and e > 0, some open neighbourhood v of the identity has,  *)
(* for every x in v, the difference g |-> f(g * x) - f g in L^2(m) with L^2  *)
(* norm less than e.                                                         *)
(* ========================================================================= *)
(* Pruned for this repository: 2 of the 10 theorems of this file are kept.   *)

needs "FLT/measureproduct.ml";;

(* ------------------------------------------------------------------------- *)
(* T1 (the finite basis modulo null functions).                              *)
(* ------------------------------------------------------------------------- *)

let LP_FINITE_DIMENSIONAL_AND_FINRANK_LE_OF_FORALL_AE_NORM_LE_MUL_NORM =
  let GDM_LP2 = prove
   (`!(m:A measure_space) (f:A->complex).
          f IN measure_lp m (&2) <=>
          measure_measurable m f /\ measure_real_integrable m (\x. norm(f x) pow
            2)`,
    REWRITE_TAC[measure_lp; IN_ELIM_THM; RPOW_POW]) in
  let GDM_MEASURABLE_MUL_CNJ = prove
   (`!(m:A measure_space) (f:A->complex) (g:A->complex).
          measure_measurable m f /\ measure_measurable m g
          ==> measure_measurable m (\x. f x * cnj(g x))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `(\x:A. (f:A->complex) x * cnj((g:A->complex) x)) =
      (\p:real^(2,2)finite_sum. fstcart p * cnj(sndcart p)) o
      (\x:A. pastecart ((f:A->complex) x) ((g:A->complex) x))`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM; FSTCART_PASTECART; SNDCART_PASTECART];
      ALL_TAC] THEN
    MATCH_MP_TAC MEASURE_MEASURABLE_COMPOSE_CONTINUOUS THEN
    ASM_SIMP_TAC[MEASURE_MEASURABLE_PASTECART] THEN
    X_GEN_TAC `y:real^(2,2)finite_sum` THEN
    MATCH_MP_TAC CONTINUOUS_COMPLEX_MUL THEN CONJ_TAC THENL
     [SIMP_TAC[LINEAR_CONTINUOUS_AT; LINEAR_FSTCART];
      MATCH_MP_TAC LINEAR_CONTINUOUS_AT THEN
      SUBGOAL_THEN `(\p:real^(2,2)finite_sum. cnj(sndcart p)) = cnj o sndcart`
      SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM; o_THM];
        MATCH_MP_TAC LINEAR_COMPOSE THEN REWRITE_TAC[LINEAR_CNJ;
          LINEAR_SNDCART]]]) in
  let GDM_MEASURABLE_NORM_POW2 = prove
   (`!(m:A measure_space) (f:A->real^N).
          measure_measurable m f
          ==> measure_measurable m (lift o (\x. norm(f x) pow 2))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `lift o (\x:A. norm((f:A->real^N) x) pow 2) =
      (\y:real^N. lift(norm y pow 2)) o (f:A->real^N)`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC MEASURE_MEASURABLE_COMPOSE_CONTINUOUS THEN ASM_REWRITE_TAC[]
      THEN
    X_GEN_TAC `y:real^N` THEN MATCH_MP_TAC CONTINUOUS_LIFT_POW THEN
    MATCH_MP_TAC CONTINUOUS_LIFT_NORM_COMPOSE THEN
      REWRITE_TAC[CONTINUOUS_AT_ID]) in
  let GDM_LP2_ADD = prove
   (`!(m:A measure_space) (f:A->complex) (g:A->complex).
          f IN measure_lp m (&2) /\ g IN measure_lp m (&2)
          ==> (\x. f x + g x) IN measure_lp m (&2)`,
    REWRITE_TAC[GDM_LP2] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[MEASURE_MEASURABLE_ADD] THEN
    MP_TAC(ISPECL [`m:A measure_space`;
      `\x:A. norm((f:A->complex) x + (g:A->complex) x) pow 2`;
      `\x:A. &2 * norm((f:A->complex) x) pow 2 + &2 * norm((g:A->complex) x) pow
        2`]
      MEASURE_REAL_INTEGRABLE_POS_MONO) THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`m:A measure_space`;
        `\x:A. (f:A->complex) x + (g:A->complex) x`] GDM_MEASURABLE_NORM_POW2)
          THEN
      ASM_SIMP_TAC[MEASURE_MEASURABLE_ADD];
      MP_TAC(ISPECL [`m:A measure_space`;
        `\x:A. &2 * norm((f:A->complex) x) pow 2`;
        `\x:A. &2 * norm((g:A->complex) x) pow 2`] MEASURE_REAL_INTEGRAL_ADD)
          THEN
      ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_LMUL];
      X_GEN_TAC `x:A` THEN DISCH_TAC THEN REWRITE_TAC[REAL_LE_POW_2] THEN
      TRANS_TAC REAL_LE_TRANS
       `(norm((f:A->complex) x) + norm((g:A->complex) x)) pow 2` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC REAL_POW_LE2 THEN REWRITE_TAC[NORM_POS_LE; NORM_TRIANGLE];
        MP_TAC(SPEC `norm((f:A->complex) x) - norm((g:A->complex) x)`
          REAL_LE_POW_2) THEN REAL_ARITH_TAC]]) in
  let GDM_LP2_CMUL = prove
   (`!(m:A measure_space) (a:complex) (f:A->complex).
          f IN measure_lp m (&2) ==> (\x. a * f x) IN measure_lp m (&2)`,
    REWRITE_TAC[GDM_LP2] THEN REPEAT STRIP_TAC THENL
     [SUBGOAL_THEN `(\x:A. (a:complex) * (f:A->complex) x) = (\y. a * y) o f`
      SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC MEASURE_MEASURABLE_COMPOSE_CONTINUOUS THEN
      ASM_SIMP_TAC[LINEAR_CONTINUOUS_AT; LINEAR_COMPLEX_MUL];
      REWRITE_TAC[COMPLEX_NORM_MUL; REAL_POW_MUL] THEN
      ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_LMUL]]) in
  let GDM_MEASURABLE_COMPONENT = prove
   (`!(m:A measure_space) (h:A->real^N) i.
          measure_measurable m h /\ 1 <= i /\ i <= dimindex(:N)
          ==> measure_measurable m (lift o (\x. h x$i))`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[MEASURE_MEASURABLE_REAL] THEN
    UNDISCH_TAC `measure_measurable m (h:A->real^N)` THEN
    REWRITE_TAC[MEASURE_MEASURABLE_COMPONENTWISE] THEN ASM_SIMP_TAC[]) in
  let GDM_INTEGRABLE_MUL_CNJ = prove
   (`!(m:A measure_space) (f:A->complex) (g:A->complex).
          f IN measure_lp m (&2) /\ g IN measure_lp m (&2)
          ==> measure_integrable m (\x. f x * cnj(g x))`,
    REWRITE_TAC[GDM_LP2] THEN REPEAT STRIP_TAC THEN
    REWRITE_TAC[measure_integrable] THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    ONCE_REWRITE_TAC[MEASURE_REAL_INTEGRABLE_ABS_EQ] THEN
    SUBGOAL_THEN
     `measure_measurable m
       (lift o (\x:A. ((f:A->complex) x * cnj((g:A->complex) x))$i))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC GDM_MEASURABLE_COMPONENT THEN
      ASM_SIMP_TAC[GDM_MEASURABLE_MUL_CNJ];
      ASM_REWRITE_TAC[]] THEN
    MP_TAC(ISPECL [`m:A measure_space`;
      `\x:A. abs(((f:A->complex) x * cnj((g:A->complex) x))$i)`;
      `\x:A. norm((f:A->complex) x) pow 2 + norm((g:A->complex) x) pow 2`]
      MEASURE_REAL_INTEGRABLE_POS_MONO) THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`m:A measure_space`;
        `\x:A. ((f:A->complex) x * cnj((g:A->complex) x))$i`]
        MEASURE_MEASURABLE_REAL_ABS) THEN ASM_SIMP_TAC[];
      MP_TAC(ISPECL [`m:A measure_space`;
        `\x:A. norm((f:A->complex) x) pow 2`;
        `\x:A. norm((g:A->complex) x) pow 2`] MEASURE_REAL_INTEGRAL_ADD) THEN
      ASM_SIMP_TAC[];
      X_GEN_TAC `x:A` THEN DISCH_TAC THEN REWRITE_TAC[REAL_ABS_POS] THEN
      TRANS_TAC REAL_LE_TRANS
       `norm((f:A->complex) x * cnj((g:A->complex) x))` THEN
      REWRITE_TAC[COMPONENT_LE_NORM; COMPLEX_NORM_MUL; COMPLEX_NORM_CNJ] THEN
      MP_TAC(SPEC `norm((f:A->complex) x) - norm((g:A->complex) x)`
        REAL_LE_POW_2) THEN
      MP_TAC(SPEC `norm((f:A->complex) x)` REAL_LE_POW_2) THEN
      MP_TAC(SPEC `norm((g:A->complex) x)` REAL_LE_POW_2) THEN
      REAL_ARITH_TAC]) in
  let GDM_INTEGRAL_CNJ = prove
   (`!(m:A measure_space) (h:A->complex).
          measure_integrable m h
          ==> measure_integrable m (\x. cnj(h x)) /\
              measure_integral m (\x. cnj(h x)) = cnj(measure_integral m h)`,
    REPEAT GEN_TAC THEN
    REWRITE_TAC[measure_integrable; DIMINDEX_2; FORALL_2; GSYM RE_DEF;
                GSYM IM_DEF; RE_CNJ; IM_CNJ] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`m:A measure_space`; `\x:A. Im((h:A->complex) x)`]
      MEASURE_REAL_INTEGRAL_NEG) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[measure_integral; measure_integrable; DIMINDEX_2; FORALL_2;
                GSYM RE_DEF; GSYM IM_DEF; RE_CNJ; IM_CNJ] THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[COMPLEX_EQ; RE_CNJ; IM_CNJ; RE_DEF; IM_DEF] THEN
    SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
    REWRITE_TAC[GSYM RE_DEF; GSYM IM_DEF; RE_CNJ; IM_CNJ] THEN
    ASM_REWRITE_TAC[]) in
  let GDM_IP_SYM = prove
   (`!(m:A measure_space) (f:A->complex) (g:A->complex).
          f IN measure_lp m (&2) /\ g IN measure_lp m (&2)
          ==> measure_integral m (\x. g x * cnj(f x)) =
              cnj(measure_integral m (\x. f x * cnj(g x)))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(\x:A. (g:A->complex) x * cnj((f:A->complex) x)) =
                  (\x. cnj(f x * cnj(g x)))` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; CNJ_MUL; CNJ_CNJ; COMPLEX_MUL_SYM]; ALL_TAC] THEN
    ASM_SIMP_TAC[GDM_INTEGRAL_CNJ; GDM_INTEGRABLE_MUL_CNJ]) in
  let GDM_LNORM2 = prove
   (`!(m:A measure_space) (f:A->complex).
          f IN measure_lp m (&2)
          ==> &0 <= measure_real_integral m (\x. norm(f x) pow 2) /\
              measure_lnorm m (&2) f =
              sqrt(measure_real_integral m (\x. norm(f x) pow 2))`,
    REPEAT GEN_TAC THEN REWRITE_TAC[GDM_LP2] THEN STRIP_TAC THEN
    SUBGOAL_THEN `&0 <= measure_real_integral m (\x:A. norm((f:A->complex) x)
      pow 2)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC MEASURE_REAL_INTEGRAL_POS_LE THEN
      ASM_REWRITE_TAC[REAL_LE_POW_2];
      ASM_REWRITE_TAC[]] THEN
    REWRITE_TAC[measure_lnorm; RPOW_POW] THEN ASM_SIMP_TAC[GSYM RPOW_SQRT] THEN
    REWRITE_TAC[real_div; REAL_MUL_LID]) in
  let GDM_INTEGRAL_CX = prove
   (`!(m:A measure_space) (r:A->real).
          measure_real_integrable m r
          ==> measure_integrable m (\x. Cx(r x)) /\
              measure_integral m (\x. Cx(r x)) = Cx(measure_real_integral m r)`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `measure_real_integrable m (\x:A. &0) /\
                  measure_real_integral m (\x:A. &0) = &0` STRIP_ASSUME_TAC
                    THENL
     [MP_TAC(ISPECL [`m:A measure_space`; `r:A->real`; `&0:real`]
        MEASURE_REAL_INTEGRAL_LMUL) THEN
      ASM_REWRITE_TAC[REAL_MUL_LZERO];
      ALL_TAC] THEN
    SUBGOAL_THEN `measure_integrable m (\x:A. Cx((r:A->real) x))` ASSUME_TAC
      THENL
     [ASM_REWRITE_TAC[measure_integrable; DIMINDEX_2; FORALL_2; GSYM RE_DEF;
                      GSYM IM_DEF; RE_CX; IM_CX; ETA_AX];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[measure_integral; COMPLEX_EQ; RE_CX; IM_CX] THEN
    REWRITE_TAC[RE_DEF; IM_DEF] THEN SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH]
      THEN
    REWRITE_TAC[GSYM RE_DEF; GSYM IM_DEF; RE_CX; IM_CX; ETA_AX] THEN
    ASM_REWRITE_TAC[]) in
  let GDM_IP_SELF = prove
   (`!(m:A measure_space) (f:A->complex).
          f IN measure_lp m (&2)
          ==> measure_integral m (\x. f x * cnj(f x)) =
              Cx(measure_lnorm m (&2) f pow 2)`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GDM_LNORM2) THEN
    ASM_SIMP_TAC[SQRT_POW_2] THEN
    REWRITE_TAC[COMPLEX_MUL_CNJ; GSYM CX_POW] THEN
    MP_TAC(ISPECL [`m:A measure_space`; `\x:A. norm((f:A->complex) x) pow 2`]
      GDM_INTEGRAL_CX) THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    UNDISCH_TAC `(f:A->complex) IN measure_lp m (&2)` THEN SIMP_TAC[GDM_LP2]) in
  let GDM_IP_LADD = prove
   (`!(m:A measure_space) (f1:A->complex) (f2:A->complex) (g:A->complex).
          f1 IN measure_lp m (&2) /\ f2 IN measure_lp m (&2) /\
          g IN measure_lp m (&2)
          ==> measure_integral m (\x. (f1 x + f2 x) * cnj(g x)) =
              measure_integral m (\x. f1 x * cnj(g x)) +
              measure_integral m (\x. f2 x * cnj(g x))`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[COMPLEX_ADD_RDISTRIB] THEN
    MP_TAC(ISPECL [`m:A measure_space`;
      `\x:A. (f1:A->complex) x * cnj((g:A->complex) x)`;
      `\x:A. (f2:A->complex) x * cnj((g:A->complex) x)`] MEASURE_INTEGRAL_ADD)
        THEN
    ASM_SIMP_TAC[GDM_INTEGRABLE_MUL_CNJ]) in
  let GDM_IP_LCMUL = prove
   (`!(m:A measure_space) (a:complex) (f:A->complex) (g:A->complex).
          f IN measure_lp m (&2) /\ g IN measure_lp m (&2)
          ==> measure_integral m (\x. (a * f x) * cnj(g x)) =
              a * measure_integral m (\x. f x * cnj(g x))`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM COMPLEX_MUL_ASSOC] THEN
    MP_TAC(ISPECL [`m:A measure_space`;
      `\x:A. (f:A->complex) x * cnj((g:A->complex) x)`; `a:complex`]
      MEASURE_INTEGRAL_COMPLEX_LMUL) THEN
    ASM_SIMP_TAC[GDM_INTEGRABLE_MUL_CNJ]) in
  let GDM_VSUM_IN = prove
   (`!(W:(A->complex)->bool) (e:num->A->complex) (u:num->complex) n.
       (!f g. f IN W /\ g IN W ==> (\x. f x + g x) IN W) /\
       (!a f. f IN W ==> (\x. a * f x) IN W) /\ (\x. Cx(&0)) IN W /\
       (!i. 1 <= i /\ i <= n ==> e i IN W)
       ==> (\x. vsum(1..n) (\i. u i * e i x)) IN W`,
    GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
    REWRITE_TAC[VSUM_CLAUSES_NUMSEG; ARITH_EQ; COMPLEX_VEC_0] THEN STRIP_TAC
      THEN
    ASM_REWRITE_TAC[ARITH_RULE `1 <= SUC n`] THEN
    FIRST_ASSUM(MP_TAC o SPECL
     [`\x:A. vsum(1..n) (\i. (u:num->complex) i * (e:num->A->complex) i x)`;
      `\x:A. (u:num->complex) (SUC n) * (e:num->A->complex) (SUC n) x`]) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `i:num` THEN STRIP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
      ASM_ARITH_TAC;
      FIRST_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[ETA_AX] THEN
      FIRST_ASSUM MATCH_MP_TAC THEN ARITH_TAC]) in
  let GDM_IP_RCMUL = prove
   (`!(m:A measure_space) (a:complex) (f:A->complex) (g:A->complex).
          f IN measure_lp m (&2) /\ g IN measure_lp m (&2)
          ==> measure_integral m (\x. f x * cnj(a * g x)) =
              cnj a * measure_integral m (\x. f x * cnj(g x))`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[CNJ_MUL] THEN
    SUBGOAL_THEN `(\x:A. (f:A->complex) x * cnj(a:complex) * cnj((g:A->complex)
      x)) =
                  (\x. cnj a * (f x * cnj(g x)))` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN CONV_TAC COMPLEX_RING; ALL_TAC]
       THEN
    MP_TAC(ISPECL [`m:A measure_space`;
      `\x:A. (f:A->complex) x * cnj((g:A->complex) x)`; `cnj(a:complex)`]
      MEASURE_INTEGRAL_COMPLEX_LMUL) THEN
    ASM_SIMP_TAC[GDM_INTEGRABLE_MUL_CNJ]) in
  let GDM_LP2_0 = prove
   (`!(m:A measure_space) (f:A->complex).
          f IN measure_lp m (&2) ==> (\x. Cx(&0)) IN measure_lp m (&2)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`m:A measure_space`; `Cx(&0)`; `f:A->complex`] GDM_LP2_CMUL)
      THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_LZERO]) in
  let GDM_LP2_VSUM = prove
   (`!(m:A measure_space) (g:A->complex) (e:num->A->complex) (u:num->complex) n.
          g IN measure_lp m (&2) /\
          (!i. 1 <= i /\ i <= n ==> e i IN measure_lp m (&2))
          ==> (\x. vsum(1..n) (\i. u i * e i x)) IN measure_lp m (&2)`,
    REPEAT STRIP_TAC THEN MATCH_MP_TAC GDM_VSUM_IN THEN
    ASM_SIMP_TAC[GDM_LP2_ADD; GDM_LP2_CMUL] THEN
    MATCH_MP_TAC GDM_LP2_0 THEN EXISTS_TAC `g:A->complex` THEN
    ASM_REWRITE_TAC[]) in
  let GDM_IP_LVSUM = prove
   (`!(m:A measure_space) (g:A->complex) (e:num->A->complex) (u:num->complex) n.
          g IN measure_lp m (&2) /\
          (!i. 1 <= i /\ i <= n ==> e i IN measure_lp m (&2))
          ==> measure_integral m (\x. vsum(1..n) (\i. u i * e i x) * cnj(g x)) =
              vsum(1..n) (\i. u i * measure_integral m (\x. e i x * cnj(g x)))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `(\x:A. vsum(1..n) (\i. (u:num->complex) i * (e:num->A->complex) i x) *
             cnj((g:A->complex) x)) =
      (\x. vsum(1..n) (\i. u i * (e i x * cnj(g x))))` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:A` THEN
      SIMP_TAC[FINITE_NUMSEG; GSYM VSUM_COMPLEX_RMUL; COMPLEX_MUL_ASSOC];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`m:A measure_space`;
      `\i (x:A). (u:num->complex) i * ((e:num->A->complex) i x *
        cnj((g:A->complex) x))`;
      `1..n`] MEASURE_INTEGRAL_VSUM) THEN
    REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN ANTS_TAC THENL
     [X_GEN_TAC `i:num` THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`m:A measure_space`;
        `\x:A. (e:num->A->complex) i x * cnj((g:A->complex) x)`;
        `(u:num->complex) i`] MEASURE_INTEGRAL_COMPLEX_LMUL) THEN
      ASM_SIMP_TAC[GDM_INTEGRABLE_MUL_CNJ; ETA_AX];
      DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
    MATCH_MP_TAC VSUM_EQ_NUMSEG THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`m:A measure_space`;
      `\x:A. (e:num->A->complex) i x * cnj((g:A->complex) x)`;
      `(u:num->complex) i`] MEASURE_INTEGRAL_COMPLEX_LMUL) THEN
    ASM_SIMP_TAC[GDM_INTEGRABLE_MUL_CNJ; ETA_AX]) in
  let GDM_ON_COEFF = prove
   (`!(m:A measure_space) (e:num->A->complex) (u:num->complex) n k.
          (!i. 1 <= i /\ i <= n ==> e i IN measure_lp m (&2)) /\
          (!i j. 1 <= i /\ i <= n /\ 1 <= j /\ j <= n
                 ==> measure_integral m (\x. e i x * cnj(e j x)) =
                     if i = j then Cx(&1) else Cx(&0)) /\
          1 <= k /\ k <= n
          ==> measure_integral m (\x. vsum(1..n) (\i. u i * e i x) * cnj(e k x))
            =
              u k`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`m:A measure_space`; `(e:num->A->complex) k`;
      `e:num->A->complex`; `u:num->complex`; `n:num`] GDM_IP_LVSUM) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    TRANS_TAC EQ_TRANS
     `vsum(1..n) (\i. if i = k then (u:num->complex) k else vec 0)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC VSUM_EQ_NUMSEG THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
      ASM_SIMP_TAC[] THEN COND_CASES_TAC THEN
      ASM_REWRITE_TAC[COMPLEX_MUL_RID; COMPLEX_MUL_RZERO; COMPLEX_VEC_0];
      ASM_REWRITE_TAC[VSUM_DELTA; IN_NUMSEG]]) in
  let GDM_ON_PYTH = prove
   (`!(m:A measure_space) (g:A->complex) (e:num->A->complex) (u:num->complex) n.
          g IN measure_lp m (&2) /\
          (!i. 1 <= i /\ i <= n ==> e i IN measure_lp m (&2)) /\
          (!i j. 1 <= i /\ i <= n /\ 1 <= j /\ j <= n
                 ==> measure_integral m (\x. e i x * cnj(e j x)) =
                     if i = j then Cx(&1) else Cx(&0))
          ==> measure_lnorm m (&2) (\x. vsum(1..n) (\i. u i * e i x)) pow 2 =
              sum(1..n) (\i. norm(u i) pow 2)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(\x:A. vsum(1..n) (\i. (u:num->complex) i *
      (e:num->A->complex) i x))
                  IN measure_lp m (&2)` ASSUME_TAC THENL
     [MATCH_MP_TAC GDM_LP2_VSUM THEN EXISTS_TAC `g:A->complex` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ONCE_REWRITE_TAC[GSYM CX_INJ] THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[GSYM(MATCH_MP GDM_IP_SELF th)]) THEN
    MP_TAC(ISPECL [`m:A measure_space`;
      `\x:A. vsum(1..n) (\i. (u:num->complex) i * (e:num->A->complex) i x)`;
      `e:num->A->complex`; `u:num->complex`; `n:num`] GDM_IP_LVSUM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    TRANS_TAC EQ_TRANS `vsum(1..n) (\i. Cx(norm((u:num->complex) i) pow 2))`
      THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC VSUM_EQ_NUMSEG THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
      REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`m:A measure_space`;
        `\x:A. vsum(1..n) (\i. (u:num->complex) i * (e:num->A->complex) i x)`;
        `(e:num->A->complex) i`] GDM_IP_SYM) THEN
      ASM_SIMP_TAC[ETA_AX] THEN DISCH_THEN SUBST1_TAC THEN
      MP_TAC(ISPECL [`m:A measure_space`; `e:num->A->complex`; `u:num->complex`;
        `n:num`; `i:num`] GDM_ON_COEFF) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[COMPLEX_MUL_CNJ; CX_POW];
      SIMP_TAC[VSUM_CX; FINITE_NUMSEG]]) in
  let GDM_EPS_LIMIT = prove
   (`!(S:real) (c:real) (K:real).
          &0 <= S /\
          (!d:real. &0 < d /\ d <= &1 ==> S pow 2 <= c pow 2 * S + d * K)
          ==> S <= c pow 2`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(S:real) pow 2 <= (c:real) pow 2 * S` ASSUME_TAC THENL
     [REWRITE_TAC[GSYM REAL_NOT_LT] THEN DISCH_TAC THEN
      ABBREV_TAC `D:real = (S:real) pow 2 - (c:real) pow 2 * S` THEN
      SUBGOAL_THEN `&0 < (D:real)` ASSUME_TAC THENL
       [EXPAND_TAC "D" THEN ASM_REWRITE_TAC[REAL_SUB_LT]; ALL_TAC] THEN
      ABBREV_TAC `q:real = (D:real) + abs(K:real) + &1` THEN
      SUBGOAL_THEN `&0 < (q:real) /\ abs(K:real) < q /\ (D:real) <= q`
        STRIP_ASSUME_TAC THENL
       [EXPAND_TAC "q" THEN MP_TAC(SPEC `K:real` REAL_ABS_POS) THEN
        UNDISCH_TAC `&0 < (D:real)` THEN REAL_ARITH_TAC; ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `(D:real) / (q:real)`) THEN
      ASM_SIMP_TAC[REAL_LT_DIV; REAL_LE_LDIV_EQ; REAL_MUL_LID; REAL_NOT_LE] THEN
      MATCH_MP_TAC(REAL_ARITH
       `(D:real) / (q:real) * (K:real) <= D / q * abs K /\ D / q * abs K < D / q
         * q /\
        D / q * q = D /\ (S:real) pow 2 - (c:real) pow 2 * S = D
        ==> c pow 2 * S + D / q * K < S pow 2`) THEN
      ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_LMUL THEN
        ASM_SIMP_TAC[REAL_LE_DIV; REAL_LT_IMP_LE; REAL_ABS_LE];
        MATCH_MP_TAC REAL_LT_LMUL THEN ASM_SIMP_TAC[REAL_LT_DIV];
        ASM_SIMP_TAC[REAL_DIV_RMUL; REAL_LT_IMP_NZ]];
      ALL_TAC] THEN
    ASM_CASES_TAC `(S:real) = &0` THENL [ASM_REWRITE_TAC[REAL_LE_POW_2];
      ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_RCANCEL_IMP THEN EXISTS_TAC `S:real` THEN
    ASM_REWRITE_TAC[GSYM REAL_POW_2] THEN ASM_REAL_ARITH_TAC) in
  let GDM_ON_INJ = prove
   (`!(m:A measure_space) (e:num->A->complex) n.
          (!i j. 1 <= i /\ i <= n /\ 1 <= j /\ j <= n
                 ==> measure_integral m (\x. e i x * cnj(e j x)) =
                     if i = j then Cx(&1) else Cx(&0))
          ==> !i j. 1 <= i /\ i <= n /\ 1 <= j /\ j <= n /\ e i = e j ==> i =
            j`,
    REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(fun th -> MP_TAC(SPECL [`i:num`; `j:num`] th) THEN
                            MP_TAC(SPECL [`i:num`; `i:num`] th)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ; ARITH_EQ]) in
  let GDM_EPS_B1 = prove
   (`!(q:num->complex) (v:num->complex) (d:real) (n:num).
       (!i. norm(q i - cnj(v i)) <= d)
       ==> norm(vsum(1..n) (\i. q i * v i) - Cx(sum(1..n) (\i. norm(v i) pow
         2)))
           <= d * sum(1..n) (\i. norm(v i))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `Cx(sum(1..(n:num)) (\i. norm((v:num->complex) i) pow 2)) =
                  vsum(1..(n:num)) (\i. cnj((v:num->complex) i) *
                    (v:num->complex) i)`
    SUBST1_TAC THENL
     [REWRITE_TAC[COMPLEX_MUL_CNJ; GSYM CX_POW; VSUM_CX]; ALL_TAC] THEN
    SIMP_TAC[GSYM VSUM_SUB; FINITE_NUMSEG] THEN
    REWRITE_TAC[GSYM SUM_LMUL] THEN
    MATCH_MP_TAC VSUM_NORM_LE THEN REWRITE_TAC[FINITE_NUMSEG] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    REWRITE_TAC[GSYM COMPLEX_SUB_RDISTRIB; COMPLEX_NORM_MUL] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[NORM_POS_LE]) in
  let GDM_EPS_B2 = prove
   (`!(q:num->complex) (v:num->complex) (d:real) (n:num).
       &0 <= d /\ d <= &1 /\ (!i. norm(q i - cnj(v i)) <= d)
       ==> sum(1..n) (\i. norm(q i) pow 2)
           <= sum(1..n) (\i. norm(v i) pow 2) + d * (&2 * sum(1..n) (\i. norm(v
             i)) + &n)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `sum(1..(n:num)) (\i. norm((v:num->complex) i) pow 2) +
      (d:real) * (&2 * sum(1..(n:num)) (\i. norm((v:num->complex) i)) +
        &(n:num)) =
      sum(1..(n:num)) (\i. norm((v:num->complex) i) pow 2 +
                           (d:real) * (&2 * norm((v:num->complex) i) + &1))`
    SUBST1_TAC THENL
     [REWRITE_TAC[SUM_ADD_NUMSEG; SUM_LMUL; SUM_CONST_NUMSEG; ADD_SUB;
       REAL_MUL_RID];
      ALL_TAC] THEN
    MATCH_MP_TAC SUM_LE_NUMSEG THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    MATCH_MP_TAC(REAL_ARITH
     `(a:real) <= ((b:real) + (dd:real)) pow 2 /\ dd * dd <= dd
      ==> a <= b pow 2 + dd * (&2 * b + &1)`) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE2 THEN REWRITE_TAC[NORM_POS_LE] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN
      MP_TAC(ISPECL [`(q:num->complex) i`; `cnj((v:num->complex) i)`]
        NORM_TRIANGLE_SUB) THEN
      REWRITE_TAC[COMPLEX_NORM_CNJ] THEN REAL_ARITH_TAC;
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[]]) in
  let GDM_EPS_B3 = prove
   (`!(s:real) (t:real) (y:real) (a:real) (c:real) (d:real) (nn:real).
       &0 <= s /\ &0 <= t /\ &0 <= d /\ &0 <= nn /\ &0 <= y /\
       s <= a + d * t /\ a <= c * sqrt y /\ y <= s + d * (&2 * t + nn)
       ==> s pow 2 <= c pow 2 * s + d * (&2 * s * t + c pow 2 * (&2 * t + nn))`,
    REPEAT STRIP_TAC THEN
    ASM_CASES_TAC `(s:real) - (d:real) * (t:real) <= &0` THENL
     [SUBGOAL_THEN `(s:real) * s <= s * ((d:real) * (t:real))` MP_TAC THENL
       [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN `&0 <= (c:real) pow 2 * (s:real)` MP_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[REAL_LE_POW_2]; ALL_TAC]
         THEN
      SUBGOAL_THEN `&0 <= (d:real) * (s:real) * (t:real)` MP_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `&0 <= (d:real) * (c:real) pow 2 * (&2 * (t:real) +
        (nn:real))` MP_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_LE_POW_2] THEN
          ASM_REAL_ARITH_TAC;
        ALL_TAC] THEN
      REAL_ARITH_TAC;
      SUBGOAL_THEN `((s:real) - (d:real) * (t:real)) pow 2 <= (c:real) pow 2 *
        (y:real)` MP_TAC THENL
       [SUBGOAL_THEN `(c:real) pow 2 * (y:real) = ((c:real) * sqrt(y:real)) pow
         2` SUBST1_TAC THENL
         [ASM_SIMP_TAC[REAL_POW_MUL; SQRT_POW_2]; ALL_TAC] THEN
        MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN `(c:real) pow 2 * (y:real) <=
                    (c:real) pow 2 * ((s:real) + (d:real) * (&2 * (t:real) +
                      (nn:real)))` MP_TAC THENL
       [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_LE_POW_2]; ALL_TAC]
         THEN
      MP_TAC(SPEC `(d:real) * (t:real)` REAL_LE_POW_2) THEN
      REAL_ARITH_TAC]) in
  let GDM_EPS_EST = prove
   (`!(q:num->complex) (v:num->complex) (c:real) (d:real) (n:num).
       &0 < d /\ d <= &1 /\ (!i. norm(q i - cnj(v i)) <= d) /\
       norm(vsum(1..n) (\i. q i * v i)) <= c * sqrt(sum(1..n) (\i. norm(q i) pow
         2))
       ==> sum(1..n) (\i. norm(v i) pow 2) pow 2
           <= c pow 2 * sum(1..n) (\i. norm(v i) pow 2) +
              d * (&2 * sum(1..n) (\i. norm(v i) pow 2) * sum(1..n) (\i. norm(v
                i)) +
                   c pow 2 * (&2 * sum(1..n) (\i. norm(v i)) + &n))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `&0 <= (d:real)` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC]
      THEN
    MP_TAC(SPECL [`q:num->complex`; `v:num->complex`; `d:real`; `n:num`]
      GDM_EPS_B1) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(SPECL [`q:num->complex`; `v:num->complex`; `d:real`; `n:num`]
      GDM_EPS_B2) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MATCH_MP_TAC GDM_EPS_B3 THEN
    EXISTS_TAC `sum(1..(n:num)) (\i. norm((q:num->complex) i) pow 2)` THEN
    EXISTS_TAC `norm(vsum(1..(n:num)) (\i. (q:num->complex) i * (v:num->complex)
      i))` THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC SUM_POS_LE_NUMSEG THEN REWRITE_TAC[REAL_LE_POW_2];
      MATCH_MP_TAC SUM_POS_LE_NUMSEG THEN REWRITE_TAC[NORM_POS_LE];
      ASM_REWRITE_TAC[];
      REWRITE_TAC[REAL_POS];
      MATCH_MP_TAC SUM_POS_LE_NUMSEG THEN REWRITE_TAC[REAL_LE_POW_2];
      MP_TAC(ISPECL [`Cx(sum(1..(n:num)) (\i. norm((v:num->complex) i) pow 2))`;
                     `vsum(1..(n:num)) (\i. (q:num->complex) i *
                       (v:num->complex) i)`] NORM_SUB) THEN
      MP_TAC(ISPECL [`Cx(sum(1..(n:num)) (\i. norm((v:num->complex) i) pow 2))`;
                     `vsum(1..(n:num)) (\i. (q:num->complex) i *
                       (v:num->complex) i)`]
                    NORM_TRIANGLE_SUB) THEN
      REWRITE_TAC[COMPLEX_NORM_CX] THEN ASM_REAL_ARITH_TAC;
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[]]) in
  let GDM_EPS_APPROX = prove
   (`!(w:complex) (d:real).
       &0 < d ==> ?q. rational(Re q) /\ rational(Im q) /\ norm(q - w) <= d`,
    REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`Re(w:complex)`; `(d:real) / &2`] RATIONAL_APPROXIMATION) THEN
    MP_TAC(SPECL [`Im(w:complex)`; `(d:real) / &2`] RATIONAL_APPROXIMATION) THEN
    ASM_REWRITE_TAC[REAL_HALF] THEN
    DISCH_THEN(X_CHOOSE_THEN `r2:real` STRIP_ASSUME_TAC) THEN
    DISCH_THEN(X_CHOOSE_THEN `r1:real` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `complex((r1:real),(r2:real))` THEN
    ASM_REWRITE_TAC[RE; IM] THEN
    MP_TAC(SPEC `complex((r1:real),(r2:real)) - (w:complex)`
      COMPLEX_NORM_LE_RE_IM) THEN
    REWRITE_TAC[RE_SUB; IM_SUB; RE; IM] THEN ASM_REAL_ARITH_TAC) in
  let GDM_EPS = prove
   (`!(v:num->complex) (c:real) (n:num).
       (!q. q IN {q | IMAGE q (1..n) SUBSET {z | rational(Re z) /\ rational(Im
         z)} /\
                      {i | ~(q i = Cx(&0))} SUBSET 1..n /\ FINITE {i | ~(q i =
                        Cx(&0))}}
            ==> norm(vsum(1..n) (\i. q i * v i)) <= c * sqrt(sum(1..n) (\i.
              norm(q i) pow 2)))
       ==> sum(1..n) (\i. norm(v i) pow 2) <= c pow 2`,
    REPEAT STRIP_TAC THEN MATCH_MP_TAC GDM_EPS_LIMIT THEN
    EXISTS_TAC `&2 * sum(1..(n:num)) (\i. norm((v:num->complex) i) pow 2) *
                sum(1..(n:num)) (\i. norm((v:num->complex) i)) +
                (c:real) pow 2 * (&2 * sum(1..(n:num)) (\i.
                  norm((v:num->complex) i)) + &(n:num))` THEN
    CONJ_TAC THENL [MATCH_MP_TAC SUM_POS_LE_NUMSEG THEN
      REWRITE_TAC[REAL_LE_POW_2]; ALL_TAC] THEN
    X_GEN_TAC `d:real` THEN STRIP_TAC THEN
    MP_TAC(GEN `i:num` (SPECL [`cnj((v:num->complex) i)`; `d:real`]
      GDM_EPS_APPROX)) THEN
    ASM_REWRITE_TAC[SKOLEM_THM; FORALL_AND_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `q0:num->complex` STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC GDM_EPS_EST THEN EXISTS_TAC `q0:num->complex` THEN
      ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `\i. if 1 <= i /\ i <= (n:num) then
      (q0:num->complex) i else Cx(&0)`) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[IN_ELIM_THM] THEN
      SUBGOAL_THEN `{i | ~((if 1 <= i /\ i <= (n:num) then (q0:num->complex) i
        else Cx(&0)) = Cx(&0))}
                    SUBSET 1..(n:num)` ASSUME_TAC THENL
       [REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_NUMSEG] THEN GEN_TAC THEN
         COND_CASES_TAC THEN
        ASM_REWRITE_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_NUMSEG; IN_ELIM_THM] THEN
         ASM_SIMP_TAC[];
        MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `1..(n:num)` THEN
          ASM_REWRITE_TAC[FINITE_NUMSEG]];
      ALL_TAC] THEN
    MATCH_MP_TAC EQ_IMP THEN BINOP_TAC THENL
     [AP_TERM_TAC THEN MATCH_MP_TAC VSUM_EQ_NUMSEG THEN SIMP_TAC[];
      AP_TERM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC SUM_EQ_NUMSEG THEN
        SIMP_TAC[]]) in
  let GDM_QSET = prove
   (`!(n:num).
       COUNTABLE {q | IMAGE q (1..n) SUBSET {z | rational(Re z) /\ rational(Im
         z)} /\
                      {i | ~(q i = Cx(&0))} SUBSET 1..n /\ FINITE {i | ~(q i =
                        Cx(&0))}} /\
       ~({q | IMAGE q (1..n) SUBSET {z | rational(Re z) /\ rational(Im z)} /\
              {i | ~(q i = Cx(&0))} SUBSET 1..n /\ FINITE {i | ~(q i = Cx(&0))}}
                = {})`,
    GEN_TAC THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`1..(n:num)`; `{z:complex | rational(Re z) /\ rational(Im
       z)}`; `\i:num. Cx(&0)`]
                    COUNTABLE_RESTRICTED_FUNSPACE) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      SIMP_TAC[FINITE_IMP_COUNTABLE; FINITE_NUMSEG] THEN
      MATCH_MP_TAC COUNTABLE_SUBSET THEN
      EXISTS_TAC `IMAGE (\p:real#real. complex(FST p,SND p)) (rational CROSS
        rational)` THEN
      SIMP_TAC[COUNTABLE_IMAGE; COUNTABLE_CROSS; COUNTABLE_RATIONAL] THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_IMAGE; EXISTS_PAIR_THM; IN_CROSS; FST;
        SND] THEN
      X_GEN_TAC `z:complex` THEN STRIP_TAC THEN
      MAP_EVERY EXISTS_TAC [`Re(z:complex)`; `Im(z:complex)`] THEN
      ASM_REWRITE_TAC[COMPLEX; IN];
      REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN EXISTS_TAC `\i:num. Cx(&0)` THEN
      REWRITE_TAC[IN_ELIM_THM; EMPTY_GSPEC; EMPTY_SUBSET; FINITE_EMPTY] THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; RE_CX; IM_CX;
        RATIONAL_NUM]]) in
  let GDM_BOUND_Q = prove
   (`!(m:A measure_space) (V:(A->complex)->bool) (c:real) (e:num->A->complex)
     (n:num) (q:num->complex).
       V SUBSET measure_lp m (&2) /\
       (!f g. f IN V /\ g IN V ==> (\x. f x + g x) IN V) /\
       (!a f. f IN V ==> (\x. a * f x) IN V) /\
       (!f. f IN V ==> measure_ae m (\x. norm(f x) <= c * measure_lnorm m (&2)
         f)) /\
       (\x. Cx(&0)) IN V /\
       (!i. 1 <= i /\ i <= n ==> e i IN V) /\
       (!i j. 1 <= i /\ i <= n /\ 1 <= j /\ j <= n
              ==> measure_integral m (\x. e i x * cnj(e j x)) = if i = j then
                Cx(&1) else Cx(&0))
       ==> measure_ae m (\x. norm(vsum(1..n) (\i. q i * e i x)) <=
                             c * sqrt(sum(1..n) (\i. norm(q i) pow 2)))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(\x. vsum(1..(n:num)) (\i. (q:num->complex) i *
      (e:num->A->complex) i x))
                  IN (V:(A->complex)->bool)` ASSUME_TAC THENL
     [MATCH_MP_TAC GDM_VSUM_IN THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `measure_lnorm (m:A measure_space) (&2)
                    (\x. vsum(1..(n:num)) (\i. (q:num->complex) i *
                      (e:num->A->complex) i x)) =
                  sqrt(sum(1..(n:num)) (\i. norm((q:num->complex) i) pow 2))`
                    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`m:A measure_space`; `(\x. Cx(&0)):A->complex`;
       `e:num->A->complex`;
                     `q:num->complex`; `n:num`] GDM_ON_PYTH) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THENL
         [FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
           ASM_REWRITE_TAC[];
          GEN_TAC THEN DISCH_TAC THEN FIRST_ASSUM(MATCH_MP_TAC o
            REWRITE_RULE[SUBSET]) THEN
          ASM_SIMP_TAC[];
          ASM_REWRITE_TAC[]];
        ALL_TAC] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC
        POW_2_SQRT THEN
      MP_TAC(ISPECL [`m:A measure_space`;
        `\x. vsum(1..(n:num)) (\i. (q:num->complex) i * (e:num->A->complex) i
          x)`] GDM_LNORM2) THEN
      ANTS_TAC THENL
       [FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN ASM_REWRITE_TAC[];
         ALL_TAC] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT2 th] THEN MATCH_MP_TAC
        SQRT_POS_LE THEN
                           MP_TAC(CONJUNCT1 th) THEN REWRITE_TAC[]);
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC
      `\x. vsum(1..(n:num)) (\i. (q:num->complex) i * (e:num->A->complex) i x)`)
        THEN
    ASM_REWRITE_TAC[]) in
  let GDM_BOUND_AE = prove
   (`!(m:A measure_space) (V:(A->complex)->bool) (c:real) (e:num->A->complex)
     (n:num).
       V SUBSET measure_lp m (&2) /\
       (!f g. f IN V /\ g IN V ==> (\x. f x + g x) IN V) /\
       (!a f. f IN V ==> (\x. a * f x) IN V) /\
       (!f. f IN V ==> measure_ae m (\x. norm(f x) <= c * measure_lnorm m (&2)
         f)) /\
       (\x. Cx(&0)) IN V /\
       (!i. 1 <= i /\ i <= n ==> e i IN V) /\
       (!i j. 1 <= i /\ i <= n /\ 1 <= j /\ j <= n
              ==> measure_integral m (\x. e i x * cnj(e j x)) = if i = j then
                Cx(&1) else Cx(&0))
       ==> measure_ae m (\x. sum(1..n) (\i. norm(e i x) pow 2) <= c pow 2)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(SPEC `n:num` GDM_QSET) THEN
    DISCH_THEN(MP_TAC o MATCH_MP COUNTABLE_AS_IMAGE) THEN
    DISCH_THEN(X_CHOOSE_TAC `qq:num->num->complex`) THEN
    MATCH_MP_TAC MEASURE_AE_MONO THEN
    EXISTS_TAC `\x:A. !k:num. norm(vsum(1..(n:num)) (\i. (qq:num->num->complex)
      k i * (e:num->A->complex) i x))
                              <= (c:real) * sqrt(sum(1..(n:num)) (\i.
                                norm((qq:num->num->complex) k i) pow 2))` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[MEASURE_AE_COUNTABLE] THEN X_GEN_TAC `k:num` THEN
      MATCH_MP_TAC GDM_BOUND_Q THEN EXISTS_TAC `V:(A->complex)->bool` THEN
        ASM_REWRITE_TAC[];
      X_GEN_TAC `x:A` THEN REWRITE_TAC[] THEN STRIP_TAC THEN
      MATCH_MP_TAC GDM_EPS THEN ASM_REWRITE_TAC[FORALL_IN_IMAGE; IN_UNIV]]) in
  let GDM_BOUND = prove
   (`!(m:A measure_space) (V:(A->complex)->bool) (c:real) (e:num->A->complex)
     (n:num).
       measure_carrier m IN measure_finite m /\
       V SUBSET measure_lp m (&2) /\
       (!f g. f IN V /\ g IN V ==> (\x. f x + g x) IN V) /\
       (!a f. f IN V ==> (\x. a * f x) IN V) /\
       (!f. f IN V ==> measure_ae m (\x. norm(f x) <= c * measure_lnorm m (&2)
         f)) /\
       (\x. Cx(&0)) IN V /\
       (!i. 1 <= i /\ i <= n ==> e i IN V) /\
       (!i j. 1 <= i /\ i <= n /\ 1 <= j /\ j <= n
              ==> measure_integral m (\x. e i x * cnj(e j x)) = if i = j then
                Cx(&1) else Cx(&0))
       ==> &n <= c pow 2 * measure_value m (measure_carrier m)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `!i. 1 <= i /\ i <= (n:num)
                      ==> measure_real_integrable (m:A measure_space)
                            (\x. norm((e:num->A->complex) i x) pow 2) /\
                          measure_real_integral m (\x. norm(e i x) pow 2) = &1`
                            ASSUME_TAC THENL
     [X_GEN_TAC `i:num` THEN STRIP_TAC THEN
      SUBGOAL_THEN `(e:num->A->complex) i IN measure_lp (m:A measure_space)
        (&2)` ASSUME_TAC THENL
       [FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN ASM_SIMP_TAC[];
         ALL_TAC] THEN
      CONJ_TAC THENL
       [UNDISCH_TAC `(e:num->A->complex) i IN measure_lp (m:A measure_space)
         (&2)` THEN
        SIMP_TAC[GDM_LP2]; ALL_TAC] THEN
      SUBGOAL_THEN `measure_lnorm (m:A measure_space) (&2) ((e:num->A->complex)
        i) pow 2 =
                    measure_real_integral m (\x. norm(e i x) pow 2)` ASSUME_TAC
                      THENL
       [MP_TAC(ISPECL [`m:A measure_space`; `(e:num->A->complex) i`] GDM_LNORM2)
         THEN
        ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[SQRT_POW_2]; ALL_TAC]
          THEN
      MP_TAC(ISPECL [`m:A measure_space`; `(e:num->A->complex) i`] GDM_IP_SELF)
        THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      FIRST_ASSUM(MP_TAC o SPECL [`i:num`; `i:num`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[CX_INJ] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`m:A measure_space`; `V:(A->complex)->bool`; `c:real`;
      `e:num->A->complex`; `n:num`]
                  GDM_BOUND_AE) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`m:A measure_space`; `\i:num x:A. norm((e:num->A->complex) i
      x) pow 2`; `1..(n:num)`]
                  MEASURE_REAL_INTEGRAL_SUM) THEN
    REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN ANTS_TAC THENL [ASM_SIMP_TAC[];
      ALL_TAC] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`m:A measure_space`; `(c:real) pow 2`]
      MEASURE_REAL_INTEGRAL_CONST) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`m:A measure_space`;
                   `\x:A. sum(1..(n:num)) (\i. norm((e:num->A->complex) i x) pow
                     2)`;
                   `\x:A. (c:real) pow 2`] MEASURE_REAL_INTEGRAL_LE_AE) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `sum(1..(n:num)) (\i. measure_real_integral (m:A measure_space)
                    (\x. norm((e:num->A->complex) i x) pow 2)) = &n` (fun th ->
                      REWRITE_TAC[th]) THEN
    MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `sum(1..(n:num)) (\i. &1)` THEN
      CONJ_TAC THENL
     [MATCH_MP_TAC SUM_EQ_NUMSEG THEN ASM_SIMP_TAC[];
      REWRITE_TAC[SUM_CONST_NUMSEG; ADD_SUB; REAL_MUL_RID]]) in
  let GDM_AE_ZERO = prove
   (`!(m:A measure_space) (g:A->complex).
          g IN measure_lp m (&2) /\ measure_lnorm m (&2) g = &0
          ==> measure_ae m (\x. g x = Cx(&0))`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`m:A measure_space`; `g:A->complex`] GDM_LNORM2) THEN
    MP_TAC(ISPECL [`m:A measure_space`; `g:A->complex`] GDM_LP2) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SYM)) THEN
    ASM_SIMP_TAC[SQRT_EQ_0] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`m:A measure_space`; `\x:A. norm((g:A->complex) x) pow 2`]
      MEASURE_REAL_INTEGRAL_POS_EQ_0) THEN
    ASM_REWRITE_TAC[REAL_LE_POW_2] THEN DISCH_TAC THEN
    MATCH_MP_TAC MEASURE_AE_MONO THEN
    EXISTS_TAC `\x:A. norm((g:A->complex) x) pow 2 = &0` THEN
    ASM_SIMP_TAC[REAL_POW_EQ_0; COMPLEX_NORM_ZERO; ARITH_EQ]) in
  let GDM_INTEGRAL_AE_ZERO = prove
   (`!(m:A measure_space) (f:A->complex).
          measure_integrable m f /\ measure_ae m (\x. f x = Cx(&0))
          ==> measure_integral m f = Cx(&0)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`m:A measure_space`; `f:A->complex`; `\x:A. Cx(&0)`]
      MEASURE_INTEGRAL_AE_EQ) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2) THEN
    REWRITE_TAC[GSYM COMPLEX_VEC_0; MEASURE_INTEGRAL_0] THEN
    DISCH_THEN(ACCEPT_TAC o SYM)) in
  let GDM_ON_INDEP = prove
   (`!(m:A measure_space) (e:num->A->complex) (u:num->complex) n.
          (!i. 1 <= i /\ i <= n ==> e i IN measure_lp m (&2)) /\
          (!i j. 1 <= i /\ i <= n /\ 1 <= j /\ j <= n
                 ==> measure_integral m (\x. e i x * cnj(e j x)) =
                     if i = j then Cx(&1) else Cx(&0)) /\
          measure_ae m (\x. vsum(1..n) (\i. u i * e i x) = Cx(&0))
          ==> !k. 1 <= k /\ k <= n ==> u k = Cx(&0)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`m:A measure_space`; `e:num->A->complex`; `u:num->complex`;
                   `n:num`; `k:num`] GDM_ON_COEFF) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN `(\x:A. vsum(1..n) (\i. (u:num->complex) i *
      (e:num->A->complex) i x))
                  IN measure_lp (m:A measure_space) (&2)` ASSUME_TAC THENL
     [MATCH_MP_TAC GDM_LP2_VSUM THEN EXISTS_TAC `(e:num->A->complex) k` THEN
      ASM_SIMP_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC GDM_INTEGRAL_AE_ZERO THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`m:A measure_space`;
        `\x:A. vsum(1..n) (\i. (u:num->complex) i * (e:num->A->complex) i x)`;
        `(e:num->A->complex) k`] GDM_INTEGRABLE_MUL_CNJ) THEN
      ASM_SIMP_TAC[];
      MATCH_MP_TAC MEASURE_AE_MONO THEN
      EXISTS_TAC `\x:A. vsum(1..n) (\i. (u:num->complex) i * (e:num->A->complex)
        i x) =
                        Cx(&0)` THEN
      ASM_SIMP_TAC[COMPLEX_MUL_LZERO]]) in
  let GDM_GS_ORTH = prove
   (`!(m:A measure_space) (f:A->complex) (e:num->A->complex) n k.
          f IN measure_lp m (&2) /\
          (!i. 1 <= i /\ i <= n ==> e i IN measure_lp m (&2)) /\
          (!i j. 1 <= i /\ i <= n /\ 1 <= j /\ j <= n
                 ==> measure_integral m (\x. e i x * cnj(e j x)) =
                     if i = j then Cx(&1) else Cx(&0)) /\
          1 <= k /\ k <= n
          ==> measure_integral m
                (\x. (f x + --Cx(&1) *
                      vsum(1..n) (\i. measure_integral m (\y. f y * cnj(e i y))
                        * e i x)) *
                     cnj(e k x)) = Cx(&0)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(\x:A. vsum(1..(n:num)) (\i. measure_integral (m:A
      measure_space)
                    (\y. (f:A->complex) y * cnj((e:num->A->complex) i y)) * e i
                      x))
                  IN measure_lp m (&2)` ASSUME_TAC THENL
     [MATCH_MP_TAC GDM_LP2_VSUM THEN EXISTS_TAC `f:A->complex` THEN
      ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`m:A measure_space`; `f:A->complex`;
      `\x:A. --Cx(&1) * vsum(1..(n:num)) (\i. measure_integral (m:A
        measure_space)
                    (\y. (f:A->complex) y * cnj((e:num->A->complex) i y)) * e i
                      x)`;
      `(e:num->A->complex) k`] GDM_IP_LADD) THEN
    ASM_SIMP_TAC[GDM_LP2_CMUL] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`m:A measure_space`; `--Cx(&1)`;
      `\x:A. vsum(1..(n:num)) (\i. measure_integral (m:A measure_space)
                    (\y. (f:A->complex) y * cnj((e:num->A->complex) i y)) * e i
                      x)`;
      `(e:num->A->complex) k`] GDM_IP_LCMUL) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`m:A measure_space`; `e:num->A->complex`;
      `\i. measure_integral (m:A measure_space)
             (\y. (f:A->complex) y * cnj((e:num->A->complex) i y))`;
      `n:num`; `k:num`] GDM_ON_COEFF) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[COMPLEX_MUL_LNEG; COMPLEX_MUL_LID; COMPLEX_ADD_RINV]) in
  let GDM_ON_SUC = prove
   (`!(m:A measure_space) (e:num->A->complex) (h:A->complex) n.
          h IN measure_lp m (&2) /\
          (!i. 1 <= i /\ i <= n ==> e i IN measure_lp m (&2)) /\
          (!i j. 1 <= i /\ i <= n /\ 1 <= j /\ j <= n
                 ==> measure_integral m (\x. e i x * cnj(e j x)) =
                     if i = j then Cx(&1) else Cx(&0)) /\
          measure_integral m (\x. h x * cnj(h x)) = Cx(&1) /\
          (!k. 1 <= k /\ k <= n ==> measure_integral m (\x. h x * cnj(e k x)) =
            Cx(&0))
          ==> !i j. 1 <= i /\ i <= SUC n /\ 1 <= j /\ j <= SUC n
                    ==> measure_integral m
                          (\x. (if i = SUC n then h else e i) x *
                               cnj((if j = SUC n then h else e j) x)) =
                        if i = j then Cx(&1) else Cx(&0)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_CASES_TAC `(i:num) = SUC n` THEN ASM_CASES_TAC `(j:num) = SUC n` THENL
     [ASM_REWRITE_TAC[];
      SUBGOAL_THEN `~(SUC n = (j:num)) /\ j <= n` STRIP_ASSUME_TAC THENL
       [ASM_ARITH_TAC; ALL_TAC] THEN
      ASM_SIMP_TAC[];
      SUBGOAL_THEN `(i:num) <= n` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      MP_TAC(ISPECL [`m:A measure_space`; `h:A->complex`; `(e:num->A->complex)
        i`]
        GDM_IP_SYM) THEN
      ASM_SIMP_TAC[CNJ_CX];
      SUBGOAL_THEN `(i:num) <= n /\ (j:num) <= n` STRIP_ASSUME_TAC THENL
       [ASM_ARITH_TAC; ALL_TAC] THEN
      ASM_SIMP_TAC[]]) in
  let GDM_NORMALIZE = prove
   (`!(m:A measure_space) (g:A->complex).
          g IN measure_lp m (&2) /\ ~(measure_lnorm m (&2) g = &0)
          ==> measure_integral m
                (\x. (Cx(inv(measure_lnorm m (&2) g)) * g x) *
                     cnj(Cx(inv(measure_lnorm m (&2) g)) * g x)) = Cx(&1)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`m:A measure_space`;
      `Cx(inv(measure_lnorm (m:A measure_space) (&2) (g:A->complex)))`;
      `g:A->complex`;
      `\x:A. Cx(inv(measure_lnorm (m:A measure_space) (&2) (g:A->complex))) * g
        x`]
      GDM_IP_LCMUL) THEN
    ASM_SIMP_TAC[GDM_LP2_CMUL] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`m:A measure_space`;
      `Cx(inv(measure_lnorm (m:A measure_space) (&2) (g:A->complex)))`;
      `g:A->complex`; `g:A->complex`] GDM_IP_RCMUL) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[GDM_IP_SELF; CNJ_CX; GSYM CX_MUL; CX_INJ] THEN
    UNDISCH_TAC `~(measure_lnorm (m:A measure_space) (&2) (g:A->complex) = &0)`
      THEN
    CONV_TAC REAL_FIELD) in
  let GDM_MAXON = prove
   (`!(m:A measure_space) (V:(A->complex)->bool) (c:real).
       measure_carrier m IN measure_finite m /\
       V SUBSET measure_lp m (&2) /\
       (!f g. f IN V /\ g IN V ==> (\x. f x + g x) IN V) /\
       (!a f. f IN V ==> (\x. a * f x) IN V) /\
       (!f. f IN V ==> measure_ae m (\x. norm(f x) <= c * measure_lnorm m (&2)
         f)) /\
       (\x. Cx(&0)) IN V
       ==> ?n. (?e. (!i. 1 <= i /\ i <= n ==> e i IN V) /\
                    (!i j. 1 <= i /\ i <= n /\ 1 <= j /\ j <= n
                           ==> measure_integral m (\x. e i x * cnj(e j x)) =
                               if i = j then Cx(&1) else Cx(&0))) /\
               (!k. (?e. (!i. 1 <= i /\ i <= k ==> e i IN V) /\
                         (!i j. 1 <= i /\ i <= k /\ 1 <= j /\ j <= k
                                ==> measure_integral m (\x. e i x * cnj(e j x))
                                  =
                                    if i = j then Cx(&1) else Cx(&0)))
                    ==> k <= n)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPEC `\n:num. ?e:num->A->complex.
        (!i. 1 <= i /\ i <= n ==> e i IN (V:(A->complex)->bool)) /\
        (!i j. 1 <= i /\ i <= n /\ 1 <= j /\ j <= n
               ==> measure_integral (m:A measure_space) (\x. e i x * cnj(e j x))
                 =
                   if i = j then Cx(&1) else Cx(&0))` num_MAX) THEN
    REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN CONJ_TAC THENL
     [EXISTS_TAC `0` THEN EXISTS_TAC `\i:num. \x:A. Cx(&0)` THEN
      REPEAT STRIP_TAC THEN MATCH_MP_TAC(TAUT `F ==> p`) THEN ASM_ARITH_TAC;
      MP_TAC(SPEC `(c:real) pow 2 * measure_value (m:A measure_space)
        (measure_carrier m)`
        REAL_ARCH_SIMPLE) THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `N:num` THEN DISCH_TAC THEN
      X_GEN_TAC `k:num` THEN
      DISCH_THEN(X_CHOOSE_THEN `e:num->A->complex` STRIP_ASSUME_TAC) THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_LE] THEN MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `(c:real) pow 2 * measure_value (m:A measure_space)
        (measure_carrier m)` THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`m:A measure_space`; `V:(A->complex)->bool`; `c:real`;
                     `e:num->A->complex`; `k:num`] GDM_BOUND) THEN
      ASM_REWRITE_TAC[]]) in
  let GDM_SPAN = prove
   (`!(m:A measure_space) (V:(A->complex)->bool) (e:num->A->complex) n f.
       V SUBSET measure_lp m (&2) /\
       (!f g. f IN V /\ g IN V ==> (\x. f x + g x) IN V) /\
       (!a f. f IN V ==> (\x. a * f x) IN V) /\
       (\x. Cx(&0)) IN V /\
       (!i. 1 <= i /\ i <= n ==> e i IN V) /\
       (!i j. 1 <= i /\ i <= n /\ 1 <= j /\ j <= n
              ==> measure_integral m (\x. e i x * cnj(e j x)) =
                  if i = j then Cx(&1) else Cx(&0)) /\
       (!k. (?e. (!i. 1 <= i /\ i <= k ==> e i IN V) /\
                 (!i j. 1 <= i /\ i <= k /\ 1 <= j /\ j <= k
                        ==> measure_integral m (\x. e i x * cnj(e j x)) =
                            if i = j then Cx(&1) else Cx(&0)))
            ==> k <= n) /\
       f IN V
       ==> measure_ae m (\x. f x = vsum(1..n)
                                (\i. measure_integral m (\y. f y * cnj(e i y)) *
                                  e i x))`,
    REPEAT STRIP_TAC THEN
    ABBREV_TAC `g = \x:A. (f:A->complex) x + --Cx(&1) *
      vsum(1..(n:num)) (\i. measure_integral (m:A measure_space)
        (\y. f y * cnj((e:num->A->complex) i y)) * e i x)` THEN
    SUBGOAL_THEN `(g:A->complex) IN (V:(A->complex)->bool)` ASSUME_TAC THENL
     [EXPAND_TAC "g" THEN FIRST_ASSUM MATCH_MP_TAC THEN CONJ_TAC THENL
       [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      FIRST_ASSUM MATCH_MP_TAC THEN MATCH_MP_TAC GDM_VSUM_IN THEN
        ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `!i. 1 <= i /\ i <= (n:num)
                      ==> (e:num->A->complex) i IN measure_lp (m:A
                        measure_space) (&2)`
      ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET])
       THEN
      ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(f:A->complex) IN measure_lp (m:A measure_space) (&2) /\
                  (g:A->complex) IN measure_lp m (&2)` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
      ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `!k. 1 <= k /\ k <= (n:num)
                      ==> measure_integral (m:A measure_space)
                            (\x. (g:A->complex) x * cnj((e:num->A->complex) k
                              x)) = Cx(&0)`
      ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN EXPAND_TAC "g" THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC GDM_GS_ORTH THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_CASES_TAC `measure_lnorm (m:A measure_space) (&2) (g:A->complex) = &0`
      THENL
     [MP_TAC(ISPECL [`m:A measure_space`; `g:A->complex`] GDM_AE_ZERO) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN MATCH_MP_TAC MEASURE_AE_MONO THEN
      EXISTS_TAC `\x:A. (g:A->complex) x = Cx(&0)` THEN ASM_REWRITE_TAC[] THEN
      EXPAND_TAC "g" THEN REWRITE_TAC[] THEN X_GEN_TAC `x:A` THEN STRIP_TAC THEN
      MATCH_MP_TAC(COMPLEX_RING
        `(a:complex) + --Cx(&1) * (b:complex) = Cx(&0) ==> a = b`) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `SUC n <= n` MP_TAC THENL [ALL_TAC; ARITH_TAC] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    EXISTS_TAC `\i. if i = SUC n
                    then (\x:A. Cx(inv(measure_lnorm (m:A measure_space) (&2)
                      (g:A->complex))) *
                                g x)
                    else (e:num->A->complex) i` THEN
    REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `i:num` THEN STRIP_TAC THEN COND_CASES_TAC THENL
       [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        FIRST_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC];
      MATCH_MP_TAC GDM_ON_SUC THEN REWRITE_TAC[] THEN
      ASM_SIMP_TAC[GDM_LP2_CMUL; GDM_NORMALIZE] THEN
      X_GEN_TAC `k:num` THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`m:A measure_space`;
        `Cx(inv(measure_lnorm (m:A measure_space) (&2) (g:A->complex)))`;
        `g:A->complex`; `(e:num->A->complex) k`] GDM_IP_LCMUL) THEN
      ASM_SIMP_TAC[COMPLEX_MUL_RZERO]]) in
  prove
   (`!(m:A measure_space) (V:(A->complex)->bool) c.
      measure_carrier m IN measure_finite m /\
      V SUBSET measure_lp m (&2) /\
      (!f g. f IN V /\ g IN V ==> (\x. f x + g x) IN V) /\
      (!a f. f IN V ==> (\x. a * f x) IN V) /\
      (!f. f IN V ==> measure_ae m (\x. norm(f x) <= c * measure_lnorm m (&2)
        f))
      ==> ?B. FINITE B /\ B SUBSET V /\
              (!u. measure_ae m (\x. vsum B (\f. u f * f x) = Cx(&0))
                   ==> !f. f IN B ==> u f = Cx(&0)) /\
              (!f. f IN V ==> ?u. measure_ae m (\x. f x = vsum B (\g. u g * g
                x))) /\
              &(CARD B) <= c pow 2 * measure_value m (measure_carrier m)`,
    REPEAT STRIP_TAC THEN
    ASM_CASES_TAC `V:(A->complex)->bool = {}` THENL
     [EXISTS_TAC `{}:(A->complex)->bool` THEN
      ASM_REWRITE_TAC[FINITE_EMPTY; EMPTY_SUBSET; NOT_IN_EMPTY; CARD_CLAUSES]
        THEN
      MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_LE_POW_2;
        MEASURE_VALUE_POS];
      ALL_TAC] THEN
    SUBGOAL_THEN `(\x:A. Cx(&0)) IN (V:(A->complex)->bool)` ASSUME_TAC THENL
     [FIRST_X_ASSUM(X_CHOOSE_TAC `f0:A->complex` o REWRITE_RULE[GSYM
       MEMBER_NOT_EMPTY]) THEN
      FIRST_ASSUM(MP_TAC o SPECL [`Cx(&0)`; `f0:A->complex`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[COMPLEX_MUL_LZERO]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`m:A measure_space`; `V:(A->complex)->bool`; `c:real`]
      GDM_MAXON) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `n:num` (CONJUNCTS_THEN2
      (X_CHOOSE_THEN `e:num->A->complex` STRIP_ASSUME_TAC) ASSUME_TAC)) THEN
    SUBGOAL_THEN `!i. 1 <= i /\ i <= (n:num)
                      ==> (e:num->A->complex) i IN measure_lp (m:A
                        measure_space) (&2)`
      ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET])
       THEN
      ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`m:A measure_space`; `e:num->A->complex`; `n:num`]
      GDM_ON_INJ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `!i j. i IN 1..(n:num) /\ j IN 1..n /\
                        (e:num->A->complex) i = e j ==> i = j` ASSUME_TAC THENL
     [REWRITE_TAC[IN_NUMSEG] THEN REPEAT STRIP_TAC THEN
      FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    EXISTS_TAC `IMAGE (e:num->A->complex) (1..n)` THEN
    CONJ_TAC THENL [SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG]; ALL_TAC] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_NUMSEG] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!(u:(A->complex)->complex) (x:A).
        vsum (IMAGE (e:num->A->complex) (1..(n:num))) (\g. u g * g x) =
        vsum (1..n) (\i. u (e i) * e i x)`
     (fun th -> REWRITE_TAC[th]) THENL
     [REPEAT GEN_TAC THEN
      MP_TAC(ISPECL [`e:num->A->complex`;
                     `\g:A->complex. (u:(A->complex)->complex) g * g (x:A)`;
                     `1..(n:num)`] VSUM_IMAGE) THEN
      REWRITE_TAC[FINITE_NUMSEG; o_DEF] THEN BETA_TAC THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN ACCEPT_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN `CARD (IMAGE (e:num->A->complex) (1..(n:num))) = n`
     (fun th -> REWRITE_TAC[th]) THENL
     [MP_TAC(ISPECL [`e:num->A->complex`; `1..(n:num)`] CARD_IMAGE_INJ) THEN
      REWRITE_TAC[FINITE_NUMSEG; CARD_NUMSEG_1] THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN ACCEPT_TAC];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [X_GEN_TAC `u:(A->complex)->complex` THEN DISCH_TAC THEN
      REWRITE_TAC[FORALL_IN_IMAGE; IN_NUMSEG] THEN
      MP_TAC(ISPECL [`m:A measure_space`; `e:num->A->complex`;
                     `\i:num. (u:(A->complex)->complex) ((e:num->A->complex)
                       i)`;
                     `n:num`] GDM_ON_INDEP) THEN
      BETA_TAC THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC];
      X_GEN_TAC `f:A->complex` THEN DISCH_TAC THEN
      EXISTS_TAC `\g:A->complex. measure_integral (m:A measure_space)
                    (\y:A. (f:A->complex) y * cnj(g y))` THEN
      BETA_TAC THEN MATCH_MP_TAC GDM_SPAN THEN
      EXISTS_TAC `V:(A->complex)->bool` THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`m:A measure_space`; `V:(A->complex)->bool`; `c:real`;
                     `e:num->A->complex`; `n:num`] GDM_BOUND) THEN
      ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Bessel's inequality (the squared norms of the coefficients of w along an  *)
(* orthonormal family e 1, ..., e n sum to at most the integral of norm(w x) *)
(* pow 2).                                                                   *)
(* ------------------------------------------------------------------------- *)

(* The family is indexed by 1..n, with no finiteness assumption on m. The
   local lemmas: integrals of conjugates and of Cx of real functions
   (lp2_l103_cnj, lp2_l103_cx, as GDM_INTEGRAL_CNJ and GDM_INTEGRAL_CX of
   T1), the expansion of norm(w - vsum(1..n) (\j. c j * y j)) pow 2
   (lp2_l103_three, lp2_l103_expand), the Kronecker double sum
   (lp2_l103_delta), integrals of finite sums (lp2_l103_vsumint), the
   integral of the expansion with c j the coefficient of w along e j
   (lp2_l103_terms) and real parts of such integrals (lp2_l103_reint); the
   integral of the nonnegative expansion then gives the bound. *)

let MEASURE_BESSEL_INEQUALITY =
  let lp2_l103_cnj = prove
   (`!(m:A measure_space) (h:A->complex).
          measure_integrable m h
          ==> measure_integrable m (\x. cnj(h x)) /\
              measure_integral m (\x. cnj(h x)) = cnj(measure_integral m h)`,
    REPEAT GEN_TAC THEN
    REWRITE_TAC[measure_integrable; DIMINDEX_2; FORALL_2; GSYM RE_DEF;
                GSYM IM_DEF; RE_CNJ; IM_CNJ] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`m:A measure_space`; `\x:A. Im((h:A->complex) x)`]
      MEASURE_REAL_INTEGRAL_NEG) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[measure_integral; measure_integrable; DIMINDEX_2; FORALL_2;
                GSYM RE_DEF; GSYM IM_DEF; RE_CNJ; IM_CNJ] THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[COMPLEX_EQ; RE_CNJ; IM_CNJ; RE_DEF; IM_DEF] THEN
    SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
    REWRITE_TAC[GSYM RE_DEF; GSYM IM_DEF; RE_CNJ; IM_CNJ] THEN
    ASM_REWRITE_TAC[]) in
  let lp2_l103_cx = prove
   (`!(m:A measure_space) (r:A->real).
          measure_real_integrable m r
          ==> measure_integrable m (\x. Cx(r x)) /\
              measure_integral m (\x. Cx(r x)) = Cx(measure_real_integral m r)`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `measure_real_integrable m (\x:A. &0) /\
                  measure_real_integral m (\x:A. &0) = &0` STRIP_ASSUME_TAC
                    THENL
     [MP_TAC(ISPECL [`m:A measure_space`; `r:A->real`; `&0:real`]
        MEASURE_REAL_INTEGRAL_LMUL) THEN
      ASM_REWRITE_TAC[REAL_MUL_LZERO];
      ALL_TAC] THEN
    SUBGOAL_THEN `measure_integrable m (\x:A. Cx((r:A->real) x))` ASSUME_TAC
      THENL
     [ASM_REWRITE_TAC[measure_integrable; DIMINDEX_2; FORALL_2; GSYM RE_DEF;
                      GSYM IM_DEF; RE_CX; IM_CX; ETA_AX];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[measure_integral; COMPLEX_EQ; RE_CX; IM_CX] THEN
    REWRITE_TAC[RE_DEF; IM_DEF] THEN SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH]
      THEN
    REWRITE_TAC[GSYM RE_DEF; GSYM IM_DEF; RE_CX; IM_CX; ETA_AX] THEN
    ASM_REWRITE_TAC[]) in
  let lp2_l103_three = prove
   (`!(n:num) (w:complex) (c:num->complex) (y:num->complex).
       vsum(1..n) (\j:num. cnj(c j) * (w * cnj(y j))) =
       w * cnj(vsum(1..n) (\j:num. c j * y j)) /\
       vsum(1..n) (\i:num. c i * cnj(w * cnj(y i))) =
       cnj w * vsum(1..n) (\j:num. c j * y j) /\
       vsum(1..n) (\i:num. vsum(1..n)
         (\j:num. (c i * cnj(c j)) * (y i * cnj(y j)))) =
       vsum(1..n) (\j:num. c j * y j) * cnj(vsum(1..n) (\j:num. c j * y j))`,
    REPEAT GEN_TAC THEN SIMP_TAC[CNJ_VSUM; FINITE_NUMSEG; CNJ_MUL; CNJ_CNJ] THEN
    SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; GSYM VSUM_COMPLEX_RMUL; FINITE_NUMSEG] THEN
    REPEAT CONJ_TAC THEN MATCH_MP_TAC VSUM_EQ THEN REPEAT STRIP_TAC THEN
    REWRITE_TAC[] THEN
    TRY(MATCH_MP_TAC VSUM_EQ THEN REPEAT STRIP_TAC THEN REWRITE_TAC[]) THEN
    CONV_TAC COMPLEX_RING) in
  let lp2_l103_expand = prove
   (`!(n:num) (w:complex) (c:num->complex) (y:num->complex).
       Cx(norm(w - vsum(1..n) (\j:num. c j * y j)) pow 2) =
       ((w * cnj w - vsum(1..n) (\j:num. cnj(c j) * (w * cnj(y j)))) -
        vsum(1..n) (\i:num. c i * cnj(w * cnj(y i)))) +
       vsum(1..n) (\i:num. vsum(1..n)
         (\j:num. (c i * cnj(c j)) * (y i * cnj(y j))))`,
    REWRITE_TAC[lp2_l103_three; CX_POW; GSYM COMPLEX_MUL_CNJ; CNJ_SUB] THEN
    CONV_TAC COMPLEX_RING) in
  let lp2_l103_delta = prove
   (`!(n:num) (c:num->complex).
       vsum(1..n) (\i:num. vsum(1..n)
         (\j:num. (c i * cnj(c j)) * (if i = j then Cx(&1) else Cx(&0)))) =
       Cx(sum(1..n) (\j:num. norm(c j) pow 2))`,
    REPEAT GEN_TAC THEN REWRITE_TAC[GSYM VSUM_CX; CX_POW] THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    TRANS_TAC EQ_TRANS
     `vsum(1..n) (\j:num. if j = i then Cx(norm((c:num->complex) i)) pow 2
                          else vec 0)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      REWRITE_TAC[COMPLEX_VEC_0] THEN ASM_CASES_TAC `i:num = j` THEN
      ASM_REWRITE_TAC[COMPLEX_MUL_RID; COMPLEX_MUL_RZERO; COMPLEX_MUL_CNJ] THEN
      COND_CASES_TAC THEN ASM_MESON_TAC[];
      ASM_REWRITE_TAC[VSUM_DELTA]]) in
  let lp2_l103_vsumint = prove
   (`!(m:A measure_space) (n:num) (f:num->A->complex) (v:num->complex).
       (!j:num. 1 <= j /\ j <= n
                ==> measure_integrable m (f j) /\ measure_integral m (f j) = v
                  j)
       ==> measure_integrable m (\x:A. vsum(1..n) (\j:num. f j x)) /\
           measure_integral m (\x:A. vsum(1..n) (\j:num. f j x)) = vsum(1..n)
             v`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`m:A measure_space`; `f:num->A->complex`; `1..n`]
      MEASURE_INTEGRAL_VSUM) THEN
    ASM_SIMP_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    MATCH_MP_TAC VSUM_EQ THEN ASM_SIMP_TAC[IN_NUMSEG]) in
  let lp2_l103_terms = prove
   (`!(m:A measure_space) (n:num) (e:num->A->complex) (w:A->complex)
      (c:num->complex).
      (!i:num j:num. 1 <= i /\ i <= n /\ 1 <= j /\ j <= n
         ==> measure_integrable m (\x:A. e i x * cnj(e j x))) /\
      (!i:num j:num. 1 <= i /\ i <= n /\ 1 <= j /\ j <= n
         ==> measure_integral m (\x:A. e i x * cnj(e j x)) =
             (if i = j then Cx(&1) else Cx(&0))) /\
      measure_real_integrable m (\x:A. norm(w x) pow 2) /\
      (!j:num. 1 <= j /\ j <= n
         ==> measure_integrable m (\x:A. w x * cnj(e j x)) /\
             measure_integral m (\x:A. w x * cnj(e j x)) = c j)
      ==> measure_integrable m
            (\x:A. Cx(norm(w x - vsum(1..n) (\j:num. c j * e j x)) pow 2)) /\
          measure_integral m
            (\x:A. Cx(norm(w x - vsum(1..n) (\j:num. c j * e j x)) pow 2)) =
          Cx(measure_real_integral m (\x:A. norm(w x) pow 2) -
             sum(1..n) (\j:num. norm(c j) pow 2))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[lp2_l103_expand] THEN
    SUBGOAL_THEN
     `measure_integrable m (\x:A. (w:A->complex) x * cnj(w x)) /\
      measure_integral m (\x:A. w x * cnj(w x)) =
      Cx(measure_real_integral m (\x:A. norm(w x) pow 2))`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[COMPLEX_MUL_CNJ; GSYM CX_POW] THEN
      MP_TAC(ISPECL [`m:A measure_space`; `\x:A. norm((w:A->complex) x) pow 2`]
        lp2_l103_cx) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`m:A measure_space`; `n:num`;
      `\(j:num) (x:A). cnj((c:num->complex) j) *
                       ((w:A->complex) x * cnj((e:num->A->complex) j x))`;
      `\j:num. cnj((c:num->complex) j) * c j`] lp2_l103_vsumint) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[MEASURE_INTEGRAL_COMPLEX_LMUL];
      STRIP_TAC] THEN
    MP_TAC(ISPECL [`m:A measure_space`; `n:num`;
      `\(i:num) (x:A). (c:num->complex) i *
                       cnj((w:A->complex) x * cnj((e:num->A->complex) i x))`;
      `\i:num. (c:num->complex) i * cnj(c i)`] lp2_l103_vsumint) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[MEASURE_INTEGRAL_COMPLEX_LMUL; lp2_l103_cnj];
      STRIP_TAC] THEN
    MP_TAC(ISPECL [`m:A measure_space`; `n:num`;
      `\(i:num) (x:A). vsum(1..n) (\j:num. ((c:num->complex) i * cnj(c j)) *
                       ((e:num->A->complex) i x * cnj(e j x)))`;
      `\i:num. vsum(1..n) (\j:num. ((c:num->complex) i * cnj(c j)) *
                       (if i = j then Cx(&1) else Cx(&0)))`] lp2_l103_vsumint)
                         THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [X_GEN_TAC `i:num` THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`m:A measure_space`; `n:num`;
        `\(j:num) (x:A). ((c:num->complex) i * cnj(c j)) *
                         ((e:num->A->complex) i x * cnj(e j x))`;
        `\j:num. ((c:num->complex) i * cnj(c j)) *
                 (if i = j then Cx(&1) else Cx(&0))`] lp2_l103_vsumint) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[MEASURE_INTEGRAL_COMPLEX_LMUL];
      STRIP_TAC] THEN
    ASM_SIMP_TAC[MEASURE_INTEGRAL_SUB; MEASURE_INTEGRAL_ADD] THEN
    REWRITE_TAC[lp2_l103_delta; COMPLEX_MUL_CNJ; GSYM CX_POW; VSUM_CX; CX_SUB]
      THEN
    MATCH_MP_TAC(COMPLEX_RING
     `c = b /\ d = b ==> (a - b) - c + d = a - b:complex`) THEN
    REWRITE_TAC[]) in
  let lp2_l103_reint = prove
   (`!(m:A measure_space) (r:A->real) (z:real).
       measure_integrable m (\x:A. Cx(r x)) /\
       measure_integral m (\x:A. Cx(r x)) = Cx z
       ==> measure_real_integrable m r /\ measure_real_integral m r = z`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`m:A measure_space`; `\x:A. Cx((r:A->real) x)`; `1`]
      MEASURE_INTEGRAL_COMPONENT) THEN
    ASM_REWRITE_TAC[DIMINDEX_2; ARITH; GSYM RE_DEF; RE_CX; ETA_AX] THEN
    MESON_TAC[]) in
  prove
 (`!(m:A measure_space) (n:num) (e:num->A->complex) (w:A->complex).
    (!i:num j:num. 1 <= i /\ i <= n /\ 1 <= j /\ j <= n
       ==> measure_integrable m (\x:A. e i x * cnj(e j x))) /\
    (!i:num j:num. 1 <= i /\ i <= n /\ 1 <= j /\ j <= n
       ==> measure_integral m (\x:A. e i x * cnj(e j x)) =
           (if i = j then Cx(&1) else Cx(&0))) /\
    measure_real_integrable m (\x:A. norm(w x) pow 2) /\
    (!j:num. 1 <= j /\ j <= n
       ==> measure_integrable m (\x:A. w x * cnj(e j x)))
    ==> sum (1..n)
          (\j:num. norm(measure_integral m (\x:A. w x * cnj(e j x))) pow 2)
        <= measure_real_integral m (\x:A. norm(w x) pow 2)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`m:A measure_space`; `n:num`; `e:num->A->complex`;
      `w:A->complex`;
      `\j:num. measure_integral m
                 (\x:A. (w:A->complex) x * cnj((e:num->A->complex) j x))`]
      lp2_l103_terms) THEN
    ASM_SIMP_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP lp2_l103_reint) THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`m:A measure_space`;
      `\x:A. norm((w:A->complex) x -
                  vsum(1..n) (\j:num. measure_integral m
                    (\x:A. w x * cnj((e:num->A->complex) j x)) * e j x)) pow 2`]
      MEASURE_REAL_INTEGRAL_POS_LE) THEN
    ASM_REWRITE_TAC[REAL_LE_POW_2] THEN REAL_ARITH_TAC);;
