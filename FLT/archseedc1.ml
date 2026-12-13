(* ========================================================================= *)
(* Archimedean seed data at a complex place, part 1: the additive character, *)
(* the test functions and the Fourier transform on C, and the Gaussian       *)
(* classes and their span.                                                   *)
(*                                                                           *)
(* Definitions: arch_psi_complex, complex_test_fun, complex_fourier,         *)
(* complex_gauss_adm, complex_gauss_gen, complex_gauss_class,                *)
(* complex_gauss_span. complex_fourier is the tate_fourier instance for      *)
(* complex_ring, arch_psi_complex and measure_scale (&2) lebesgue_measure    *)
(* (the Fourier transform of Autoformalization/fourier_transform.ml is on R  *)
(* only).                                                                    *)
(*                                                                           *)
(* Top-level theorems: COMPLEX_RE_IM_PRODUCT_INTEGRAL,                       *)
(* TATEFOURIER_COMPLEXTESTFUN_ZERO_SELF, MEASURE_INTEGRAL_COMPLEX_LMUL_NZ,   *)
(* MEASURE_INTEGRAL_COMPLEX_LMUL_ALL, CLSC_SWAP, CLSC_CONTINUOUS, CLSC_ROT,  *)
(* REAL_AMGM_WEIGHTED_LE, CLSC_BOUND, CLSC_SLICE_CONTINUOUS,                 *)
(* COMPLEX_GAUSSIAN_INTEGRABLE, CLSC_INTEGRABLE_SLICEZ, CLSC_LINE_DERIV,     *)
(* COMPLEX_FOURIER_GAUSS_SPAN.                                               *)
(*                                                                           *)
(* Local copies: MEASURE_REAL_INTEGRAL_MEASURE_SCALE of twistedorbital.ml    *)
(* and CAST_PASTECART, CAST_SURJ, CAST_LINEAR, CAST_DIMINDEX,                *)
(* COMPLEX_FUBINI, COMPLEX_TONELLI of mf_rankin.ml (local lets of their      *)
(* users, with an SC_ prefix; the closures of those files are heavy). The    *)
(* Gaussian lemmas of mf_theta.ml are cited.                                 *)
(*                                                                           *)
(* The loads run with type_invention_error off; it is set back on before the *)
(* theorems of this file.                                                    *)
(* ========================================================================= *)
(* Pruned for this repository: 11 of the 18 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Multivariate/measure.ml";;
needs "Multivariate/complex_ring.ml";;
needs "Multivariate/profinite_groups.ml";;
needs "Multivariate/gamma.ml";;
needs "Probability/measure.ml";;
needs "Multivariate/lpspaces.ml";;
needs "FLT/adele_ring.ml";;
needs "FLT/tatelocal_fourier.ml";;
needs "FLT/haarquotient.ml";;
needs "FLT/haarconstruct.ml";;
needs "FLT/measureproduct.ml";;
type_invention_error := false;;
needs "FLT/mf_theta.ml";;
type_invention_error := true;;

let arch_psi_complex = new_definition
 `!z:complex. arch_psi_complex z = cexp(--(Cx(&2 * pi) * ii * (z + cnj z)))`;;

let complex_fourier = new_definition
 `!(f:complex->complex) (y:complex).
     complex_fourier f y =
     tate_fourier complex_ring arch_psi_complex (lebesgue_measure:complex
       measure_space) f y`;;

let complex_gauss_adm = new_definition
 `!(a1:real) (a2:real) (gr:complex) (gi:complex).
     complex_gauss_adm a1 a2 gr gi <=>
     &0 < a1 /\ &0 < a2 /\ gr * gi = Cx(&0) /\ norm gr pow 2 < a1 * a2`;;

let complex_gauss_gen = new_definition
 `!(a1:real) (a2:real) (gr:complex) (gi:complex) (b1:complex) (c1:complex)
    (b2:complex) (c2:complex) (z:complex) (t:complex).
     complex_gauss_gen (a1,a2,gr,gi,b1,c1,b2,c2) z t =
     cexp((--Cx(&2 * pi * a1 * norm z pow 2) +
           Cx(&2 * pi) * ((b1 + (gr + gi * ii) * cnj t) * z +
                          (c1 + (cnj gr + cnj gi * ii) * t) * cnj z)) +
          (--Cx(&2 * pi * a2 * norm t pow 2) +
           Cx(&2 * pi) * (b2 * t + c2 * cnj t)))`;;

let COMPLEX_GAUSS_CLASS_RULES,COMPLEX_GAUSS_CLASS_INDUCT,
    COMPLEX_GAUSS_CLASS_CASES =
  new_inductive_definition
 `(!(a1:real) (a2:real) (gr:complex) (gi:complex) (b1:complex) (c1:complex)
     (b2:complex) (c2:complex).
     complex_gauss_adm a1 a2 gr gi
     ==> complex_gauss_class (complex_gauss_gen (a1,a2,gr,gi,b1,c1,b2,c2))) /\
  (!(c:complex) (f:complex->complex->complex).
     complex_gauss_class f ==> complex_gauss_class (\z t. c * f z t)) /\
  (!(f:complex->complex->complex) (g:complex->complex->complex).
     complex_gauss_class f /\ complex_gauss_class g
     ==> complex_gauss_class (\z t. f z t + g z t)) /\
  (!(f:complex->complex->complex).
     complex_gauss_class f ==> complex_gauss_class (\z t. z * f z t)) /\
  (!(f:complex->complex->complex).
     complex_gauss_class f ==> complex_gauss_class (\z t. cnj z * f z t)) /\
  (!(f:complex->complex->complex).
     complex_gauss_class f ==> complex_gauss_class (\z t. t * f z t)) /\
  (!(f:complex->complex->complex).
     complex_gauss_class f ==> complex_gauss_class (\z t. cnj t * f z t))`;;

let COMPLEX_RE_IM_PRODUCT_INTEGRAL =
  let SC_CAST_PASTECART = prove
 (`!x y:real^1.
        (lambda i. (pastecart x y)$i):complex = complex(drop x,drop y)`,
  REPEAT GEN_TAC THEN
  SIMP_TAC[CART_EQ; LAMBDA_BETA; DIMINDEX_2; FORALL_2; complex; VECTOR_2] THEN
  SIMP_TAC[pastecart; LAMBDA_BETA; DIMINDEX_FINITE_SUM; DIMINDEX_1; ARITH;
           drop]) in
  let SC_CAST_SURJ = prove
 (`IMAGE (\w:real^(1,1)finite_sum. (lambda i. w$i):complex)
         (:real^(1,1)finite_sum) = (:complex)`,
  REWRITE_TAC[EXTENSION; IN_IMAGE; IN_UNIV] THEN X_GEN_TAC `z:complex` THEN
  EXISTS_TAC `pastecart (lift(Re z)) (lift(Im z))` THEN
  REWRITE_TAC[SC_CAST_PASTECART; LIFT_DROP; COMPLEX_EQ; RE; IM]) in
  let SC_CAST_LINEAR = prove
 (`linear (\w:real^(1,1)finite_sum. (lambda i. w$i):complex) /\
   (!w w':real^(1,1)finite_sum.
        (lambda i. w$i):complex = (lambda i. w'$i) ==> w = w')`,
  CONJ_TAC THENL
   [REWRITE_TAC[linear] THEN
    SIMP_TAC[CART_EQ; LAMBDA_BETA; VECTOR_ADD_COMPONENT;
             VECTOR_MUL_COMPONENT; DIMINDEX_2; DIMINDEX_FINITE_SUM;
             DIMINDEX_1; ARITH];
    SIMP_TAC[CART_EQ; LAMBDA_BETA; DIMINDEX_2; DIMINDEX_FINITE_SUM;
             DIMINDEX_1; ARITH]]) in
  let SC_CAST_DIMINDEX = prove
 (`dimindex(:(1,1)finite_sum) = dimindex(:2)`,
  REWRITE_TAC[DIMINDEX_FINITE_SUM; DIMINDEX_1; DIMINDEX_2] THEN ARITH_TAC) in
  let SC_COMPLEX_FUBINI = prove
 (`!h:complex->real^N.
        h absolutely_integrable_on (:complex)
        ==> negligible {y | ~((\x. h(complex(drop x,drop y)))
                              absolutely_integrable_on (:real^1))} /\
            (\y. integral (:real^1) (\x. h(complex(drop x,drop y))))
            absolutely_integrable_on (:real^1) /\
            integral (:real^1)
              (\y. integral (:real^1) (\x. h(complex(drop x,drop y)))) =
            integral (:complex) h`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPEC `\w:real^(1,1)finite_sum. (h:complex->real^N)(lambda i. w$i)`
    FUBINI_HAS_ABSOLUTE_INTEGRAL_ALT) THEN
  REWRITE_TAC[SC_CAST_PASTECART] THEN ANTS_TAC THENL
   [MP_TAC(ISPECL [`h:complex->real^N`; `(:real^(1,1)finite_sum)`;
                   `I:num->num`] ABSOLUTELY_INTEGRABLE_TWIZZLE_EQ) THEN
    REWRITE_TAC[SC_CAST_DIMINDEX; PERMUTES_I; I_THM; SC_CAST_SURJ] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`h:complex->real^N`; `(:real^(1,1)finite_sum)`;
                 `I:num->num`] INTEGRAL_TWIZZLE_EQ) THEN
  REWRITE_TAC[SC_CAST_DIMINDEX; PERMUTES_I; I_THM; SC_CAST_SURJ] THEN
  DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]) in
  let SC_COMPLEX_TONELLI = prove
 (`!h:complex->real^N.
        h measurable_on (:complex)
        ==> (h absolutely_integrable_on (:complex) <=>
             negligible {y | ~((\x. h(complex(drop x,drop y)))
                               absolutely_integrable_on (:real^1))} /\
             (\y. integral (:real^1)
                    (\x. lift(norm(h(complex(drop x,drop y))))))
             integrable_on (:real^1))`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPEC `\w:real^(1,1)finite_sum. (h:complex->real^N)(lambda i. w$i)`
    FUBINI_TONELLI_ALT) THEN
  REWRITE_TAC[SC_CAST_PASTECART] THEN ANTS_TAC THENL
   [MP_TAC(ISPECL [`\w:real^(1,1)finite_sum. (lambda i. w$i):complex`;
                   `h:complex->real^N`; `(:real^(1,1)finite_sum)`]
      MEASURABLE_ON_LINEAR_IMAGE_EQ_GEN) THEN
    REWRITE_TAC[SC_CAST_DIMINDEX; SC_CAST_LINEAR; SC_CAST_SURJ; o_DEF] THEN
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MP_TAC(ISPECL [`h:complex->real^N`; `(:real^(1,1)finite_sum)`;
                 `I:num->num`] ABSOLUTELY_INTEGRABLE_TWIZZLE_EQ) THEN
  REWRITE_TAC[SC_CAST_DIMINDEX; PERMUTES_I; I_THM; SC_CAST_SURJ]) in
 prove
 (`!f g:real^1->complex.
     f absolutely_integrable_on (:real^1) /\
     g absolutely_integrable_on (:real^1) /\
     (\z:complex. f(lift(Re z)) * g(lift(Im z))) measurable_on (:complex)
     ==> (\z:complex. f(lift(Re z)) * g(lift(Im z)))
         absolutely_integrable_on (:complex) /\
         integral (:complex) (\z:complex. f(lift(Re z)) * g(lift(Im z))) =
         integral (:real^1) f * integral (:real^1) g`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(\z:complex. (f:real^1->complex)(lift(Re z)) *
                 (g:real^1->complex)(lift(Im z)))
    absolutely_integrable_on (:complex)`
  ASSUME_TAC THENL
   [MP_TAC(ISPEC `\z:complex. (f:real^1->complex)(lift(Re z)) *
                              (g:real^1->complex)(lift(Im z))`
      SC_COMPLEX_TONELLI) THEN
    ASM_REWRITE_TAC[RE; IM; LIFT_DROP] THEN DISCH_THEN SUBST1_TAC THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[ABSOLUTELY_INTEGRABLE_COMPLEX_RMUL; EMPTY_GSPEC;
                   NEGLIGIBLE_EMPTY];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(\y:real^1. drop(integral (:real^1)
                    (\x. lift(norm((f:real^1->complex) x)))) %
                  lift(norm((g:real^1->complex) y))) integrable_on (:real^1)`
    MP_TAC THENL
     [ASM_SIMP_TAC[INTEGRABLE_CMUL;
                   ABSOLUTELY_INTEGRABLE_IMP_LIFT_NORM_INTEGRABLE];
      ALL_TAC] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `y:real^1` THEN
    REWRITE_TAC[COMPLEX_NORM_MUL] THEN ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN
    REWRITE_TAC[LIFT_CMUL] THEN
    ASM_SIMP_TAC[INTEGRAL_CMUL;
                 ABSOLUTELY_INTEGRABLE_IMP_LIFT_NORM_INTEGRABLE] THEN
    REWRITE_TAC[GSYM DROP_EQ; DROP_CMUL; LIFT_DROP] THEN
    MATCH_ACCEPT_TAC REAL_MUL_SYM;
    ASM_REWRITE_TAC[]] THEN
  MP_TAC(ISPEC `\z:complex. (f:real^1->complex)(lift(Re z)) *
                            (g:real^1->complex)(lift(Im z))`
    SC_COMPLEX_FUBINI) THEN
  ASM_REWRITE_TAC[RE; IM; LIFT_DROP] THEN
  DISCH_THEN(SUBST1_TAC o SYM o last o CONJUNCTS) THEN
  ASM_SIMP_TAC[INTEGRAL_COMPLEX_RMUL; INTEGRAL_COMPLEX_LMUL;
               ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE]);;

let MEASURE_INTEGRAL_COMPLEX_LMUL_NZ = prove
 (`!(m:A measure_space) (f:A->complex) (c:complex).
     ~(c = Cx(&0))
     ==> measure_integral m (\x. c * f x) = c * measure_integral m f`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `measure_integrable (m:A measure_space) (f:A->complex)` THEN
  ASM_SIMP_TAC[MEASURE_INTEGRAL_COMPLEX_LMUL] THEN
  SUBGOAL_THEN `~measure_integrable (m:A measure_space)
                  (\x. (c:complex) * (f:A->complex) x)`
  ASSUME_TAC THENL
   [DISCH_THEN(MP_TAC o SPEC `inv c:complex` o
      MATCH_MP MEASURE_INTEGRAL_COMPLEX_LMUL) THEN
    ASM_SIMP_TAC[COMPLEX_MUL_ASSOC; COMPLEX_MUL_LINV; COMPLEX_MUL_LID;
                 ETA_AX];
    ASM_REWRITE_TAC[measure_integral; COMPLEX_VEC_0; COMPLEX_MUL_RZERO]]);;

let MEASURE_INTEGRAL_COMPLEX_LMUL_ALL = prove
 (`!(m:A measure_space) (f:A->complex) (c:complex).
     measure_integral m (\x. c * f x) = c * measure_integral m f`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `c = Cx(&0)` THEN
  ASM_SIMP_TAC[MEASURE_INTEGRAL_COMPLEX_LMUL_NZ] THEN
  REWRITE_TAC[COMPLEX_MUL_LZERO; GSYM COMPLEX_VEC_0; MEASURE_INTEGRAL_0]);;

let CLSC_CONTINUOUS =
  let SC_PAIR_CONT_ATOMS = prove
 (`(\p:real^(2,2)finite_sum. fstcart p) continuous_on (:real^(2,2)finite_sum) /\
   (\p:real^(2,2)finite_sum. sndcart p) continuous_on (:real^(2,2)finite_sum) /\
   (\p:real^(2,2)finite_sum. cnj(fstcart p))
     continuous_on (:real^(2,2)finite_sum) /\
   (\p:real^(2,2)finite_sum. cnj(sndcart p))
     continuous_on (:real^(2,2)finite_sum) /\
   (\p:real^(2,2)finite_sum. Cx(norm(fstcart p)))
     continuous_on (:real^(2,2)finite_sum) /\
   (\p:real^(2,2)finite_sum. Cx(norm(sndcart p)))
     continuous_on (:real^(2,2)finite_sum)`,
  let lin = SIMP_TAC[ETA_AX; LINEAR_CONTINUOUS_ON; LINEAR_FSTCART;
    LINEAR_SNDCART] in
  REPEAT CONJ_TAC THEN
  FIRST [lin THEN NO_TAC;
         ONCE_REWRITE_TAC[GSYM o_DEF] THEN MATCH_MP_TAC CONTINUOUS_ON_COMPOSE
           THEN
         REWRITE_TAC[CONTINUOUS_ON_CNJ] THEN lin THEN NO_TAC;
         REWRITE_TAC[CONTINUOUS_ON_CX_LIFT] THEN
         MATCH_MP_TAC CONTINUOUS_ON_LIFT_NORM_COMPOSE THEN lin]) in
  let SC_PAIR_CONT_TAC =
  let atoms = CONJUNCTS SC_PAIR_CONT_ATOMS @
              [MATCH_MP LINEAR_CONTINUOUS_ON LINEAR_FSTCART;
               MATCH_MP LINEAR_CONTINUOUS_ON LINEAR_SNDCART;
                 CONTINUOUS_ON_CONST] in
  REPEAT(CONJ_TAC ORELSE FIRST (map MATCH_ACCEPT_TAC atoms) ORELSE
         FIRST (map MATCH_MP_TAC [CONTINUOUS_ON_ADD; CONTINUOUS_ON_NEG;
        CONTINUOUS_ON_COMPLEX_MUL; CONTINUOUS_ON_COMPLEX_POW])) in
  let SC_GAUSS_GEN_CONTINUOUS = prove
 (`!(a1:real) (a2:real) (gr:complex) (gi:complex) (b1:complex) (c1:complex)
    (b2:complex) (c2:complex).
     (\p:real^(2,2)finite_sum.
        complex_gauss_gen (a1,a2,gr,gi,b1,c1,b2,c2) (fstcart p) (sndcart p))
     continuous_on (:real^(2,2)finite_sum)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[complex_gauss_gen] THEN
  ONCE_REWRITE_TAC[GSYM o_DEF] THEN MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN
  REWRITE_TAC[CONTINUOUS_ON_CEXP] THEN REWRITE_TAC[o_DEF; CX_MUL; CX_POW] THEN
  SC_PAIR_CONT_TAC) in
  let SC_PAIR_CONT_TAC =
  let atoms = CONJUNCTS SC_PAIR_CONT_ATOMS @
              [MATCH_MP LINEAR_CONTINUOUS_ON LINEAR_FSTCART;
               MATCH_MP LINEAR_CONTINUOUS_ON LINEAR_SNDCART;
                 CONTINUOUS_ON_CONST] in
  REPEAT(FIRST_ASSUM MATCH_ACCEPT_TAC ORELSE CONJ_TAC ORELSE
         FIRST (map MATCH_ACCEPT_TAC atoms) ORELSE
         FIRST (map MATCH_MP_TAC [CONTINUOUS_ON_ADD; CONTINUOUS_ON_NEG;
        CONTINUOUS_ON_COMPLEX_MUL; CONTINUOUS_ON_COMPLEX_POW])) in
 prove
 (`!f:complex->complex->complex.
     complex_gauss_class f
     ==> (\p:real^(2,2)finite_sum. f (fstcart p) (sndcart p))
         continuous_on (:real^(2,2)finite_sum)`,
  MATCH_MP_TAC COMPLEX_GAUSS_CLASS_INDUCT THEN
  CONV_TAC(TOP_DEPTH_CONV BETA_CONV) THEN
  REWRITE_TAC[SC_GAUSS_GEN_CONTINUOUS] THEN REPEAT STRIP_TAC THEN
  SC_PAIR_CONT_TAC);;

let CLSC_SLICE_CONTINUOUS = prove
 (`!(f:complex->complex->complex) (t:complex).
     complex_gauss_class f ==> (\z. f z t) continuous_on (:complex)`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(ASSUME_TAC o MATCH_MP CLSC_CONTINUOUS) THEN
  SUBGOAL_THEN
   `(\z:complex. (f:complex->complex->complex) z t) =
    (\p:real^(2,2)finite_sum. f (fstcart p) (sndcart p)) o
    (\z:complex. pastecart z (t:complex))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_DEF; FSTCART_PASTECART; SNDCART_PASTECART];
    ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_ON_PASTECART THEN
    REWRITE_TAC[CONTINUOUS_ON_ID; CONTINUOUS_ON_CONST];
    FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP
      (REWRITE_RULE[IMP_CONJ] CONTINUOUS_ON_SUBSET)) THEN
    REWRITE_TAC[SUBSET_UNIV]]);;

let COMPLEX_GAUSSIAN_INTEGRABLE = prove
 (`!e:real.
     &0 < e
     ==> (\z:complex. lift(exp(--e * norm z pow 2))) integrable_on (:complex)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `g = \x:real^1. cexp(--(Cx e * Cx(drop x) pow 2))` THEN
  SUBGOAL_THEN
   `((g:real^1->complex) has_integral Cx(inv(sqrt(e / pi)))) (:real^1)`
  ASSUME_TAC THENL
   [EXPAND_TAC "g" THEN MP_TAC(SPEC `e / pi` GAUSSIAN_INTEGRAL_CX) THEN
    ASM_SIMP_TAC[REAL_LT_DIV; PI_POS; REAL_DIV_LMUL; PI_NZ];
    ALL_TAC] THEN
  SUBGOAL_THEN `(g:real^1->complex) absolutely_integrable_on (:real^1)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MEASURABLE_BOUNDED_BY_INTEGRABLE_IMP_ABSOLUTELY_INTEGRABLE THEN
    EXISTS_TAC `(\z:complex. lift(Re z)) o (g:real^1->complex)` THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC INTEGRABLE_IMP_MEASURABLE THEN
      REWRITE_TAC[integrable_on] THEN ASM_MESON_TAC[];
      MATCH_MP_TAC INTEGRABLE_LINEAR THEN
      REWRITE_TAC[LINEAR_LIFT_RE; integrable_on] THEN ASM_MESON_TAC[];
      EXPAND_TAC "g" THEN REWRITE_TAC[o_DEF; LIFT_DROP; IN_UNIV] THEN
      GEN_TAC THEN
      REWRITE_TAC[GSYM CX_POW; GSYM CX_MUL; GSYM CX_NEG; GSYM CX_EXP; RE_CX;
                  COMPLEX_NORM_CX; REAL_ABS_EXP; REAL_LE_REFL]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`g:real^1->complex`; `g:real^1->complex`]
                COMPLEX_RE_IM_PRODUCT_INTEGRAL) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(\z:complex. (g:real^1->complex)(lift(Re z)) * g(lift(Im z))) =
    (\z. Cx(exp(--e * norm z pow 2)))`
  SUBST1_TAC THENL
   [EXPAND_TAC "g" THEN REWRITE_TAC[FUN_EQ_THM; LIFT_DROP; COMPLEX_SQNORM] THEN
    GEN_TAC THEN
    REWRITE_TAC[GSYM CX_POW; GSYM CX_MUL; GSYM CX_NEG; GSYM CX_EXP] THEN
    REWRITE_TAC[GSYM CX_MUL; GSYM REAL_EXP_ADD] THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_IMP_MEASURABLE_ON THEN
    SUBGOAL_THEN
     `(\z:complex. Cx(exp(--e * norm z pow 2))) =
      (\z. complex_gauss_gen (e / (&2 * pi),&1,Cx(&0),Cx(&0),Cx(&0),Cx(&0),
                              Cx(&0),Cx(&0)) z (Cx(&0)))`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; complex_gauss_gen] THEN GEN_TAC THEN
      REWRITE_TAC[CNJ_CX; COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO;
                  COMPLEX_ADD_LID; COMPLEX_ADD_RID; COMPLEX_NORM_CX;
                  REAL_ABS_0; REAL_POW_2; REAL_MUL_LZERO; REAL_MUL_RZERO;
                  COMPLEX_NEG_0] THEN
      REWRITE_TAC[GSYM CX_NEG; GSYM CX_EXP] THEN
      AP_TERM_TAC THEN AP_TERM_TAC THEN
      MP_TAC PI_POS THEN CONV_TAC REAL_FIELD;
      ALL_TAC] THEN
    MATCH_MP_TAC(ISPECL
     [`complex_gauss_gen (e / (&2 * pi),&1,Cx(&0),Cx(&0),Cx(&0),Cx(&0),
                          Cx(&0),Cx(&0))`; `Cx(&0)`]
     CLSC_SLICE_CONTINUOUS) THEN
    MATCH_MP_TAC(CONJUNCT1 COMPLEX_GAUSS_CLASS_RULES) THEN
    REWRITE_TAC[complex_gauss_adm; COMPLEX_MUL_LZERO; COMPLEX_NORM_CX;
                REAL_ABS_0; REAL_MUL_RID] THEN
    ASM_SIMP_TAC[REAL_LT_DIV; REAL_LT_MUL; PI_POS; REAL_OF_NUM_LT; ARITH;
                 REAL_POW_ZERO];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE o
             CONJUNCT1) THEN
  DISCH_THEN(MP_TAC o C CONJ LINEAR_LIFT_RE) THEN
  DISCH_THEN(MP_TAC o MATCH_MP INTEGRABLE_LINEAR) THEN
  SIMP_TAC[o_DEF; RE_CX]);;

let COMPLEX_FOURIER_GAUSS_SPAN =
  let SC_GAUSS_1D_SHIFT2 = prove
 (`!(a:real) (s:complex).
     &0 < a
     ==> ((\x:real^1. cexp(--Cx(&2 * pi * a * drop x pow 2) +
                           Cx(&4 * pi * a) * s * Cx(drop x)))
          has_integral (cexp(Cx(&2 * pi * a) * s pow 2) *
                        Cx(inv(sqrt(&2 * a))))) (:real^1)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`&2 * (a:real)`; `--(Im s)`] GAUSS_SHIFT_INTEGRAL) THEN
  ASM_SIMP_TAC[REAL_LT_MUL; REAL_OF_NUM_LT; ARITH] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`\x:real^1. cexp(--(Cx(pi * &2 * a) *
                        (Cx(drop x) + ii * Cx(--(Im s))) pow 2))`;
    `Cx(inv(sqrt(&2 * a)))`; `(:real^1)`; `lift(--(Re s))`]
   HAS_INTEGRAL_TRANSLATION) THEN
  ASM_REWRITE_TAC[TRANSLATION_UNIV] THEN
  DISCH_THEN(MP_TAC o SPEC `cexp(Cx(&2 * pi * a) * s pow 2)` o
             MATCH_MP HAS_INTEGRAL_COMPLEX_LMUL) THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:real^1` THEN BETA_TAC THEN
  REWRITE_TAC[GSYM CEXP_ADD; DROP_ADD; LIFT_DROP] THEN AP_TERM_TAC THEN
  MP_TAC(SPEC `s:complex` COMPLEX_EXPAND) THEN
  REWRITE_TAC[CX_ADD; CX_NEG; CX_MUL; CX_POW] THEN CONV_TAC COMPLEX_RING) in
  let SC_GAUSS_1D_SHIFT2_ABS = prove
 (`!(a:real) (s:complex).
     &0 < a
     ==> (\x:real^1. cexp(--Cx(&2 * pi * a * drop x pow 2) +
                          Cx(&4 * pi * a) * s * Cx(drop x)))
         absolutely_integrable_on (:real^1)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC MEASURABLE_BOUNDED_BY_INTEGRABLE_IMP_ABSOLUTELY_INTEGRABLE THEN
  EXISTS_TAC `(\z:complex. lift(Re z)) o
              (\x:real^1. cexp(--Cx(&2 * pi * a * drop x pow 2) +
                               Cx(&4 * pi * a) * Cx(Re s) * Cx(drop x)))` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC INTEGRABLE_IMP_MEASURABLE THEN REWRITE_TAC[integrable_on] THEN
    EXISTS_TAC `cexp(Cx(&2 * pi * a) * s pow 2) *
                Cx(inv(sqrt(&2 * a)))` THEN
    MATCH_MP_TAC SC_GAUSS_1D_SHIFT2 THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC INTEGRABLE_LINEAR THEN
    REWRITE_TAC[LINEAR_LIFT_RE; integrable_on] THEN
    EXISTS_TAC `cexp(Cx(&2 * pi * a) * Cx(Re s) pow 2) *
                Cx(inv(sqrt(&2 * a)))` THEN
    MATCH_MP_TAC SC_GAUSS_1D_SHIFT2 THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `x:real^1` THEN DISCH_THEN(K ALL_TAC) THEN
    REWRITE_TAC[o_DEF; LIFT_DROP] THEN
    MATCH_MP_TAC REAL_EQ_IMP_LE THEN REWRITE_TAC[NORM_CEXP; RE_CEXP] THEN
    REWRITE_TAC[RE_ADD; RE_NEG; IM_ADD; IM_NEG; complex_mul; RE; IM;
                RE_CX; IM_CX] THEN
    REWRITE_TAC[REAL_MUL_LZERO; REAL_MUL_RZERO; REAL_SUB_RZERO;
                REAL_ADD_LID; REAL_ADD_RID; REAL_NEG_0; COS_0;
                REAL_MUL_RID] THEN
    AP_TERM_TAC THEN REAL_ARITH_TAC]) in
  let SC_GAUSS_2D_SPAN_INTEGRAL = prove
 (`!(a:real) (B1:complex) (B2:complex).
     &0 < a
     ==> (\z. cexp(--Cx(&2 * pi * a * norm z pow 2) +
                   Cx(&2 * pi) * (B1 * z + B2 * cnj z)))
         absolutely_integrable_on (:complex) /\
         integral (:complex)
          (\z. cexp(--Cx(&2 * pi * a * norm z pow 2) +
                    Cx(&2 * pi) * (B1 * z + B2 * cnj z))) =
         Cx(inv(&2 * a)) * cexp(Cx(&2 * pi) * B1 * B2 * Cx(inv a))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `~((a:real) = &0)` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC]
    THEN
  SUBGOAL_THEN `~(&2 * (a:real) = &0)` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC;
    ALL_TAC]
    THEN
  SUBGOAL_THEN
   `(\z. cexp(--Cx(&2 * pi * a * norm z pow 2) +
             Cx(&2 * pi) * (B1 * z + B2 * cnj z))) measurable_on (:complex)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_IMP_MEASURABLE_ON THEN
    SUBGOAL_THEN
     `(\z. cexp(--Cx(&2 * pi * a * norm z pow 2) +
               Cx(&2 * pi) * (B1 * z + B2 * cnj z))) =
      (\z. complex_gauss_gen (a,&1,Cx(&0),Cx(&0),B1,B2,Cx(&0),Cx(&0))
                             z (Cx(&0)))`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; complex_gauss_gen] THEN GEN_TAC THEN
      REWRITE_TAC[CNJ_CX; COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO;
                  COMPLEX_ADD_LID; COMPLEX_ADD_RID; COMPLEX_NORM_CX;
                  REAL_ABS_0; REAL_POW_2; REAL_MUL_LZERO; REAL_MUL_RZERO;
                  COMPLEX_NEG_0];
      ALL_TAC] THEN
    MATCH_MP_TAC(ISPECL
     [`complex_gauss_gen (a,&1,Cx(&0),Cx(&0),B1,B2,Cx(&0),Cx(&0))`;
      `Cx(&0)`] CLSC_SLICE_CONTINUOUS) THEN
    MATCH_MP_TAC(CONJUNCT1 COMPLEX_GAUSS_CLASS_RULES) THEN
    REWRITE_TAC[complex_gauss_adm; COMPLEX_MUL_LZERO; COMPLEX_NORM_CX;
                REAL_ABS_0; REAL_MUL_RID] THEN
    ASM_SIMP_TAC[REAL_OF_NUM_LT; ARITH; REAL_POW_ZERO];
    ALL_TAC] THEN
  ABBREV_TAC `s1 = (B1 + B2) * Cx(inv(&2 * a))` THEN
  ABBREV_TAC `s2 = ii * (B1 - B2) * Cx(inv(&2 * a))` THEN
  SUBGOAL_THEN
   `(\z. cexp(--Cx(&2 * pi * a * norm z pow 2) +
             Cx(&2 * pi) * (B1 * z + B2 * cnj z))) =
    (\z. cexp(--Cx(&2 * pi * a * Re z pow 2) +
              Cx(&4 * pi * a) * s1 * Cx(Re z)) *
         cexp(--Cx(&2 * pi * a * Im z pow 2) +
              Cx(&4 * pi * a) * s2 * Cx(Im z)))`
  ASSUME_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; GSYM CEXP_ADD] THEN X_GEN_TAC `z:complex` THEN
    AP_TERM_TAC THEN MAP_EVERY EXPAND_TAC ["s1"; "s2"] THEN
    MP_TAC(SPEC `z:complex` COMPLEX_EXPAND) THEN
    MP_TAC(AP_TERM `cnj` (SPEC `z:complex` COMPLEX_EXPAND)) THEN
    REWRITE_TAC[CNJ_ADD; CNJ_MUL; CNJ_CX; CNJ_II; COMPLEX_SQNORM] THEN
    MP_TAC(MATCH_MP REAL_MUL_RINV (ASSUME `~(&2 * (a:real) = &0)`)) THEN
    DISCH_THEN(MP_TAC o AP_TERM `Cx`) THEN
    REWRITE_TAC[CX_ADD; CX_NEG; CX_MUL; CX_POW] THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  MP_TAC(REWRITE_RULE[LIFT_DROP] (BETA_RULE (ISPECL
   [`\x:real^1. cexp(--Cx(&2 * pi * a * drop x pow 2) +
                     Cx(&4 * pi * a) * s1 * Cx(drop x))`;
    `\x:real^1. cexp(--Cx(&2 * pi * a * drop x pow 2) +
                     Cx(&4 * pi * a) * s2 * Cx(drop x))`]
   COMPLEX_RE_IM_PRODUCT_INTEGRAL))) THEN
  ASM_SIMP_TAC[SC_GAUSS_1D_SHIFT2_ABS] THEN
  ANTS_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> ASM_REWRITE_TAC[th]) THEN
  MP_TAC(SPECL [`a:real`; `s1:complex`] SC_GAUSS_1D_SHIFT2) THEN
  MP_TAC(SPECL [`a:real`; `s2:complex`] SC_GAUSS_1D_SHIFT2) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o MATCH_MP INTEGRAL_UNIQUE) THEN
  DISCH_THEN(SUBST1_TAC o MATCH_MP INTEGRAL_UNIQUE) THEN
  SUBGOAL_THEN `Cx(inv(sqrt(&2 * a))) * Cx(inv(sqrt(&2 * a))) =
                Cx(inv(&2 * a))` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM CX_MUL; CX_INJ; GSYM REAL_INV_MUL; GSYM REAL_POW_2] THEN
    ASM_SIMP_TAC[SQRT_POW_2; REAL_LE_MUL; REAL_POS; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `Cx(&2 * pi * a) * s1 pow 2 + Cx(&2 * pi * a) * s2 pow 2 =
                Cx(&2 * pi) * B1 * B2 * Cx(inv a)` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["s1"; "s2"] THEN
    MP_TAC(MATCH_MP REAL_MUL_RINV (ASSUME `~((a:real) = &0)`)) THEN
    DISCH_THEN(MP_TAC o AP_TERM `Cx`) THEN
    REWRITE_TAC[REAL_INV_MUL; CX_MUL; COMPLEX_POW_II_2] THEN
    MP_TAC(SPEC `&2:real` REAL_MUL_RINV) THEN
    REWRITE_TAC[REAL_OF_NUM_EQ; ARITH] THEN
    DISCH_THEN(MP_TAC o AP_TERM `Cx`) THEN REWRITE_TAC[CX_MUL] THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  ONCE_REWRITE_TAC[COMPLEX_RING
   `(e1 * c) * (e2 * c) = (c * c) * (e1 * e2:complex)`] THEN
  ASM_REWRITE_TAC[GSYM CEXP_ADD]) in
 prove
 (`!(a:real) (b1:complex) (b2:complex) (w:complex).
     &0 < a
     ==> complex_fourier
          (\z. cexp(--Cx(&2 * pi * a * norm z pow 2) +
                    Cx(&2 * pi) * (b1 * z + b2 * cnj z))) w =
         Cx(inv(&2 * a)) *
         cexp(Cx(&2 * pi) * (b1 - ii * w) * (b2 - ii * cnj w) * Cx(inv a))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[complex_fourier; tate_fourier; COMPLEX_RING_CLAUSES] THEN
  SUBGOAL_THEN
   `(\x. cexp(--Cx(&2 * pi * a * norm x pow 2) +
              Cx(&2 * pi) * (b1 * x + b2 * cnj x)) * arch_psi_complex(x * w)) =
    (\z. cexp(--Cx(&2 * pi * a * norm z pow 2) +
              Cx(&2 * pi) * ((b1 - ii * w) * z + (b2 - ii * cnj w) * cnj z)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; arch_psi_complex; GSYM CEXP_ADD] THEN GEN_TAC THEN
    AP_TERM_TAC THEN REWRITE_TAC[CNJ_MUL] THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  MP_TAC(SPECL [`a:real`; `b1 - ii * w:complex`; `b2 - ii * cnj w:complex`]
               SC_GAUSS_2D_SPAN_INTEGRAL) THEN
  ASM_REWRITE_TAC[GSYM MEASURE_INTEGRABLE_LEBESGUE] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[MEASURE_INTEGRAL_LEBESGUE]);;

let COMPLEX_RADIAL_INTEGRAL =
  let SC_CAST_PASTECART = prove
 (`!x y:real^1.
        (lambda i. (pastecart x y)$i):complex = complex(drop x,drop y)`,
  REPEAT GEN_TAC THEN
  SIMP_TAC[CART_EQ; LAMBDA_BETA; DIMINDEX_2; FORALL_2; complex; VECTOR_2] THEN
  SIMP_TAC[pastecart; LAMBDA_BETA; DIMINDEX_FINITE_SUM; DIMINDEX_1; ARITH;
           drop]) in
  let SC_CAST_SURJ = prove
 (`IMAGE (\w:real^(1,1)finite_sum. (lambda i. w$i):complex)
         (:real^(1,1)finite_sum) = (:complex)`,
  REWRITE_TAC[EXTENSION; IN_IMAGE; IN_UNIV] THEN X_GEN_TAC `z:complex` THEN
  EXISTS_TAC `pastecart (lift(Re z)) (lift(Im z))` THEN
  REWRITE_TAC[SC_CAST_PASTECART; LIFT_DROP; COMPLEX_EQ; RE; IM]) in
  let SC_CAST_LINEAR = prove
 (`linear (\w:real^(1,1)finite_sum. (lambda i. w$i):complex) /\
   (!w w':real^(1,1)finite_sum.
        (lambda i. w$i):complex = (lambda i. w'$i) ==> w = w')`,
  CONJ_TAC THENL
   [REWRITE_TAC[linear] THEN
    SIMP_TAC[CART_EQ; LAMBDA_BETA; VECTOR_ADD_COMPONENT;
             VECTOR_MUL_COMPONENT; DIMINDEX_2; DIMINDEX_FINITE_SUM;
             DIMINDEX_1; ARITH];
    SIMP_TAC[CART_EQ; LAMBDA_BETA; DIMINDEX_2; DIMINDEX_FINITE_SUM;
             DIMINDEX_1; ARITH]]) in
  let SC_CAST_DIMINDEX = prove
 (`dimindex(:(1,1)finite_sum) = dimindex(:2)`,
  REWRITE_TAC[DIMINDEX_FINITE_SUM; DIMINDEX_1; DIMINDEX_2] THEN ARITH_TAC) in
  let SC_COMPLEX_FUBINI = prove
 (`!h:complex->real^N.
        h absolutely_integrable_on (:complex)
        ==> negligible {y | ~((\x. h(complex(drop x,drop y)))
                              absolutely_integrable_on (:real^1))} /\
            (\y. integral (:real^1) (\x. h(complex(drop x,drop y))))
            absolutely_integrable_on (:real^1) /\
            integral (:real^1)
              (\y. integral (:real^1) (\x. h(complex(drop x,drop y)))) =
            integral (:complex) h`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPEC `\w:real^(1,1)finite_sum. (h:complex->real^N)(lambda i. w$i)`
    FUBINI_HAS_ABSOLUTE_INTEGRAL_ALT) THEN
  REWRITE_TAC[SC_CAST_PASTECART] THEN ANTS_TAC THENL
   [MP_TAC(ISPECL [`h:complex->real^N`; `(:real^(1,1)finite_sum)`;
                   `I:num->num`] ABSOLUTELY_INTEGRABLE_TWIZZLE_EQ) THEN
    REWRITE_TAC[SC_CAST_DIMINDEX; PERMUTES_I; I_THM; SC_CAST_SURJ] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`h:complex->real^N`; `(:real^(1,1)finite_sum)`;
                 `I:num->num`] INTEGRAL_TWIZZLE_EQ) THEN
  REWRITE_TAC[SC_CAST_DIMINDEX; PERMUTES_I; I_THM; SC_CAST_SURJ] THEN
  DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]) in
  let SC_COMPLEX_TONELLI = prove
 (`!h:complex->real^N.
        h measurable_on (:complex)
        ==> (h absolutely_integrable_on (:complex) <=>
             negligible {y | ~((\x. h(complex(drop x,drop y)))
                               absolutely_integrable_on (:real^1))} /\
             (\y. integral (:real^1)
                    (\x. lift(norm(h(complex(drop x,drop y))))))
             integrable_on (:real^1))`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPEC `\w:real^(1,1)finite_sum. (h:complex->real^N)(lambda i. w$i)`
    FUBINI_TONELLI_ALT) THEN
  REWRITE_TAC[SC_CAST_PASTECART] THEN ANTS_TAC THENL
   [MP_TAC(ISPECL [`\w:real^(1,1)finite_sum. (lambda i. w$i):complex`;
                   `h:complex->real^N`; `(:real^(1,1)finite_sum)`]
      MEASURABLE_ON_LINEAR_IMAGE_EQ_GEN) THEN
    REWRITE_TAC[SC_CAST_DIMINDEX; SC_CAST_LINEAR; SC_CAST_SURJ; o_DEF] THEN
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MP_TAC(ISPECL [`h:complex->real^N`; `(:real^(1,1)finite_sum)`;
                 `I:num->num`] ABSOLUTELY_INTEGRABLE_TWIZZLE_EQ) THEN
  REWRITE_TAC[SC_CAST_DIMINDEX; PERMUTES_I; I_THM; SC_CAST_SURJ]) in
  let SC_POLAR_DERIV = prove
 (`!x:complex.
     ((\x. Cx(Re x) * cexp(ii * Cx(Im x))) has_derivative
      (\h. Cx(Re x) * (cexp(ii * Cx(Im x)) * (ii * Cx(Im h))) +
           Cx(Re h) * cexp(ii * Cx(Im x)))) (at x)`,
  GEN_TAC THEN
  SUBGOAL_THEN `((\x:complex. Cx(Re x)) has_derivative (\h. Cx(Re h))) (at x)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC HAS_DERIVATIVE_LINEAR THEN
    REWRITE_TAC[linear; RE_ADD; RE_CMUL; CX_ADD; CX_MUL; COMPLEX_CMUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((\x:complex. cexp(ii * Cx(Im x))) has_derivative
     (\h. cexp(ii * Cx(Im x)) * (ii * Cx(Im h)))) (at x)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `((\x:complex. ii * Cx(Im x)) has_derivative (\h. ii * Cx(Im h))) (at x)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC HAS_DERIVATIVE_LINEAR THEN
      REWRITE_TAC[linear; IM_ADD; IM_CMUL; CX_ADD; CX_MUL; COMPLEX_CMUL] THEN
      CONJ_TAC THEN CONV_TAC COMPLEX_RING;
      ALL_TAC] THEN
    MP_TAC(SPEC `ii * Cx(Im(x:complex))` HAS_COMPLEX_DERIVATIVE_CEXP) THEN
    REWRITE_TAC[has_complex_derivative] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`\x:complex. ii * Cx(Im x)`; `cexp`;
                   `\h:complex. ii * Cx(Im h)`;
                   `\h:complex. cexp(ii * Cx(Im x)) * h`; `x:complex`]
           DIFF_CHAIN_AT) THEN
    ASM_SIMP_TAC[o_DEF];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`( * ):complex->complex->complex`;
                 `\x:complex. Cx(Re x)`; `\x:complex. cexp(ii * Cx(Im x))`;
                 `\h:complex. Cx(Re h)`;
                 `\h:complex. cexp(ii * Cx(Im x)) * (ii * Cx(Im h))`;
                 `x:complex`]
         HAS_DERIVATIVE_BILINEAR_AT) THEN
  ASM_SIMP_TAC[BILINEAR_COMPLEX_MUL]) in
  let SC_POLAR_DET = prove
 (`!x:complex.
     det(matrix(\h:complex. Cx(Re x) * (cexp(ii * Cx(Im x)) * (ii * Cx(Im h))) +
                            Cx(Re h) * cexp(ii * Cx(Im x)))) = Re x`,
  GEN_TAC THEN
  SIMP_TAC[DET_2; matrix; LAMBDA_BETA; DIMINDEX_2; ARITH; LE_REFL] THEN
  REWRITE_TAC[COMPLEX_BASIS; GSYM RE_DEF; GSYM IM_DEF] THEN
  REWRITE_TAC[CEXP_EULER; GSYM CX_COS; GSYM CX_SIN] THEN
  REWRITE_TAC[complex_mul; complex_add; RE; IM; RE_CX; IM_CX; RE_II; IM_II] THEN
  MP_TAC(SPEC `Im(x:complex)` SIN_CIRCLE) THEN CONV_TAC REAL_RING) in
  let SC_POLAR_INJ = prove
 (`!x y:complex.
     &0 < Re x /\ --pi < Im x /\ Im x <= pi /\
     &0 < Re y /\ --pi < Im y /\ Im y <= pi /\
     Cx(Re x) * cexp(ii * Cx(Im x)) = Cx(Re y) * cexp(ii * Cx(Im y))
     ==> x = y`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `Re(x:complex) = Re y` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o AP_TERM `norm:complex->real`) THEN
    REWRITE_TAC[COMPLEX_NORM_MUL; NORM_CEXP_II; COMPLEX_NORM_CX] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `cexp(ii * Cx(Im x)) = cexp(ii * Cx(Im y))` MP_TAC THENL
   [MATCH_MP_TAC(COMPLEX_RING
     `!a b c:complex. ~(c = Cx(&0)) /\ c * a = c * b ==> a = b`) THEN
    EXISTS_TAC `Cx(Re(y:complex))` THEN
    ASM_REWRITE_TAC[CX_INJ] THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ASM_MESON_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o AP_TERM `clog`) THEN
  ASM_SIMP_TAC[CLOG_CEXP; IM_MUL_II; RE_CX] THEN
  REWRITE_TAC[COMPLEX_EQ_MUL_LCANCEL; II_NZ; CX_INJ] THEN
  ASM_REWRITE_TAC[COMPLEX_EQ]) in
  let SC_POLAR_IMAGE = prove
 (`IMAGE (\x:complex. Cx(Re x) * cexp(ii * Cx(Im x)))
         {x:complex | &0 < Re x /\ --pi < Im x /\ Im x <= pi} =
   (:complex) DIFF {Cx(&0)}`,
  REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM; IN_DIFF; IN_UNIV; IN_SING] THEN
  X_GEN_TAC `z:complex` THEN EQ_TAC THENL
   [STRIP_TAC THEN ASM_REWRITE_TAC[COMPLEX_ENTIRE; CX_INJ; CEXP_NZ] THEN
    ASM_REAL_ARITH_TAC;
    DISCH_TAC THEN EXISTS_TAC `complex(norm(z:complex), Im(clog z))` THEN
    REWRITE_TAC[RE; IM] THEN
    MP_TAC(SPEC `z:complex` CLOG_WORKS) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[COMPLEX_NORM_NZ] THEN
    FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC LAND_CONV [GSYM th]) THEN
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [COMPLEX_EXPAND] THEN
    ASM_SIMP_TAC[CEXP_ADD; RE_CLOG; GSYM CX_EXP; EXP_LOG; COMPLEX_NORM_NZ]]) in
  let SC_POLAR_CHANGE = prove
 (`!(f:complex->real^N) b.
     (\x. Re x % f(Cx(Re x) * cexp(ii * Cx(Im x)))) absolutely_integrable_on
       {x:complex | &0 < Re x /\ --pi < Im x /\ Im x <= pi} /\
     integral {x:complex | &0 < Re x /\ --pi < Im x /\ Im x <= pi}
       (\x. Re x % f(Cx(Re x) * cexp(ii * Cx(Im x)))) = b <=>
     f absolutely_integrable_on (:complex) /\ integral (:complex) f = b`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`f:complex->real^N`;
    `\x:complex. Cx(Re x) * cexp(ii * Cx(Im x))`;
    `\x h:complex. Cx(Re x) * (cexp(ii * Cx(Im x)) * (ii * Cx(Im h))) +
                   Cx(Re h) * cexp(ii * Cx(Im x))`;
    `{x:complex | &0 < Re x /\ --pi < Im x /\ Im x <= pi}`; `b:real^N`]
    HAS_ABSOLUTE_INTEGRAL_CHANGE_OF_VARIABLES) THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  REWRITE_TAC[SC_POLAR_IMAGE; SC_POLAR_DET] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REWRITE_TAC[SET_RULE `{x:complex | P x /\ Q x /\ R x} =
              {x:complex | P x} INTER {x:complex | Q x} INTER {x | R x}`] THEN
      REPEAT(MATCH_MP_TAC LEBESGUE_MEASURABLE_INTER THEN CONJ_TAC) THEN
      REWRITE_TAC[RE_DEF; IM_DEF; real_gt] THEN
      SIMP_TAC[LEBESGUE_MEASURABLE_OPEN; LEBESGUE_MEASURABLE_CLOSED;
               OPEN_HALFSPACE_COMPONENT_GT; OPEN_HALFSPACE_COMPONENT_LT;
               CLOSED_HALFSPACE_COMPONENT_LE; GSYM real_gt];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC HAS_DERIVATIVE_AT_WITHIN THEN
      REWRITE_TAC[SC_POLAR_DERIV];
      REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[SC_POLAR_INJ]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:complex. x IN {x:complex | &0 < Re x /\ --pi < Im x /\ Im x <= pi}
      ==> abs(Re x) % (f:complex->real^N)(Cx(Re x) * cexp(ii * Cx(Im x))) =
          Re x % f(Cx(Re x) * cexp(ii * Cx(Im x)))`
  ASSUME_TAC THENL
   [SIMP_TAC[IN_ELIM_THM; REAL_ARITH `&0 < (x:real) ==> abs x = x`]; ALL_TAC]
     THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP INTEGRAL_EQ th]) THEN
  SUBGOAL_THEN
   `negligible(((:complex) DIFF {Cx(&0)}) DIFF (:complex) UNION
               (:complex) DIFF ((:complex) DIFF {Cx(&0)}))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NEGLIGIBLE_SUBSET THEN EXISTS_TAC `{Cx(&0)}` THEN
    REWRITE_TAC[NEGLIGIBLE_SING] THEN SET_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP INTEGRAL_SPIKE_SET th;
    MATCH_MP ABSOLUTELY_INTEGRABLE_SPIKE_SET_EQ th]) THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SMT_TAC[ABSOLUTELY_INTEGRABLE_EQ]) in
  let SC_ANGLE_INTEGRAL = prove
 (`!c:real^N.
     ((\y:real^1. if --pi < drop y /\ drop y <= pi then c else vec 0)
      has_integral ((&2 * pi) % c)) (:real^1)`,
  GEN_TAC THEN
  MP_TAC(ISPECL [`(\y:real^1. c):real^1->real^N`;
                 `{y:real^1 | --pi < drop y /\ drop y <= pi}`;
                 `(&2 * pi) % c:real^N`] HAS_INTEGRAL_RESTRICT_UNIV) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC HAS_INTEGRAL_SPIKE_SET THEN
  EXISTS_TAC `interval[lift(--pi),lift pi]` THEN CONJ_TAC THENL
   [MATCH_MP_TAC NEGLIGIBLE_SUBSET THEN EXISTS_TAC `{lift(--pi)}` THEN
    REWRITE_TAC[NEGLIGIBLE_SING; SUBSET; IN_UNION; IN_DIFF; IN_ELIM_THM;
                IN_INTERVAL_1; IN_SING; LIFT_DROP] THEN
    GEN_TAC THEN REWRITE_TAC[GSYM DROP_EQ; LIFT_DROP] THEN REAL_ARITH_TAC;
    MP_TAC(ISPECL [`lift(--pi)`; `lift pi`; `c:real^N`] HAS_INTEGRAL_CONST) THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN AP_THM_TAC THEN
    AP_TERM_TAC THEN
    SIMP_TAC[CONTENT_1; LIFT_DROP; PI_POS; REAL_ARITH `&0 < (x:real) ==> --x <=
      x`]
      THEN
    REAL_ARITH_TAC]) in
  let SC_POLAR_STRIP_INTEGRAL = prove
 (`!H:real^1->real^N.
     H continuous_on {t:real^1 | &0 < drop t} /\
     H absolutely_integrable_on {t:real^1 | &0 < drop t}
     ==> (\x:complex. H(lift(Re x))) absolutely_integrable_on
           {x:complex | &0 < Re x /\ --pi < Im x /\ Im x <= pi} /\
         integral {x:complex | &0 < Re x /\ --pi < Im x /\ Im x <= pi}
           (\x. H(lift(Re x))) =
         (&2 * pi) % integral {t:real^1 | &0 < drop t} H`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!x y:real^1.
      (if complex(drop x,drop y) IN
          {x:complex | &0 < Re x /\ --pi < Im x /\ Im x <= pi}
       then (H:real^1->real^N)(lift(Re(complex(drop x,drop y)))) else vec 0) =
      (if --pi < drop y /\ drop y <= pi
       then (if x IN {t:real^1 | &0 < drop t} then H x else vec 0)
       else vec 0)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[IN_ELIM_THM; RE; IM; LIFT_DROP] THEN
    REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\x:complex. if x IN {x:complex | &0 < Re x /\ --pi < Im x /\ Im x <= pi}
                 then (H:real^1->real^N)(lift(Re x)) else vec 0)
    measurable_on (:complex)`
  ASSUME_TAC THENL
   [REWRITE_TAC[MEASURABLE_ON_UNIV] THEN
    MATCH_MP_TAC CONTINUOUS_IMP_MEASURABLE_ON_LEBESGUE_MEASURABLE_SUBSET THEN
    CONJ_TAC THENL
     [GEN_REWRITE_TAC LAND_CONV [GSYM o_DEF] THEN
      MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN
      SIMP_TAC[RE_DEF; CONTINUOUS_ON_LIFT_COMPONENT; DIMINDEX_2; ARITH] THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
        CONTINUOUS_ON_SUBSET)) THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; LIFT_DROP] THEN
      SIMP_TAC[];
      REWRITE_TAC[SET_RULE `{x:complex | P x /\ Q x /\ R x} =
              {x:complex | P x} INTER {x:complex | Q x} INTER {x | R x}`] THEN
      REPEAT(MATCH_MP_TAC LEBESGUE_MEASURABLE_INTER THEN CONJ_TAC) THEN
      REWRITE_TAC[RE_DEF; IM_DEF; real_gt] THEN
      SIMP_TAC[LEBESGUE_MEASURABLE_OPEN; LEBESGUE_MEASURABLE_CLOSED;
               OPEN_HALFSPACE_COMPONENT_GT; OPEN_HALFSPACE_COMPONENT_LT;
               CLOSED_HALFSPACE_COMPONENT_LE; GSYM real_gt]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\x:complex. if x IN {x:complex | &0 < Re x /\ --pi < Im x /\ Im x <= pi}
                 then (H:real^1->real^N)(lift(Re x)) else vec 0)
    absolutely_integrable_on (:complex)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP SC_COMPLEX_TONELLI th]) THEN
    BETA_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC(MESON[NEGLIGIBLE_EMPTY] `(s:real^1->bool) = {} ==> negligible
       s`) THEN
      REWRITE_TAC[EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY] THEN
      X_GEN_TAC `y:real^1` THEN
      ASM_CASES_TAC `--pi < drop(y:real^1) /\ drop y <= pi` THEN
      ASM_REWRITE_TAC[ABSOLUTELY_INTEGRABLE_0] THEN
      UNDISCH_TAC
       `(H:real^1->real^N) absolutely_integrable_on {t:real^1 | &0 < drop t}`
         THEN
      ONCE_REWRITE_TAC[GSYM ABSOLUTELY_INTEGRABLE_RESTRICT_UNIV] THEN
      REWRITE_TAC[IN_ELIM_THM; IN_UNIV];
      MATCH_MP_TAC INTEGRABLE_EQ THEN
      EXISTS_TAC `\y:real^1. if --pi < drop y /\ drop y <= pi
        then integral {t:real^1 | &0 < drop t} (\x. lift(norm((H:real^1->real^N)
          x)))
        else vec 0` THEN
      CONJ_TAC THENL
       [X_GEN_TAC `y:real^1` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
        ASM_CASES_TAC `--pi < drop(y:real^1) /\ drop y <= pi` THEN
        ASM_REWRITE_TAC[] THEN
        REWRITE_TAC[COND_RAND; NORM_0; LIFT_NUM; INTEGRAL_0] THEN
        REWRITE_TAC[INTEGRAL_RESTRICT_UNIV];
        REWRITE_TAC[integrable_on] THEN
        EXISTS_TAC `(&2 * pi) % integral {t:real^1 | &0 < drop t}
                     (\x. lift(norm((H:real^1->real^N) x)))` THEN
        REWRITE_TAC[SC_ANGLE_INTEGRAL]]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ONCE_REWRITE_TAC[GSYM ABSOLUTELY_INTEGRABLE_RESTRICT_UNIV] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM INTEGRAL_RESTRICT_UNIV] THEN
  BETA_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP SC_COMPLEX_FUBINI) THEN
  BETA_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM o last o
    CONJUNCTS) THEN
  REWRITE_TAC[COND_ABS] THEN
  REWRITE_TAC[COND_RAND; INTEGRAL_0; INTEGRAL_RESTRICT_UNIV] THEN
  MATCH_MP_TAC INTEGRAL_UNIQUE THEN REWRITE_TAC[SC_ANGLE_INTEGRAL]) in
  prove
 (`!G:real^1->real^N.
     (\t. drop t % G t) continuous_on {t:real^1 | &0 < drop t} /\
     (\t. drop t % G t) absolutely_integrable_on {t:real^1 | &0 < drop t}
     ==> (\z:complex. G(lift(norm z))) absolutely_integrable_on (:complex) /\
         integral (:complex) (\z. G(lift(norm z))) =
         (&2 * pi) % integral {t:real^1 | &0 < drop t} (\t. drop t % G t)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM SC_POLAR_CHANGE] THEN BETA_TAC THEN
  MP_TAC(ISPEC `\t:real^1. drop t % (G:real^1->real^N) t`
    SC_POLAR_STRIP_INTEGRAL) THEN
  ASM_REWRITE_TAC[] THEN BETA_TAC THEN REWRITE_TAC[LIFT_DROP] THEN
  SUBGOAL_THEN
   `!x:complex. x IN {x:complex | &0 < Re x /\ --pi < Im x /\ Im x <= pi}
      ==> Re x % (G:real^1->real^N)(lift(Re x)) =
          Re x % G(lift(norm(Cx(Re x) * cexp(ii * Cx(Im x)))))`
  ASSUME_TAC THENL
   [SIMP_TAC[IN_ELIM_THM; COMPLEX_NORM_MUL; NORM_CEXP_II; COMPLEX_NORM_CX;
             REAL_MUL_RID; REAL_ARITH `&0 < (x:real) ==> abs x = x`];
    ALL_TAC] THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_EQ THEN
    EXISTS_TAC `\x:complex. Re x % (G:real^1->real^N)(lift(Re x))` THEN
    ASM_SIMP_TAC[];
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC INTEGRAL_EQ THEN ASM_SIMP_TAC[]]);;

let COMPLEX_GAUSS_MELLIN =
  let SC_EULER_ABS = prove
 (`!z. &0 < Re z
       ==> (\t. Cx(drop t) cpow (z - Cx(&1)) / cexp(Cx(drop t)))
           absolutely_integrable_on {t:real^1 | &0 <= drop t}`,
  GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC MEASURABLE_BOUNDED_BY_INTEGRABLE_IMP_ABSOLUTELY_INTEGRABLE THEN
  EXISTS_TAC `\t:real^1. lift(Re(Cx(drop t) cpow (Cx(Re z) - Cx(&1)) /
                                 cexp(Cx(drop t))))` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC INTEGRABLE_IMP_MEASURABLE THEN
    REWRITE_TAC[integrable_on] THEN EXISTS_TAC `cgamma z` THEN
    ASM_SIMP_TAC[EULER_HAS_INTEGRAL_CGAMMA];
    MP_TAC(ISPECL
     [`\t:real^1. Cx(drop t) cpow (Cx(Re z) - Cx(&1)) / cexp(Cx(drop t))`;
      `\w:complex. lift(Re w)`; `{t:real^1 | &0 <= drop t}`]
     INTEGRABLE_LINEAR) THEN
    REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [REWRITE_TAC[integrable_on] THEN EXISTS_TAC `cgamma(Cx(Re z))` THEN
      MATCH_MP_TAC EULER_HAS_INTEGRAL_CGAMMA THEN ASM_REWRITE_TAC[RE_CX];
      REWRITE_TAC[RE_DEF] THEN
      SIMP_TAC[LINEAR_LIFT_COMPONENT; DIMINDEX_2; ARITH]];
    X_GEN_TAC `t:real^1` THEN REWRITE_TAC[IN_ELIM_THM; LIFT_DROP] THEN
    DISCH_TAC THEN ASM_CASES_TAC `drop t = &0` THEN
    ASM_REWRITE_TAC[CPOW_0; complex_div; COMPLEX_MUL_LZERO; COMPLEX_NORM_0;
                    RE_CX; REAL_LE_REFL] THEN
    SUBGOAL_THEN `&0 < drop t` ASSUME_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[GSYM CX_SUB; CPOW_REAL_REAL; GSYM CX_EXP; GSYM CX_INV;
                 GSYM CX_MUL; RE_CX; COMPLEX_NORM_MUL; COMPLEX_NORM_INV;
                 COMPLEX_NORM_CX; NORM_CPOW_REAL] THEN
    ASM_SIMP_TAC[cpow; CX_INJ; REAL_LT_IMP_NZ; GSYM CX_LOG; NORM_CEXP;
                 GSYM CX_MUL; GSYM CX_EXP; RE_CX; RE_MUL_CX; RE_SUB;
                 REAL_ABS_EXP; REAL_LE_REFL]]) in
  let SC_MELLIN_EXP_ALG = prove
 (`!lc lt e s:complex.
     Cx(&2) * cexp lc * cexp lt *
     (cexp((s - Cx(&1)) * (lc + Cx(&2) * lt)) * e) =
     (Cx(&2) * cexp(s * lc)) * (cexp((Cx(&2) * s - Cx(&1)) * lt) * e)`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `cexp((s - Cx(&1)) * (lc + Cx(&2) * lt)) =
    cexp(s * lc) * cexp((Cx(&2) * s - Cx(&1)) * lt) * cexp(--lc) *
    cexp(--lt)`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM CEXP_ADD] THEN AP_TERM_TAC THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  REWRITE_TAC[CEXP_NEG] THEN
  MP_TAC(SPEC `lc:complex` CEXP_NZ) THEN MP_TAC(SPEC `lt:complex` CEXP_NZ) THEN
  CONV_TAC COMPLEX_FIELD) in
  let SC_GAUSS_MELLIN_PT = prove
 (`!c t s:complex.
     &0 < c /\ &0 < t
     ==> abs(&2 * c * t) %
         (Cx(c * t pow 2) cpow (s - Cx(&1)) / cexp(Cx(c * t pow 2))) =
         (Cx(&2) * Cx c cpow s) *
         (Cx t cpow (Cx(&2) * s - Cx(&1)) * cexp(--Cx(c * t pow 2)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < (c:real) * t pow 2` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_MUL; REAL_POW_LT]; ALL_TAC] THEN
  SUBGOAL_THEN `abs(&2 * (c:real) * t) = &2 * c * t` SUBST1_TAC THENL
   [REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_NUM] THEN
    ASM_SIMP_TAC[REAL_ARITH `&0 < (x:real) ==> abs x = x`];
    ALL_TAC] THEN
  ASM_SIMP_TAC[cpow; CX_INJ; REAL_LT_IMP_NZ; GSYM CX_LOG; LOG_MUL; LOG_POW;
               REAL_POW_LT] THEN
  REWRITE_TAC[COMPLEX_CMUL; complex_div; GSYM CEXP_NEG] THEN
  MP_TAC(ISPECL [`Cx(log c)`; `Cx(log t)`; `cexp(--Cx(c * t pow 2))`;
                 `s:complex`] SC_MELLIN_EXP_ALG) THEN
  ASM_SIMP_TAC[GSYM CX_EXP; EXP_LOG] THEN
  REWRITE_TAC[CX_MUL; CX_ADD; CX_POW; COMPLEX_MUL_ASSOC]) in
  prove
 (`!c s. &0 < c /\ &0 < Re s
     ==> (\t. Cx(drop t) cpow (Cx(&2) * s - Cx(&1)) *
              cexp(--Cx(c * drop t pow 2)))
         absolutely_integrable_on {t:real^1 | &0 < drop t} /\
         integral {t:real^1 | &0 < drop t}
           (\t. Cx(drop t) cpow (Cx(&2) * s - Cx(&1)) *
                cexp(--Cx(c * drop t pow 2))) =
         cgamma s / (Cx(&2) * Cx c cpow s)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(Cx(&2) * Cx c cpow s = Cx(&0))` ASSUME_TAC THENL
   [REWRITE_TAC[COMPLEX_ENTIRE; CPOW_EQ_0; CX_INJ] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\u:real^1. Cx(drop u) cpow (s - Cx(&1)) / cexp(Cx(drop u))`;
    `\t:real^1. lift(c * drop t pow 2)`; `\r:real. &2 * c * r`;
    `{t:real^1 | &0 < drop t}`; `cgamma s`]
   HAS_ABSOLUTE_INTEGRAL_CHANGE_OF_VARIABLES_1) THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN REWRITE_TAC[LIFT_DROP] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC LEBESGUE_MEASURABLE_OPEN THEN
      REWRITE_TAC[drop; GSYM real_gt; OPEN_HALFSPACE_COMPONENT_GT];
      REWRITE_TAC[IN_ELIM_THM; GSYM DROP_EQ; LIFT_DROP] THEN
      REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_POW_EQ THEN EXISTS_TAC `2` THEN
      ASM_SIMP_TAC[REAL_LT_IMP_LE; ARITH_EQ] THEN
      ASM_MESON_TAC[REAL_EQ_MUL_LCANCEL; REAL_LT_IMP_NZ];
      X_GEN_TAC `x:real^1` THEN DISCH_TAC THEN
      MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_AT_WITHIN THEN
      MP_TAC(INST [`\t:real. c * t pow 2`,`f:real->real`;
                   `&2 * c * drop x`,`f':real`; `drop(x:real^1)`,`x:real`]
        HAS_REAL_VECTOR_DERIVATIVE_AT) THEN
      REWRITE_TAC[o_DEF; LIFT_DROP] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      REAL_DIFF_TAC THEN CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC REAL_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (\t:real^1. lift(c * drop t pow 2)) {t | &0 < drop t} =
    {u:real^1 | &0 < drop u}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `u:real^1` THEN EQ_TAC THENL
     [STRIP_TAC THEN ASM_REWRITE_TAC[LIFT_DROP] THEN
      ASM_SIMP_TAC[REAL_LT_MUL; REAL_POW_LT];
      DISCH_TAC THEN EXISTS_TAC `lift(sqrt(drop u / c))` THEN
      ASM_SIMP_TAC[LIFT_DROP; SQRT_POW_2; SQRT_POS_LT; REAL_LT_DIV;
                   REAL_LT_IMP_LE; REAL_DIV_LMUL; REAL_LT_IMP_NZ]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\u:real^1. Cx(drop u) cpow (s - Cx(&1)) / cexp(Cx(drop u)))
    absolutely_integrable_on {u | &0 < drop u} /\
    integral {u:real^1 | &0 < drop u}
      (\u. Cx(drop u) cpow (s - Cx(&1)) / cexp(Cx(drop u))) = cgamma s`
  (fun th -> REWRITE_TAC[th]) THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_ON_LEBESGUE_MEASURABLE_SUBSET THEN
      EXISTS_TAC `{t:real^1 | &0 <= drop t}` THEN
      ASM_SIMP_TAC[SC_EULER_ABS] THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN REPEAT CONJ_TAC THEN
      TRY REAL_ARITH_TAC THEN MATCH_MP_TAC LEBESGUE_MEASURABLE_OPEN THEN
      REWRITE_TAC[drop; GSYM real_gt; OPEN_HALFSPACE_COMPONENT_GT];
      ASM_SIMP_TAC[GSYM EULER_INTEGRAL] THEN
      MATCH_MP_TAC INTEGRAL_SPIKE_SET THEN
      MATCH_MP_TAC NEGLIGIBLE_SUBSET THEN EXISTS_TAC `{vec 0:real^1}` THEN
      REWRITE_TAC[NEGLIGIBLE_SING; SUBSET; IN_UNION; IN_DIFF; IN_ELIM_THM;
                  IN_SING] THEN
      REWRITE_TAC[GSYM DROP_EQ; DROP_VEC] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:real^1. x IN {t:real^1 | &0 < drop t}
      ==> abs(&2 * c * drop x) %
          (Cx(c * drop x pow 2) cpow (s - Cx(&1)) /
           cexp(Cx(c * drop x pow 2))) =
          (Cx(&2) * Cx c cpow s) *
          (Cx(drop x) cpow (Cx(&2) * s - Cx(&1)) *
           cexp(--Cx(c * drop x pow 2)))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[IN_ELIM_THM; SC_GAUSS_MELLIN_PT]; ALL_TAC] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP INTEGRAL_EQ th]) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `(\x:real^1. (Cx(&2) * Cx c cpow s) *
                (Cx(drop x) cpow (Cx(&2) * s - Cx(&1)) *
                 cexp(--Cx(c * drop x pow 2))))
    absolutely_integrable_on {t | &0 < drop t}`
  ASSUME_TAC THENL
   [MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_EQ THEN
    EXISTS_TAC `\x:real^1. abs(&2 * c * drop x) %
          (Cx(c * drop x pow 2) cpow (s - Cx(&1)) /
           cexp(Cx(c * drop x pow 2)))` THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\t:real^1. Cx(drop t) cpow (Cx(&2) * s - Cx(&1)) *
                cexp(--Cx(c * drop t pow 2))) =
    (\t. inv(Cx(&2) * Cx c cpow s) *
         ((Cx(&2) * Cx c cpow s) *
          (Cx(drop t) cpow (Cx(&2) * s - Cx(&1)) *
           cexp(--Cx(c * drop t pow 2)))))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN
    ASM_SIMP_TAC[COMPLEX_MUL_ASSOC; COMPLEX_MUL_LINV; COMPLEX_MUL_LID];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_COMPLEX_LMUL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) INTEGRAL_COMPLEX_LMUL o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[complex_div] THEN CONV_TAC COMPLEX_RING);;

let COMPLEX_TEST_RADIAL_POINT =
  prove
 (`!n w e t.
     &0 < t
     ==> t % (Cx t pow n * e * Cx t cpow (Cx(&2) * w - Cx(&2))) =
         Cx t cpow (Cx(&2) * (w + Cx(&n / &2)) - Cx(&1)) * e`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[cpow; CX_INJ; REAL_LT_IMP_NZ; GSYM CX_LOG; COMPLEX_CMUL] THEN
  SUBGOAL_THEN `Cx t = cexp(Cx(log t))` SUBST1_TAC THENL
   [ASM_SIMP_TAC[GSYM CX_EXP; EXP_LOG]; ALL_TAC] THEN
  REWRITE_TAC[GSYM CEXP_N] THEN
  SUBGOAL_THEN
   `cexp((Cx(&2) * (w + Cx(&n / &2)) - Cx(&1)) * Cx(log t)) =
    cexp(Cx(log t)) * cexp(Cx(&n) * Cx(log t)) *
    cexp((Cx(&2) * w - Cx(&2)) * Cx(log t))`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM CEXP_ADD] THEN AP_TERM_TAC THEN
    REWRITE_TAC[COMPLEX_ADD_LDISTRIB] THEN REWRITE_TAC[GSYM CX_MUL] THEN
    REWRITE_TAC[REAL_ARITH `&2 * &n / &2 = &n`] THEN REWRITE_TAC[CX_MUL] THEN
    CONV_TAC COMPLEX_RING;
    CONV_TAC COMPLEX_RING]);;

let CPOW_DROP_CONTINUOUS_ON_POS =
  prove
 (`!c:complex. (\t:real^1. Cx(drop t) cpow c) continuous_on
               {t:real^1 | &0 < drop t}`,
  GEN_TAC THEN
  SUBGOAL_THEN `(\t:real^1. Cx(drop t) cpow c) =
                (\z. z cpow c) o (\t:real^1. Cx(drop t))` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_ON_CX_DROP THEN REWRITE_TAC[CONTINUOUS_ON_ID];
    MATCH_MP_TAC CONTINUOUS_AT_IMP_CONTINUOUS_ON THEN
    REWRITE_TAC[FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `t:real^1` THEN DISCH_TAC THEN
    MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_IMP_CONTINUOUS_AT THEN
    EXISTS_TAC `c * Cx(drop t) cpow (c - Cx(&1))` THEN
    MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_CPOW THEN
    ASM_REWRITE_TAC[RE_CX; IM_CX]]);;
