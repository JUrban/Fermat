(* ========================================================================= *)
(* Langlands-Tunnell at 3, the dihedral form by a theta series:              *)
(* the Weil representation at a complex place. The local algebra             *)
(* is C x C with the norm form N(y1,y2) = y1 y2; s = 1 or -1 is the sign of  *)
(* the additive character weil_arch_psi s z = exp(s 2 pi i (z + cnj z)). The *)
(* six constants weil_arch_* are in FLT/weildatum.ml. No Schwartz space      *)
(* is set up at this place: the representation acts on the family            *)
(*   G_(b,al,be) (y) = sqrt(al be) psi(b y1 y2)                              *)
(*                     exp(-2 pi (al |y1|^2 + be |y2|^2))                    *)
(* (weil_arch_gauss s (b,al,be); b complex, al, be > 0) through the action   *)
(* weil_arch_act of the pairs (g,t), g a complex 2 x 2 matrix, t = (t1,t2),  *)
(* det g = t1 t2, on the parameters (b,al,be).                               *)
(*                                                                           *)
(* Interface theorems:                                                       *)
(* WEIL_ARCH_ACT                                                             *)
(*     The action of a product of two pairs is the composition of the        *)
(*     actions; the new al, be are positive; the identity acts trivially.    *)
(* WEIL_ARCH_ACT_CONTINUOUS                                                  *)
(*     The three components of the action are continuous on any topological  *)
(*     space on which the entries, t and the parameters are continuous.      *)
(* WEIL_ARCH_FAMILY                                                          *)
(*     On the family, with constant exactly 1: weil_arch_n s b0 is the       *)
(*     action of ([1 b0; 0 1],(1,1)), weil_arch_torus t that of              *)
(*     ([t1 t2, 0; 0 1],t), and the Fourier transform weil_arch_w s that of  *)
(*     ([0 1; -1 0],(1,1)).                                                  *)
(* WEIL_ARCH_BOUND                                                           *)
(*     |G_(b,al,be) (y)| = sqrt(al be) exp(-2 pi (al |y1|^2 + be |y2|^2)).   *)
(* WEIL_ARCH_GAUSS_CONTINUOUS                                                *)
(*     (p,y) |-> G_p (y) is continuous, in the same composition form.        *)
(* WEIL_ARCH_GAUSS_INJECTIVE                                                 *)
(*     The parameters are determined by the function.                        *)
(* WEIL_ARCH_UNITARY                                                         *)
(*     A matrix that preserves the standard Hermitian form (a unitary        *)
(*     matrix) fixes the parameters (0,1,1) of the Gaussian.                 *)
(* WEIL_ARCH_SCHWARTZ                                                        *)
(*     For a finite index set cpl, complex c v w, c' v w and al v > 0, the   *)
(*     function exp(i sum Re(c v w x_v x_w + c' v w x_v cnj x_w))            *)
(*     exp(- sum al v |x_v|^2) of the complex coordinates x_v = SND x v is   *)
(*     mixed_shape_schwartz {} cpl (FLT/adelicschwartz.ml).                  *)
(*                                                                           *)
(* Route. The action: the cocycle identity of the denominator                *)
(* D = |c b + d|^2 + |c|^2 al be (WARC_ACT_COCYCLE: the action of GL2(C) on  *)
(* hyperbolic 3-space in the coordinates (b,al be)), by complex algebra with *)
(* |z|^2 = z cnj z. The family: n and torus by rewriting; the Fourier        *)
(* transform by Tonelli and Fubini for the product of two copies of twice    *)
(* the Lebesgue measure on C (WARC_FUBINI_SCALED_LEBESGUE, from PROD_TONELLI *)
(* and PROD_FUBINI_VECTOR of FLT/measureproduct.ml) and twice the            *)
(* Gaussian integral with a complex linear term (WARC_GAUSS_INTEGRAL, from   *)
(* COMPLEX_FOURIER_GAUSS_SPAN of FLT/archseedc1.ml at w = 0). The            *)
(* Schwartz property: the smallest class of functions that contains the      *)
(* function and is closed under sums, constant multiples and multiplication  *)
(* by the coordinates and their conjugates (WARC_COORD_CLASS) is closed      *)
(* under directional derivatives and has the decay bounds; on a line the     *)
(* function is the exponential of a polynomial in the parameter              *)
(* (WARC_PHASE_GAUSS_LINE), differentiated as a holomorphic function         *)
(* (HAS_VECTOR_DERIVATIVE_REAL_COMPLEX of Multivariate/canal.ml); the        *)
(* criterion WARC_SCHWARTZ_CLOSURE is the local lemma msi_closure of         *)
(* FLT/adelicinversion.ml (a file outside the closure of this one).          *)
(*                                                                           *)
(* The first section has general lemmas (complex algebra, scaled measures,   *)
(* products of measures on euclidean spaces, Gaussian integrals, the decay   *)
(* of t^n exp(-a t^2), the Schwartz criterion); some are copies of local     *)
(* lemmas of FLT/archseedc1.ml.                                              *)
(*                                                                           *)
(* Loading: the three needs lines below in this order. The file sets its     *)
(* numeral priorities and restores the interface at its end.                 *)
(* ========================================================================= *)
(* Pruned for this repository: 42 of the 46 theorems of this file are kept.  *)

(* ------------------------------------------------------------------------- *)
(* The needs lines run with type_invention_error off: many files switch it   *)
(* on for their own text and leave it on, and some library files below do    *)
(* not load with it. The value on entry is put back.                         *)
(* ------------------------------------------------------------------------- *)

let weilarch_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/weildatum.ml";;
type_invention_error := false;;
needs "FLT/adelicschwartz.ml";;
type_invention_error := false;;
needs "FLT/archseedc1.ml";;
needs "Multivariate/transcendentals_lemmas.ml";;
type_invention_error := weilarch_saved_tie;;

let weilarch_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* General lemmas: complex algebra.                                          *)
(* ------------------------------------------------------------------------- *)

let WARC_CX_NORM_POW_2 = prove
 (`!z:complex. Cx(norm z pow 2) = z * cnj z`,
  REWRITE_TAC[CX_POW; COMPLEX_MUL_CNJ]);;

(* The cocycle of the action of GL2(C) on hyperbolic 3-space in the          *)
(* coordinates (b,r), r = rho^2: with np / dp the first coordinate of the    *)
(* image of (b,r) under [a' b0'; c' d'], the denominator and the numerator   *)
(* of the image under [a b0; c d] are those of the product matrix over dp.   *)
(* The denominator is positive for an invertible matrix.                     *)

let WARC_ACT_COCYCLE = prove
 (`!(a:complex) b0 c d a' b0' c' d' b r np dp.
     np = (a' * b + b0') * cnj(c' * b + d') + a' * cnj c' * r /\
     (c' * b + d') * cnj(c' * b + d') + c' * cnj c' * r = dp /\
     cnj r = r /\ cnj dp = dp /\ ~(dp = Cx(&0))
     ==> (c * np / dp + d) * cnj(c * np / dp + d) +
         c * cnj c *
         (r * (a' * d' - b0' * c') * cnj(a' * d' - b0' * c')) / (dp * dp) =
         (((c * a' + d * c') * b + (c * b0' + d * d')) *
          cnj((c * a' + d * c') * b + (c * b0' + d * d')) +
          (c * a' + d * c') * cnj(c * a' + d * c') * r) / dp /\
         (a * np / dp + b0) * cnj(c * np / dp + d) +
         a * cnj c *
         (r * (a' * d' - b0' * c') * cnj(a' * d' - b0' * c')) / (dp * dp) =
         (((a * a' + b0 * c') * b + (a * b0' + b0 * d')) *
          cnj((c * a' + d * c') * b + (c * b0' + d * d')) +
          (a * a' + b0 * c') * cnj(c * a' + d * c') * r) / dp`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[CNJ_ADD; CNJ_MUL; CNJ_SUB; CNJ_DIV; CNJ_CNJ] THEN
  MAP_EVERY UNDISCH_TAC
   [`~(dp = Cx(&0))`;
    `(c' * b + d') * cnj(c' * b + d') + c' * cnj c' * r = dp`] THEN
  REWRITE_TAC[CNJ_ADD; CNJ_MUL] THEN CONV_TAC COMPLEX_FIELD);;

let WARC_DENOM_POS = prove
 (`!(a:complex) b0 c d b al be.
     ~(a * d - b0 * c = Cx(&0)) /\ &0 < al /\ &0 < be
     ==> &0 < norm(c * b + d) pow 2 + norm c pow 2 * al * be`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `c = Cx(&0)` THENL
   [MATCH_MP_TAC(REAL_ARITH `&0 < x /\ &0 <= y ==> &0 < x + y`) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LT THEN REWRITE_TAC[COMPLEX_NORM_NZ] THEN
      UNDISCH_TAC `~(a * d - b0 * c = Cx(&0))` THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING;
      ASM_REWRITE_TAC[COMPLEX_NORM_0] THEN
      CONV_TAC REAL_RAT_REDUCE_CONV THEN REAL_ARITH_TAC];
    MATCH_MP_TAC(REAL_ARITH `&0 <= x /\ &0 < y ==> &0 < x + y`) THEN
    REWRITE_TAC[REAL_LE_POW_2] THEN
    MATCH_MP_TAC REAL_LT_MUL THEN
    ASM_SIMP_TAC[REAL_LT_MUL; REAL_POW_LT; COMPLEX_NORM_NZ]]);;

(* ------------------------------------------------------------------------- *)
(* General lemmas: real inequalities; the decay of t^n exp(-a t^2) (from     *)
(* GAUSSIAN_DECAY_POW of Multivariate/transcendentals.ml).                   *)
(* ------------------------------------------------------------------------- *)

let WARC_AMGM = prove
 (`!(a:real) (b:real). &0 <= a /\ &0 <= b ==> a * b <= a pow 2 + b pow 2`,
  REPEAT STRIP_TAC THEN MP_TAC(SPEC `a - b:real` REAL_LE_POW_2) THEN
  MP_TAC(SPECL [`a:real`; `b:real`] REAL_LE_MUL) THEN
  ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC);;

let WARC_GAUSS_DECAY = prove
 (`!a n. &0 < a
         ==> ?B. !t. &0 <= t ==> t pow n * exp(--(a * t pow 2)) <= B`,
  REPEAT STRIP_TAC THEN EXISTS_TAC `exp(&n pow 2 / (&4 * a))` THEN
  X_GEN_TAC `t:real` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`a:real`; `n:num`; `t:real`] GAUSSIAN_DECAY_POW) THEN
  SUBGOAL_THEN `&0 < (&1 + abs(t:real)) pow n` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LT THEN REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN
  MATCH_MP_TAC(REAL_ARITH
   `(x:real) * e <= e * y ==> e * y <= b ==> x * e <= b`) THEN
  GEN_REWRITE_TAC RAND_CONV [REAL_MUL_SYM] THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN
  MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* General lemmas: derivatives along a real line in C.                       *)
(* ------------------------------------------------------------------------- *)

let WARC_CX_AFFINE_DERIV = prove
 (`!(a:complex) b t.
     ((\t. a + Cx(drop t) * b) has_vector_derivative b) (at t)`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `(\t:real^1. a + Cx(drop t) * b) = (\t. (\z. a + z * b) (Cx(drop t)))`
  SUBST1_TAC THENL [REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_REAL_COMPLEX THEN
  COMPLEX_DIFF_TAC THEN CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* General lemmas: scaled measures (copies of local lemmas of                *)
(* FLT/archseedc1.ml, TATEFOURIER_COMPLEXTESTFUN_ZERO_SELF; the real         *)
(* integral is also MEASURE_REAL_INTEGRAL_MEASURE_SCALE of                   *)
(* FLT/twistedorbital.ml).                                                   *)
(* ------------------------------------------------------------------------- *)

let WARC_MEASURE_REAL_INTEGRABLE_SCALE = prove
 (`!(m:A measure_space) (c:real) (g:A->real).
       &0 < c
       ==> (measure_real_integrable (measure_scale c m) g <=>
            measure_real_integrable m g)`,
  let RIC = prove
   (`!(g:real->real) (s:real->bool) (c:real).
       ~(c = &0)
       ==> ((\t. c * g t) real_integrable_on s <=> g real_integrable_on s)`,
    REPEAT STRIP_TAC THEN EQ_TAC THEN DISCH_TAC THENL
     [FIRST_ASSUM(MP_TAC o SPEC `inv c:real` o
        MATCH_MP REAL_INTEGRABLE_LMUL) THEN
      ASM_SIMP_TAC[REAL_MUL_ASSOC; REAL_MUL_LINV; REAL_MUL_LID; ETA_AX];
      ASM_SIMP_TAC[REAL_INTEGRABLE_LMUL]]) in
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~((c:real) = &0)` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[measure_real_integrable; measure_measurable;
               MEASURE_SCALE_COMPONENTS; RIC]);;

let WARC_MEASURE_REAL_INTEGRAL_SCALE = prove
 (`!(m:A measure_space) (f:A->real) (c:real).
    &0 < c
    ==> measure_real_integral (measure_scale c m) f =
        c * measure_real_integral m f`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `measure_real_integrable (m:A measure_space) (f:A->real)`
  THENL
   [ALL_TAC;
    ASM_SIMP_TAC[measure_real_integral; WARC_MEASURE_REAL_INTEGRABLE_SCALE;
                 REAL_MUL_RZERO]] THEN
  SUBGOAL_THEN
   `!g:A->real.
      (!x:A. x IN measure_carrier (m:A measure_space) ==> &0 <= g x) /\
      measure_real_integrable m g
      ==> measure_real_integral (measure_scale (c:real) m) g =
          c * measure_real_integral m g`
  ASSUME_TAC THENL
   [GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `measure_real_integrable (measure_scale (c:real) (m:A measure_space))
        (g:A->real) /\
      (!x:A. x IN measure_carrier(measure_scale c m) ==> &0 <= g x)`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[WARC_MEASURE_REAL_INTEGRABLE_SCALE;
                   MEASURE_SCALE_COMPONENTS];
      ALL_TAC] THEN
    ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_POS] THEN
    ASM_SIMP_TAC[MEASURE_SCALE_COMPONENTS] THEN
    MATCH_MP_TAC REAL_INTEGRAL_LMUL THEN
    MP_TAC(ISPECL [`m:A measure_space`; `g:A->real`]
      MEASURE_REAL_INTEGRABLE_POS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_real_integrable (measure_scale (c:real) (m:A measure_space))
      (f:A->real)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[WARC_MEASURE_REAL_INTEGRABLE_SCALE]; ALL_TAC] THEN
  MP_TAC(ISPECL [`m:A measure_space`; `f:A->real`]
    MEASURE_REAL_INTEGRAL_POSNEG) THEN
  MP_TAC(ISPECL [`measure_scale (c:real) (m:A measure_space)`; `f:A->real`]
    MEASURE_REAL_INTEGRAL_POSNEG) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[REAL_SUB_LDISTRIB; REAL_LE_MAX; REAL_LE_REFL]);;

let WARC_MEASURE_INTEGRABLE_SCALE = prove
 (`!(m:A measure_space) (f:A->real^N) (c:real).
     &0 < c
     ==> (measure_integrable (measure_scale c m) f <=>
          measure_integrable m f)`,
  SIMP_TAC[measure_integrable; WARC_MEASURE_REAL_INTEGRABLE_SCALE]);;

let WARC_MEASURE_INTEGRAL_SCALE = prove
 (`!(m:A measure_space) (f:A->real^N) (c:real).
     &0 < c
     ==> measure_integral (measure_scale c m) f = c % measure_integral m f`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[measure_integral; measure_integrable] THEN
  ASM_SIMP_TAC[WARC_MEASURE_REAL_INTEGRABLE_SCALE] THEN COND_CASES_TAC THEN
  ASM_SIMP_TAC[CART_EQ; LAMBDA_BETA; VECTOR_MUL_COMPONENT; VEC_COMPONENT;
               WARC_MEASURE_REAL_INTEGRAL_SCALE; REAL_MUL_RZERO]);;

let WARC_SIGMA_FINITE_SCALE = prove
 (`!(m:A measure_space) c.
     &0 < c /\ sigma_finite_measure m
     ==> sigma_finite_measure (measure_scale c m)`,
  SIMP_TAC[sigma_finite_measure; MEASURE_SCALE_COMPONENTS]);;

(* ------------------------------------------------------------------------- *)
(* General lemmas: products of measures on euclidean spaces. A               *)
(* continuous function is measurable for the product of two sigma-finite     *)
(* measures that measure the open sets; integrability on the product from    *)
(* the iterated integral of the norm (copies of local lemmas of              *)
(* FLT/archseedc1.ml, COMPLEX_TATE_ZETA_STRIP_FE); and Fubini for a          *)
(* continuous function on C x C whose absolute value is a product of         *)
(* integrable functions, for twice the Lebesgue measure on                   *)
(* each factor.                                                              *)
(* ------------------------------------------------------------------------- *)

let WARC_PROD_MEASURABLE_CONTINUOUS = prove
 (`!(m1:(real^M) measure_space) (m2:(real^N) measure_space)
    (h:real^M#real^N->real^P).
     sigma_finite_measure m1 /\ sigma_finite_measure m2 /\
     measure_carrier m1 = (:real^M) /\ measure_carrier m2 = (:real^N) /\
     (!u. open u ==> u IN measure_sets m1) /\
     (!v. open v ==> v IN measure_sets m2) /\
     continuous_map (prod_topology euclidean euclidean,euclidean) h
     ==> measure_measurable (prod_measure m1 m2) h`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[measure_measurable] THEN
  X_GEN_TAC `u:real^P->bool` THEN DISCH_TAC THEN
  MATCH_MP_TAC BOREL_IN_PROD_MEASURE_SETS THEN
  MAP_EVERY EXISTS_TAC
   [`euclidean:(real^M)topology`; `euclidean:(real^N)topology`] THEN
  ASM_REWRITE_TAC[TOPSPACE_EUCLIDEAN; SECOND_COUNTABLE_EUCLIDEAN;
                  GSYM OPEN_IN] THEN
  MATCH_MP_TAC OPEN_IMP_BOREL_IN THEN
  REWRITE_TAC[PROD_MEASURE_CARRIER] THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(:real^M) CROSS (:real^N) =
    topspace(prod_topology (euclidean:(real^M)topology)
                           (euclidean:(real^N)topology))`
  SUBST1_TAC THENL
   [REWRITE_TAC[TOPSPACE_PROD_TOPOLOGY; TOPSPACE_EUCLIDEAN]; ALL_TAC] THEN
  MATCH_MP_TAC OPEN_IN_CONTINUOUS_MAP_PREIMAGE THEN
  EXISTS_TAC `euclidean:(real^P)topology` THEN ASM_REWRITE_TAC[GSYM OPEN_IN]);;

let WARC_PROD_INTEGRABLE_TONELLI = prove
 (`!(m1:A measure_space) (m2:B measure_space) (h:A#B->real^N).
     sigma_finite_measure m1 /\ sigma_finite_measure m2 /\
     measure_measurable (prod_measure m1 m2) h /\
     measure_ae m1 (\x. measure_real_integrable m2 (\y. norm(h(x,y)))) /\
     measure_real_integrable m1
      (\x. measure_real_integral m2 (\y. norm(h(x,y))))
     ==> measure_integrable (prod_measure m1 m2) h`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `measure_real_integrable (prod_measure m1 m2)
     (\p. norm((h:A#B->real^N) p))` ASSUME_TAC THENL
   [MATCH_MP_TAC PROD_TONELLI THEN ASM_REWRITE_TAC[NORM_POS_LE] THEN
    SUBGOAL_THEN `lift o (\p. norm((h:A#B->real^N) p)) =
                  (\v:real^N. lift(norm v)) o h` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC MEASURE_MEASURABLE_COMPOSE_CONTINUOUS THEN
    ASM_REWRITE_TAC[] THEN GEN_TAC THEN
    MATCH_MP_TAC CONTINUOUS_LIFT_NORM_COMPOSE THEN
    REWRITE_TAC[CONTINUOUS_AT_ID];
    ALL_TAC] THEN
  REWRITE_TAC[measure_integrable] THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  ONCE_REWRITE_TAC[MEASURE_REAL_INTEGRABLE_ABS_EQ] THEN BETA_TAC THEN
  SUBGOAL_THEN
   `measure_measurable (prod_measure m1 m2) (lift o (\p. (h:A#B->real^N) p$i))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `lift o (\p. (h:A#B->real^N) p$i) =
                  (\v:real^N. lift(v$i)) o h` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC MEASURE_MEASURABLE_COMPOSE_CONTINUOUS THEN
    ASM_REWRITE_TAC[] THEN GEN_TAC THEN
    MATCH_MP_TAC LINEAR_CONTINUOUS_AT THEN REWRITE_TAC[LINEAR_LIFT_COMPONENT];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`prod_measure (m1:A measure_space) (m2:B measure_space)`;
                 `\p. abs((h:A#B->real^N) p$i)`;
                 `\p. norm((h:A#B->real^N) p)`]
         MEASURE_REAL_INTEGRABLE_POS_MONO) THEN
  ASM_REWRITE_TAC[REAL_ABS_POS; COMPONENT_LE_NORM] THEN ANTS_TAC THENL
   [SUBGOAL_THEN `lift o (\p. abs((h:A#B->real^N) p$i)) =
                  (\v:real^N. lift(abs(v$i))) o h` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC MEASURE_MEASURABLE_COMPOSE_CONTINUOUS THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:real^N` THEN
    MP_TAC(ISPECL [`at (y:real^N)`; `\v:real^N. lift(v$i)`]
           CONTINUOUS_LIFT_NORM_COMPOSE) THEN
    REWRITE_TAC[NORM_LIFT] THEN DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC LINEAR_CONTINUOUS_AT THEN REWRITE_TAC[LINEAR_LIFT_COMPONENT];
    SIMP_TAC[]]);;

let WARC_FUBINI_SCALED_LEBESGUE = prove
 (`!(h:complex#complex->complex) e1 e2.
     continuous_map (prod_topology euclidean euclidean,euclidean) h /\
     measure_real_integrable
       (measure_scale (&2) (lebesgue_measure:complex measure_space)) e1 /\
     measure_real_integrable
       (measure_scale (&2) (lebesgue_measure:complex measure_space)) e2 /\
     (!y1 y2. norm(h(y1,y2)) = e1 y1 * e2 y2)
     ==> measure_integrable
           (prod_measure
              (measure_scale (&2) (lebesgue_measure:complex measure_space))
              (measure_scale (&2) (lebesgue_measure:complex measure_space)))
           h /\
         measure_integral
           (measure_scale (&2) (lebesgue_measure:complex measure_space))
           (\y1. measure_integral
                   (measure_scale (&2)
                      (lebesgue_measure:complex measure_space))
                   (\y2. h(y1,y2))) =
         measure_integral
           (prod_measure
              (measure_scale (&2) (lebesgue_measure:complex measure_space))
              (measure_scale (&2) (lebesgue_measure:complex measure_space)))
           h`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC
   `m2 = measure_scale (&2) (lebesgue_measure:complex measure_space)` THEN
  STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [ALL_TAC;
    DISCH_THEN(MP_TAC o MATCH_MP PROD_FUBINI_VECTOR) THEN SIMP_TAC[]] THEN
  SUBGOAL_THEN
   `sigma_finite_measure (m2:complex measure_space) /\
    measure_carrier m2 = (:complex) /\
    (!u:complex->bool. open u ==> u IN measure_sets m2)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "m2" THEN
    SIMP_TAC[WARC_SIGMA_FINITE_SCALE; LEBESGUE_MEASURE_SIGMA_FINITE;
             MEASURE_SCALE_COMPONENTS; REAL_ARITH `&0 < &2`;
             LEBESGUE_MEASURE_CARRIER; LEBESGUE_MEASURE_SETS;
             LEBESGUE_MEASURABLE_OPEN];
    ALL_TAC] THEN
  MATCH_MP_TAC WARC_PROD_INTEGRABLE_TONELLI THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC WARC_PROD_MEASURABLE_CONTINUOUS THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC MEASURE_AE_TRIVIAL THEN X_GEN_TAC `y1:complex` THEN
    DISCH_TAC THEN REWRITE_TAC[] THEN
    ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_LMUL];
    ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_LMUL] THEN
    ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN
    ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_LMUL; ETA_AX]]);;

(* ------------------------------------------------------------------------- *)
(* General lemmas: the Gaussian integral over C with a complex linear        *)
(* term, for twice the Lebesgue measure: the integral of                     *)
(* exp(-2 pi a |z|^2 + 2 pi (c1 z + c2 cnj z)) is (1/a) exp(2 pi c1 c2 / a). *)
(* ------------------------------------------------------------------------- *)

let WARC_GAUSS_INTEGRAL = prove
 (`!a c1 c2.
     &0 < a
     ==> measure_integral
           (measure_scale (&2) (lebesgue_measure:complex measure_space))
           (\z. cexp(--Cx(&2 * pi * a * norm z pow 2) +
                     Cx(&2 * pi) * (c1 * z + c2 * cnj z))) =
         Cx(inv a) * cexp(Cx(&2 * pi) * c1 * c2 * Cx(inv a))`,
  REPEAT STRIP_TAC THEN
  SIMP_TAC[WARC_MEASURE_INTEGRAL_SCALE; REAL_ARITH `&0 < &2`] THEN
  MP_TAC(SPECL [`a:real`; `c1:complex`; `c2:complex`; `Cx(&0)`]
    COMPLEX_FOURIER_GAUSS_SPAN) THEN
  ASM_REWRITE_TAC[complex_fourier; tate_fourier; COMPLEX_RING_CLAUSES;
                  COMPLEX_MUL_RZERO; arch_psi_complex; CNJ_CX;
                  COMPLEX_ADD_LID; COMPLEX_NEG_0; CEXP_0; COMPLEX_MUL_RID;
                  COMPLEX_SUB_RZERO] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[COMPLEX_CMUL; COMPLEX_MUL_ASSOC; GSYM CX_MUL] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  UNDISCH_TAC `&0 < a` THEN CONV_TAC REAL_FIELD);;

let WARC_GAUSS_INTEGRAL_POLY = prove
 (`!a k p c1 c2.
     &0 < a
     ==> measure_integral
           (measure_scale (&2) (lebesgue_measure:complex measure_space))
           (\z. k * cexp(Cx(&2 * pi) *
                         (p + c1 * z + c2 * cnj z - Cx a * z * cnj z))) =
         k * Cx(inv a) * cexp(Cx(&2 * pi) * (p + c1 * c2 * Cx(inv a)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\z. k * cexp(Cx(&2 * pi) *
                  (p + c1 * z + c2 * cnj z - Cx a * z * cnj z))) =
    (\z. (k * cexp(Cx(&2 * pi) * p)) *
         cexp(--Cx(&2 * pi * a * norm z pow 2) +
              Cx(&2 * pi) * (c1 * z + c2 * cnj z)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `z:complex` THEN
    REWRITE_TAC[GSYM COMPLEX_MUL_ASSOC; GSYM CEXP_ADD] THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[CX_MUL; WARC_CX_NORM_POW_2] THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  ASM_SIMP_TAC[MEASURE_INTEGRAL_COMPLEX_LMUL_ALL; WARC_GAUSS_INTEGRAL] THEN
  REWRITE_TAC[COMPLEX_ADD_LDISTRIB; CEXP_ADD] THEN CONV_TAC COMPLEX_RING);;

let WARC_GAUSS_REAL_INTEGRABLE = prove
 (`!a. &0 < a
       ==> measure_real_integrable
             (measure_scale (&2) (lebesgue_measure:complex measure_space))
             (\z. exp(--(a * norm z pow 2)))`,
  REPEAT STRIP_TAC THEN
  SIMP_TAC[WARC_MEASURE_REAL_INTEGRABLE_SCALE; REAL_ARITH `&0 < &2`] THEN
  REWRITE_TAC[MEASURE_REAL_INTEGRABLE_LEBESGUE; o_DEF] THEN
  MATCH_MP_TAC NONNEGATIVE_ABSOLUTELY_INTEGRABLE THEN
  REWRITE_TAC[DIMINDEX_1; IN_UNIV;
              ARITH_RULE `1 <= i /\ i <= 1 <=> i = 1`] THEN
  REWRITE_TAC[FORALL_UNWIND_THM2; GSYM drop; LIFT_DROP; REAL_EXP_POS_LE] THEN
  MP_TAC(SPEC `a:real` COMPLEX_GAUSSIAN_INTEGRABLE) THEN
  ASM_REWRITE_TAC[REAL_MUL_LNEG]);;

(* ------------------------------------------------------------------------- *)
(* General lemmas: a criterion for mixed_shape_schwartz (a class of          *)
(* functions that contains g, is closed under directional derivatives and    *)
(* has the decay bounds; the local lemma msi_closure of                      *)
(* FLT/adelicinversion.ml), and the point of a line at parameter 0.          *)
(* ------------------------------------------------------------------------- *)

let WARC_SCHWARTZ_CLOSURE = prove
 (`!(rpl:J->bool) (cpl:J->bool) (g:(J->real)#(J->complex)->complex) s.
       g IN s /\
       (!f e. f IN s
              ==> ?f'. f' IN s /\
                       !x. x IN ring_carrier(mixed_shape_ring rpl cpl)
                           ==> ((\t. f (RESTRICTION rpl
                                          (\v. FST x v + drop t * FST e v),
                                        RESTRICTION cpl
                                          (\v. SND x v +
                                               Cx(drop t) * SND e v)))
                                has_vector_derivative f' x) (at (vec 0))) /\
       (!f n v. f IN s
                ==> ?b. !x. x IN ring_carrier(mixed_shape_ring rpl cpl)
                            ==> (v IN rpl
                                 ==> abs(FST x v) pow n * norm(f x) <= b) /\
                                (v IN cpl
                                 ==> norm(SND x v) pow n * norm(f x) <= b))
       ==> mixed_shape_schwartz rpl cpl g`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 MP_TAC
    ASSUME_TAC)) THEN
  REWRITE_TAC[RIGHT_IMP_EXISTS_THM; SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_TAC
   `drv:((J->real)#(J->complex)->complex)->
        (J->real)#(J->complex)->
        (J->real)#(J->complex)->complex`) THEN
  REWRITE_TAC[mixed_shape_schwartz] THEN
  MP_TAC(prove_recursive_functions_exist list_RECURSION
   `(d:((J->real)#(J->complex))list->
       (J->real)#(J->complex)->complex) [] = g /\
    (!e l. d (CONS e l) = drv (d l) e)`) THEN
  DISCH_THEN(X_CHOOSE_THEN
   `d:((J->real)#(J->complex))list->
      (J->real)#(J->complex)->complex` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC
   `d:((J->real)#(J->complex))list->
      (J->real)#(J->complex)->complex` THEN
  SUBGOAL_THEN
   `!l. (d:((J->real)#(J->complex))list->
          (J->real)#(J->complex)->complex) l IN s`
  ASSUME_TAC THENL [LIST_INDUCT_TAC THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN ASM_MESON_TAC[]);;

let WARC_MIXED_LINE_0 = prove
 (`!(rpl:J->bool) (cpl:J->bool) x e.
     x IN ring_carrier(mixed_shape_ring rpl cpl)
     ==> (RESTRICTION rpl (\v. FST x v + drop(vec 0) * FST e v),
          RESTRICTION cpl (\v. SND x v + Cx(drop(vec 0)) * SND e v)) = x`,
  REWRITE_TAC[FORALL_PAIR_THM; mixed_shape_ring; PROD_RING; PRODUCT_RING;
              IN_CROSS; IN_CARTESIAN_PRODUCT; FST; SND; PAIR_EQ;
              RESTRICTION_UNIQUE; DROP_VEC; REAL_MUL_LZERO;
              COMPLEX_MUL_LZERO; REAL_ADD_RID; COMPLEX_ADD_RID] THEN
  SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The action of the pairs on the parameters: the three generators, the      *)
(* group action (WEIL_ARCH_ACT) and continuity (WEIL_ARCH_ACT_CONTINUOUS).   *)
(* ------------------------------------------------------------------------- *)

let WARC_ACT_N = prove
 (`!b0 b al be.
     weil_arch_act (ring_mat2 (Cx(&1)) b0 (Cx(&0)) (Cx(&1)),
                    (Cx(&1),Cx(&1))) (b,al,be) =
     (b + b0,al,be)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[weil_arch_act; RING_MAT2_COMPONENT; FST; SND; PAIR_EQ] THEN
  REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_ADD_LID; COMPLEX_MUL_LID; CNJ_CX;
              COMPLEX_NORM_CX; REAL_ABS_NUM; COMPLEX_MUL_RID] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN
  REWRITE_TAC[REAL_MUL_LZERO; REAL_ADD_RID; REAL_DIV_1; COMPLEX_DIV_1;
              REAL_MUL_RID; COMPLEX_ADD_RID]);;

let WARC_ACT_TORUS = prove
 (`!t1 t2 b al be.
     weil_arch_act (ring_mat2 (t1 * t2) (Cx(&0)) (Cx(&0)) (Cx(&1)),
                    (t1,t2)) (b,al,be) =
     ((t1 * t2) * b,al * norm t1 pow 2,be * norm t2 pow 2)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[weil_arch_act; RING_MAT2_COMPONENT; FST; SND; PAIR_EQ] THEN
  REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_ADD_LID; COMPLEX_MUL_LID; CNJ_CX;
              COMPLEX_NORM_CX; REAL_ABS_NUM; COMPLEX_MUL_RID;
              COMPLEX_ADD_RID] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN
  REWRITE_TAC[REAL_MUL_LZERO; REAL_ADD_RID; REAL_DIV_1; COMPLEX_DIV_1;
              REAL_MUL_RID; COMPLEX_ADD_RID; COMPLEX_MUL_RZERO]);;

let WARC_ACT_W = prove
 (`!b al be.
     weil_arch_act (ring_mat2 (Cx(&0)) (Cx(&1)) (--Cx(&1)) (Cx(&0)),
                    (Cx(&1),Cx(&1))) (b,al,be) =
     (--cnj b / Cx(norm b pow 2 + al * be),
      al / (norm b pow 2 + al * be),
      be / (norm b pow 2 + al * be))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[weil_arch_act; RING_MAT2_COMPONENT; FST; SND; PAIR_EQ] THEN
  REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_ADD_LID; COMPLEX_ADD_RID;
              COMPLEX_MUL_LID; COMPLEX_MUL_LNEG; CNJ_CX; CNJ_NEG;
              COMPLEX_NORM_CX; NORM_NEG; REAL_ABS_NUM] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN
  REWRITE_TAC[REAL_MUL_LID; real_div]);;

(* One step of the composition: the denominator and the numerator of the     *)
(* action of [a b0; c d] on the image of (b,al,be) under the pair            *)
(* ([a' b0'; c' d'],t').                                                     *)

let WARC_ACT_STEP = prove
 (`!(a:complex) b0 c d a' b0' c' d' t1' t2' b al be.
     a' * d' - b0' * c' = t1' * t2' /\
     &0 < norm(c' * b + d') pow 2 + norm c' pow 2 * al * be
     ==> norm(c * ((a' * b + b0') * cnj(c' * b + d') +
                   a' * cnj c' * Cx(al * be)) /
              Cx(norm(c' * b + d') pow 2 + norm c' pow 2 * al * be) + d)
         pow 2 +
         norm c pow 2 *
         (al * norm t1' pow 2 /
          (norm(c' * b + d') pow 2 + norm c' pow 2 * al * be)) *
         (be * norm t2' pow 2 /
          (norm(c' * b + d') pow 2 + norm c' pow 2 * al * be)) =
         (norm((c * a' + d * c') * b + (c * b0' + d * d')) pow 2 +
          norm(c * a' + d * c') pow 2 * al * be) /
         (norm(c' * b + d') pow 2 + norm c' pow 2 * al * be) /\
         (a * ((a' * b + b0') * cnj(c' * b + d') +
               a' * cnj c' * Cx(al * be)) /
          Cx(norm(c' * b + d') pow 2 + norm c' pow 2 * al * be) + b0) *
         cnj(c * ((a' * b + b0') * cnj(c' * b + d') +
                  a' * cnj c' * Cx(al * be)) /
             Cx(norm(c' * b + d') pow 2 + norm c' pow 2 * al * be) + d) +
         a * cnj c *
         Cx((al * norm t1' pow 2 /
             (norm(c' * b + d') pow 2 + norm c' pow 2 * al * be)) *
            (be * norm t2' pow 2 /
             (norm(c' * b + d') pow 2 + norm c' pow 2 * al * be))) =
         (((a * a' + b0 * c') * b + (a * b0' + b0 * d')) *
          cnj((c * a' + d * c') * b + (c * b0' + d * d')) +
          (a * a' + b0 * c') * cnj(c * a' + d * c') * Cx(al * be)) /
         Cx(norm(c' * b + d') pow 2 + norm c' pow 2 * al * be)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC
   `den = norm(c' * b + d':complex) pow 2 + norm(c':complex) pow 2 *
          al * be` THEN
  ABBREV_TAC
   `np = (a' * b + b0') * cnj(c' * b + d') + a' * cnj c' * Cx(al * be)` THEN
  MP_TAC(ISPECL
   [`a:complex`; `b0:complex`; `c:complex`; `d:complex`;
    `a':complex`; `b0':complex`; `c':complex`; `d':complex`;
    `b:complex`; `Cx(al * be)`; `np:complex`; `Cx den`]
   WARC_ACT_COCYCLE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[CNJ_CX; CX_INJ] THEN CONJ_TAC THENL
     [EXPAND_TAC "den" THEN
      REWRITE_TAC[CX_ADD; CX_MUL; WARC_CX_NORM_POW_2;
                  GSYM COMPLEX_MUL_ASSOC];
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[CNJ_MUL] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC MP_TAC) THEN
  REWRITE_TAC[GSYM CX_INJ; CX_ADD; CX_MUL; CX_DIV; WARC_CX_NORM_POW_2] THEN
  CONV_TAC COMPLEX_FIELD);;

let WEIL_ARCH_ACT = prove
 (`!(g:complex^2^2) g' t t' b al be.
   ~(FST t = Cx(&0)) /\ ~(SND t = Cx(&0)) /\
   ring_matrix_det complex_ring g = FST t * SND t /\
   ~(FST t' = Cx(&0)) /\ ~(SND t' = Cx(&0)) /\
   ring_matrix_det complex_ring g' = FST t' * SND t' /\ &0 < al /\ &0 < be
   ==> weil_arch_act (ring_matrix_mul complex_ring g g',
                      (FST t * FST t',SND t * SND t')) (b,al,be) =
       weil_arch_act (g,t) (weil_arch_act (g',t') (b,al,be)) /\
       &0 < FST(SND(weil_arch_act (g,t) (b,al,be))) /\
       &0 < SND(SND(weil_arch_act (g,t) (b,al,be))) /\
       weil_arch_act (ring_matrix_1 complex_ring,(Cx(&1),Cx(&1))) (b,al,be) =
       (b,al,be)`,
  REWRITE_TAC[FORALL_RING_MAT2; FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`a:complex`; `b0:complex`; `c:complex`; `d:complex`;
    `a':complex`; `b0':complex`; `c':complex`; `d':complex`;
    `t1:complex`; `t2:complex`; `t1':complex`; `t2':complex`;
    `b:complex`; `al:real`; `be:real`] THEN
  SIMP_TAC[RING_MATRIX_DET_MAT2; RING_MATRIX_MUL_MAT2; RING_MATRIX_1_MAT2;
           COMPLEX_RING_CLAUSES; IN_UNIV; ring_sub; GSYM complex_sub] THEN
  REWRITE_TAC[FST; SND; WARC_ACT_N; COMPLEX_ADD_RID] THEN STRIP_TAC THEN
  REWRITE_TAC[weil_arch_act; RING_MAT2_COMPONENT; FST; SND] THEN
  SUBGOAL_THEN
   `&0 < norm(c' * b + d':complex) pow 2 +
         norm(c':complex) pow 2 * al * be /\
    &0 < norm(c * b + d:complex) pow 2 + norm(c:complex) pow 2 * al * be /\
    &0 < norm((c * a' + d * c') * b + (c * b0' + d * d'):complex) pow 2 +
         norm(c * a' + d * c':complex) pow 2 * al * be`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC WARC_DENOM_POS THENL
     [MAP_EVERY EXISTS_TAC [`a':complex`; `b0':complex`];
      MAP_EVERY EXISTS_TAC [`a:complex`; `b0:complex`];
      MAP_EVERY EXISTS_TAC
       [`a * a' + b0 * c':complex`; `a * b0' + b0 * d':complex`] THEN
      REWRITE_TAC[COMPLEX_RING
       `((a:complex) * a' + b0 * c') * (c * b0' + d * d') -
        (a * b0' + b0 * d') * (c * a' + d * c') =
        (a * d - b0 * c) * (a' * d' - b0' * c')`]] THEN
    ASM_REWRITE_TAC[COMPLEX_ENTIRE];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(SPECL
     [`a:complex`; `b0:complex`; `c:complex`; `d:complex`;
      `a':complex`; `b0':complex`; `c':complex`; `d':complex`;
      `t1':complex`; `t2':complex`; `b:complex`; `al:real`; `be:real`]
     WARC_ACT_STEP) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC SUBST1_TAC) THEN
    REWRITE_TAC[PAIR_EQ; CX_DIV; COMPLEX_NORM_MUL; REAL_POW_MUL] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC(COMPLEX_FIELD
       `~(p = Cx(&0)) /\ ~(q = Cx(&0)) ==> n / q = (n / p) / (q / p)`) THEN
      ASM_SIMP_TAC[CX_INJ; REAL_LT_IMP_NZ];
      MATCH_MP_TAC(REAL_FIELD
       `&0 < p /\ &0 < q
        ==> al * (x * y) / q = (al * y / p) * x / (q / p)`) THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC(REAL_FIELD
       `&0 < p /\ &0 < q
        ==> al * (x * y) / q = (al * y / p) * x / (q / p)`) THEN
      ASM_REWRITE_TAC[]];
    CONJ_TAC THEN MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LT_DIV THEN
    ASM_SIMP_TAC[REAL_POW_LT; COMPLEX_NORM_NZ]]);;

(* Continuity of maps into the complex and real numbers built from           *)
(* continuous maps by the field operations, cnj, cexp, Cx, sqrt, norm.       *)

let WARC_CONT_TAC =
  REPEAT(FIRST
   [FIRST_ASSUM MATCH_ACCEPT_TAC;
    MATCH_ACCEPT_TAC CONTINUOUS_MAP_REAL_CONST;
    MATCH_ACCEPT_TAC CONTINUOUS_MAP_VECTOR_CONST;
    MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL THEN CONJ_TAC;
    MATCH_MP_TAC CONTINUOUS_MAP_VECTOR_ADD THEN CONJ_TAC;
    MATCH_MP_TAC CONTINUOUS_MAP_VECTOR_SUB THEN CONJ_TAC;
    MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_NEG_EUCLIDEAN;
    MATCH_MP_TAC CONTINUOUS_MAP_CNJ;
    MATCH_MP_TAC CONTINUOUS_MAP_CEXP;
    MATCH_MP_TAC CONTINUOUS_MAP_CX;
    MATCH_MP_TAC CONTINUOUS_MAP_SQRT;
    MATCH_MP_TAC CONTINUOUS_MAP_REAL_MUL THEN CONJ_TAC;
    MATCH_MP_TAC CONTINUOUS_MAP_REAL_ADD THEN CONJ_TAC;
    MATCH_MP_TAC CONTINUOUS_MAP_REAL_POW;
    MATCH_MP_TAC CONTINUOUS_MAP_NORM]);;

let WEIL_ARCH_ACT_CONTINUOUS = prove
 (`!(top:X topology) ga gb gc gd t1 t2 pb pal pbe.
   continuous_map (top,(euclidean:complex topology)) ga /\
   continuous_map (top,(euclidean:complex topology)) gb /\
   continuous_map (top,(euclidean:complex topology)) gc /\
   continuous_map (top,(euclidean:complex topology)) gd /\
   continuous_map (top,(euclidean:complex topology)) t1 /\
   continuous_map (top,(euclidean:complex topology)) t2 /\
   continuous_map (top,(euclidean:complex topology)) pb /\
   continuous_map (top,euclideanreal) pal /\
   continuous_map (top,euclideanreal) pbe /\
   (!x. x IN topspace top
        ==> ~(t1 x = Cx(&0)) /\ ~(t2 x = Cx(&0)) /\
            ga x * gd x - gb x * gc x = t1 x * t2 x /\
            &0 < pal x /\ &0 < pbe x)
   ==> continuous_map (top,(euclidean:complex topology))
         (\x. FST(weil_arch_act
                    (ring_mat2 (ga x) (gb x) (gc x) (gd x),(t1 x,t2 x))
                    (pb x,pal x,pbe x))) /\
       continuous_map (top,euclideanreal)
         (\x. FST(SND(weil_arch_act
                    (ring_mat2 (ga x) (gb x) (gc x) (gd x),(t1 x,t2 x))
                    (pb x,pal x,pbe x)))) /\
       continuous_map (top,euclideanreal)
         (\x. SND(SND(weil_arch_act
                    (ring_mat2 (ga x) (gb x) (gc x) (gd x),(t1 x,t2 x))
                    (pb x,pal x,pbe x))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[weil_arch_act; RING_MAT2_COMPONENT; FST; SND] THEN
  SUBGOAL_THEN
   `continuous_map (top,euclideanreal)
      (\x:X. norm(gc x * pb x + gd x:complex) pow 2 +
             norm(gc x:complex) pow 2 * pal x * pbe x) /\
    (!x:X. x IN topspace top
           ==> &0 < norm(gc x * pb x + gd x:complex) pow 2 +
                    norm(gc x:complex) pow 2 * pal x * pbe x)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [WARC_CONT_TAC; ALL_TAC] THEN
    X_GEN_TAC `x:X` THEN DISCH_TAC THEN MATCH_MP_TAC WARC_DENOM_POS THEN
    MAP_EVERY EXISTS_TAC [`(ga:X->complex) x`; `(gb:X->complex) x`] THEN
    ASM_SIMP_TAC[COMPLEX_ENTIRE];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_DIV THEN REPEAT CONJ_TAC THENL
     [WARC_CONT_TAC; WARC_CONT_TAC;
      ASM_SIMP_TAC[CX_INJ; REAL_LT_IMP_NZ]];
    MATCH_MP_TAC CONTINUOUS_MAP_REAL_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_REAL_DIV THEN
    ASM_SIMP_TAC[REAL_LT_IMP_NZ] THEN WARC_CONT_TAC;
    MATCH_MP_TAC CONTINUOUS_MAP_REAL_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_REAL_DIV THEN
    ASM_SIMP_TAC[REAL_LT_IMP_NZ] THEN WARC_CONT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The additive character and the Gaussian family: absolute value            *)
(* (WEIL_ARCH_BOUND), continuity (WEIL_ARCH_GAUSS_CONTINUOUS), and the       *)
(* parameters are determined by the function (WEIL_ARCH_GAUSS_INJECTIVE).    *)
(* ------------------------------------------------------------------------- *)

let WARC_PSI_NORM = prove
 (`!s z. norm(weil_arch_psi s z) = &1`,
  REWRITE_TAC[weil_arch_psi; NORM_CEXP; COMPLEX_ADD_CNJ; RE_MUL_CX;
              RE_MUL_II; IM_CX; REAL_NEG_0; REAL_MUL_RZERO; REAL_EXP_0]);;

let WARC_PSI_ADD = prove
 (`!s z w. weil_arch_psi s (z + w) = weil_arch_psi s z * weil_arch_psi s w`,
  REWRITE_TAC[weil_arch_psi; GSYM CEXP_ADD; CNJ_ADD] THEN
  REPEAT GEN_TAC THEN AP_TERM_TAC THEN CONV_TAC COMPLEX_RING);;

let WARC_PSI_EXP = prove
 (`!s z. weil_arch_psi s z =
         cexp(Cx(&2 * pi) * (Cx s * ii * z + Cx s * ii * cnj z))`,
  REWRITE_TAC[weil_arch_psi; CX_MUL] THEN REPEAT GEN_TAC THEN
  AP_TERM_TAC THEN CONV_TAC COMPLEX_RING);;

let WEIL_ARCH_BOUND = prove
 (`!s b al be y.
   &0 < al /\ &0 < be
   ==> norm(weil_arch_gauss s (b,al,be) y) =
       sqrt(al * be) *
       exp(--(&2 * pi * (al * norm(FST y) pow 2 + be * norm(SND y) pow 2)))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[weil_arch_gauss; COMPLEX_NORM_MUL; WARC_PSI_NORM; NORM_CEXP;
              RE_NEG; RE_CX; COMPLEX_NORM_CX; REAL_MUL_LID] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[REAL_ABS_REFL] THEN
  MATCH_MP_TAC SQRT_POS_LE THEN MATCH_MP_TAC REAL_LE_MUL THEN
  ASM_REAL_ARITH_TAC);;

let WEIL_ARCH_GAUSS_CONTINUOUS = prove
 (`!(top:X topology) s pb pal pbe y1 y2.
   continuous_map (top,(euclidean:complex topology)) pb /\
   continuous_map (top,euclideanreal) pal /\
   continuous_map (top,euclideanreal) pbe /\
   continuous_map (top,(euclidean:complex topology)) y1 /\
   continuous_map (top,(euclidean:complex topology)) y2 /\
   (!x. x IN topspace top ==> &0 < pal x /\ &0 < pbe x)
   ==> continuous_map (top,(euclidean:complex topology))
         (\x. weil_arch_gauss s (pb x,pal x,pbe x) (y1 x,y2 x))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[weil_arch_gauss; weil_arch_psi; FST; SND] THEN
  WARC_CONT_TAC);;

(* ------------------------------------------------------------------------- *)
(* The operators on the family (WEIL_ARCH_FAMILY): n and the torus by        *)
(* rewriting; the Fourier transform by Fubini and twice the Gaussian         *)
(* integral.                                                                 *)
(* ------------------------------------------------------------------------- *)

let WARC_FAMILY_N = prove
 (`!s b al be b0.
     weil_arch_n s b0 (weil_arch_gauss s (b,al,be)) =
     weil_arch_gauss s (b + b0,al,be)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM] THEN
  REWRITE_TAC[weil_arch_n; weil_arch_gauss; FST; SND; COMPLEX_ADD_RDISTRIB;
              WARC_PSI_ADD] THEN
  REPEAT GEN_TAC THEN CONV_TAC COMPLEX_RING);;

let WARC_FAMILY_TORUS = prove
 (`!s b al be t1 t2.
     weil_arch_torus (t1,t2) (weil_arch_gauss s (b,al,be)) =
     weil_arch_gauss s
       ((t1 * t2) * b,al * norm t1 pow 2,be * norm t2 pow 2)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`y1:complex`; `y2:complex`] THEN
  REWRITE_TAC[weil_arch_torus; weil_arch_gauss; FST; SND] THEN
  SUBGOAL_THEN
   `sqrt((al * norm(t1:complex) pow 2) * be * norm(t2:complex) pow 2) =
    (norm t1 * norm t2) * sqrt(al * be)`
  SUBST1_TAC THENL
   [REWRITE_TAC[REAL_ARITH
     `(al * a pow 2) * be * b pow 2 = (a * b) pow 2 * al * be`] THEN
    REWRITE_TAC[SQRT_MUL; POW_2_SQRT_ABS] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[REAL_ABS_REFL] THEN
    SIMP_TAC[REAL_LE_MUL; NORM_POS_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `b * (t1 * y1) * t2 * y2 = ((t1 * t2) * b) * y1 * y2:complex`
  SUBST1_TAC THENL [CONV_TAC COMPLEX_RING; ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_NORM_MUL; REAL_POW_MUL; REAL_MUL_ASSOC; CX_MUL] THEN
  REWRITE_TAC[GSYM COMPLEX_MUL_ASSOC]);;

(* The kernel of the transform as one exponential, and the inner             *)
(* integral over the second variable.                                        *)

let WARC_KERNEL_EXP = prove
 (`!s b al be x1 x2 y1 y2.
     weil_arch_gauss s (b,al,be) (y1,y2) *
     weil_arch_psi s (x1 * y2 + x2 * y1) =
     Cx(sqrt(al * be)) *
     cexp(Cx(&2 * pi) *
          ((Cx s * ii * (x2 * y1 + cnj x2 * cnj y1) - Cx al * y1 * cnj y1) +
           (Cx s * ii * (b * y1 + x1)) * y2 +
           (Cx s * ii * (cnj b * cnj y1 + cnj x1)) * cnj y2 -
           Cx be * y2 * cnj y2))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[weil_arch_gauss; FST; SND; WARC_PSI_EXP;
              GSYM COMPLEX_MUL_ASSOC; GSYM CEXP_ADD] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[CX_ADD; CX_MUL; WARC_CX_NORM_POW_2; CNJ_ADD; CNJ_MUL] THEN
  CONV_TAC COMPLEX_RING);;

let WARC_W_INNER = prove
 (`!s b al be x1 x2 y1.
     (s = &1 \/ s = -- &1) /\ &0 < be
     ==> measure_integral
           (measure_scale (&2) (lebesgue_measure:complex measure_space))
           (\y2. weil_arch_gauss s (b,al,be) (y1,y2) *
                 weil_arch_psi s (x1 * y2 + x2 * y1)) =
         (Cx(sqrt(al * be)) * Cx(inv be)) *
         cexp(Cx(&2 * pi) *
              (--(x1 * cnj x1 * Cx(inv be)) +
               (Cx s * ii * x2 - b * cnj x1 * Cx(inv be)) * y1 +
               (Cx s * ii * cnj x2 - cnj b * x1 * Cx(inv be)) * cnj y1 -
               Cx(al + norm b pow 2 * inv be) * y1 * cnj y1))`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN
  ASM_SIMP_TAC[WARC_KERNEL_EXP; WARC_GAUSS_INTEGRAL_POLY] THEN
  REWRITE_TAC[GSYM COMPLEX_MUL_ASSOC] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[CX_ADD; CX_MUL; WARC_CX_NORM_POW_2] THEN
  SUBGOAL_THEN `Cx s * Cx s = Cx(&1)` MP_TAC THENL
   [FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC) THEN
    REWRITE_TAC[GSYM CX_MUL] THEN CONV_TAC REAL_RAT_REDUCE_CONV;
    CONV_TAC COMPLEX_RING]);;

let WARC_FAMILY_W = prove
 (`!s b al be.
     (s = &1 \/ s = -- &1) /\ &0 < al /\ &0 < be
     ==> weil_arch_w s (weil_arch_gauss s (b,al,be)) =
         weil_arch_gauss s
           (--cnj b / Cx(norm b pow 2 + al * be),
            al / (norm b pow 2 + al * be),
            be / (norm b pow 2 + al * be))`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`x1:complex`; `x2:complex`] THEN
  REWRITE_TAC[weil_arch_w; FST; SND] THEN
  MP_TAC(ISPECL
   [`\y:complex#complex.
       weil_arch_gauss s (b,al,be) y *
       weil_arch_psi s (x1 * SND y + x2 * FST y)`;
    `\y1:complex. sqrt(al * be) * exp(--((&2 * pi * al) * norm y1 pow 2))`;
    `\y2:complex. exp(--((&2 * pi * be) * norm y2 pow 2))`]
   WARC_FUBINI_SCALED_LEBESGUE) THEN
  REWRITE_TAC[FST; SND] THEN ANTS_TAC THENL
   [SUBGOAL_THEN `&0 < &2 * pi * al /\ &0 < &2 * pi * be` STRIP_ASSUME_TAC
    THENL
     [ASM_SIMP_TAC[REAL_LT_MUL; PI_POS; REAL_ARITH `&0 < &2`]; ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [SUBGOAL_THEN
       `continuous_map (prod_topology euclidean euclidean,euclidean)
          (FST:complex#complex->complex) /\
        continuous_map (prod_topology euclidean euclidean,euclidean)
          (SND:complex#complex->complex)`
      STRIP_ASSUME_TAC THENL
       [REWRITE_TAC[CONTINUOUS_MAP_FST; CONTINUOUS_MAP_SND]; ALL_TAC] THEN
      REWRITE_TAC[weil_arch_gauss; weil_arch_psi] THEN WARC_CONT_TAC;
      ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_LMUL; WARC_GAUSS_REAL_INTEGRABLE];
      ASM_SIMP_TAC[WARC_GAUSS_REAL_INTEGRABLE];
      REPEAT GEN_TAC THEN
      ASM_SIMP_TAC[COMPLEX_NORM_MUL; WARC_PSI_NORM; WEIL_ARCH_BOUND; FST;
                   SND; REAL_MUL_RID] THEN
      REWRITE_TAC[GSYM REAL_MUL_ASSOC; GSYM REAL_EXP_ADD] THEN
      AP_TERM_TAC THEN AP_TERM_TAC THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
  ASM_SIMP_TAC[WARC_W_INNER] THEN
  ABBREV_TAC `den = norm(b:complex) pow 2 + al * be` THEN
  SUBGOAL_THEN `&0 < den` ASSUME_TAC THENL
   [EXPAND_TAC "den" THEN
    MATCH_MP_TAC(REAL_ARITH `&0 <= x /\ &0 < y ==> &0 < x + y`) THEN
    ASM_SIMP_TAC[REAL_LE_POW_2; REAL_LT_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 < al + norm(b:complex) pow 2 * inv be /\
    inv(al + norm(b:complex) pow 2 * inv be) = be * inv den`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `al + norm(b:complex) pow 2 * inv be = den / be`
    SUBST1_TAC THENL
     [EXPAND_TAC "den" THEN UNDISCH_TAC `&0 < be` THEN
      CONV_TAC REAL_FIELD;
      ASM_SIMP_TAC[REAL_LT_DIV; REAL_INV_DIV] THEN REWRITE_TAC[real_div]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[WARC_GAUSS_INTEGRAL_POLY] THEN
  REWRITE_TAC[weil_arch_gauss; FST; SND; WARC_PSI_EXP; GSYM CEXP_ADD] THEN
  REWRITE_TAC[COMPLEX_MUL_ASSOC] THEN
  MATCH_MP_TAC(MESON[]
   `k1 = k2 /\ e1 = e2 ==> k1 * cexp e1 = k2 * cexp e2`) THEN
  CONJ_TAC THENL
   [REWRITE_TAC[GSYM CX_MUL; CX_INJ] THEN
    SUBGOAL_THEN
     `sqrt(al / den * be / den) = sqrt(al * be) * inv den`
    SUBST1_TAC THENL
     [REWRITE_TAC[REAL_ARITH
       `al / den * be / den = (al * be) * inv den pow 2`] THEN
      REWRITE_TAC[SQRT_MUL; POW_2_SQRT_ABS] THEN
      AP_TERM_TAC THEN REWRITE_TAC[REAL_ABS_REFL; REAL_LE_INV_EQ] THEN
      ASM_REAL_ARITH_TAC;
      UNDISCH_TAC `&0 < be` THEN CONV_TAC REAL_FIELD];
    ALL_TAC] THEN
  REWRITE_TAC[CX_ADD; CX_MUL; CX_DIV; CX_INV; WARC_CX_NORM_POW_2;
              CNJ_MUL; CNJ_DIV; CNJ_NEG; CNJ_CNJ; CNJ_CX; complex_div] THEN
  SUBGOAL_THEN
   `inv(Cx be) * Cx be = Cx(&1) /\
    inv(Cx den) * (b * cnj b + Cx al * Cx be) = Cx(&1) /\
    Cx s * Cx s = Cx(&1)`
  MP_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REWRITE_TAC[GSYM CX_INV; GSYM CX_MUL; CX_INJ] THEN
      UNDISCH_TAC `&0 < be` THEN CONV_TAC REAL_FIELD;
      REWRITE_TAC[GSYM CX_INV; GSYM WARC_CX_NORM_POW_2; GSYM CX_MUL;
                  GSYM CX_ADD; CX_INJ] THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `&0 < den` THEN CONV_TAC REAL_FIELD;
      FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC) THEN
      REWRITE_TAC[GSYM CX_MUL] THEN CONV_TAC REAL_RAT_REDUCE_CONV];
    CONV_TAC COMPLEX_RING]);;

let WEIL_ARCH_FAMILY = prove
 (`!s b al be b0 t.
   (s = &1 \/ s = -- &1) /\ &0 < al /\ &0 < be /\
   ~(FST t = Cx(&0)) /\ ~(SND t = Cx(&0))
   ==> weil_arch_n s b0 (weil_arch_gauss s (b,al,be)) =
       weil_arch_gauss s
         (weil_arch_act (ring_mat2 (Cx(&1)) b0 (Cx(&0)) (Cx(&1)),
                         (Cx(&1),Cx(&1))) (b,al,be)) /\
       weil_arch_torus t (weil_arch_gauss s (b,al,be)) =
       weil_arch_gauss s
         (weil_arch_act (ring_mat2 (FST t * SND t) (Cx(&0)) (Cx(&0)) (Cx(&1)),
                         t) (b,al,be)) /\
       weil_arch_w s (weil_arch_gauss s (b,al,be)) =
       weil_arch_gauss s
         (weil_arch_act (ring_mat2 (Cx(&0)) (Cx(&1)) (--Cx(&1)) (Cx(&0)),
                         (Cx(&1),Cx(&1))) (b,al,be))`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REWRITE_TAC[WARC_ACT_N; WARC_ACT_TORUS; WARC_ACT_W; WARC_FAMILY_N;
              WARC_FAMILY_TORUS] THEN
  MATCH_MP_TAC WARC_FAMILY_W THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A unitary matrix fixes the parameters of the Gaussian.                    *)
(* ------------------------------------------------------------------------- *)

let WEIL_ARCH_UNITARY = prove
 (`!(u:complex^2^2).
   ring_matrix_det complex_ring u = Cx(&1) /\
   (!x y. norm(x * u$1$1 + y * u$2$1) pow 2 +
          norm(x * u$1$2 + y * u$2$2) pow 2 =
          norm x pow 2 + norm y pow 2)
   ==> weil_arch_act (u,(Cx(&1),Cx(&1))) (Cx(&0),&1,&1) = (Cx(&0),&1,&1)`,
  GEN_TAC THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  REWRITE_TAC[weil_arch_act; FST; SND] THEN
  MAP_EVERY ABBREV_TAC
   [`a = (u:complex^2^2)$1$1`; `b0 = (u:complex^2^2)$1$2`;
    `c = (u:complex^2^2)$2$1`; `d = (u:complex^2^2)$2$2`] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `norm(c:complex) pow 2 + norm(d:complex) pow 2 = &1 /\
    b0 * cnj d + a * cnj c = Cx(&0)`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPECL [`Cx(&1)`; `ii`]) THEN
    FIRST_ASSUM(MP_TAC o SPECL [`Cx(&1)`; `Cx(&1)`]) THEN
    FIRST_ASSUM(MP_TAC o SPECL [`Cx(&1)`; `Cx(&0)`]) THEN
    FIRST_ASSUM(MP_TAC o SPECL [`Cx(&0)`; `Cx(&1)`]) THEN
    REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_MUL_LID; COMPLEX_ADD_LID;
                COMPLEX_ADD_RID; COMPLEX_NORM_CX; COMPLEX_NORM_II;
                REAL_ABS_NUM] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th] THEN MP_TAC th) THEN
    REWRITE_TAC[GSYM CX_INJ; CX_ADD; WARC_CX_NORM_POW_2; CNJ_ADD; CNJ_MUL;
                CNJ_II] THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `norm(c * Cx(&0) + d) pow 2 + norm(c:complex) pow 2 * &1 * &1 = &1`
  SUBST1_TAC THENL
   [REWRITE_TAC[COMPLEX_MUL_RZERO; COMPLEX_ADD_LID; REAL_MUL_RID] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[PAIR_EQ; COMPLEX_MUL_RZERO; COMPLEX_ADD_LID; COMPLEX_NORM_CX;
              REAL_ABS_NUM; COMPLEX_DIV_1; REAL_DIV_1; REAL_MUL_LID;
              COMPLEX_MUL_RID] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The Schwartz property of a Gaussian with a real quadratic phase on a      *)
(* finite product of copies of C (WEIL_ARCH_SCHWARTZ).                       *)
(* ------------------------------------------------------------------------- *)

(* The smallest class of functions that contains g and is closed under       *)
(* sums, constant multiples and multiplication by the complex coordinates    *)
(* in cpl and their conjugates.                                              *)

let WARC_COORD_CLASS = prove
 (`!(cpl:J->bool) (g:(J->real)#(J->complex)->complex).
     ?s. g IN s /\
         (!p q. p IN s /\ q IN s ==> (\x. p x + q x) IN s) /\
         (!a p. p IN s ==> (\x. a * p x) IN s) /\
         (!v p. v IN cpl /\ p IN s ==> (\x. SND x v * p x) IN s) /\
         (!v p. v IN cpl /\ p IN s ==> (\x. cnj(SND x v) * p x) IN s) /\
         (!u. g IN u /\
              (!p q. p IN u /\ q IN u ==> (\x. p x + q x) IN u) /\
              (!a p. p IN u ==> (\x. a * p x) IN u) /\
              (!v p. v IN cpl /\ p IN u ==> (\x. SND x v * p x) IN u) /\
              (!v p. v IN cpl /\ p IN u ==> (\x. cnj(SND x v) * p x) IN u)
              ==> s SUBSET u)`,
  REPEAT GEN_TAC THEN
  EXISTS_TAC
   `{h:(J->real)#(J->complex)->complex |
     !u. g IN u /\
         (!p q. p IN u /\ q IN u ==> (\x. p x + q x) IN u) /\
         (!a p. p IN u ==> (\x. a * p x) IN u) /\
         (!v p. v IN cpl /\ p IN u ==> (\x. SND x v * p x) IN u) /\
         (!v p. v IN cpl /\ p IN u ==> (\x. cnj(SND x v) * p x) IN u)
         ==> h IN u}` THEN
  REWRITE_TAC[IN_ELIM_THM; SUBSET] THEN REPEAT CONJ_TAC THENL
   [SIMP_TAC[];
    REPEAT STRIP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN CONJ_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[]]);;

(* The function on a line, as the exponential of a polynomial in the         *)
(* parameter, and its derivative at parameter 0.                             *)

let WARC_PHASE_GAUSS_LINE = prove
 (`!(cpl:J->bool) (c:J->J->complex) (c':J->J->complex) (al:J->real)
    (p:J->complex) (q:J->complex) (r:J->real) (t:real).
     (\x:(J->real)#(J->complex).
          cexp(ii * Cx(sum cpl (\v. sum cpl
                    (\w. Re(c v w * SND x v * SND x w) +
                         Re(c' v w * SND x v * cnj(SND x w)))))) *
          cexp(--Cx(sum cpl (\v. al v * norm(SND x v) pow 2))))
     (r,RESTRICTION cpl (\v. p v + Cx t * q v)) =
     cexp(ii * vsum cpl (\v. vsum cpl (\w.
            (c v w * (p v + Cx t * q v) * (p w + Cx t * q w) +
             cnj(c v w) * (cnj(p v) + Cx t * cnj(q v)) *
                          (cnj(p w) + Cx t * cnj(q w)) +
             c' v w * (p v + Cx t * q v) * (cnj(p w) + Cx t * cnj(q w)) +
             cnj(c' v w) * (cnj(p v) + Cx t * cnj(q v)) *
                           (p w + Cx t * q w)) / Cx(&2))) -
          vsum cpl (\v. Cx(al v) * (p v + Cx t * q v) *
                        (cnj(p v) + Cx t * cnj(q v))))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SND; GSYM CEXP_ADD] THEN AP_TERM_TAC THEN
  REWRITE_TAC[GSYM VSUM_CX] THEN
  MATCH_MP_TAC(COMPLEX_RING
   `a = a' /\ b = b' ==> ii * a + --b = ii * a' - b'`) THEN
  CONJ_TAC THEN MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `v:J` THEN
  DISCH_TAC THEN REWRITE_TAC[] THENL
   [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `w:J` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    ASM_REWRITE_TAC[RESTRICTION; CX_ADD; CX_RE_CNJ; CNJ_MUL; CNJ_ADD;
                    CNJ_CNJ; CNJ_CX] THEN
    CONV_TAC COMPLEX_FIELD;
    ASM_REWRITE_TAC[RESTRICTION; CX_MUL; WARC_CX_NORM_POW_2; CNJ_ADD;
                    CNJ_MUL; CNJ_CX]]);;

let WARC_PHASE_GAUSS_DERIV = prove
 (`!(cpl:J->bool) (c:J->J->complex) (c':J->J->complex) (al:J->real)
    (p:J->complex) (q:J->complex).
     FINITE cpl
     ==> ((\z. cexp(ii * vsum cpl (\v. vsum cpl (\w.
                 (c v w * (p v + z * q v) * (p w + z * q w) +
                  cnj(c v w) * (cnj(p v) + z * cnj(q v)) *
                               (cnj(p w) + z * cnj(q w)) +
                  c' v w * (p v + z * q v) * (cnj(p w) + z * cnj(q w)) +
                  cnj(c' v w) * (cnj(p v) + z * cnj(q v)) *
                                (p w + z * q w)) / Cx(&2))) -
               vsum cpl (\v. Cx(al v) * (p v + z * q v) *
                             (cnj(p v) + z * cnj(q v)))))
          has_complex_derivative
          (ii * vsum cpl (\v. vsum cpl (\w.
                 (c v w * (q v * p w + p v * q w) +
                  cnj(c v w) * (cnj(q v) * cnj(p w) + cnj(p v) * cnj(q w)) +
                  c' v w * (q v * cnj(p w) + p v * cnj(q w)) +
                  cnj(c' v w) * (cnj(q v) * p w + cnj(p v) * q w)) /
                 Cx(&2))) -
           vsum cpl (\v. Cx(al v) * (q v * cnj(p v) + p v * cnj(q v)))) *
          cexp(ii * vsum cpl (\v. vsum cpl (\w.
                 (c v w * (p v + Cx(&0) * q v) * (p w + Cx(&0) * q w) +
                  cnj(c v w) * (cnj(p v) + Cx(&0) * cnj(q v)) *
                               (cnj(p w) + Cx(&0) * cnj(q w)) +
                  c' v w * (p v + Cx(&0) * q v) *
                           (cnj(p w) + Cx(&0) * cnj(q w)) +
                  cnj(c' v w) * (cnj(p v) + Cx(&0) * cnj(q v)) *
                                (p w + Cx(&0) * q w)) / Cx(&2))) -
               vsum cpl (\v. Cx(al v) * (p v + Cx(&0) * q v) *
                             (cnj(p v) + Cx(&0) * cnj(q v)))))
         (at (Cx(&0)))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_CEXP_CHAIN THEN
  MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_SUB THEN CONJ_TAC THENL
   [MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_LMUL_AT THEN
    MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_VSUM THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `v:J` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_VSUM THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `w:J` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    COMPLEX_DIFF_TAC THEN CONV_TAC COMPLEX_FIELD;
    MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_VSUM THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `v:J` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    COMPLEX_DIFF_TAC THEN CONV_TAC COMPLEX_RING]);;

let WARC_PHASE_GAUSS_LINE_DERIV = prove
 (`!(cpl:J->bool) (c:J->J->complex) (c':J->J->complex) (al:J->real)
    g x e.
     FINITE cpl /\
     g = (\x:(J->real)#(J->complex).
            cexp(ii * Cx(sum cpl (\v. sum cpl
                      (\w. Re(c v w * SND x v * SND x w) +
                           Re(c' v w * SND x v * cnj(SND x w)))))) *
            cexp(--Cx(sum cpl (\v. al v * norm(SND x v) pow 2)))) /\
     x IN ring_carrier(mixed_shape_ring {} cpl)
     ==> ((\t. g(RESTRICTION {} (\v. FST x v + drop t * FST e v),
                 RESTRICTION cpl (\v. SND x v + Cx(drop t) * SND e v)))
          has_vector_derivative
          (ii * vsum cpl (\v. vsum cpl (\w.
                 (c v w * (SND e v * SND x w + SND x v * SND e w) +
                  cnj(c v w) * (cnj(SND e v) * cnj(SND x w) +
                                cnj(SND x v) * cnj(SND e w)) +
                  c' v w * (SND e v * cnj(SND x w) +
                            SND x v * cnj(SND e w)) +
                  cnj(c' v w) * (cnj(SND e v) * SND x w +
                                 cnj(SND x v) * SND e w)) /
                 Cx(&2))) -
           vsum cpl (\v. Cx(al v) * (SND e v * cnj(SND x v) +
                                     SND x v * cnj(SND e v)))) *
          g x) (at (vec 0))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
  FIRST_ASSUM(fun th -> GEN_REWRITE_TAC
    (RATOR_CONV o RAND_CONV o RAND_CONV o RAND_CONV)
    [SYM(SPEC `e:(J->real)#(J->complex)`
          (MATCH_MP WARC_MIXED_LINE_0 th))]) THEN
  PURE_REWRITE_TAC[WARC_PHASE_GAUSS_LINE] THEN
  REWRITE_TAC[DROP_VEC] THEN
  MP_TAC(ISPECL
   [`cpl:J->bool`; `c:J->J->complex`; `c':J->J->complex`; `al:J->real`;
    `SND(x:(J->real)#(J->complex))`; `SND(e:(J->real)#(J->complex))`]
   WARC_PHASE_GAUSS_DERIV) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP HAS_VECTOR_DERIVATIVE_REAL_COMPLEX o
    GEN_REWRITE_RULE (RAND_CONV o RAND_CONV o RAND_CONV)
      [SYM(SPEC `0` DROP_VEC)]) THEN
  REWRITE_TAC[]);;

let WEIL_ARCH_SCHWARTZ = prove
 (`!(cpl:J->bool) (c:J->J->complex) (c':J->J->complex) (al:J->real).
   FINITE cpl /\ ~(cpl = {}) /\ (!v. v IN cpl ==> &0 < al v)
   ==> mixed_shape_schwartz {} cpl
         (\x. cexp(ii * Cx(sum cpl (\v. sum cpl
                    (\w. Re(c v w * SND x v * SND x w) +
                         Re(c' v w * SND x v * cnj(SND x w)))))) *
              cexp(--Cx(sum cpl (\v. al v * norm(SND x v) pow 2))))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `g = \x:(J->real)#(J->complex).
          cexp(ii * Cx(sum cpl (\v. sum cpl
                    (\w. Re(c v w * SND x v * SND x w) +
                         Re(c' v w * SND x v * cnj(SND x w)))))) *
          cexp(--Cx(sum cpl (\v. al v * norm(SND x v) pow 2)))` THEN
  X_CHOOSE_THEN `s:((J->real)#(J->complex)->complex)->bool`
   (CONJUNCTS_THEN2 (LABEL_TAC "g") (CONJUNCTS_THEN2 (LABEL_TAC "add")
     (CONJUNCTS_THEN2 (LABEL_TAC "cmul") (CONJUNCTS_THEN2 (LABEL_TAC "xr")
       (CONJUNCTS_THEN2 (LABEL_TAC "cr") (LABEL_TAC "ind"))))))
   (ISPECL [`cpl:J->bool`; `g:(J->real)#(J->complex)->complex`]
      WARC_COORD_CLASS) THEN
  (* finite sums stay in the class *)
  SUBGOAL_THEN
   `!(k:J->bool) (f:J->(J->real)#(J->complex)->complex).
       FINITE k /\ (!i. i IN k ==> f i IN s)
       ==> (\x. vsum k (\i. f i x)) IN s`
  (LABEL_TAC "vsum") THENL
   [REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
    MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
    SIMP_TAC[VSUM_CLAUSES; FORALL_IN_INSERT; NOT_IN_EMPTY;
             COMPLEX_VEC_0] THEN
    CONJ_TAC THENL
     [SUBGOAL_THEN
       `(\x:(J->real)#(J->complex). Cx(&0)) = (\x. Cx(&0) * g x)`
      SUBST1_TAC THENL
       [REWRITE_TAC[COMPLEX_MUL_LZERO]; ASM_SIMP_TAC[]];
      REPEAT STRIP_TAC THEN USE_THEN "add" MATCH_MP_TAC THEN
      ASM_SIMP_TAC[ETA_AX]];
    ALL_TAC] THEN
  MATCH_MP_TAC WARC_SCHWARTZ_CLOSURE THEN
  EXISTS_TAC `s:((J->real)#(J->complex)->complex)->bool` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [(* closed under directional derivatives *)
    ONCE_REWRITE_TAC[SWAP_FORALL_THM] THEN
    X_GEN_TAC `e:(J->real)#(J->complex)` THEN
    USE_THEN "ind" (MP_TAC o SPEC
     `{f:(J->real)#(J->complex)->complex |
       f IN s /\
       ?f'. f' IN s /\
            !x. x IN ring_carrier(mixed_shape_ring {} cpl)
                ==> ((\t. f (RESTRICTION {} (\v. FST x v + drop t * FST e v),
                            RESTRICTION cpl
                              (\v. SND x v + Cx(drop t) * SND e v)))
                     has_vector_derivative f' x) (at (vec 0))}`) THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    ANTS_TAC THENL
     [ALL_TAC;
      DISCH_THEN(fun th -> GEN_TAC THEN
        DISCH_THEN(ACCEPT_TAC o CONJUNCT2 o MATCH_MP th))] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [EXISTS_TAC
       `\x:(J->real)#(J->complex).
          vsum cpl (\v. vsum cpl (\w.
            (ii * (c v w * SND (e:(J->real)#(J->complex)) v +
                   cnj(c' v w) * cnj(SND e v)) / Cx(&2)) *
            (SND x w * (g:(J->real)#(J->complex)->complex) x) +
            (ii * (cnj(c v w) * cnj(SND e v) + c' v w * SND e v) /
                  Cx(&2)) *
            (cnj(SND x w) * g x) +
            (ii * (c v w * SND e w + c' v w * cnj(SND e w)) / Cx(&2)) *
            (SND x v * g x) +
            (ii * (cnj(c v w) * cnj(SND e w) + cnj(c' v w) * SND e w) /
                  Cx(&2)) *
            (cnj(SND x v) * g x))) +
          vsum cpl (\v.
            (--(Cx(al v) * SND e v)) * (cnj(SND x v) * g x) +
            (--(Cx(al v) * cnj(SND e v))) * (SND x v * g x))` THEN
      CONJ_TAC THENL
       [USE_THEN "add" MATCH_MP_TAC THEN CONJ_TAC THENL
         [USE_THEN "vsum" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
          X_GEN_TAC `v:J` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
          USE_THEN "vsum" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
          X_GEN_TAC `w:J` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
          REPEAT(USE_THEN "add" MATCH_MP_TAC THEN CONJ_TAC) THEN
          USE_THEN "cmul" MATCH_MP_TAC THEN
          (USE_THEN "xr" MATCH_MP_TAC ORELSE USE_THEN "cr" MATCH_MP_TAC) THEN
          ASM_REWRITE_TAC[];
          USE_THEN "vsum" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
          X_GEN_TAC `v:J` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
          USE_THEN "add" MATCH_MP_TAC THEN CONJ_TAC THEN
          USE_THEN "cmul" MATCH_MP_TAC THEN
          (USE_THEN "xr" MATCH_MP_TAC ORELSE USE_THEN "cr" MATCH_MP_TAC) THEN
          ASM_REWRITE_TAC[]];
        ALL_TAC] THEN
      X_GEN_TAC `x:(J->real)#(J->complex)` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN
      MP_TAC(ISPECL
       [`cpl:J->bool`; `c:J->J->complex`; `c':J->J->complex`;
        `al:J->real`; `g:(J->real)#(J->complex)->complex`;
        `x:(J->real)#(J->complex)`; `e:(J->real)#(J->complex)`]
       WARC_PHASE_GAUSS_LINE_DERIV) THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      CONV_TAC SYM_CONV THEN
      REWRITE_TAC[COMPLEX_MUL_ASSOC; GSYM COMPLEX_ADD_RDISTRIB] THEN
      ASM_SIMP_TAC[VSUM_COMPLEX_RMUL] THEN
      REWRITE_TAC[GSYM COMPLEX_ADD_RDISTRIB] THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN
      ASM_SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; complex_sub; GSYM VSUM_NEG] THEN
      BINOP_TAC THEN MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `v:J` THEN
      DISCH_TAC THEN REWRITE_TAC[] THENL
       [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `w:J` THEN DISCH_TAC THEN
        REWRITE_TAC[] THEN CONV_TAC COMPLEX_FIELD;
        CONV_TAC COMPLEX_RING];
      MAP_EVERY X_GEN_TAC
       [`p:(J->real)#(J->complex)->complex`;
        `q:(J->real)#(J->complex)->complex`] THEN
      DISCH_THEN(CONJUNCTS_THEN2
       (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN
          `p':(J->real)#(J->complex)->complex` STRIP_ASSUME_TAC))
       (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN
          `q':(J->real)#(J->complex)->complex` STRIP_ASSUME_TAC))) THEN
      CONJ_TAC THENL
       [USE_THEN "add" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      EXISTS_TAC
       `\x:(J->real)#(J->complex). (p' x:complex) + q' x` THEN
      CONJ_TAC THENL
       [USE_THEN "add" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_ADD THEN ASM_SIMP_TAC[];
      MAP_EVERY X_GEN_TAC
       [`a:complex`; `p:(J->real)#(J->complex)->complex`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN
          `p':(J->real)#(J->complex)->complex` STRIP_ASSUME_TAC)) THEN
      CONJ_TAC THENL
       [USE_THEN "cmul" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      EXISTS_TAC `\x:(J->real)#(J->complex). (a:complex) * p' x` THEN
      CONJ_TAC THENL
       [USE_THEN "cmul" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_COMPLEX_LMUL THEN ASM_SIMP_TAC[];
      MAP_EVERY X_GEN_TAC
       [`u:J`; `p:(J->real)#(J->complex)->complex`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        (X_CHOOSE_THEN `p':(J->real)#(J->complex)->complex`
           STRIP_ASSUME_TAC))) THEN
      CONJ_TAC THENL
       [USE_THEN "xr" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      EXISTS_TAC
       `\x:(J->real)#(J->complex).
          SND (e:(J->real)#(J->complex)) u * p x + SND x u * p' x` THEN
      CONJ_TAC THENL
       [USE_THEN "add" MATCH_MP_TAC THEN CONJ_TAC THENL
         [USE_THEN "cmul" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
          USE_THEN "xr" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
        ALL_TAC] THEN
      X_GEN_TAC `x:(J->real)#(J->complex)` THEN DISCH_TAC THEN
      ASM_REWRITE_TAC[SND; RESTRICTION] THEN
      MP_TAC(ISPECL
       [`( * ):complex->complex->complex`;
        `\t:real^1. SND (x:(J->real)#(J->complex)) (u:J) +
                    Cx(drop t) * SND (e:(J->real)#(J->complex)) u`;
        `\t:real^1. (p:(J->real)#(J->complex)->complex)
                    (RESTRICTION {} (\v. FST x v + drop t * FST e v),
                     RESTRICTION cpl
                       (\v. SND x v + Cx(drop t) * SND e v))`;
        `SND (e:(J->real)#(J->complex)) (u:J)`;
        `(p':(J->real)#(J->complex)->complex) x`;
        `vec 0:real^1`] HAS_VECTOR_DERIVATIVE_BILINEAR_AT) THEN
      ASM_SIMP_TAC[BILINEAR_COMPLEX_MUL; WARC_CX_AFFINE_DERIV;
                   WARC_MIXED_LINE_0] THEN
      REWRITE_TAC[DROP_VEC; COMPLEX_MUL_LZERO; COMPLEX_ADD_RID] THEN
      MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      CONV_TAC COMPLEX_RING;
      MAP_EVERY X_GEN_TAC
       [`u:J`; `p:(J->real)#(J->complex)->complex`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        (X_CHOOSE_THEN `p':(J->real)#(J->complex)->complex`
           STRIP_ASSUME_TAC))) THEN
      CONJ_TAC THENL
       [USE_THEN "cr" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      EXISTS_TAC
       `\x:(J->real)#(J->complex).
          cnj(SND (e:(J->real)#(J->complex)) u) * p x +
          cnj(SND x u) * p' x` THEN
      CONJ_TAC THENL
       [USE_THEN "add" MATCH_MP_TAC THEN CONJ_TAC THENL
         [USE_THEN "cmul" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
          USE_THEN "cr" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
        ALL_TAC] THEN
      X_GEN_TAC `x:(J->real)#(J->complex)` THEN DISCH_TAC THEN
      ASM_REWRITE_TAC[SND; RESTRICTION; CNJ_ADD; CNJ_MUL; CNJ_CX] THEN
      MP_TAC(ISPECL
       [`( * ):complex->complex->complex`;
        `\t:real^1. cnj(SND (x:(J->real)#(J->complex)) (u:J)) +
                    Cx(drop t) * cnj(SND (e:(J->real)#(J->complex)) u)`;
        `\t:real^1. (p:(J->real)#(J->complex)->complex)
                    (RESTRICTION {} (\v. FST x v + drop t * FST e v),
                     RESTRICTION cpl
                       (\v. SND x v + Cx(drop t) * SND e v))`;
        `cnj(SND (e:(J->real)#(J->complex)) (u:J))`;
        `(p':(J->real)#(J->complex)->complex) x`;
        `vec 0:real^1`] HAS_VECTOR_DERIVATIVE_BILINEAR_AT) THEN
      ASM_SIMP_TAC[BILINEAR_COMPLEX_MUL; WARC_CX_AFFINE_DERIV;
                   WARC_MIXED_LINE_0] THEN
      REWRITE_TAC[DROP_VEC; COMPLEX_MUL_LZERO; COMPLEX_ADD_RID] THEN
      MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      CONV_TAC COMPLEX_RING];
    ALL_TAC] THEN
  (* the decay bounds *)
  SUBGOAL_THEN
   `!f. f IN s
        ==> !n v. v IN cpl
                  ==> ?b. !x:(J->real)#(J->complex).
                            norm(SND x v) pow n * norm(f x:complex) <= b`
  ASSUME_TAC THENL
   [USE_THEN "ind" (MP_TAC o SPEC
     `{f:(J->real)#(J->complex)->complex |
       !n v. v IN cpl
             ==> ?b. !x:(J->real)#(J->complex).
                       norm(SND x v) pow n * norm(f x:complex) <= b}`) THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
    REPEAT CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`n:num`; `v:J`] THEN DISCH_TAC THEN
      MP_TAC(SPECL [`(al:J->real) v`; `n:num`] WARC_GAUSS_DECAY) THEN
      ASM_SIMP_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
      X_GEN_TAC `b:real` THEN DISCH_TAC THEN
      X_GEN_TAC `x:(J->real)#(J->complex)` THEN
      FIRST_X_ASSUM(MP_TAC o SPEC
       `norm(SND (x:(J->real)#(J->complex)) (v:J))`) THEN
      REWRITE_TAC[NORM_POS_LE] THEN
      MATCH_MP_TAC(REAL_ARITH `a <= b ==> b <= c ==> a <= c`) THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN SIMP_TAC[REAL_POW_LE; NORM_POS_LE] THEN
      EXPAND_TAC "g" THEN
      REWRITE_TAC[COMPLEX_NORM_MUL; NORM_CEXP; RE_MUL_II; IM_CX; RE_NEG;
                  RE_CX; REAL_NEG_0; REAL_EXP_0; REAL_MUL_LID;
                  REAL_EXP_MONO_LE; REAL_LE_NEG2] THEN
      MP_TAC(ISPECL
       [`\v:J. al v * norm(SND (x:(J->real)#(J->complex)) v) pow 2`;
        `cpl:J->bool`; `v:J`] SUM_DELETE) THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(REAL_ARITH `&0 <= d ==> d = s - a ==> a <= s`) THEN
      MATCH_MP_TAC SUM_POS_LE THEN REWRITE_TAC[IN_DELETE] THEN
      REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN
      ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_LE_POW_2];
      MAP_EVERY X_GEN_TAC
       [`p:(J->real)#(J->complex)->complex`;
        `q:(J->real)#(J->complex)->complex`] THEN
      STRIP_TAC THEN MAP_EVERY X_GEN_TAC [`n:num`; `v:J`] THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`n:num`; `v:J`]) THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`n:num`; `v:J`]) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_TAC `b1:real`) THEN
      DISCH_THEN(X_CHOOSE_TAC `b2:real`) THEN
      EXISTS_TAC `b1 + b2:real` THEN
      X_GEN_TAC `x:(J->real)#(J->complex)` THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC
       `norm(SND (x:(J->real)#(J->complex)) (v:J)) pow n *
        norm((p:(J->real)#(J->complex)->complex) x) +
        norm(SND x v) pow n *
        norm((q:(J->real)#(J->complex)->complex) x)` THEN
      CONJ_TAC THENL
       [REWRITE_TAC[GSYM REAL_ADD_LDISTRIB] THEN
        MATCH_MP_TAC REAL_LE_LMUL THEN
        SIMP_TAC[REAL_POW_LE; NORM_POS_LE; NORM_TRIANGLE];
        MATCH_MP_TAC REAL_LE_ADD2 THEN ASM_REWRITE_TAC[]];
      MAP_EVERY X_GEN_TAC
       [`a:complex`; `p:(J->real)#(J->complex)->complex`] THEN
      DISCH_TAC THEN MAP_EVERY X_GEN_TAC [`n:num`; `v:J`] THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`n:num`; `v:J`]) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `b:real`) THEN
      EXISTS_TAC `norm(a:complex) * b` THEN
      X_GEN_TAC `x:(J->real)#(J->complex)` THEN
      REWRITE_TAC[COMPLEX_NORM_MUL] THEN
      SUBGOAL_THEN
       `norm(SND (x:(J->real)#(J->complex)) (v:J)) pow n *
        norm(a:complex) *
        norm((p:(J->real)#(J->complex)->complex) x) =
        norm a * norm(SND x v) pow n * norm(p x)`
      SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[NORM_POS_LE];
      MAP_EVERY X_GEN_TAC
       [`u:J`; `p:(J->real)#(J->complex)->complex`] THEN
      DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN
      MAP_EVERY X_GEN_TAC [`n:num`; `v:J`] THEN DISCH_TAC THEN
      FIRST_ASSUM(MP_TAC o SPECL [`n * 2`; `v:J`]) THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`2`; `u:J`]) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_TAC `b2:real`) THEN
      DISCH_THEN(X_CHOOSE_TAC `b1:real`) THEN
      EXISTS_TAC `b1 + b2:real` THEN
      X_GEN_TAC `x:(J->real)#(J->complex)` THEN
      REWRITE_TAC[COMPLEX_NORM_MUL] THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC
       `norm(SND (x:(J->real)#(J->complex)) (v:J)) pow (n * 2) *
        norm((p:(J->real)#(J->complex)->complex) x) +
        norm(SND x (u:J)) pow 2 * norm(p x)` THEN
      CONJ_TAC THENL
       [REWRITE_TAC[GSYM REAL_ADD_RDISTRIB; REAL_MUL_ASSOC;
                    GSYM REAL_POW_POW] THEN
        MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[NORM_POS_LE] THEN
        MATCH_MP_TAC WARC_AMGM THEN SIMP_TAC[REAL_POW_LE; NORM_POS_LE];
        MATCH_MP_TAC REAL_LE_ADD2 THEN ASM_REWRITE_TAC[]];
      MAP_EVERY X_GEN_TAC
       [`u:J`; `p:(J->real)#(J->complex)->complex`] THEN
      DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN
      MAP_EVERY X_GEN_TAC [`n:num`; `v:J`] THEN DISCH_TAC THEN
      FIRST_ASSUM(MP_TAC o SPECL [`n * 2`; `v:J`]) THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`2`; `u:J`]) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_TAC `b2:real`) THEN
      DISCH_THEN(X_CHOOSE_TAC `b1:real`) THEN
      EXISTS_TAC `b1 + b2:real` THEN
      X_GEN_TAC `x:(J->real)#(J->complex)` THEN
      REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CNJ] THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC
       `norm(SND (x:(J->real)#(J->complex)) (v:J)) pow (n * 2) *
        norm((p:(J->real)#(J->complex)->complex) x) +
        norm(SND x (u:J)) pow 2 * norm(p x)` THEN
      CONJ_TAC THENL
       [REWRITE_TAC[GSYM REAL_ADD_RDISTRIB; REAL_MUL_ASSOC;
                    GSYM REAL_POW_POW] THEN
        MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[NORM_POS_LE] THEN
        MATCH_MP_TAC WARC_AMGM THEN SIMP_TAC[REAL_POW_LE; NORM_POS_LE];
        MATCH_MP_TAC REAL_LE_ADD2 THEN ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC
   [`f:(J->real)#(J->complex)->complex`; `n:num`; `v:J`] THEN
  DISCH_TAC THEN REWRITE_TAC[NOT_IN_EMPTY] THEN
  ASM_CASES_TAC `(v:J) IN cpl` THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`n:num`; `v:J`] o
    MATCH_MP (ASSUME
     `!f. f IN s
          ==> !n v. v IN cpl
                    ==> ?b. !x:(J->real)#(J->complex).
                              norm(SND x v) pow n * norm(f x:complex) <=
                              b`)) THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[]);;

the_interface := weilarch_saved_interface;;
