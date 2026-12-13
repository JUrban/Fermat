(* ========================================================================= *)
(* Archimedean local vocabulary for GL2(R) and GL2(C):                       *)
(* smooth compactly supported test functions, SO(2) and                      *)
(* SU(2) invariance, orbital transforms, the discrete-series pairing, the    *)
(* Paley-Wiener transform data, the local Casimir operators and the local    *)
(* archimedean datum over C.  Definitions only.                              *)
(*                                                                           *)
(* Definitions:                                                              *)
(*   split_transform                                                         *)
(*   elliptic_transform                                                      *)
(*   discrete_series_pairing (the Chebyshev U_(k-2)(cos th) written as       *)
(*     sin((k-1) th) / sin th, equal on (0,pi))                              *)
(*   su2_average                                                             *)
(*   twisted_split_transform                                                 *)
(*   twisted_elliptic_transform                                              *)
(*   arch_datum_c (a predicate: the entire function ze and the abscissa ab   *)
(*     existential; iterated derivative norms as bounds on all partials of   *)
(*     each length)                                                          *)
(*   trivial_artin_c (fields (u1,k1,u2,k2))                                  *)
(*                                                                           *)
(* Theorem:                                                                  *)
(*   EQ_ZERO_ON_IOO_OF_FORALL_INTERVALINTEGRAL_MUL_U_EQ_ZERO                 *)
(*                                                                           *)
(* Vocabulary of the statements: smooth_compact_gl2r, smooth_compact_gl2c,   *)
(* so2_bi_weight (with rot t = [[cos t, sin t], [-sin t, cos t]] the weight  *)
(* m character is rot t |-> exp(i m t) on both sides), so2_conj_invariant,   *)
(* su2_bi_invariant, pw_transform_data, torus_euler_sq (a1 d/da1 - a2 d/da2, *)
(* squared), and the local Casimir operators at a real and a complex place   *)
(* (local_casimir_real, local_casimir_hol, local_casimir_bar; a derivative   *)
(* is 0 off differentiability, by a guard). Integrals of non-integrable      *)
(* functions are unspecified: all uses are on smooth compactly supported     *)
(* inputs.                                                                   *)
(* ========================================================================= *)

needs "Multivariate/gamma.ml";;
needs "FLT/cinfinity.ml";;
needs "Multivariate/complex_ring.ml";;
needs "Library/matrix_groups.ml";;

let smooth_compact_gl2r = new_definition
 `smooth_compact_gl2r (f:real^2^2->complex) <=>
    smooth_on {x:real^4 | ~(det(ring_mat2 (x$1) (x$2) (x$3) (x$4):real^2^2) =
        &0)}
              (\x:real^4. f(ring_mat2 (x$1) (x$2) (x$3) (x$4))) /\
    (?k:real^4->bool.
       compact k /\
       (!x:real^4. x IN k ==> ~(det(ring_mat2 (x$1) (x$2) (x$3) (x$4):real^2^2)
           = &0)) /\
       (!x:real^4. ~(x IN k) ==> f(ring_mat2 (x$1) (x$2) (x$3) (x$4)) =
           Cx(&0)))`;;

let smooth_compact_gl2c = new_definition
 `smooth_compact_gl2c (f:complex^2^2->complex) <=>
    let c = \x:real^8. (ring_mat2 (complex(x$1,x$2)) (complex(x$3,x$4))
                                  (complex(x$5,x$6))
                                      (complex(x$7,x$8)):complex^2^2) in
    smooth_on {x:real^8 | ~(ring_matrix_det complex_ring (c x) = Cx(&0))}
              (\x:real^8. f(c x)) /\
    (?k:real^8->bool.
       compact k /\
       (!x:real^8. x IN k ==> ~(ring_matrix_det complex_ring (c x) = Cx(&0))) /\
       (!x:real^8. ~(x IN k) ==> f(c x) = Cx(&0)))`;;

let so2_bi_weight = new_definition
 `so2_bi_weight (m:num) (f:real^2^2->complex) <=>
    !(s:real) (t:real) (g:real^2^2).
      f(ring_mat2 (cos s) (sin s) (--(sin s)) (cos s) ** g **
        ring_mat2 (cos t) (sin t) (--(sin t)) (cos t)) =
      cexp(ii * Cx(&m * (s + t))) * f g`;;

let so2_conj_invariant = new_definition
 `so2_conj_invariant (f:real^2^2->complex) <=>
    !(t:real) (g:real^2^2).
      f(ring_mat2 (cos t) (sin t) (--(sin t)) (cos t) ** g **
        ring_mat2 (cos t) (--(sin t)) (sin t) (cos t)) = f g`;;

let su2_bi_invariant = new_definition
 `su2_bi_invariant (f:complex^2^2->complex) <=>
    !(a:complex) (b:complex) (c:complex) (d:complex) (g:complex^2^2).
      norm a pow 2 + norm b pow 2 = &1 /\ norm c pow 2 + norm d pow 2 = &1
      ==> f(ring_matrix_mul complex_ring
              (ring_matrix_mul complex_ring (ring_mat2 a b (--(cnj b)) (cnj a))
                  g)
              (ring_mat2 c d (--(cnj d)) (cnj c))) = f g`;;

let split_transform = new_definition
 `split_transform (f:real^2^2->complex) (a1:real) (a2:real) =
    if ~(a1 * a2 = &0) then
      Cx(&1 / (&2 * pi)) *
      integral (interval[lift(&0),lift(&2 * pi)])
        (\th:real^1. integral (:real^1)
           (\u:real^1.
              f(ring_mat2 (cos(drop th)) (sin(drop th)) (--(sin(drop th)))
                          (cos(drop th)) **
                ring_mat2 a1 (drop u) (&0) a2 **
                ring_mat2 (cos(drop th)) (--(sin(drop th))) (sin(drop th))
                          (cos(drop th)))))
    else Cx(&0)`;;

let elliptic_transform = new_definition
 `elliptic_transform (f:real^2^2->complex) (r:real) (th:real) =
    if &0 < r then
      Cx(&4 * sin th pow 2) *
      integral {y:real^1 | &0 < drop y}
        (\y:real^1. integral (:real^1)
           (\x:real^1.
              (f(ring_mat2 (drop y) (drop x) (&0) (&1) **
                 ring_mat2 (r * cos th) (r * sin th) (--(r * sin th)) (r * cos
                     th) **
                 matrix_inv(ring_mat2 (drop y) (drop x) (&0) (&1))) +
               f(ring_mat2 (drop y) (drop x) (&0) (&1) **
                 ring_mat2 (r * cos(--th)) (r * sin(--th)) (--(r * sin(--th)))
                           (r * cos(--th)) **
                 matrix_inv(ring_mat2 (drop y) (drop x) (&0) (&1)))) /
              Cx(drop y) pow 2))
    else Cx(&0)`;;

let discrete_series_pairing = new_definition
 `discrete_series_pairing (k:num) (h:real->real->complex)
                          (e:real->real->complex) (r:real) =
    integral (interval[lift(&0),lift pi])
      (\th:real^1. e r (drop th) *
                   Cx(sin((&k - &1) * drop th) / sin(drop th))) -
    Cx(&2 * pi / r) *
    integral (:real^1)
      (\t:real^1. Cx(exp(--((&k - &1) * abs(drop t)))) *
         (h (r * exp(drop t)) (r * exp(--(drop t))) +
          --Cx(&1) pow k *
          h (--(r * exp(drop t))) (--(r * exp(--(drop t))))))`;;

(* A function g continuous on (0,pi) and absolutely integrable on [0,pi]     *)
(*   whose integrals against every Chebyshev U_j(cos th) vanish is 0 on      *)
(*   (0,pi). Conventions: U_j(cos th) is written sin((j + 1) th) / sin th,   *)
(*   equal to it off the null set {0, pi} (as in discrete_series_pairing).   *)
(*   Proof: the U_j(cos th) span the polynomials in cos th, dense in C[0,pi] *)
(*   (Stone-Weierstrass), then a tent function at th.                        *)

let EQ_ZERO_ON_IOO_OF_FORALL_INTERVALINTEGRAL_MUL_U_EQ_ZERO =
  let CHEB_SIN_MUL_ABS_LE = prove
   (`!n x. abs(sin(&n * x)) <= &n * abs(sin x)`,
    (* Multivariate/transcendentals.ml *)
    ACCEPT_TAC REAL_ABS_SIN_MULTIPLE_LE) in
  let CHEB_COSPOW_W_BOUND = prove
   (`!i m x. &0 < x /\ x < pi
             ==> abs(cos x pow i * sin(&m * x) / sin x) <= &m`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `&0 < sin x` ASSUME_TAC THENL
     [ASM_SIMP_TAC[SIN_POS_PI]; ALL_TAC] THEN
    REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_DIV; REAL_ABS_POW] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN
    ASM_SIMP_TAC[REAL_POW_LE; REAL_ABS_POS; REAL_POW_1_LE; COS_BOUND;
                 REAL_LE_DIV; REAL_ARITH `&0 < (s:real) ==> abs s = s`;
                 REAL_LE_LDIV_EQ] THEN
    MP_TAC(SPECL [`m:num`; `x:real`] CHEB_SIN_MUL_ABS_LE) THEN
    ASM_SIMP_TAC[REAL_ARITH `&0 < (s:real) ==> abs s = s`]) in
  let CHEB_INTEGRABLE_MUL_BOUNDED = prove
   (`!(g:real->complex) (h:real->real) B.
       (\th:real^1. g(drop th)) absolutely_integrable_on
         interval[lift(&0),lift pi] /\
       h real_continuous_on real_interval(&0,pi) /\
       (!x. &0 < x /\ x < pi ==> abs(h x) <= B)
       ==> (\th:real^1. g(drop th) * Cx(h(drop th))) absolutely_integrable_on
             interval(lift(&0),lift pi)`,
    REPEAT GEN_TAC THEN
    REWRITE_TAC[GSYM ABSOLUTELY_INTEGRABLE_ON_OPEN_INTERVAL] THEN
    STRIP_TAC THEN ONCE_REWRITE_TAC[COMPLEX_MUL_SYM] THEN
    MP_TAC(ISPECL [`( * ):complex->complex->complex`;
                   `\th:real^1. Cx(h(drop th))`;
                   `\th:real^1. (g:real->complex)(drop th)`;
                   `interval(lift(&0),lift pi)`]
           ABSOLUTELY_INTEGRABLE_BOUNDED_MEASURABLE_PRODUCT) THEN
    REWRITE_TAC[BILINEAR_COMPLEX_MUL] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_IMP_MEASURABLE_ON_LEBESGUE_MEASURABLE_SUBSET THEN
      SIMP_TAC[LEBESGUE_MEASURABLE_OPEN; OPEN_INTERVAL] THEN
      REWRITE_TAC[CONTINUOUS_ON_CX_LIFT] THEN
      FIRST_X_ASSUM(MP_TAC o check (is_comb o concl) o
        GEN_REWRITE_RULE I [REAL_CONTINUOUS_ON]) THEN
      REWRITE_TAC[IMAGE_LIFT_REAL_INTERVAL; o_DEF];
      REWRITE_TAC[BOUNDED_POS; FORALL_IN_IMAGE; COMPLEX_NORM_CX;
                  IN_INTERVAL_1; LIFT_DROP] THEN
      EXISTS_TAC `abs(B:real) + &1` THEN
      CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
      X_GEN_TAC `x:real^1` THEN STRIP_TAC THEN
      MATCH_MP_TAC(REAL_ARITH `(a:real) <= B ==> a <= abs B + &1`) THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]) in
  let CHEB_COSPOW_W_CONTINUOUS = prove
   (`!i m. (\x. cos x pow i * sin(&m * x) / sin x) real_continuous_on
           real_interval(&0,pi)`,
    REPEAT GEN_TAC THEN MATCH_MP_TAC REAL_CONTINUOUS_ON_MUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_CONTINUOUS_ON_POW THEN
      REWRITE_TAC[REAL_CONTINUOUS_ON_COS];
      MATCH_MP_TAC REAL_CONTINUOUS_ON_DIV THEN
      REWRITE_TAC[REAL_CONTINUOUS_ON_SIN; IN_REAL_INTERVAL] THEN CONJ_TAC THENL
       [SUBGOAL_THEN `(\x. sin(&m * x)) = sin o (\x. &m * x)` SUBST1_TAC THENL
         [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
        MATCH_MP_TAC REAL_CONTINUOUS_ON_COMPOSE THEN
        SIMP_TAC[REAL_CONTINUOUS_ON_SIN; REAL_CONTINUOUS_ON_LMUL;
                 REAL_CONTINUOUS_ON_ID];
        MESON_TAC[SIN_POS_PI; REAL_LT_IMP_NZ]]]) in
  let CHEB_COSPOW_W_INTEGRAL_ZERO = prove
   (`!g:real->complex.
       (\th:real^1. g(drop th)) absolutely_integrable_on
         interval[lift(&0),lift pi] /\
       (!j:num. integral (interval[lift(&0),lift pi])
                  (\th:real^1. g(drop th) *
                               Cx(sin((&j + &1) * drop th) / sin(drop th))) =
                Cx(&0))
       ==> !i m. integral (interval(lift(&0),lift pi))
                   (\th:real^1. g(drop th) *
                      Cx(cos(drop th) pow i * sin(&m * drop th) /
                         sin(drop th))) =
                 Cx(&0)`,
    GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!i m. (\th:real^1. (g:real->complex)(drop th) *
               Cx(cos(drop th) pow i * sin(&m * drop th) / sin(drop th)))
            integrable_on interval(lift(&0),lift pi)`
    ASSUME_TAC THENL
     [REPEAT GEN_TAC THEN MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE THEN
      MP_TAC(ISPECL [`g:real->complex`;
                     `\x. cos x pow i * sin(&m * x) / sin x`; `&m:real`]
             CHEB_INTEGRABLE_MUL_BOUNDED) THEN
      ASM_SIMP_TAC[CHEB_COSPOW_W_CONTINUOUS; CHEB_COSPOW_W_BOUND];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!i. integral (interval(lift(&0),lift pi))
            (\th:real^1. (g:real->complex)(drop th) *
               Cx(cos(drop th) pow i * sin(&0 * drop th) / sin(drop th))) =
          Cx(&0)`
    ASSUME_TAC THENL
     [REWRITE_TAC[REAL_MUL_LZERO; SIN_0; real_div; REAL_MUL_RZERO;
                  COMPLEX_MUL_RZERO] THEN
      REWRITE_TAC[GSYM COMPLEX_VEC_0; INTEGRAL_0];
      ALL_TAC] THEN
    INDUCT_TAC THEN INDUCT_TAC THEN ASM_REWRITE_TAC[] THENL
     [REWRITE_TAC[real_pow; REAL_MUL_LID; GSYM REAL_OF_NUM_SUC;
                  INTEGRAL_OPEN_INTERVAL] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!c x. cos x pow (SUC i) * sin(c * x) / sin x =
            inv(&2) * (cos x pow i * sin((c + &1) * x) / sin x) +
            inv(&2) * (cos x pow i * sin((c - &1) * x) / sin x)`
    ASSUME_TAC THENL
     [REPEAT GEN_TAC THEN
      REWRITE_TAC[real_pow; REAL_ADD_RDISTRIB; REAL_SUB_RDISTRIB; REAL_MUL_LID;
                  SIN_ADD; SIN_SUB; real_div] THEN
      CONV_TAC REAL_RING;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `&(SUC m) + &1 = (&(SUC(SUC m)):real) /\ &(SUC m) - &1 = (&m:real)`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[GSYM REAL_OF_NUM_SUC] THEN REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `!th:real^1.
        (g:real->complex)(drop th) *
        Cx(cos(drop th) pow SUC i * sin(&(SUC m) * drop th) / sin(drop th)) =
        Cx(inv(&2)) * (g(drop th) * Cx(cos(drop th) pow i *
                         sin(&(SUC(SUC m)) * drop th) / sin(drop th))) +
        Cx(inv(&2)) * (g(drop th) * Cx(cos(drop th) pow i *
                         sin(&m * drop th) / sin(drop th)))`
    (fun th -> REWRITE_TAC[th]) THENL
     [GEN_TAC THEN ASM_REWRITE_TAC[] THEN REWRITE_TAC[CX_ADD; CX_MUL] THEN
      CONV_TAC COMPLEX_RING;
      ALL_TAC] THEN
    ASM_SIMP_TAC[INTEGRAL_ADD; INTEGRABLE_COMPLEX_LMUL;
                 INTEGRAL_COMPLEX_LMUL] THEN
    REWRITE_TAC[COMPLEX_MUL_RZERO; COMPLEX_ADD_LID]) in
  let CHEB_INTEGRABLE_MUL_CONTINUOUS = prove
   (`!(g:real->complex) (h:real->real).
       (\th:real^1. g(drop th)) absolutely_integrable_on
         interval[lift(&0),lift pi] /\
       h real_continuous_on real_interval[&0,pi]
       ==> (\th:real^1. g(drop th) * Cx(h(drop th))) absolutely_integrable_on
             interval[lift(&0),lift pi]`,
    REPEAT STRIP_TAC THEN
    REWRITE_TAC[GSYM ABSOLUTELY_INTEGRABLE_ON_OPEN_INTERVAL] THEN
    MP_TAC(ISPECL [`h:real->real`; `real_interval[&0,pi]`]
      REAL_COMPACT_CONTINUOUS_IMAGE) THEN
    ASM_REWRITE_TAC[REAL_COMPACT_INTERVAL] THEN
    DISCH_THEN(MP_TAC o MATCH_MP REAL_COMPACT_IMP_BOUNDED) THEN
    REWRITE_TAC[real_bounded; FORALL_IN_IMAGE; IN_REAL_INTERVAL] THEN
    DISCH_THEN(X_CHOOSE_TAC `B:real`) THEN
    MATCH_MP_TAC CHEB_INTEGRABLE_MUL_BOUNDED THEN EXISTS_TAC `B:real` THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
      REAL_CONTINUOUS_ON_SUBSET)) THEN
    REWRITE_TAC[REAL_INTERVAL_OPEN_SUBSET_CLOSED]) in
  let CHEB_POLY_COS_INTEGRAL_ZERO = prove
   (`!g:real->complex.
       (\th:real^1. g(drop th)) absolutely_integrable_on
         interval[lift(&0),lift pi] /\
       (!j:num. integral (interval[lift(&0),lift pi])
                  (\th:real^1. g(drop th) *
                               Cx(sin((&j + &1) * drop th) / sin(drop th))) =
                Cx(&0))
       ==> !p. polynomial_function p
               ==> integral (interval[lift(&0),lift pi])
                     (\th:real^1. g(drop th) * Cx(p(cos(drop th)))) = Cx(&0)`,
    GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!k. (\th:real^1. (g:real->complex)(drop th) * Cx(cos(drop th) pow k))
          integrable_on interval[lift(&0),lift pi]`
    ASSUME_TAC THENL
     [GEN_TAC THEN MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE THEN
      MP_TAC(ISPECL [`g:real->complex`; `\x. cos x pow k`]
        CHEB_INTEGRABLE_MUL_CONTINUOUS) THEN
      ASM_SIMP_TAC[REAL_CONTINUOUS_ON_POW; REAL_CONTINUOUS_ON_COS];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!k. integral (interval[lift(&0),lift pi])
            (\th:real^1. (g:real->complex)(drop th) * Cx(cos(drop th) pow k)) =
          Cx(&0)`
    ASSUME_TAC THENL
     [GEN_TAC THEN
      MP_TAC(SPEC `g:real->complex` CHEB_COSPOW_W_INTEGRAL_ZERO) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPECL [`k:num`; `1`]) THEN
      REWRITE_TAC[GSYM INTEGRAL_OPEN_INTERVAL] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN MATCH_MP_TAC INTEGRAL_EQ THEN
      X_GEN_TAC `t:real^1` THEN REWRITE_TAC[IN_INTERVAL_1; LIFT_DROP] THEN
      STRIP_TAC THEN REWRITE_TAC[REAL_MUL_LID] THEN
      SUBGOAL_THEN `~(sin(drop t) = &0)` ASSUME_TAC THENL
       [ASM_MESON_TAC[SIN_POS_PI; REAL_LT_IMP_NZ];
        ASM_SIMP_TAC[REAL_DIV_REFL; REAL_MUL_RID]];
      ALL_TAC] THEN
    REWRITE_TAC[polynomial_function] THEN GEN_TAC THEN
    DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `c:num->real`
      ASSUME_TAC)) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `!th:real^1. (g:real->complex)(drop th) *
                  Cx(sum(0..n) (\i. c i * cos(drop th) pow i)) =
                  vsum(0..n) (\i. Cx(c i) *
                                  (g(drop th) * Cx(cos(drop th) pow i)))`
    (fun th -> REWRITE_TAC[th]) THENL
     [GEN_TAC THEN
      SIMP_TAC[GSYM VSUM_CX; FINITE_NUMSEG; GSYM VSUM_COMPLEX_LMUL; CX_MUL] THEN
      MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
      CONV_TAC COMPLEX_RING;
      ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) INTEGRAL_VSUM o lhand o snd) THEN
    ASM_SIMP_TAC[FINITE_NUMSEG; INTEGRABLE_COMPLEX_LMUL] THEN
    DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[INTEGRAL_COMPLEX_LMUL; COMPLEX_MUL_RZERO] THEN
    REWRITE_TAC[GSYM COMPLEX_VEC_0; VSUM_0]) in
  let CHEB_WEIERSTRASS_POLY_COS = prove
   (`!f e. f real_continuous_on real_interval[&0,pi] /\ &0 < e
           ==> ?p. polynomial_function p /\
                   !x. x IN real_interval[&0,pi] ==> abs(f x - p(cos x)) < e`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`\h:real->real. ?p. polynomial_function p /\
                                       h = (\x. p(cos x))`;
                   `real_interval[&0,pi]`] REAL_STONE_WEIERSTRASS) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[REAL_COMPACT_INTERVAL] THEN REPEAT CONJ_TAC THENL
       [GEN_TAC THEN DISCH_THEN(X_CHOOSE_THEN `p:real->real`
          (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
        SUBGOAL_THEN `(\x. (p:real->real)(cos x)) = p o cos` SUBST1_TAC THENL
         [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
        MATCH_MP_TAC REAL_CONTINUOUS_ON_COMPOSE THEN
        ASM_SIMP_TAC[REAL_CONTINUOUS_ON_COS;
                     REAL_CONTINUOUS_ON_POLYNOMIAL_FUNCTION];
        X_GEN_TAC `c:real` THEN EXISTS_TAC `\x:real. (c:real)` THEN
        REWRITE_TAC[POLYNOMIAL_FUNCTION_CONST];
        MAP_EVERY X_GEN_TAC [`h1:real->real`; `h2:real->real`] THEN
        DISCH_THEN(CONJUNCTS_THEN2
         (X_CHOOSE_THEN `p1:real->real` STRIP_ASSUME_TAC)
         (X_CHOOSE_THEN `p2:real->real` STRIP_ASSUME_TAC)) THEN
        EXISTS_TAC `\x. (p1:real->real) x + p2 x` THEN
        ASM_SIMP_TAC[POLYNOMIAL_FUNCTION_ADD];
        MAP_EVERY X_GEN_TAC [`h1:real->real`; `h2:real->real`] THEN
        DISCH_THEN(CONJUNCTS_THEN2
         (X_CHOOSE_THEN `p1:real->real` STRIP_ASSUME_TAC)
         (X_CHOOSE_THEN `p2:real->real` STRIP_ASSUME_TAC)) THEN
        EXISTS_TAC `\x. (p1:real->real) x * p2 x` THEN
        ASM_SIMP_TAC[POLYNOMIAL_FUNCTION_MUL];
        MAP_EVERY X_GEN_TAC [`x:real`; `y:real`] THEN
        REWRITE_TAC[IN_REAL_INTERVAL] THEN STRIP_TAC THEN
        EXISTS_TAC `cos` THEN CONJ_TAC THENL
         [EXISTS_TAC `\x:real. x` THEN
          REWRITE_TAC[POLYNOMIAL_FUNCTION_ID; ETA_AX];
          ASM_MESON_TAC[COS_INJ_PI]]];
      DISCH_THEN(MP_TAC o SPECL [`f:real->real`; `e:real`]) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `h:real->real` (CONJUNCTS_THEN2 MP_TAC
        ASSUME_TAC)) THEN
      DISCH_THEN(X_CHOOSE_THEN `p:real->real` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `p:real->real` THEN ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o check (is_forall o concl)) THEN
      ASM_REWRITE_TAC[]]) in
  let CHEB_CONTINUOUS_INTEGRAL_ZERO = prove
   (`!g:real->complex.
       (\th:real^1. g(drop th)) absolutely_integrable_on
         interval[lift(&0),lift pi] /\
       (!j:num. integral (interval[lift(&0),lift pi])
                  (\th:real^1. g(drop th) *
                               Cx(sin((&j + &1) * drop th) / sin(drop th))) =
                Cx(&0))
       ==> !f. f real_continuous_on real_interval[&0,pi]
               ==> integral (interval[lift(&0),lift pi])
                     (\th:real^1. g(drop th) * Cx(f(drop th))) = Cx(&0)`,
    GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `f:real->real` THEN DISCH_TAC THEN
    MP_TAC(ISPEC `g:real->complex` CHEB_POLY_COS_INTEGRAL_ZERO) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    ABBREV_TAC `K = drop(integral (interval[lift(&0),lift pi])
                   (\th:real^1. lift(norm((g:real->complex)(drop th)))))` THEN
    SUBGOAL_THEN `(\th:real^1. lift(norm((g:real->complex)(drop th))))
                  integrable_on interval[lift(&0),lift pi]`
    ASSUME_TAC THENL
     [MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE THEN
      MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_NORM THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 <= (K:real)` ASSUME_TAC THENL
     [EXPAND_TAC "K" THEN MATCH_MP_TAC INTEGRAL_DROP_POS THEN
      ASM_REWRITE_TAC[LIFT_DROP; NORM_POS_LE];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!e. &0 < e
          ==> norm(integral (interval[lift(&0),lift pi])
                     (\th:real^1. g(drop th) * Cx(f(drop th)))) <= e`
    ASSUME_TAC THENL
     [X_GEN_TAC `e:real` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`f:real->real`; `(e:real) / (K + &1)`]
        CHEB_WEIERSTRASS_POLY_COS) THEN
      ASM_SIMP_TAC[REAL_LT_DIV;
                   REAL_ARITH `&0 <= (K:real) ==> &0 < K + &1`] THEN
      DISCH_THEN(X_CHOOSE_THEN `p:real->real` STRIP_ASSUME_TAC) THEN
      SUBGOAL_THEN
       `(\x. (p:real->real)(cos x)) real_continuous_on real_interval[&0,pi]`
      ASSUME_TAC THENL
       [SUBGOAL_THEN `(\x. (p:real->real)(cos x)) = p o cos` SUBST1_TAC THENL
         [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
        MATCH_MP_TAC REAL_CONTINUOUS_ON_COMPOSE THEN
        ASM_SIMP_TAC[REAL_CONTINUOUS_ON_COS;
                     REAL_CONTINUOUS_ON_POLYNOMIAL_FUNCTION];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`g:real->complex`; `\x. (p:real->real)(cos x)`]
        CHEB_INTEGRABLE_MUL_CONTINUOUS) THEN
      MP_TAC(ISPECL [`g:real->complex`; `f:real->real`]
        CHEB_INTEGRABLE_MUL_CONTINUOUS) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(ASSUME_TAC o
        MATCH_MP ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE) THEN
      DISCH_THEN(ASSUME_TAC o
        MATCH_MP ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE) THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `p:real->real`) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `(e:real) / (K + &1) * K` THEN CONJ_TAC THENL
       [ALL_TAC;
        MATCH_MP_TAC REAL_LE_TRANS THEN
        EXISTS_TAC `(e:real) / (K + &1) * (K + &1)` THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC REAL_LE_LMUL THEN
          ASM_SIMP_TAC[REAL_LE_DIV; REAL_LT_IMP_LE;
                       REAL_ARITH `&0 <= (K:real) ==> &0 <= K + &1`] THEN
          REAL_ARITH_TAC;
          ASM_SIMP_TAC[REAL_DIV_RMUL;
                       REAL_ARITH `&0 <= (K:real) ==> ~(K + &1 = &0)`;
                       REAL_LE_REFL]]] THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC
       `norm(integral (interval[lift(&0),lift pi])
               (\th:real^1. g(drop th) * Cx(f(drop th)) -
                            g(drop th) * Cx(p(cos(drop th)))))` THEN
      CONJ_TAC THENL
       [ASM_SIMP_TAC[INTEGRAL_SUB; COMPLEX_SUB_RZERO; REAL_LE_REFL];
        ALL_TAC] THEN
      EXPAND_TAC "K" THEN REWRITE_TAC[GSYM DROP_CMUL] THEN
      ASM_SIMP_TAC[GSYM INTEGRAL_CMUL] THEN
      MATCH_MP_TAC INTEGRAL_NORM_BOUND_INTEGRAL THEN
      ASM_SIMP_TAC[INTEGRABLE_SUB; INTEGRABLE_CMUL] THEN
      X_GEN_TAC `t:real^1` THEN REWRITE_TAC[IN_INTERVAL_1; LIFT_DROP] THEN
      STRIP_TAC THEN
      REWRITE_TAC[GSYM COMPLEX_SUB_LDISTRIB; GSYM CX_SUB; COMPLEX_NORM_MUL;
                  COMPLEX_NORM_CX; DROP_CMUL; LIFT_DROP] THEN
      GEN_REWRITE_TAC LAND_CONV [REAL_MUL_SYM] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN
      REWRITE_TAC[NORM_POS_LE] THEN MATCH_MP_TAC REAL_LT_IMP_LE THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[IN_REAL_INTERVAL];
      ALL_TAC] THEN
    REWRITE_TAC[GSYM COMPLEX_NORM_ZERO] THEN
    MATCH_MP_TAC(REAL_ARITH `&0 <= (x:real) /\ ~(&0 < x) ==> x = &0`) THEN
    REWRITE_TAC[NORM_POS_LE] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC
     `norm(integral (interval[lift(&0),lift pi])
             (\th:real^1. g(drop th) * Cx(f(drop th)))) / &2`) THEN
    ASM_REAL_ARITH_TAC) in
  let CHEB_TENT_INTEGRAL_LBOUND = prove
   (`!t0 d. &0 < d /\ &0 <= t0 - d /\ t0 + d <= pi
            ==> (\x. max (&0) (d - abs(x - t0))) real_continuous_on
                  real_interval[&0,pi] /\
                (\x:real^1. lift(max (&0) (d - abs(drop x - t0)))) integrable_on
                  interval[lift(&0),lift pi] /\
                d * d / &2 <=
                drop(integral (interval[lift(&0),lift pi])
                       (\x:real^1. lift(max (&0) (d - abs(drop x - t0)))))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `(\x:real. max (&0) (d - abs(x - t0))) real_continuous_on
                  real_interval[&0,pi]` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_CONTINUOUS_ON_MAX THEN
      REWRITE_TAC[REAL_CONTINUOUS_ON_CONST] THEN
      MATCH_MP_TAC REAL_CONTINUOUS_ON_SUB THEN
      REWRITE_TAC[REAL_CONTINUOUS_ON_CONST] THEN
      MATCH_MP_TAC REAL_CONTINUOUS_ON_ABS THEN
      SIMP_TAC[REAL_CONTINUOUS_ON_SUB; REAL_CONTINUOUS_ON_ID;
               REAL_CONTINUOUS_ON_CONST];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(\x:real^1. lift(max (&0) (d - abs(drop x - t0)))) integrable_on
                  interval[lift(&0),lift pi]` ASSUME_TAC THENL
     [MATCH_MP_TAC INTEGRABLE_CONTINUOUS THEN
      FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [REAL_CONTINUOUS_ON]) THEN
      REWRITE_TAC[IMAGE_LIFT_REAL_INTERVAL; o_DEF];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`\x:real^1. lift(d / &2)`;
      `interval[lift(t0 - d / &2),lift(t0 + d / &2)]`;
      `interval[lift(&0),lift pi]`;
      `content(interval[lift(t0 - d / &2),lift(t0 + d / &2)]) % lift(d / &2)`]
     HAS_INTEGRAL_RESTRICT) THEN
    REWRITE_TAC[HAS_INTEGRAL_CONST] THEN
    ANTS_TAC THENL
     [REWRITE_TAC[SUBSET_INTERVAL_1; LIFT_DROP] THEN ASM_REAL_ARITH_TAC;
      DISCH_TAC] THEN
    MP_TAC(ISPECL
     [`\x:real^1. if x IN interval[lift(t0 - d / &2),lift(t0 + d / &2)]
                  then lift(d / &2) else vec 0`;
      `\x:real^1. lift(max (&0) (d - abs(drop x - t0)))`;
      `interval[lift(&0),lift pi]`;
      `content(interval[lift(t0 - d / &2),lift(t0 + d / &2)]) % lift(d / &2)`;
      `integral (interval[lift(&0),lift pi])
         (\x:real^1. lift(max (&0) (d - abs(drop x - t0))))`]
     HAS_INTEGRAL_DROP_LE) THEN
    ASM_SIMP_TAC[INTEGRABLE_INTEGRAL] THEN ANTS_TAC THENL
     [X_GEN_TAC `x:real^1` THEN DISCH_TAC THEN COND_CASES_TAC THEN
      ASM_REWRITE_TAC[DROP_VEC; LIFT_DROP; IN_INTERVAL_1] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[IN_INTERVAL_1; LIFT_DROP]) THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `drop(lift(t0 - d / &2)) <= drop(lift(t0 + d / &2))`
    MP_TAC THENL
     [REWRITE_TAC[LIFT_DROP] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SIMP_TAC[CONTENT_1; DROP_CMUL; LIFT_DROP] THEN REAL_ARITH_TAC) in
  prove
   (`!g:real->complex.
       (\th:real^1. g(drop th)) continuous_on interval(lift(&0),lift pi) /\
       (\th:real^1. g(drop th)) absolutely_integrable_on
         interval[lift(&0),lift pi] /\
       (!j:num. integral (interval[lift(&0),lift pi])
                  (\th:real^1. g(drop th) *
                               Cx(sin((&j + &1) * drop th) / sin(drop th))) =
                Cx(&0))
       ==> !th. &0 < th /\ th < pi ==> g th = Cx(&0)`,
    GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPEC `g:real->complex` CHEB_CONTINUOUS_INTEGRAL_ZERO) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    X_GEN_TAC `t0:real` THEN STRIP_TAC THEN
    REWRITE_TAC[GSYM COMPLEX_NORM_ZERO] THEN
    MATCH_MP_TAC(REAL_ARITH `&0 <= (x:real) /\ ~(&0 < x) ==> x = &0`) THEN
    REWRITE_TAC[NORM_POS_LE] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(\th:real^1. (g:real->complex)(drop th)) continuous (at (lift t0))`
    MP_TAC THENL
     [UNDISCH_TAC `(\th:real^1. (g:real->complex)(drop th)) continuous_on
                   interval(lift(&0),lift pi)` THEN
      SIMP_TAC[CONTINUOUS_ON_EQ_CONTINUOUS_AT; OPEN_INTERVAL] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[IN_INTERVAL_1; LIFT_DROP];
      ALL_TAC] THEN
    REWRITE_TAC[continuous_at; LIFT_DROP] THEN
    DISCH_THEN(MP_TAC o SPEC `norm((g:real->complex) t0) / &2`) THEN
    ASM_REWRITE_TAC[REAL_HALF] THEN
    DISCH_THEN(X_CHOOSE_THEN `d0:real` STRIP_ASSUME_TAC) THEN
    MP_TAC(SPECL [`t0:real`; `min d0 (min t0 (pi - t0))`]
      CHEB_TENT_INTEGRAL_LBOUND) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `&0 < min d0 (min t0 (pi - t0)) /\ min d0 (min t0 (pi - t0)) <= d0`
    MP_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SPEC_TAC(`min d0 (min t0 (pi - t0))`,`d:real`) THEN
    X_GEN_TAC `d:real` THEN STRIP_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `\x:real. max (&0) (d - abs(x - t0))`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    ABBREV_TAC `J = drop(integral (interval[lift(&0),lift pi])
                      (\x:real^1. lift(max (&0) (d - abs(drop x - t0)))))` THEN
    SUBGOAL_THEN
     `(\x:real^1. Cx(max (&0) (d - abs(drop x - t0)))) integrable_on
        interval[lift(&0),lift pi] /\
      integral (interval[lift(&0),lift pi])
        (\x:real^1. Cx(max (&0) (d - abs(drop x - t0)))) = Cx J`
    STRIP_ASSUME_TAC THENL
     [SUBGOAL_THEN `linear (\v:real^1. Cx(drop v))` ASSUME_TAC THENL
       [REWRITE_TAC[linear; DROP_ADD; DROP_CMUL; CX_ADD; CX_MUL; COMPLEX_CMUL];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`\x:real^1. lift(max (&0) (d - abs(drop x - t0)))`;
                     `interval[lift(&0),lift pi]`; `\v:real^1. Cx(drop v)`]
             INTEGRAL_LINEAR) THEN
      MP_TAC(ISPECL [`\x:real^1. lift(max (&0) (d - abs(drop x - t0)))`;
                     `\v:real^1. Cx(drop v)`; `interval[lift(&0),lift pi]`]
             INTEGRABLE_LINEAR) THEN
      ASM_REWRITE_TAC[o_DEF; LIFT_DROP] THEN SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`g:real->complex`; `\x:real. max (&0) (d - abs(x - t0))`]
      CHEB_INTEGRABLE_MUL_CONTINUOUS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(ASSUME_TAC o MATCH_MP ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE) THEN
    SUBGOAL_THEN
     `norm((g:real->complex) t0) * J <= norm((g:real->complex) t0) / &2 * J`
    MP_TAC THENL
     [ALL_TAC;
      MATCH_MP_TAC(REAL_ARITH
       `&0 < (n:real) * J ==> n * J <= n / &2 * J ==> F`) THEN
      MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_LTE_TRANS THEN EXISTS_TAC `(d:real) * d / &2` THEN
      ASM_SIMP_TAC[REAL_LT_MUL; REAL_HALF; REAL_LT_DIV; REAL_OF_NUM_LT;
                   ARITH]] THEN
    SUBGOAL_THEN `&0 <= (J:real)` ASSUME_TAC THENL
     [EXPAND_TAC "J" THEN MATCH_MP_TAC INTEGRAL_DROP_POS THEN
      ASM_REWRITE_TAC[LIFT_DROP] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `norm((g:real->complex) t0) * J =
      norm(integral (interval[lift(&0),lift pi])
       (\x:real^1. g t0 * Cx(max (&0) (d - abs(drop x - t0))) -
                   g(drop x) * Cx(max (&0) (d - abs(drop x - t0)))))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[INTEGRAL_SUB; INTEGRABLE_COMPLEX_LMUL; INTEGRAL_COMPLEX_LMUL;
                   COMPLEX_SUB_RZERO; COMPLEX_NORM_MUL; COMPLEX_NORM_CX] THEN
      ASM_SIMP_TAC[REAL_ARITH `&0 <= (J:real) ==> abs J = J`];
      ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC
     `drop(integral (interval[lift(&0),lift pi])
        (\x:real^1. lift(norm((g:real->complex) t0) / &2 *
                         max (&0) (d - abs(drop x - t0)))))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC INTEGRAL_NORM_BOUND_INTEGRAL THEN
      ASM_SIMP_TAC[INTEGRABLE_SUB; INTEGRABLE_COMPLEX_LMUL; LIFT_CMUL;
                   INTEGRABLE_CMUL] THEN
      X_GEN_TAC `x:real^1` THEN REWRITE_TAC[IN_INTERVAL_1; LIFT_DROP] THEN
      STRIP_TAC THEN
      REWRITE_TAC[GSYM COMPLEX_SUB_RDISTRIB; COMPLEX_NORM_MUL; COMPLEX_NORM_CX;
                  DROP_CMUL; LIFT_DROP] THEN
      REWRITE_TAC[REAL_ARITH `abs(max (&0) (y:real)) = max (&0) y`] THEN
      ASM_CASES_TAC `abs(drop x - t0) < d` THENL
       [MATCH_MP_TAC REAL_LE_RMUL THEN
        CONJ_TAC THENL [ALL_TAC; REAL_ARITH_TAC] THEN
        ONCE_REWRITE_TAC[NORM_SUB] THEN MATCH_MP_TAC REAL_LT_IMP_LE THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `x:real^1`) THEN
        REWRITE_TAC[dist; NORM_1; DROP_SUB; LIFT_DROP] THEN
        DISCH_THEN MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
        SUBGOAL_THEN `max (&0) (d - abs(drop x - t0)) = &0` SUBST1_TAC THENL
         [ASM_REAL_ARITH_TAC; REWRITE_TAC[REAL_MUL_RZERO; REAL_LE_REFL]]];
      ASM_SIMP_TAC[LIFT_CMUL; INTEGRAL_CMUL; DROP_CMUL; REAL_LE_REFL]]);;

let torus_euler_sq = new_definition
 `torus_euler_sq (g:real->real->complex) (a1:real) (a2:real) =
    let d = \(q:real->real->complex) (b1:real) (b2:real).
              Cx b1 * vector_derivative (\t:real^1. q (drop t) b2) (at (lift
                  b1)) -
              Cx b2 * vector_derivative (\t:real^1. q b1 (drop t)) (at (lift
                  b2)) in
    d (d g) a1 a2`;;

let local_casimir_real = new_definition
 `local_casimir_real (f:real^2^2->complex) (g:real^2^2) =
    let dd = \(m:real->real^2^2) (q:real^2^2->complex) (x:real^2^2).
               if (\t:real^1. q(x ** m(drop t))) differentiable (at (lift(&0)))
               then vector_derivative (\t:real^1. q(x ** m(drop t))) (at
                   (lift(&0)))
               else Cx(&0) in
    let mh = (\t:real. ring_mat2 (exp t) (&0) (&0) (exp(--t)):real^2^2) and
        me = (\t:real. ring_mat2 (&1) t (&0) (&1):real^2^2) and
        mf = (\t:real. ring_mat2 (&1) (&0) t (&1):real^2^2) in
    --(Cx(&1 / &4) * dd mh (dd mh f) g - Cx(&1 / &2) * dd mh f g +
       dd me (dd mf f) g)`;;

let local_casimir_hol = new_definition
 `local_casimir_hol (w:complex^2^2->complex) (g:complex^2^2) =
    let dd = \(m:real->complex^2^2) (q:complex^2^2->complex) (x:complex^2^2).
               if (\t:real^1. q(ring_matrix_mul complex_ring x (m(drop t))))
                  differentiable (at (lift(&0)))
               then vector_derivative
                      (\t:real^1. q(ring_matrix_mul complex_ring x (m(drop t))))
                      (at (lift(&0)))
               else Cx(&0) in
    let del = \(m:real->complex^2^2) (mi:real->complex^2^2)
               (q:complex^2^2->complex) (x:complex^2^2).
               Cx(&1 / &2) * (dd m q x - ii * dd mi q x) in
    let mh = (\t:real. ring_mat2 (cexp(Cx t)) (Cx(&0)) (Cx(&0)) (cexp(--Cx t)))
        and
        mih = (\t:real. ring_mat2 (cexp(Cx t * ii)) (Cx(&0)) (Cx(&0))
                                  (cexp(--(Cx t * ii)))) and
        me = (\t:real. ring_mat2 (Cx(&1)) (Cx t) (Cx(&0)) (Cx(&1))) and
        mie = (\t:real. ring_mat2 (Cx(&1)) (Cx t * ii) (Cx(&0)) (Cx(&1))) and
        mf = (\t:real. ring_mat2 (Cx(&1)) (Cx(&0)) (Cx t) (Cx(&1))) and
        mif = (\t:real. ring_mat2 (Cx(&1)) (Cx(&0)) (Cx t * ii) (Cx(&1))) in
    --(Cx(&1 / &4) * del mh mih (del mh mih w) g -
       Cx(&1 / &2) * del mh mih w g + del me mie (del mf mif w) g)`;;

let local_casimir_bar = new_definition
 `local_casimir_bar (w:complex^2^2->complex) (g:complex^2^2) =
    let dd = \(m:real->complex^2^2) (q:complex^2^2->complex) (x:complex^2^2).
               if (\t:real^1. q(ring_matrix_mul complex_ring x (m(drop t))))
                  differentiable (at (lift(&0)))
               then vector_derivative
                      (\t:real^1. q(ring_matrix_mul complex_ring x (m(drop t))))
                      (at (lift(&0)))
               else Cx(&0) in
    let del = \(m:real->complex^2^2) (mi:real->complex^2^2)
               (q:complex^2^2->complex) (x:complex^2^2).
               Cx(&1 / &2) * (dd m q x + ii * dd mi q x) in
    let mh = (\t:real. ring_mat2 (cexp(Cx t)) (Cx(&0)) (Cx(&0)) (cexp(--Cx t)))
        and
        mih = (\t:real. ring_mat2 (cexp(Cx t * ii)) (Cx(&0)) (Cx(&0))
                                  (cexp(--(Cx t * ii)))) and
        me = (\t:real. ring_mat2 (Cx(&1)) (Cx t) (Cx(&0)) (Cx(&1))) and
        mie = (\t:real. ring_mat2 (Cx(&1)) (Cx t * ii) (Cx(&0)) (Cx(&1))) and
        mf = (\t:real. ring_mat2 (Cx(&1)) (Cx(&0)) (Cx t) (Cx(&1))) and
        mif = (\t:real. ring_mat2 (Cx(&1)) (Cx(&0)) (Cx t * ii) (Cx(&1))) in
    --(Cx(&1 / &4) * del mh mih (del mh mih w) g -
       Cx(&1 / &2) * del mh mih w g + del me mie (del mf mif w) g)`;;

let su2_average = new_definition
 `su2_average (f:complex^2^2->complex) =
    Cx(&1 / (&4 * pi pow 3)) *
    integral (interval[lift(&0),lift(&2 * pi)]) (\ps:real^1.
     integral (interval[lift(&0),lift(pi / &2)]) (\et:real^1.
      integral (interval[lift(&0),lift(&2 * pi)]) (\x1:real^1.
       integral (interval[lift(&0),lift(&2 * pi)]) (\x2:real^1.
        Cx(sin(drop et) * cos(drop et)) *
        f(ring_mat2
           (cexp(Cx(drop ps) * ii) * (Cx(cos(drop et)) * cexp(Cx(drop x1) *
               ii)))
           (cexp(Cx(drop ps) * ii) * (Cx(sin(drop et)) * cexp(Cx(drop x2) *
               ii)))
           (cexp(Cx(drop ps) * ii) *
            --(Cx(sin(drop et)) * cexp(--(Cx(drop x2) * ii))))
           (cexp(Cx(drop ps) * ii) *
            (Cx(cos(drop et)) * cexp(--(Cx(drop x1) * ii)))))))))`;;

let twisted_split_transform = new_definition
 `twisted_split_transform (f:complex^2^2->complex) (a1:real) (a2:real) =
    if &0 < a1 /\ &0 < a2 then
      integral (:complex)
        (\v:complex. su2_average
           (\k:complex^2^2.
              f(ring_matrix_mul complex_ring
                  (ring_matrix_mul complex_ring (ring_matrix_inv complex_ring k)
                     (ring_mat2 (Cx(sqrt a1)) v (Cx(&0)) (Cx(sqrt a2))))
                  (ring_matrix_map cnj k))))
    else Cx(&0)`;;

let twisted_elliptic_transform = new_definition
 `twisted_elliptic_transform (f:complex^2^2->complex) (r:real) (th:real) =
    if &0 < r then
      Cx(&4 * sin th pow 2) *
      integral {p:real^1 | &0 < drop p}
        (\p:real^1. integral (:complex)
           (\u:complex.
              let el = \t:real. ring_mat2
                  (Cx(sqrt r) * --(u * Cx(drop p) * cexp(--(Cx(t / &2) * ii))))
                  (Cx(sqrt r) *
                   (inv(Cx(drop p)) * cexp(Cx(t / &2) * ii) -
                    Cx(norm u pow 2) * Cx(drop p) * cexp(--(Cx(t / &2) * ii))))
                  (Cx(sqrt r) * (Cx(drop p) * cexp(--(Cx(t / &2) * ii))))
                  (Cx(sqrt r) * (cnj u * Cx(drop p) * cexp(--(Cx(t / &2) *
                      ii)))) in
              inv(Cx(drop p)) *
              (su2_average
                 (\k:complex^2^2.
                    f(ring_matrix_mul complex_ring
                        (ring_matrix_mul complex_ring
                           (ring_matrix_inv complex_ring k) (el th))
                        (ring_matrix_map cnj k))) +
               su2_average
                 (\k:complex^2^2.
                    f(ring_matrix_mul complex_ring
                        (ring_matrix_mul complex_ring
                           (ring_matrix_inv complex_ring k) (el(--th)))
                        (ring_matrix_map cnj k))))))
    else Cx(&0)`;;
