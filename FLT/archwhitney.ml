(* ========================================================================= *)
(* Whitney even/odd functions with smooth parameters                         *)
(*                                                                           *)
(* EXISTS_LINEAR_SMOOTH_COMPACT_APPLY_SQ_EVEN_ODD: there is a map W on       *)
(* functions real^1 -> complex, linear on smooth functions with compact      *)
(* support, such that for such f the function W f is smooth with compact     *)
(* support, W f (lift(x pow 2)) = f(lift x) when f is even and Cx x * W f    *)
(* (lift(x pow 2)) = f(lift x) when f is odd; and for H smooth with compact  *)
(* support on real^(1,N)finite_sum the map q |-> W (\x. H(pastecart x        *)
(* (sndcart q))) (fstcart q) is smooth with compact support.                 *)
(*                                                                           *)
(* Route: W f is a cutoff times the inverse Fourier integral of kernels k1,  *)
(* k2 (ccos and the sinc of csqrt, cut off by rtheta) against the Fourier    *)
(* transform of f; the kernels form derivative chains with bounded members,  *)
(* the inversion formulas come from the odd/even integral identities, and    *)
(* the smoothness in the parameters comes from differentiation under the     *)
(* integral sign (WH_DIFF_UNDER_INTEGRAL_M) with the decay of the Fourier    *)
(* transforms of the slices (WH_SLICE_SCHWARTZ, WH_HP_SMOOTH_SUPPORT,        *)
(* WH_SMOOTH_CS_BOUNDED; these four general helpers are top level for the    *)
(* later theorems); every other helper is a local let of the theorem.        *)
(*                                                                           *)
(* The loads run with type_invention_error off; it is set back on before     *)
(* the theorems of this file. The real Multivariate files load first         *)
(* (transcendentals, realanalysis, moretop, cauchy), then lpspaces, the      *)
(* Fourier library and the work files cinfinity.ml and archcasimir.ml.       *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Multivariate/transcendentals.ml";;
needs "Multivariate/realanalysis.ml";;
needs "Multivariate/moretop.ml";;
needs "Multivariate/cauchy.ml";;
needs "Multivariate/lpspaces.ml";;
hide_constant "phi";;
needs "Autoformalization/fourier_transform.ml";;
unhide_constant "phi";;
needs "FLT/cinfinity.ml";;
needs "FLT/archcasimir.ml";;
type_invention_error := true;;

let WH_SLICE_SCHWARTZ =
 prove
 (`!G:real^(1,N)finite_sum->complex.
        smooth_on (:real^(1,N)finite_sum) G /\
        (?k. compact k /\ !z. ~(z IN k) ==> G z = Cx(&0))
        ==> ?R. &0 < R /\
                (!p x. R < abs x ==> G(pastecart (lift x) p) = Cx(&0)) /\
                (!p. schwartz (\x. G(pastecart (lift x) p)))`,
  GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `k:real^(1,N)finite_sum->bool` STRIP_ASSUME_TAC)) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP COMPACT_IMP_BOUNDED) THEN
  REWRITE_TAC[BOUNDED_POS] THEN
  DISCH_THEN(X_CHOOSE_THEN `R:real` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `!l p x. R < abs x
                ==> higher_partial l (G:real^(1,N)finite_sum->complex)
                      (pastecart (lift x) p) = Cx(&0)`
  ASSUME_TAC THENL
  [REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN
   MATCH_MP_TAC HIGHER_PARTIAL_EQ_0_OUTSIDE_CLOSURE_SUPPORT THEN DISCH_TAC THEN
   SUBGOAL_THEN
    `closure {y | ~((G:real^(1,N)finite_sum->complex) y = vec 0)} SUBSET k`
   MP_TAC THENL
   [MATCH_MP_TAC CLOSURE_MINIMAL THEN ASM_SIMP_TAC[COMPACT_IMP_CLOSED] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM; COMPLEX_VEC_0] THEN ASM_MESON_TAC[];
    REWRITE_TAC[SUBSET] THEN
    DISCH_THEN(MP_TAC o SPEC `pastecart (lift x) (p:real^N)`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `pastecart (lift x) (p:real^N)`) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPEC `pastecart (lift x) (p:real^N)` NORM_FSTCART) THEN
    REWRITE_TAC[FSTCART_PASTECART; NORM_LIFT] THEN ASM_REAL_ARITH_TAC];
   ALL_TAC] THEN
  EXISTS_TAC `R:real` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
  [REPEAT GEN_TAC THEN DISCH_TAC THEN
   FIRST_X_ASSUM(MP_TAC o SPECL [`[]:num list`; `p:real^N`; `x:real`]) THEN
   ASM_REWRITE_TAC[higher_partial];
   ALL_TAC] THEN
  X_GEN_TAC `p:real^N` THEN
  MP_TAC(ISPECL
   [`\n x. higher_partial (REPLICATE n 1) (G:real^(1,N)finite_sum->complex)
             (pastecart (lift x) (p:real^N))`;
    `R:real`] COMPACT_SUPPORT_SMOOTH_IMP_SCHWARTZ) THEN
  REWRITE_TAC[REPLICATE; higher_partial; LIFT_DROP; ETA_AX] THEN
  ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
  REPEAT CONJ_TAC THENL
  [ASM_REAL_ARITH_TAC;
   REPEAT GEN_TAC THEN
   MP_TAC(ISPECL [`higher_partial (REPLICATE n 1)
                     (G:real^(1,N)finite_sum->complex)`;
                  `lift x`; `p:real^N`]
     HAS_VECTOR_DERIVATIVE_PASTECART_HIGHER_PARTIAL_1) THEN
   REWRITE_TAC[higher_partial] THEN DISCH_THEN MATCH_MP_TAC THEN
   MATCH_MP_TAC SMOOTH_ON_IMP_DIFFERENTIABLE_AT THEN
   EXISTS_TAC `(:real^(1,N)finite_sum)` THEN
     REWRITE_TAC[OPEN_UNIV; IN_UNIV] THEN
   MATCH_MP_TAC SMOOTH_ON_HIGHER_PARTIAL THEN ASM_REWRITE_TAC[] THEN
   REWRITE_TAC[DIMINDEX_FINITE_SUM; DIMINDEX_1] THEN
   SPEC_TAC(`n:num`,`n:num`) THEN INDUCT_TAC THEN
   ASM_REWRITE_TAC[REPLICATE; ALL] THEN ARITH_TAC;
   REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC]);;

let WH_HP_SMOOTH_SUPPORT =
 prove
 (`!(G:real^M->complex) l.
        smooth_on (:real^M) G /\
        (?k. compact k /\ !z. ~(z IN k) ==> G z = Cx(&0)) /\
        ALL (\i. 1 <= i /\ i <= dimindex(:M)) l
        ==> smooth_on (:real^M) (higher_partial l G) /\
            (?k. compact k /\
                 !z. ~(z IN k) ==> higher_partial l G z = Cx(&0))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
    (X_CHOOSE_THEN `k:real^M->bool` STRIP_ASSUME_TAC) ASSUME_TAC)) THEN
  CONJ_TAC THENL
  [MATCH_MP_TAC SMOOTH_ON_HIGHER_PARTIAL THEN ASM_REWRITE_TAC[];
   EXISTS_TAC `k:real^M->bool` THEN ASM_REWRITE_TAC[] THEN
   REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN
   MATCH_MP_TAC HIGHER_PARTIAL_EQ_0_OUTSIDE_CLOSURE_SUPPORT THEN
   DISCH_TAC THEN
   SUBGOAL_THEN `closure {y | ~((G:real^M->complex) y = vec 0)} SUBSET k`
   MP_TAC THENL
   [MATCH_MP_TAC CLOSURE_MINIMAL THEN ASM_SIMP_TAC[COMPACT_IMP_CLOSED] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM; COMPLEX_VEC_0] THEN ASM_MESON_TAC[];
    REWRITE_TAC[SUBSET] THEN ASM_MESON_TAC[]]]);;

let WH_DIFF_UNDER_INTEGRAL_M =
 prove
 (`!(ff:real^M->real^1->complex) (gg:real^M->real^1->real^M->complex)
    (dm:real^1->real) (q0:real^M).
     (!q x. ((\q. ff q x) has_derivative gg q x) (at q)) /\
     (!q. (ff q) absolutely_integrable_on (:real^1)) /\
     (!u. (\x. gg q0 x u) absolutely_integrable_on (:real^1)) /\
     (!q x u. norm(gg q x u) <= dm x * norm u) /\
     (\x. lift(dm x)) absolutely_integrable_on (:real^1)
     ==> ((\q. integral (:real^1) (ff q)) has_derivative
          (\u. integral (:real^1) (\x. gg q0 x u))) (at q0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "d") STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `!q x. linear((gg:real^M->real^1->real^M->complex) q x)`
  ASSUME_TAC THENL
  [REPEAT GEN_TAC THEN USE_THEN "d" (MP_TAC o SPECL [`q:real^M`;
    `x:real^1`]) THEN
   SIMP_TAC[has_derivative];
   ALL_TAC] THEN
  REWRITE_TAC[has_derivative_at] THEN CONJ_TAC THENL
  [REWRITE_TAC[linear] THEN REPEAT STRIP_TAC THEN
   ASM_SIMP_TAC[LINEAR_ADD; LINEAR_CMUL] THEN
   ASM_SIMP_TAC[INTEGRAL_ADD; INTEGRAL_CMUL;
     ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE];
   ALL_TAC] THEN
  REWRITE_TAC[LIM_AT_SEQUENTIALLY] THEN X_GEN_TAC `qq:num->real^M` THEN
  STRIP_TAC THEN REWRITE_TAC[o_DEF] THEN
  SUBGOAL_THEN `!n. ~((qq:num->real^M) n = q0)` ASSUME_TAC THENL
  [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. inv(norm((qq:num->real^M) n - q0)) %
        (integral (:real^1) ((ff:real^M->real^1->complex) (qq n)) -
         (integral (:real^1) (ff q0) +
          integral (:real^1)
           (\x. (gg:real^M->real^1->real^M->complex) q0 x (qq n - q0)))) =
        integral (:real^1)
         (\x. inv(norm(qq n - q0)) %
              (ff (qq n) x - (ff q0 x + gg q0 x (qq n - q0))))`
   (fun th -> REWRITE_TAC[th]) THENL
  [GEN_TAC THEN SUBGOAL_THEN
    `(ff:real^M->real^1->complex) (qq(n:num)) integrable_on (:real^1) /\
     ff q0 integrable_on (:real^1) /\
     (\x. (gg:real^M->real^1->real^M->complex) q0 x (qq n - q0))
     integrable_on (:real^1)`
   STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE]; ALL_TAC] THEN
   ASM_SIMP_TAC[INTEGRABLE_SUB; INTEGRABLE_ADD; ETA_AX; INTEGRAL_CMUL] THEN
   ASM_SIMP_TAC[INTEGRAL_SUB; INTEGRAL_ADD; INTEGRABLE_ADD; ETA_AX];
   ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\n x. inv(norm((qq:num->real^M) n - q0)) %
           ((ff:real^M->real^1->complex) (qq n) x -
            (ff q0 x + (gg:real^M->real^1->real^M->complex) q0 x (qq n - q0)))`;
    `\x:real^1. vec 0:complex`; `\x:real^1. lift(&2 * dm x)`; `(:real^1)`]
   DOMINATED_CONVERGENCE) THEN
  BETA_TAC THEN REWRITE_TAC[INTEGRAL_0] THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  REPEAT CONJ_TAC THENL
  [X_GEN_TAC `n:num` THEN SUBGOAL_THEN
    `(ff:real^M->real^1->complex) (qq(n:num)) integrable_on (:real^1) /\
     ff q0 integrable_on (:real^1) /\
     (\x. (gg:real^M->real^1->real^M->complex) q0 x (qq n - q0))
     integrable_on (:real^1)`
   STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE]; ALL_TAC] THEN
   MATCH_MP_TAC INTEGRABLE_CMUL THEN
   ASM_SIMP_TAC[INTEGRABLE_SUB; INTEGRABLE_ADD; ETA_AX];
   REWRITE_TAC[LIFT_CMUL] THEN MATCH_MP_TAC INTEGRABLE_CMUL THEN
   ASM_SIMP_TAC[ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE];
   REWRITE_TAC[IN_UNIV; LIFT_DROP; NORM_MUL; REAL_ABS_INV; REAL_ABS_NORM] THEN
   MAP_EVERY X_GEN_TAC [`k:num`; `x:real^1`] THEN
   MP_TAC(ISPECL [`\q. (ff:real^M->real^1->complex) q x`;
                  `\q. (gg:real^M->real^1->real^M->complex) q x`;
                  `(:real^M)`; `(dm:real^1->real) x`] DIFFERENTIABLE_BOUND) THEN
   BETA_TAC THEN REWRITE_TAC[CONVEX_UNIV; IN_UNIV; WITHIN_UNIV] THEN
   ANTS_TAC THENL
   [USE_THEN "d" (fun th -> REWRITE_TAC[th]) THEN X_GEN_TAC `q:real^M` THEN
    MP_TAC(ISPEC `(gg:real^M->real^1->real^M->complex) q x` ONORM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(ASSUME_TAC o SPECL [`(qq:num->real^M) k`; `q0:real^M`])] THEN
   SUBGOAL_THEN `~(norm((qq:num->real^M) k - q0) = &0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[NORM_EQ_0; VECTOR_SUB_EQ]; ALL_TAC] THEN
   MATCH_MP_TAC REAL_LE_TRANS THEN
   EXISTS_TAC `inv(norm((qq:num->real^M) k - q0)) *
               (&2 * (dm(x:real^1) * norm(qq k - q0)))` THEN
   CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_LE_INV_EQ; NORM_POS_LE] THEN
    MATCH_MP_TAC(NORM_ARITH `norm(a - b:complex) <= e /\ norm(c:complex) <= e
                             ==> norm(a - (b + c)) <= &2 * e`) THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC REAL_EQ_IMP_LE THEN
    UNDISCH_TAC `~(norm((qq:num->real^M) k - q0) = &0)` THEN
    CONV_TAC REAL_FIELD];
   REWRITE_TAC[IN_UNIV] THEN X_GEN_TAC `x:real^1` THEN
   USE_THEN "d" (MP_TAC o SPECL [`q0:real^M`; `x:real^1`]) THEN
   REWRITE_TAC[has_derivative_at; LIM_AT_SEQUENTIALLY] THEN
   DISCH_THEN(MP_TAC o SPEC `qq:num->real^M` o CONJUNCT2) THEN
   ASM_REWRITE_TAC[o_DEF]]);;

let WH_SMOOTH_CS_BOUNDED =
 prove
 (`!G:real^M->complex.
        smooth_on (:real^M) G /\
        (?k. compact k /\ !z. ~(z IN k) ==> G z = Cx(&0))
        ==> ?B. &0 < B /\ !z. norm(G z) <= B`,
  GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `k:real^M->bool` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `(G:real^M->complex) continuous_on k` ASSUME_TAC THENL
  [MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
   EXISTS_TAC `(:real^M)` THEN REWRITE_TAC[SUBSET_UNIV] THEN
   UNDISCH_TAC `smooth_on (:real^M) (G:real^M->complex)` THEN
   REWRITE_TAC[smooth_on] THEN DISCH_THEN(MP_TAC o SPEC `[]:num list`) THEN
   SIMP_TAC[ALL; higher_partial; DIFFERENTIABLE_IMP_CONTINUOUS_ON];
   ALL_TAC] THEN
  MP_TAC(ISPECL [`G:real^M->complex`; `k:real^M->bool`]
    COMPACT_CONTINUOUS_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP COMPACT_IMP_BOUNDED) THEN
  REWRITE_TAC[BOUNDED_POS; FORALL_IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `B:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `B:real` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `z:real^M` THEN ASM_CASES_TAC `(z:real^M) IN k` THEN
  ASM_SIMP_TAC[COMPLEX_NORM_CX; REAL_ABS_0; REAL_LT_IMP_LE]);;

let EXISTS_LINEAR_SMOOTH_COMPACT_APPLY_SQ_EVEN_ODD =
  let WH_CCOS_CSQRT_HOLO =
 prove
 (`(\z. ccos(csqrt z)) holomorphic_on (:complex)`,
  SUBGOAL_THEN `!r. (\z. ccos(csqrt z)) holomorphic_on ball(Cx(&0),r)`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC POWER_SERIES_HOLOMORPHIC THEN
    MAP_EVERY EXISTS_TAC
     [`\n. --Cx(&1) pow n / Cx(&(FACT(2 * n)))`; `from 0`] THEN
    X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
    MP_TAC(SPEC `csqrt w` CCOS_CONVERGES) THEN
    REWRITE_TAC[COMPLEX_SUB_RZERO; GSYM COMPLEX_POW_POW; CSQRT] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM; complex_div; COMPLEX_MUL_AC];
    SIMP_TAC[HOLOMORPHIC_ON_OPEN; OPEN_UNIV; IN_UNIV] THEN
    X_GEN_TAC `z:complex` THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `norm(z:complex) + &1`) THEN
    SIMP_TAC[HOLOMORPHIC_ON_OPEN; OPEN_BALL; IN_BALL] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[dist; COMPLEX_SUB_LZERO; NORM_NEG] THEN REAL_ARITH_TAC]) in
  let WH_CSINC_CSQRT_HOLO =
 prove
 (`(\z. if z = Cx(&0) then Cx(&1) else csin(csqrt z) / csqrt z)
   holomorphic_on (:complex)`,
  SUBGOAL_THEN
   `!r. (\z. if z = Cx(&0) then Cx(&1) else csin(csqrt z) / csqrt z)
        holomorphic_on ball(Cx(&0),r)`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC POWER_SERIES_HOLOMORPHIC THEN
    MAP_EVERY EXISTS_TAC
     [`\n. --Cx(&1) pow n / Cx(&(FACT(2 * n + 1)))`; `from 0`] THEN
    X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
    REWRITE_TAC[COMPLEX_SUB_RZERO] THEN
    ASM_CASES_TAC `w = Cx(&0)` THEN ASM_REWRITE_TAC[] THENL
     [REWRITE_TAC[sums; FROM_0; INTER_UNIV] THEN MATCH_MP_TAC
       LIM_EVENTUALLY THEN
      REWRITE_TAC[EVENTUALLY_SEQUENTIALLY] THEN EXISTS_TAC `0` THEN
      X_GEN_TAC `n:num` THEN DISCH_TAC THEN
      SIMP_TAC[VSUM_CLAUSES_LEFT; LE_0] THEN
      SUBGOAL_THEN
       `vsum(0 + 1..n) (\i. --Cx(&1) pow i / Cx(&(FACT(2 * i + 1))) *
                           Cx(&0) pow i) = vec 0`
      SUBST1_TAC THENL
       [MATCH_MP_TAC VSUM_EQ_0 THEN REWRITE_TAC[IN_NUMSEG] THEN
        X_GEN_TAC `i:num` THEN STRIP_TAC THEN
        ASM_SIMP_TAC[COMPLEX_POW_ZERO; ARITH_RULE `0 + 1 <= i ==> ~(i = 0)`;
                     COMPLEX_MUL_RZERO; COMPLEX_VEC_0];
        REWRITE_TAC[complex_pow; ARITH; FACT; VECTOR_ADD_RID] THEN
        CONV_TAC COMPLEX_FIELD];
      SUBGOAL_THEN `~(csqrt w = Cx(&0))` ASSUME_TAC THENL
       [ASM_REWRITE_TAC[CSQRT_EQ_0]; ALL_TAC] THEN
      MP_TAC(SPEC `csqrt w` CSIN_CONVERGES) THEN
      DISCH_THEN(MP_TAC o SPEC `inv(csqrt w)` o MATCH_MP
        SERIES_COMPLEX_LMUL) THEN
      MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN BINOP_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `n:num` THEN
        REWRITE_TAC[COMPLEX_POW_ADD; COMPLEX_POW_1; GSYM COMPLEX_POW_POW;
                    CSQRT] THEN
        UNDISCH_TAC `~(csqrt w = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD;
        REWRITE_TAC[complex_div; COMPLEX_MUL_SYM]]];
    SIMP_TAC[HOLOMORPHIC_ON_OPEN; OPEN_UNIV; IN_UNIV] THEN
    X_GEN_TAC `z:complex` THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `norm(z:complex) + &1`) THEN
    SIMP_TAC[HOLOMORPHIC_ON_OPEN; OPEN_BALL; IN_BALL] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[dist; COMPLEX_SUB_LZERO; NORM_NEG] THEN REAL_ARITH_TAC]) in
  let WH_IM_SQ_STRIP =
 prove
 (`!u:complex. -- &3 < Re(u pow 2) /\ abs(Im(u pow 2)) < &1 ==> abs(Im u) < &2`,
  GEN_TAC THEN REWRITE_TAC[COMPLEX_POW_2; complex_mul; RE; IM] THEN
  SPEC_TAC(`Im u`,`q:real`) THEN SPEC_TAC(`Re u`,`p:real`) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[GSYM REAL_NOT_LE] THEN
    DISCH_TAC THEN
  SUBGOAL_THEN `abs(p:real) * &4 <= abs(p * q + q * p)` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_ARITH `(p:real) * q + q * p = &2 * p * q`; REAL_ABS_MUL;
     REAL_ABS_NUM] THEN
    MATCH_MP_TAC(REAL_ARITH
     `abs(p:real) * &2 <= abs p * abs(q:real) ==> abs p * &4 <= &2 * abs p
       * abs q`) THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_ABS_POS];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`p:real`; `&1:real`] REAL_LT_SQUARE_ABS) THEN
  MP_TAC(ISPECL [`&2:real`; `q:real`] REAL_LE_SQUARE_ABS) THEN
  REWRITE_TAC[REAL_ABS_NUM; REAL_POW_2] THEN ASM_REAL_ARITH_TAC) in
  let WH_NORM_CCOS_CSIN_LE =
 prove
 (`!u:complex. norm(ccos u) <= exp(abs(Im u)) /\ norm(csin u) <=
   exp(abs(Im u))`,
  GEN_TAC THEN REWRITE_TAC[ccos; csin; COMPLEX_NORM_DIV; COMPLEX_NORM_MUL;
    COMPLEX_NORM_CX;
    COMPLEX_NORM_II; REAL_ABS_NUM; REAL_MUL_RID] THEN
  MP_TAC(ISPECL [`cexp(ii * u)`; `cexp(--ii * u)`] NORM_TRIANGLE) THEN
  MP_TAC(ISPECL [`cexp(ii * u)`; `--cexp(--ii * u)`] NORM_TRIANGLE) THEN
  REWRITE_TAC[NORM_NEG; GSYM VECTOR_SUB] THEN
  REWRITE_TAC[NORM_CEXP; RE_MUL_II; COMPLEX_MUL_LNEG; RE_NEG; REAL_NEG_NEG] THEN
  MP_TAC(SPECL [`--(Im u)`; `abs(Im u)`] REAL_EXP_MONO_LE) THEN
  MP_TAC(SPECL [`Im u`; `abs(Im u)`] REAL_EXP_MONO_LE) THEN REAL_ARITH_TAC) in
  let WH_CCOS_CSQRT_BALL_BOUND =
 prove
 (`!a w. -- &2 <= a /\ w IN ball(Cx a,&1) ==> norm(ccos(csqrt w)) <= exp(&2)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_BALL; dist] THEN STRIP_TAC THEN
  MP_TAC(ISPEC `csqrt w` WH_IM_SQ_STRIP) THEN REWRITE_TAC[CSQRT] THEN
  MP_TAC(ISPEC `Cx a - w` COMPLEX_NORM_GE_RE_IM) THEN
  REWRITE_TAC[RE_SUB; IM_SUB; RE_CX; IM_CX] THEN
  STRIP_TAC THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `exp(abs(Im(csqrt w)))` THEN
  REWRITE_TAC[WH_NORM_CCOS_CSIN_LE; REAL_EXP_MONO_LE] THEN
    ASM_REAL_ARITH_TAC) in
  let WH_CSINC_BALL_BOUND =
 prove
 (`?M. !a w. -- &2 <= a /\ w IN ball(Cx a,&1)
         ==> norm(if w = Cx(&0) then Cx(&1) else csin(csqrt w) / csqrt w) <= M`,
  MP_TAC WH_CSINC_CSQRT_HOLO THEN
  DISCH_THEN(MP_TAC o MATCH_MP HOLOMORPHIC_ON_IMP_CONTINUOUS_ON) THEN
  DISCH_THEN(MP_TAC o ISPEC `cball(vec 0:complex,&1)` o
    MATCH_MP(REWRITE_RULE[IMP_CONJ] CONTINUOUS_ON_SUBSET)) THEN
  REWRITE_TAC[SUBSET_UNIV] THEN
  DISCH_THEN(MP_TAC o MATCH_MP(REWRITE_RULE[IMP_CONJ]
    COMPACT_CONTINUOUS_IMAGE)) THEN
  REWRITE_TAC[COMPACT_CBALL] THEN DISCH_THEN(MP_TAC o MATCH_MP
    COMPACT_IMP_BOUNDED) THEN
  REWRITE_TAC[BOUNDED_POS; FORALL_IN_IMAGE; IN_CBALL_0] THEN
  DISCH_THEN(X_CHOOSE_THEN `M:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `max M (exp(&2))` THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `norm(w:complex) <= &1` THENL
   [MATCH_MP_TAC(REAL_ARITH `(x:real) <= M ==> x <= max M e`) THEN
     ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_CASES_TAC `w = Cx(&0)` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[COMPLEX_NORM_CX; REAL_ABS_NUM]) THEN
      ASM_REAL_ARITH_TAC;
    ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN `&1 <= norm(csqrt w)` ASSUME_TAC THENL
   [MP_TAC(AP_TERM `norm:complex->real` (SPEC `w:complex` CSQRT)) THEN
    REWRITE_TAC[COMPLEX_NORM_POW] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`2:num`; `norm(csqrt w)`; `&1:real`] REAL_POW_LT2) THEN
    ASM_REWRITE_TAC[NORM_POS_LE; REAL_POW_ONE; ARITH_EQ] THEN
      ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPEC `csqrt w` WH_IM_SQ_STRIP) THEN REWRITE_TAC[CSQRT] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[IN_BALL; dist]) THEN
  MP_TAC(ISPEC `Cx a - w` COMPLEX_NORM_GE_RE_IM) THEN
  REWRITE_TAC[RE_SUB; IM_SUB; RE_CX; IM_CX] THEN
  STRIP_TAC THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
  REWRITE_TAC[COMPLEX_NORM_DIV] THEN
  SUBGOAL_THEN `&0 < norm(csqrt w)` ASSUME_TAC THENL
    [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `exp(&2)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `exp(abs(Im(csqrt w)))` THEN
    REWRITE_TAC[WH_NORM_CCOS_CSIN_LE; REAL_EXP_MONO_LE] THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `max M (exp(&2)) * &1` THEN
      CONJ_TAC THENL
     [REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(SPEC `&2:real` REAL_EXP_POS_LT) THEN REAL_ARITH_TAC]]) in
  let WH_HCD_STRIP_BOUND =
 prove
 (`!G:complex->complex.
     G holomorphic_on (:complex) /\
     (?M. !a w. -- &2 <= a /\ w IN ball(Cx a,&1) ==> norm(G w) <= M)
     ==> !n. ?B. !a. -- &2 <= a
                     ==> norm(higher_complex_derivative n G (Cx a)) <= B`,
  GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC
    `M:real`)) THEN
  X_GEN_TAC `n:num` THEN ASM_CASES_TAC `n = 0` THENL
   [EXISTS_TAC `M:real` THEN ASM_REWRITE_TAC[higher_complex_derivative] THEN
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      EXISTS_TAC `a:real` THEN
    ASM_REWRITE_TAC[CENTRE_IN_BALL; REAL_LT_01];
    ALL_TAC] THEN
  EXISTS_TAC `&(FACT n) * (abs M + &1) / &1 pow n` THEN
  X_GEN_TAC `a:real` THEN DISCH_TAC THEN
  MATCH_MP_TAC CAUCHY_HIGHER_COMPLEX_DERIVATIVE_BOUND THEN
  EXISTS_TAC `Cx(&0)` THEN ASM_REWRITE_TAC[REAL_LT_01; LT_NZ] THEN REPEAT
    CONJ_TAC THENL
   [ASM_MESON_TAC[HOLOMORPHIC_ON_SUBSET; SUBSET_UNIV];
    ASM_MESON_TAC[HOLOMORPHIC_ON_IMP_CONTINUOUS_ON;
      CONTINUOUS_ON_SUBSET; SUBSET_UNIV];
    X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
    REWRITE_TAC[IN_BALL; dist; COMPLEX_SUB_LZERO; NORM_NEG] THEN
    MATCH_MP_TAC(REAL_ARITH `(x:real) <= M ==> x < abs M + &1`) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `a:real` THEN
      ASM_REWRITE_TAC[]]) in
  let WH_HCD_CHAIN =
 prove
 (`!G:complex->complex m y.
     G holomorphic_on (:complex)
     ==> ((\z. higher_complex_derivative m G (Cx(drop z))) has_vector_derivative
          higher_complex_derivative (SUC m) G (Cx y)) (at(lift y))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_REAL_COMPLEX THEN
  REWRITE_TAC[LIFT_DROP; higher_complex_derivative; ETA_AX] THEN
  REWRITE_TAC[HAS_COMPLEX_DERIVATIVE_DIFFERENTIABLE] THEN
  MATCH_MP_TAC HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT THEN EXISTS_TAC
    `(:complex)` THEN
  ASM_SIMP_TAC[HOLOMORPHIC_HIGHER_COMPLEX_DERIVATIVE; OPEN_UNIV; IN_UNIV]) in
  let WH_KC_HCD_BOUND =
 prove
 (`!n. ?B. !a. -- &2 <= a
               ==> norm(higher_complex_derivative n (\z. ccos(csqrt z))
                 (Cx a)) <= B`,
  MATCH_MP_TAC WH_HCD_STRIP_BOUND THEN BETA_TAC THEN
    REWRITE_TAC[WH_CCOS_CSQRT_HOLO] THEN
  EXISTS_TAC `exp(&2)` THEN MATCH_ACCEPT_TAC WH_CCOS_CSQRT_BALL_BOUND) in
  let WH_KS_HCD_BOUND =
 prove
 (`!n. ?B. !a. -- &2 <= a
               ==> norm(higher_complex_derivative n
                     (\z. if z = Cx(&0) then Cx(&1) else
                       csin(csqrt z) / csqrt z)
                     (Cx a)) <= B`,
  MATCH_MP_TAC WH_HCD_STRIP_BOUND THEN BETA_TAC THEN
    REWRITE_TAC[WH_CSINC_CSQRT_HOLO] THEN
  MATCH_ACCEPT_TAC WH_CSINC_BALL_BOUND) in
  let WH_CHAIN_DERIV_ZERO =
 prove
 (`!(f:real->complex) (f':complex) (x:real) (e:real) (k:complex).
     &0 < e /\ (!y. abs(y - x) < e ==> f y = k) /\
     ((\z. f(drop z)) has_vector_derivative f') (at(lift x))
     ==> f' = Cx(&0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\z. (f:real->complex)(drop z)`; `lift x`; `f':complex`; `Cx(&0)`]
   VECTOR_DERIVATIVE_UNIQUE_AT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ONCE_REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN
  MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_TRANSFORM_AT THEN
  EXISTS_TAC `\z:real^1. (k:complex)` THEN EXISTS_TAC `e:real` THEN
  ASM_REWRITE_TAC[HAS_VECTOR_DERIVATIVE_CONST] THEN
  X_GEN_TAC `z:real^1` THEN REWRITE_TAC[DIST_REAL; GSYM drop; LIFT_DROP] THEN
  DISCH_TAC THEN CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[]) in
  let WH_CHAIN_ZERO_LEFT =
 prove
 (`!(p:num->real->complex) (a:real).
     (!x. x < a ==> p 0 x = Cx(&0)) /\
     (!n y. ((\z. p n (drop z)) has_vector_derivative p (SUC n) y)
            (at(lift y)))
     ==> !n x. x < a ==> p n x = Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN INDUCT_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `x:real` THEN DISCH_TAC THEN
  MATCH_MP_TAC WH_CHAIN_DERIV_ZERO THEN
  MAP_EVERY EXISTS_TAC
   [`(p:num->real->complex) n`; `x:real`; `a - x:real`; `Cx(&0)`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_REAL_ARITH_TAC;
    X_GEN_TAC `y:real` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REAL_ARITH_TAC]) in
  let WH_CHAIN_CONST_RIGHT =
 prove
 (`!(p:num->real->complex) (a:real) (c:complex).
     (!x. a < x ==> p 0 x = c) /\
     (!n y. ((\z. p n (drop z)) has_vector_derivative p (SUC n) y)
            (at(lift y)))
     ==> !n x. a < x ==> p (SUC n) x = Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN INDUCT_TAC THEN
  X_GEN_TAC `x:real` THEN DISCH_TAC THEN
  MATCH_MP_TAC WH_CHAIN_DERIV_ZERO THENL
   [MAP_EVERY EXISTS_TAC
     [`(p:num->real->complex) 0`; `x:real`; `x - a:real`; `c:complex`];
    MAP_EVERY EXISTS_TAC
     [`(p:num->real->complex) (SUC n)`; `x:real`; `x - a:real`; `Cx(&0)`]]
  THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THEN TRY ASM_REAL_ARITH_TAC THEN
  X_GEN_TAC `y:real` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_REAL_ARITH_TAC) in
  let WH_CHAIN_BOUNDED_SUPPORT =
 prove
 (`!(f:real->complex) (a:real) (b:real).
     (!y. ?f'. ((\z. f(drop z)) has_vector_derivative f') (at(lift y))) /\
     (!x. x < a \/ b < x ==> f x = Cx(&0))
     ==> ?B. !x. norm(f x) <= B`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "d") (LABEL_TAC "z")) THEN
  SUBGOAL_THEN
   `compact(IMAGE (\z. (f:real->complex)(drop z)) (interval[lift a,lift b]))`
  MP_TAC THENL
   [MATCH_MP_TAC COMPACT_CONTINUOUS_IMAGE THEN
     REWRITE_TAC[COMPACT_INTERVAL] THEN
    MATCH_MP_TAC CONTINUOUS_AT_IMP_CONTINUOUS_ON THEN
    X_GEN_TAC `z:real^1` THEN DISCH_TAC THEN
    USE_THEN "d" (MP_TAC o SPEC `drop z`) THEN REWRITE_TAC[LIFT_DROP] THEN
    REWRITE_TAC[has_vector_derivative] THEN
    MESON_TAC[differentiable; DIFFERENTIABLE_IMP_CONTINUOUS_AT];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP COMPACT_IMP_BOUNDED) THEN
  REWRITE_TAC[BOUNDED_POS; FORALL_IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `B:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `B:real` THEN X_GEN_TAC `x:real` THEN
  ASM_CASES_TAC `x < (a:real) \/ b < x` THENL
   [ASM_SIMP_TAC[COMPLEX_NORM_CX; REAL_ABS_NUM; REAL_LT_IMP_LE];
    FIRST_X_ASSUM(MP_TAC o SPEC `lift x`) THEN
    REWRITE_TAC[IN_INTERVAL_1; LIFT_DROP] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REAL_ARITH_TAC]) in
  let WH_CUTOFF_CHAIN =
 prove
 (`?c:num->real->complex.
     (!w. c 0 w = Cx(rtheta(&3 + &2 * w))) /\
     (!n y. ((\z. c n (drop z)) has_vector_derivative c (SUC n) y)
            (at(lift y))) /\
     (!n w. w < -- &2 ==> c n w = Cx(&0)) /\
     (!n w. -- &1 < w ==> c (SUC n) w = Cx(&0)) /\
     (!n. ?B. !w. norm(c n w) <= B)`,
  X_CHOOSE_THEN `d:num->real->complex` STRIP_ASSUME_TAC RTHETA_CHAIN THEN
  MP_TAC(ISPECL [`d:num->real->complex`; `&3:real`; `&2:real`]
    AFFINE_CHAIN) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `c = \n x. Cx(&2) pow n * (d:num->real->complex) n (&3 + &2 * x)` THEN
  DISCH_TAC THEN EXISTS_TAC `c:num->real->complex` THEN
  SUBGOAL_THEN `!w. (c:num->real->complex) 0 w = Cx(rtheta(&3 + &2 * w))`
  ASSUME_TAC THENL
   [EXPAND_TAC "c" THEN ASM_REWRITE_TAC[complex_pow; COMPLEX_MUL_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n y. ((\z. (c:num->real->complex) n (drop z)) has_vector_derivative
           c (SUC n) y) (at(lift y))`
  ASSUME_TAC THENL [EXPAND_TAC "c" THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `a /\ b /\ (a /\ b ==> c) ==> a /\ b /\ c`) THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC WH_CHAIN_ZERO_LEFT THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `w:real` THEN DISCH_TAC THEN REWRITE_TAC[CX_INJ] THEN
    MATCH_MP_TAC RTHETA_ZERO THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC WH_CHAIN_CONST_RIGHT THEN EXISTS_TAC `Cx(&1)` THEN
    ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `w:real` THEN DISCH_TAC THEN REWRITE_TAC[CX_INJ] THEN
    MATCH_MP_TAC RTHETA_ONE THEN ASM_REAL_ARITH_TAC;
    STRIP_TAC THEN INDUCT_TAC THENL
     [EXISTS_TAC `&1:real` THEN ASM_REWRITE_TAC[COMPLEX_NORM_CX] THEN
      X_GEN_TAC `w:real` THEN
      MP_TAC(SPEC `&3 + &2 * (w:real)` RTHETA_BOUNDS) THEN REAL_ARITH_TAC;
      MATCH_MP_TAC WH_CHAIN_BOUNDED_SUPPORT THEN
      MAP_EVERY EXISTS_TAC [`-- &2:real`; `-- &1:real`] THEN CONJ_TAC THENL
       [X_GEN_TAC `y:real` THEN
        EXISTS_TAC `(c:num->real->complex) (SUC(SUC n)) y` THEN
        ASM_REWRITE_TAC[];
        ASM_SMT_TAC[]]]]) in
  let WH_KERNEL_CHAIN =
 prove
 (`!G:complex->complex.
     G holomorphic_on (:complex) /\
     (!n. ?B. !a. -- &2 <= a
                  ==> norm(higher_complex_derivative n G (Cx a)) <= B)
     ==> ?k:num->real->complex.
           (!w. k 0 w = Cx(rtheta(&3 + &2 * w)) * G(Cx w)) /\
           (!n y. ((\z. k n (drop z)) has_vector_derivative k (SUC n) y)
                  (at(lift y))) /\
           (!n w. w < -- &2 ==> k n w = Cx(&0)) /\
           (!n. ?B. !w. norm(k n w) <= B)`,
  GEN_TAC THEN STRIP_TAC THEN
  X_CHOOSE_THEN `c:num->real->complex` STRIP_ASSUME_TAC WH_CUTOFF_CHAIN THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `Bc:num->real` o REWRITE_RULE[SKOLEM_THM]) THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `Be:num->real` o REWRITE_RULE[SKOLEM_THM]) THEN
  EXISTS_TAC
   `\n w. vsum(0..n) (\j. Cx(&(binom(n,j))) * (c:num->real->complex) j w *
                          higher_complex_derivative (n - j) G (Cx w))` THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[VSUM_SING_NUMSEG; binom; SUB_REFL;
                    higher_complex_derivative; COMPLEX_MUL_LID];
    REPEAT GEN_TAC THEN
    MP_TAC(ISPECL
     [`c:num->real->complex`;
      `\m w. higher_complex_derivative m (G:complex->complex) (Cx w)`;
      `n:num`; `y:real`] LEIBNIZ_DERIV) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[WH_HCD_CHAIN];
    REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN
    MATCH_MP_TAC VSUM_EQ_0 THEN REWRITE_TAC[COMPLEX_VEC_0] THEN
    ASM_SIMP_TAC[COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO];
    X_GEN_TAC `n:num` THEN
    EXISTS_TAC
     `sum(0..n) (\j. &(binom(n,j)) * abs((Bc:num->real) j) *
                     abs((Be:num->real)(n - j)))` THEN
    X_GEN_TAC `w:real` THEN MATCH_MP_TAC VSUM_NORM_LE THEN
    REWRITE_TAC[FINITE_NUMSEG] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX; REAL_ABS_NUM] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_POS] THEN
    ASM_CASES_TAC `(w:real) < -- &2` THENL
     [ASM_SIMP_TAC[COMPLEX_NORM_CX; REAL_ABS_NUM; REAL_MUL_LZERO] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_ABS_POS];
      MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC[NORM_POS_LE] THEN
      CONJ_TAC THEN MATCH_MP_TAC(REAL_ARITH `(x:real) <= b ==> x <= abs b`) THEN
      ASM_SMT_TAC[REAL_NOT_LT]]]) in
  let WH_ODD_INTEGRAL_ZERO =
 prove
 (`!G:real->complex.
     (\x. G(drop x)) integrable_on (:real^1) /\ (!t. G(--t) = --(G t))
     ==> integral (:real^1) (\x. G(drop x)) = Cx(&0)`,
  REPEAT STRIP_TAC THEN MP_TAC(ISPEC `G:real->complex` INTEGRAL_REFLECT_R) THEN
  ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[INTEGRAL_NEG] THEN
  CONV_TAC COMPLEX_RING) in
  let WH_ODD_DIFF_INTEGRAL =
 prove
 (`!A B:real->complex.
     (\x. A(drop x)) integrable_on (:real^1) /\
     (\x. B(drop x)) integrable_on (:real^1) /\
     (!t. A(--t) - B(--t) = --(A t - B t))
     ==> integral (:real^1) (\x. A(drop x)) =
         integral (:real^1) (\x. B(drop x))`,
  REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[GSYM COMPLEX_SUB_0] THEN
  W(MP_TAC o PART_MATCH (rand o rand) INTEGRAL_SUB o lhand o snd) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[] THEN
  MP_TAC(ISPEC `\t. (A:real->complex) t - B t` WH_ODD_INTEGRAL_ZERO) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC INTEGRABLE_SUB THEN ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]]) in
  let WH_KC_REAL =
 prove
 (`!t. ccos(csqrt(Cx(t pow 2))) = Cx(cos t)`,
  GEN_TAC THEN
  SIMP_TAC[CSQRT_CX; REAL_LE_POW_2; POW_2_SQRT_ABS; GSYM CX_COS; CX_INJ] THEN
  REWRITE_TAC[real_abs] THEN COND_CASES_TAC THEN REWRITE_TAC[COS_NEG]) in
  let WH_KS_REAL =
 prove
 (`!t. Cx t * (if Cx(t pow 2) = Cx(&0) then Cx(&1)
               else csin(csqrt(Cx(t pow 2))) / csqrt(Cx(t pow 2))) =
       Cx(sin t)`,
  GEN_TAC THEN ASM_CASES_TAC `(t:real) = &0` THEN
  ASM_REWRITE_TAC[COMPLEX_MUL_LZERO; SIN_0; CX_INJ; REAL_POW_EQ_0] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  SIMP_TAC[CSQRT_CX; REAL_LE_POW_2; POW_2_SQRT_ABS; GSYM CX_SIN;
           GSYM CX_DIV; GSYM CX_MUL; CX_INJ] THEN
  REWRITE_TAC[real_abs] THEN COND_CASES_TAC THEN REWRITE_TAC[SIN_NEG] THEN
  UNDISCH_TAC `~((t:real) = &0)` THEN CONV_TAC REAL_FIELD) in
  let WH_KERNEL_PRODUCT_ABSINT =
 prove
 (`!(k:real->complex) (g:real->complex) (c:real).
     (\z. k(drop z)) continuous_on (:real^1) /\ (?B. !w. norm(k w) <= B) /\
     (\z. g(drop z)) absolutely_integrable_on (:real^1)
     ==> (\t. k(c * drop t pow 2) * g(drop t))
         absolutely_integrable_on (:real^1)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
    (X_CHOOSE_TAC `B:real`) ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`( * ):complex->complex->complex`;
                 `\t:real^1. (k:real->complex)(c * drop t pow 2)`;
                 `\z:real^1. (g:real->complex)(drop z)`; `(:real^1)`]
    ABSOLUTELY_INTEGRABLE_BOUNDED_MEASURABLE_PRODUCT) THEN
  ASM_REWRITE_TAC[BILINEAR_COMPLEX_MUL] THEN DISCH_THEN MATCH_MP_TAC THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_IMP_MEASURABLE_ON THEN
    SUBGOAL_THEN
     `(\t:real^1. (k:real->complex)(c * drop t pow 2)) =
      (\z. k(drop z)) o (\t. lift(c * drop t pow 2))`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM; LIFT_DROP]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN
    CONJ_TAC THENL [ALL_TAC; ASM_MESON_TAC[CONTINUOUS_ON_SUBSET; SUBSET_UNIV]]
    THEN REWRITE_TAC[LIFT_CMUL] THEN MATCH_MP_TAC CONTINUOUS_ON_CMUL THEN
    MATCH_MP_TAC CONTINUOUS_ON_LIFT_POW THEN
    REWRITE_TAC[LIFT_DROP; CONTINUOUS_ON_ID];
    REWRITE_TAC[BOUNDED_POS; FORALL_IN_IMAGE; IN_UNIV] THEN
    EXISTS_TAC `abs (B:real) + &1` THEN CONJ_TAC THENL
      [REAL_ARITH_TAC; ALL_TAC] THEN
    X_GEN_TAC `t:real^1` THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `c * drop t pow 2`) THEN REAL_ARITH_TAC]) in
  let WH_INVERT_EVEN =
 prove
 (`!(k1:real->complex) (k2:real->complex) (h:real->complex) (x:real).
     (!w. k1 w = Cx(rtheta(&3 + &2 * w)) * ccos(csqrt(Cx w))) /\
     (\z. k1(drop z)) continuous_on (:real^1) /\ (?B. !w. norm(k1 w) <= B) /\
     (\z. k2(drop z)) continuous_on (:real^1) /\ (?B. !w. norm(k2 w) <= B) /\
     schwartz h /\ (!u. h(--u) = h u)
     ==> Cx(inv(sqrt(&2 * pi))) *
         integral (:real^1)
          (\t. (k1(x pow 2 * drop t pow 2) +
                ii * Cx(drop t) * k2(x pow 2 * drop t pow 2)) *
               fourier h (drop t)) = h x`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!u. (k1:real->complex)(x pow 2 * u pow 2) = Cx(cos(x * u))`
  (LABEL_TAC "kc") THENL
   [GEN_TAC THEN ASM_REWRITE_TAC[GSYM REAL_POW_MUL] THEN
    SIMP_TAC[RTHETA_ONE; REAL_LE_POW_2; COMPLEX_MUL_LID; WH_KC_REAL;
             REAL_ARITH `&0 <= (a:real) ==> &1 <= &3 + &2 * a`];
    ALL_TAC] THEN
  SUBGOAL_THEN `!u. fourier (h:real->complex) (--u) = fourier h u`
  (LABEL_TAC "fr") THENL
   [GEN_TAC THEN REWRITE_TAC[GSYM FOURIER_REFLECT] THEN
    ASM_REWRITE_TAC[ETA_AX];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV
    [GSYM(MATCH_MP FOURIER_284C_INVERSION th)]) THEN
  AP_TERM_TAC THEN
  MP_TAC(ISPECL
   [`\u. ((k1:real->complex)(x pow 2 * u pow 2) +
          ii * Cx u * (k2:real->complex)(x pow 2 * u pow 2)) *
         fourier (h:real->complex) u`;
    `\u. cexp(ii * Cx x * Cx u) * fourier (h:real->complex) u`]
   WH_ODD_DIFF_INTEGRAL) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE THEN
    REWRITE_TAC[COMPLEX_ADD_RDISTRIB] THEN
    MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_ADD THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`k1:real->complex`; `fourier (h:real->complex)`;
                     `(x:real) pow 2`] WH_KERNEL_PRODUCT_ABSINT) THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_SMT_TAC[SCHWARTZ_FHAT_ABSINT];
      REWRITE_TAC[COMPLEX_RING
       `(ii * a * b) * c = ii * (b * (a * c))`] THEN
      MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_COMPLEX_LMUL THEN
      MP_TAC(ISPECL [`k2:real->complex`;
                     `\u. Cx u * fourier (h:real->complex) u`;
                     `(x:real) pow 2`] WH_KERNEL_PRODUCT_ABSINT) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
      MP_TAC(MATCH_MP SCHWARTZ_ABSINT (MATCH_MP SCHWARTZ_MUL_X
       (MATCH_MP SCHWARTZ_FOURIER (ASSUME `schwartz (h:real->complex)`)))) THEN
      REWRITE_TAC[]];
    MATCH_MP_TAC FOURIER_INV_MODULATED_INTEGRABLE THEN
    ASM_SIMP_TAC[SCHWARTZ_FHAT_ABSINT];
    X_GEN_TAC `t:real` THEN
    REWRITE_TAC[CEXP_EULER; GSYM CX_MUL; GSYM CX_COS; GSYM CX_SIN;
                REAL_MUL_RNEG; COS_NEG; SIN_NEG; REAL_POW_NEG; ARITH] THEN
    USE_THEN "kc" (fun kc -> USE_THEN "fr" (fun fr -> REWRITE_TAC[kc; fr]))
    THEN REWRITE_TAC[CX_NEG] THEN CONV_TAC COMPLEX_RING]) in
  let WH_INVERT_ODD =
 prove
 (`!(k1:real->complex) (k2:real->complex) (h:real->complex) (x:real).
     (!w. k1 w = Cx(rtheta(&3 + &2 * w)) * ccos(csqrt(Cx w))) /\
     (!w. k2 w = Cx(rtheta(&3 + &2 * w)) *
                 (if Cx w = Cx(&0) then Cx(&1)
                  else csin(csqrt(Cx w)) / csqrt(Cx w))) /\
     (\z. k1(drop z)) continuous_on (:real^1) /\ (?B. !w. norm(k1 w) <= B) /\
     (\z. k2(drop z)) continuous_on (:real^1) /\ (?B. !w. norm(k2 w) <= B) /\
     schwartz h /\ (!u. h(--u) = --(h u))
     ==> Cx x *
         (Cx(inv(sqrt(&2 * pi))) *
          integral (:real^1)
           (\t. (k1(x pow 2 * drop t pow 2) +
                 ii * Cx(drop t) * k2(x pow 2 * drop t pow 2)) *
                fourier h (drop t))) = h x`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!u. (k1:real->complex)(x pow 2 * u pow 2) = Cx(cos(x * u))`
  (LABEL_TAC "kc") THENL
   [GEN_TAC THEN ASM_REWRITE_TAC[GSYM REAL_POW_MUL] THEN
    SIMP_TAC[RTHETA_ONE; REAL_LE_POW_2; COMPLEX_MUL_LID; WH_KC_REAL;
             REAL_ARITH `&0 <= (a:real) ==> &1 <= &3 + &2 * a`];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u. Cx x * Cx u * (k2:real->complex)(x pow 2 * u pow 2) = Cx(sin(x * u))`
  (LABEL_TAC "ks") THENL
   [GEN_TAC THEN ASM_REWRITE_TAC[GSYM REAL_POW_MUL] THEN
    SIMP_TAC[RTHETA_ONE; REAL_LE_POW_2; COMPLEX_MUL_LID;
             REAL_ARITH `&0 <= (a:real) ==> &1 <= &3 + &2 * a`] THEN
    REWRITE_TAC[COMPLEX_MUL_ASSOC; GSYM CX_MUL; WH_KS_REAL];
    ALL_TAC] THEN
  SUBGOAL_THEN `!u. fourier (h:real->complex) (--u) = --fourier h u`
  (LABEL_TAC "fr") THENL
   [GEN_TAC THEN REWRITE_TAC[GSYM FOURIER_REFLECT] THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`h:real->complex`; `--Cx(&1)`; `u:real`] FOURIER_LMUL) THEN
    REWRITE_TAC[COMPLEX_MUL_LNEG; COMPLEX_MUL_LID] THEN
    DISCH_THEN MATCH_MP_TAC THEN MATCH_MP_TAC SCHWARTZ_MOD_INT THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\t. ((k1:real->complex)(x pow 2 * drop t pow 2) +
          ii * Cx(drop t) * (k2:real->complex)(x pow 2 * drop t pow 2)) *
         fourier (h:real->complex) (drop t)) integrable_on (:real^1)`
  (LABEL_TAC "ai") THENL
   [MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE THEN
    REWRITE_TAC[COMPLEX_ADD_RDISTRIB] THEN
    MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_ADD THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`k1:real->complex`; `fourier (h:real->complex)`;
                     `(x:real) pow 2`] WH_KERNEL_PRODUCT_ABSINT) THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_SMT_TAC[SCHWARTZ_FHAT_ABSINT];
      REWRITE_TAC[COMPLEX_RING
       `(ii * a * b) * c = ii * (b * (a * c))`] THEN
      MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_COMPLEX_LMUL THEN
      MP_TAC(ISPECL [`k2:real->complex`;
                     `\u. Cx u * fourier (h:real->complex) u`;
                     `(x:real) pow 2`] WH_KERNEL_PRODUCT_ABSINT) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
      MP_TAC(MATCH_MP SCHWARTZ_ABSINT (MATCH_MP SCHWARTZ_MUL_X
       (MATCH_MP SCHWARTZ_FOURIER (ASSUME `schwartz (h:real->complex)`)))) THEN
      REWRITE_TAC[]];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV
    [GSYM(MATCH_MP FOURIER_284C_INVERSION th)]) THEN
  GEN_REWRITE_TAC LAND_CONV
   [COMPLEX_RING `a * (c * i) = c * (a * i:complex)`] THEN
  AP_TERM_TAC THEN
  USE_THEN "ai" (fun ai -> REWRITE_TAC[GSYM(MATCH_MP INTEGRAL_COMPLEX_LMUL ai)])
  THEN REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`\u. Cx x * (((k1:real->complex)(x pow 2 * u pow 2) +
          ii * Cx u * (k2:real->complex)(x pow 2 * u pow 2)) *
         fourier (h:real->complex) u)`;
    `\u. cexp(ii * Cx x * Cx u) * fourier (h:real->complex) u`]
   WH_ODD_DIFF_INTEGRAL) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC INTEGRABLE_COMPLEX_LMUL THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC FOURIER_INV_MODULATED_INTEGRABLE THEN
    ASM_SIMP_TAC[SCHWARTZ_FHAT_ABSINT];
    X_GEN_TAC `t:real` THEN
    USE_THEN "ks" (fun ks -> MP_TAC(SPEC `t:real` ks) THEN
                             MP_TAC(SPEC `--t:real` ks)) THEN
    REWRITE_TAC[CEXP_EULER; GSYM CX_MUL; GSYM CX_COS; GSYM CX_SIN;
                REAL_MUL_RNEG; COS_NEG; SIN_NEG; REAL_POW_NEG; ARITH] THEN
    USE_THEN "kc" (fun kc -> USE_THEN "fr" (fun fr -> REWRITE_TAC[kc; fr]))
    THEN REWRITE_TAC[CX_NEG] THEN CONV_TAC COMPLEX_RING]) in
  let WH_RAW_ABSINT =
 prove
 (`!(k1:real->complex) (k2:real->complex) (h:real->complex) (c:real).
     (\z. k1(drop z)) continuous_on (:real^1) /\ (?B. !w. norm(k1 w) <= B) /\
     (\z. k2(drop z)) continuous_on (:real^1) /\ (?B. !w. norm(k2 w) <= B) /\
     schwartz h
     ==> (\t. (k1(c * drop t pow 2) + ii * Cx(drop t) * k2(c * drop t pow 2)) *
              fourier h (drop t)) absolutely_integrable_on (:real^1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[COMPLEX_ADD_RDISTRIB] THEN
  MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_ADD THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`k1:real->complex`; `fourier (h:real->complex)`;
                   `c:real`] WH_KERNEL_PRODUCT_ABSINT) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_MESON_TAC[SCHWARTZ_FHAT_ABSINT];
    REWRITE_TAC[COMPLEX_RING `(ii * a * b) * c = ii * (b * (a * c))`] THEN
    MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_COMPLEX_LMUL THEN
    MP_TAC(ISPECL [`k2:real->complex`;
                   `\u. Cx u * fourier (h:real->complex) u`;
                   `c:real`] WH_KERNEL_PRODUCT_ABSINT) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    MP_TAC(MATCH_MP SCHWARTZ_ABSINT (MATCH_MP SCHWARTZ_MUL_X
     (MATCH_MP SCHWARTZ_FOURIER (ASSUME `schwartz (h:real->complex)`)))) THEN
    REWRITE_TAC[]]) in
  let WH_FOURIER_LINEAR =
 prove
 (`!(h:real->complex) (g:real->complex) (a:complex) (b:complex) (u:real).
     schwartz h /\ schwartz g
     ==> fourier (\x. a * h x + b * g x) u = a * fourier h u + b * fourier g u`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\x. a * (h:real->complex) x`; `\x. b * (g:real->complex) x`;
                 `u:real`] FOURIER_ADD) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`\x. a * (h:real->complex) x`; `u:real`]
        SCHWARTZ_MOD_INT);
      MP_TAC(ISPECL [`\x. b * (g:real->complex) x`; `u:real`]
        SCHWARTZ_MOD_INT)] THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[SCHWARTZ_CMUL];
    DISCH_THEN SUBST1_TAC] THEN
  BINOP_TAC THEN MATCH_MP_TAC FOURIER_LMUL THEN MATCH_MP_TAC
    SCHWARTZ_MOD_INT THEN
  ASM_REWRITE_TAC[]) in
  let WH_RAW_LINEAR =
 prove
 (`!(k1:real->complex) (k2:real->complex) (h:real->complex) (g:real->complex)
    (a:complex) (b:complex) (c:real).
     (\z. k1(drop z)) continuous_on (:real^1) /\ (?B. !w. norm(k1 w) <= B) /\
     (\z. k2(drop z)) continuous_on (:real^1) /\ (?B. !w. norm(k2 w) <= B) /\
     schwartz h /\ schwartz g
     ==> integral (:real^1)
          (\t. (k1(c * drop t pow 2) + ii * Cx(drop t) * k2(c * drop t pow 2)) *
               fourier (\x. a * h x + b * g x) (drop t)) =
         a * integral (:real^1)
              (\t. (k1(c * drop t pow 2) +
                    ii * Cx(drop t) * k2(c * drop t pow 2)) *
                   fourier h (drop t)) +
         b * integral (:real^1)
              (\t. (k1(c * drop t pow 2) +
                    ii * Cx(drop t) * k2(c * drop t pow 2)) *
                   fourier g (drop t))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k1:real->complex`; `k2:real->complex`; `h:real->complex`;
                 `c:real`] WH_RAW_ABSINT) THEN
  MP_TAC(ISPECL [`k1:real->complex`; `k2:real->complex`; `g:real->complex`;
                 `c:real`] WH_RAW_ABSINT) THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT(DISCH_THEN(ASSUME_TAC o MATCH_MP ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE))
  THEN ASM_SIMP_TAC[WH_FOURIER_LINEAR] THEN
  REWRITE_TAC[COMPLEX_RING
   `k * (a * x + b * y) = a * (k * x) + b * (k * y:complex)`] THEN
  ASM_SIMP_TAC[INTEGRAL_ADD; INTEGRAL_COMPLEX_LMUL; INTEGRABLE_COMPLEX_LMUL]) in
  let WH_RAW_DECOMP =
 prove
 (`!(k1:real->complex) (k2:real->complex) (h:real->complex) (x:real).
     (!w. k1 w = Cx(rtheta(&3 + &2 * w)) * ccos(csqrt(Cx w))) /\
     (!w. k2 w = Cx(rtheta(&3 + &2 * w)) *
                 (if Cx w = Cx(&0) then Cx(&1)
                  else csin(csqrt(Cx w)) / csqrt(Cx w))) /\
     (\z. k1(drop z)) continuous_on (:real^1) /\ (?B. !w. norm(k1 w) <= B) /\
     (\z. k2(drop z)) continuous_on (:real^1) /\ (?B. !w. norm(k2 w) <= B) /\
     schwartz h /\ ~(x = &0)
     ==> Cx(inv(sqrt(&2 * pi))) *
         integral (:real^1)
          (\t. (k1(x pow 2 * drop t pow 2) +
                ii * Cx(drop t) * k2(x pow 2 * drop t pow 2)) *
               fourier h (drop t)) =
         Cx(inv(&2)) * (h x + h(--x)) +
         (Cx(inv(&2)) * (h x - h(--x))) / Cx x`,
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  ABBREV_TAC `he = \u:real. Cx(inv(&2)) * ((h:real->complex) u + h(--u))` THEN
  ABBREV_TAC `ho = \u:real. Cx(inv(&2)) * ((h:real->complex) u - h(--u))` THEN
  SUBGOAL_THEN `schwartz (he:real->complex) /\ schwartz (ho:real->complex)`
  STRIP_ASSUME_TAC THENL
  [MAP_EVERY EXPAND_TAC ["he"; "ho"] THEN CONJ_TAC THEN
   MATCH_MP_TAC SCHWARTZ_CMUL THEN
   ASM_SIMP_TAC[SCHWARTZ_ADD; SCHWARTZ_SUB; SCHWARTZ_REFLECT]; ALL_TAC] THEN
  SUBGOAL_THEN `(!u. (he:real->complex)(--u) = he u) /\
                (!u. (ho:real->complex)(--u) = --(ho u))` STRIP_ASSUME_TAC THENL
  [MAP_EVERY EXPAND_TAC ["he"; "ho"] THEN REWRITE_TAC[REAL_NEG_NEG] THEN
   CONJ_TAC THEN GEN_TAC THEN CONV_TAC COMPLEX_RING; ALL_TAC] THEN
  MP_TAC(ISPECL [`k1:real->complex`; `k2:real->complex`; `he:real->complex`;
                 `x:real`] WH_INVERT_EVEN) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  MP_TAC(ISPECL [`k1:real->complex`; `k2:real->complex`; `ho:real->complex`;
                 `x:real`] WH_INVERT_ODD) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  MP_TAC(ISPECL [`k1:real->complex`; `k2:real->complex`; `he:real->complex`;
                 `ho:real->complex`; `Cx(&1)`; `Cx(&1)`; `(x:real) pow 2`]
         WH_RAW_LINEAR) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(\u:real. Cx(&1) * (he:real->complex) u + Cx(&1) * ho u) = h`
  SUBST1_TAC THENL
  [MAP_EVERY EXPAND_TAC ["he"; "ho"] THEN REWRITE_TAC[FUN_EQ_THM] THEN
   GEN_TAC THEN
   REWRITE_TAC[COMPLEX_RING `Cx(&1) * c * (a + b) + Cx(&1) * c * (a - b) =
                             (Cx(&2) * c) * a`; GSYM CX_MUL] THEN
   CONV_TAC REAL_RAT_REDUCE_CONV THEN REWRITE_TAC[COMPLEX_MUL_LID];
   DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN `Cx(inv(&2)) * ((h:real->complex) x + h(--x)) +
                (Cx(inv(&2)) * (h x - h(--x))) / Cx x =
                (he:real->complex) x + ho x / Cx x` SUBST1_TAC THENL
  [MAP_EVERY EXPAND_TAC ["he"; "ho"] THEN REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC(COMPLEX_FIELD
   `!C a b ex ox xx:complex. ~(xx = Cx(&0)) /\ C * a = ex /\ xx * (C * b) = ox
        ==> C * (Cx(&1) * a + Cx(&1) * b) = ex + ox / xx`) THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  ASM_REWRITE_TAC[CX_INJ]) in
  let WH_RAW_SUPPORT =
 prove
 (`!(k1:real->complex) (k2:real->complex) (h:real->complex) (R:real) (y:real).
     (!w. k1 w = Cx(rtheta(&3 + &2 * w)) * ccos(csqrt(Cx w))) /\
     (!w. k2 w = Cx(rtheta(&3 + &2 * w)) *
                 (if Cx w = Cx(&0) then Cx(&1)
                  else csin(csqrt(Cx w)) / csqrt(Cx w))) /\
     (\z. k1(drop z)) continuous_on (:real^1) /\ (?B. !w. norm(k1 w) <= B) /\
     (\z. k2(drop z)) continuous_on (:real^1) /\ (?B. !w. norm(k2 w) <= B) /\
     schwartz h /\ &0 <= R /\ (!u. R < abs u ==> h u = Cx(&0)) /\
     R pow 2 < y
     ==> Cx(inv(sqrt(&2 * pi))) *
         integral (:real^1)
          (\t. (k1(y * drop t pow 2) + ii * Cx(drop t) * k2(y * drop t pow 2)) *
               fourier h (drop t)) = Cx(&0)`,
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  SUBGOAL_THEN `(R:real) < sqrt y /\ sqrt y pow 2 = y` STRIP_ASSUME_TAC THENL
  [CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LT_RSQRT THEN FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC SQRT_POW_2 THEN
    MAP_EVERY UNDISCH_TAC [`&0 <= (R:real)`; `(R:real) pow 2 < y`] THEN
    MP_TAC(SPEC `R:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k1:real->complex`; `k2:real->complex`; `h:real->complex`;
                 `sqrt y`] WH_RAW_DECOMP) THEN
  ANTS_TAC THENL
  [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
   MAP_EVERY UNDISCH_TAC [`&0 <= (R:real)`; `R < sqrt y`] THEN REAL_ARITH_TAC;
   ALL_TAC] THEN
  REWRITE_TAC[ASSUME `sqrt y pow 2 = y`] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `(h:real->complex)(sqrt y) = Cx(&0) /\ h(--sqrt y) = Cx(&0)`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
  [CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[REAL_ABS_NEG] THEN
   MAP_EVERY UNDISCH_TAC [`&0 <= (R:real)`; `R < sqrt y`] THEN REAL_ARITH_TAC;
   REWRITE_TAC[COMPLEX_ADD_RID; COMPLEX_SUB_REFL; COMPLEX_MUL_RZERO;
               complex_div; COMPLEX_MUL_LZERO]]) in
  let WH_SMOOTH1_VD =
  let WH_HP1_VD = prove
   (`!f:real^1->real^E x.
        f differentiable (at x)
        ==> (f has_vector_derivative higher_partial [1] f x) (at x)`,
    REPEAT GEN_TAC THEN
    REWRITE_TAC[FRECHET_DERIVATIVE_WORKS; higher_partial; has_vector_derivative]
      THEN
    ABBREV_TAC `D = frechet_derivative (f:real^1->real^E) (at x)` THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `(\u:real^1. drop u % (D:real^1->real^E)(basis 1)) = D`
     (fun th -> ASM_REWRITE_TAC[th]) THEN
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `u:real^1` THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o REWRITE_RULE[has_derivative]) THEN
    DISCH_THEN(MP_TAC o SPECL [`drop(u:real^1)`; `basis 1:real^1`] o
               MATCH_MP LINEAR_CMUL) THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN AP_TERM_TAC THEN
    REWRITE_TAC[CART_EQ; DIMINDEX_1; FORALL_1; VECTOR_MUL_COMPONENT; drop] THEN
    SIMP_TAC[BASIS_COMPONENT; DIMINDEX_1; LE_REFL; REAL_MUL_RID]) in
  prove
   (`!f:real^1->real^E.
        smooth_on (:real^1) f
        ==> (!x. (f has_vector_derivative higher_partial [1] f x) (at x)) /\
            (!x. vector_derivative f (at x) = higher_partial [1] f x) /\
            (higher_partial [1] f) continuous_on (:real^1)`,
    GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `!x. ((f:real^1->real^E) has_vector_derivative
                       higher_partial [1] f x) (at x)` ASSUME_TAC THENL
     [GEN_TAC THEN MATCH_MP_TAC WH_HP1_VD THEN
      MATCH_MP_TAC SMOOTH_ON_IMP_DIFFERENTIABLE_AT THEN
      EXISTS_TAC `(:real^1)` THEN ASM_REWRITE_TAC[OPEN_UNIV; IN_UNIV];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [GEN_TAC THEN MATCH_MP_TAC VECTOR_DERIVATIVE_AT THEN ASM_REWRITE_TAC[];
      FIRST_X_ASSUM(MP_TAC o SPEC `[1]:num list` o REWRITE_RULE[smooth_on]) THEN
      REWRITE_TAC[ALL; DIMINDEX_1; LE_REFL] THEN SIMP_TAC[]]) in
  let WH_SMOOTH_SCHWARTZ =
 prove
 (`!f:real^1->complex.
        smooth_on (:real^1) f /\
        (?k. compact k /\ !x. ~(x IN k) ==> f x = Cx(&0))
        ==> ?R. &0 < R /\ (!x. R < abs x ==> f(lift x) = Cx(&0)) /\
                schwartz (\x. f(lift x))`,
  GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `k:real^1->bool` STRIP_ASSUME_TAC)) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP COMPACT_IMP_BOUNDED) THEN
  REWRITE_TAC[BOUNDED_POS] THEN
  DISCH_THEN(X_CHOOSE_THEN `R:real` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `!l x. R < abs x
                ==> higher_partial l (f:real^1->complex) (lift x) = Cx(&0)`
  ASSUME_TAC THENL
  [REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN
   MATCH_MP_TAC HIGHER_PARTIAL_EQ_0_OUTSIDE_CLOSURE_SUPPORT THEN DISCH_TAC THEN
   SUBGOAL_THEN `closure {y | ~((f:real^1->complex) y = vec 0)} SUBSET k`
   MP_TAC THENL
   [MATCH_MP_TAC CLOSURE_MINIMAL THEN ASM_SIMP_TAC[COMPACT_IMP_CLOSED] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM; COMPLEX_VEC_0] THEN ASM_MESON_TAC[];
    REWRITE_TAC[SUBSET] THEN DISCH_THEN(MP_TAC o SPEC `lift x`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `lift x`) THEN
    ASM_REWRITE_TAC[NORM_LIFT] THEN ASM_REAL_ARITH_TAC];
   ALL_TAC] THEN
  EXISTS_TAC `R:real` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
  [GEN_TAC THEN DISCH_TAC THEN
   FIRST_X_ASSUM(MP_TAC o SPECL [`[]:num list`; `x:real`]) THEN
   ASM_REWRITE_TAC[higher_partial];
   ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\n x. higher_partial (REPLICATE n 1) (f:real^1->complex) (lift x)`;
    `R:real`] COMPACT_SUPPORT_SMOOTH_IMP_SCHWARTZ) THEN
  REWRITE_TAC[REPLICATE; higher_partial; LIFT_DROP; ETA_AX] THEN
  ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
  REPEAT CONJ_TAC THENL
  [ASM_REAL_ARITH_TAC;
   REPEAT GEN_TAC THEN
   MP_TAC(ISPEC `higher_partial (REPLICATE n 1) (f:real^1->complex)`
     WH_SMOOTH1_VD) THEN
   ANTS_TAC THENL
   [MATCH_MP_TAC SMOOTH_ON_HIGHER_PARTIAL THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[DIMINDEX_1] THEN SPEC_TAC(`n:num`,`n:num`) THEN
    INDUCT_TAC THEN ASM_REWRITE_TAC[REPLICATE; ALL; LE_REFL];
    DISCH_THEN(MP_TAC o SPEC `lift x` o CONJUNCT1) THEN
    REWRITE_TAC[higher_partial]];
   REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC]) in
  let WH_PARAM_CHAIN =
  let WH_VD_RMUL = prove
   (`!(f:real^1->complex) f' c x.
        (f has_vector_derivative f') (at x)
        ==> ((\x. f x * c) has_vector_derivative (f' * c)) (at x)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`( * ):complex->complex->complex`; `f:real^1->complex`;
                   `\x:real^1. (c:complex)`; `f':complex`; `vec 0:complex`;
                   `x:real^1`] HAS_VECTOR_DERIVATIVE_BILINEAR_AT) THEN
    ASM_REWRITE_TAC[HAS_VECTOR_DERIVATIVE_CONST; BILINEAR_COMPLEX_MUL] THEN
    REWRITE_TAC[COMPLEX_VEC_0; COMPLEX_MUL_RZERO; COMPLEX_ADD_LID]) in
  prove
  (`!(k:num->real->complex) (g:real->complex).
      (!n y. ((\z. k n (drop z)) has_vector_derivative k (SUC n) y)
             (at(lift y))) /\
      (!n. ?B. !w. norm(k n w) <= B) /\
      (!n. (\t. Cx(drop t pow 2) pow n * g(drop t))
           absolutely_integrable_on (:real^1))
      ==> ?r:num->real->complex.
            (!y. r 0 y =
                 integral (:real^1) (\t. k 0 (y * drop t pow 2) * g(drop t))) /\
            (!n y. ((\z. r n (drop z)) has_vector_derivative r (SUC n) y)
                   (at(lift y)))`,
   REPEAT GEN_TAC THEN STRIP_TAC THEN
   EXISTS_TAC `\n y. integral (:real^1)
      (\t. (k:num->real->complex) n (y * drop t pow 2) *
           (Cx(drop t pow 2) pow n * (g:real->complex)(drop t)))` THEN
   REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[complex_pow; COMPLEX_MUL_LID]; ALL_TAC] THEN
   MAP_EVERY X_GEN_TAC [`n:num`; `y:real`] THEN
   SUBGOAL_THEN `!m. (\z. (k:num->real->complex) m (drop z)) continuous_on
                     (:real^1)` ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC CONTINUOUS_AT_IMP_CONTINUOUS_ON THEN
    X_GEN_TAC `z:real^1` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPECL [`m:num`; `drop z`]) THEN
    REWRITE_TAC[LIFT_DROP; has_vector_derivative] THEN
    MESON_TAC[differentiable; DIFFERENTIABLE_IMP_CONTINUOUS_AT]; ALL_TAC] THEN
   SUBGOAL_THEN `!m c. (\t. (k:num->real->complex) m (c * drop t pow 2) *
                       (Cx(drop t pow 2) pow m * (g:real->complex)(drop t)))
                      absolutely_integrable_on (:real^1)` ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN
    MP_TAC(ISPECL [`(k:num->real->complex) m`;
                   `\t. Cx(t pow 2) pow m * (g:real->complex) t`; `c:real`]
           WH_KERNEL_PRODUCT_ABSINT) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
   FIRST_ASSUM(X_CHOOSE_TAC `B:real` o SPEC `SUC n`) THEN
   MP_TAC(ISPECL
    [`\y x. (k:num->real->complex) n (y * x pow 2) *
            (Cx(x pow 2) pow n * (g:real->complex) x)`;
     `\y x. (k:num->real->complex) (SUC n) (y * x pow 2) *
            (Cx(x pow 2) pow (SUC n) * (g:real->complex) x)`;
     `\x. B * norm(Cx(x pow 2) pow (SUC n) * (g:real->complex) x)`;
     `y:real`] DIFF_UNDER_INTEGRAL) THEN
   REWRITE_TAC[] THEN ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
   REPEAT CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`u:real`; `x:real`] THEN
    SUBGOAL_THEN
     `(k:num->real->complex) (SUC n) (u * x pow 2) *
      (Cx(x pow 2) pow (SUC n) * (g:real->complex) x) =
      (x pow 2 % k (SUC n) (u * x pow 2)) * (Cx(x pow 2) pow n * g x)`
    SUBST1_TAC THENL
    [REWRITE_TAC[COMPLEX_CMUL; complex_pow] THEN CONV_TAC COMPLEX_RING;
     ALL_TAC] THEN
    MATCH_MP_TAC WH_VD_RMUL THEN
    MP_TAC(ISPECL [`(k:num->real->complex) n`;
                   `(k:num->real->complex) (SUC n) (u * x pow 2)`;
                   `&0:real`; `(x:real) pow 2`; `u:real`]
                     AFFINE_CHAIN_STEP) THEN
    REWRITE_TAC[REAL_ARITH `!z. &0 + (x:real) pow 2 * z = z * x pow 2`] THEN
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`u:real`; `x:real`] THEN
    REWRITE_TAC[COMPLEX_NORM_MUL] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
    ASM_SIMP_TAC[REAL_LE_MUL; NORM_POS_LE];
    REWRITE_TAC[LIFT_CMUL] THEN MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_CMUL THEN
    MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_NORM THEN ASM_REWRITE_TAC[]]) in
  let WH_CHAIN_CONT =
 prove
 (`!k:num->real->complex.
      (!n y. ((\z. k n (drop z)) has_vector_derivative k (SUC n) y)
             (at(lift y)))
      ==> !m. (\z. k m (drop z)) continuous_on (:real^1)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTINUOUS_AT_IMP_CONTINUOUS_ON THEN
  X_GEN_TAC `z:real^1` THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o SPECL [`m:num`; `drop z`]) THEN
  REWRITE_TAC[LIFT_DROP; has_vector_derivative] THEN
  MESON_TAC[differentiable; DIFFERENTIABLE_IMP_CONTINUOUS_AT]) in
  let WH_XPOW_ABSINT =
 prove
 (`!ph:real->complex.
      schwartz ph
      ==> !m. (\t. Cx(drop t) pow m * ph(drop t)) absolutely_integrable_on
              (:real^1)`,
  GEN_TAC THEN DISCH_THEN(X_CHOOSE_THEN `gg:num->real->complex`
    STRIP_ASSUME_TAC o MATCH_MP XPOW_SCHWARTZ_SEQ) THEN
  SUBGOAL_THEN `!m. (gg:num->real->complex) m = \t. Cx t pow m * ph t`
  ASSUME_TAC THENL
  [INDUCT_TAC THEN ASM_REWRITE_TAC[complex_pow; COMPLEX_MUL_LID; ETA_AX] THEN
   REWRITE_TAC[FUN_EQ_THM; COMPLEX_MUL_ASSOC]; ALL_TAC] THEN
  GEN_TAC THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP SCHWARTZ_ABSINT o SPEC `m:num`) THEN
  ASM_REWRITE_TAC[]) in
  let WH_RAW_CHAIN =
  let WH_VD_LMUL = prove
   (`!(f:real^1->complex) f' a x.
        (f has_vector_derivative f') (at x)
        ==> ((\x. a * f x) has_vector_derivative (a * f')) (at x)`,
    (* Multivariate/canal.ml *)
    REWRITE_TAC[HAS_VECTOR_DERIVATIVE_COMPLEX_LMUL]) in
  prove
  (`!(k1:num->real->complex) (k2:num->real->complex) (h:real->complex).
      (!n y. ((\z. k1 n (drop z)) has_vector_derivative k1 (SUC n) y)
             (at(lift y))) /\
      (!n. ?B. !w. norm(k1 n w) <= B) /\
      (!n y. ((\z. k2 n (drop z)) has_vector_derivative k2 (SUC n) y)
             (at(lift y))) /\
      (!n. ?B. !w. norm(k2 n w) <= B) /\
      schwartz h
      ==> ?r:num->real->complex.
            (!y. r 0 y =
                 Cx(inv(sqrt(&2 * pi))) *
                 integral (:real^1)
                  (\t. (k1 0 (y * drop t pow 2) +
                        ii * Cx(drop t) * k2 0 (y * drop t pow 2)) *
                       fourier h (drop t))) /\
            (!n y. ((\z. r n (drop z)) has_vector_derivative r (SUC n) y)
                   (at(lift y)))`,
   REPEAT GEN_TAC THEN STRIP_TAC THEN
   ABBREV_TAC `ph = fourier (h:real->complex)` THEN
   SUBGOAL_THEN `schwartz (ph:real->complex)` ASSUME_TAC THENL
   [EXPAND_TAC "ph" THEN ASM_SIMP_TAC[SCHWARTZ_FOURIER]; ALL_TAC] THEN
   FIRST_ASSUM(ASSUME_TAC o MATCH_MP WH_XPOW_ABSINT) THEN
   MP_TAC(ISPECL [`k1:num->real->complex`; `ph:real->complex`]
     WH_PARAM_CHAIN) THEN
   ANTS_TAC THENL
   [ASM_REWRITE_TAC[CX_POW; COMPLEX_POW_POW];
    DISCH_THEN(X_CHOOSE_THEN `r1:num->real->complex` STRIP_ASSUME_TAC)] THEN
   MP_TAC(ISPECL [`k2:num->real->complex`;
                  `\t. ii * Cx t * (ph:real->complex) t`] WH_PARAM_CHAIN) THEN
   ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN GEN_TAC THEN
    SUBGOAL_THEN
     `(\t. Cx(drop t pow 2) pow n * ii * Cx(drop t) *
           (ph:real->complex)(drop t)) =
      (\t. ii * (Cx(drop t) pow (SUC(2 * n)) * ph(drop t)))`
    SUBST1_TAC THENL
    [REWRITE_TAC[FUN_EQ_THM; complex_pow; CX_POW; COMPLEX_POW_POW] THEN
     GEN_TAC THEN CONV_TAC COMPLEX_RING;
     MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_COMPLEX_LMUL THEN ASM_REWRITE_TAC[]];
    DISCH_THEN(X_CHOOSE_THEN `r2:num->real->complex` STRIP_ASSUME_TAC)] THEN
   EXISTS_TAC `\n y. Cx(inv(sqrt(&2 * pi))) *
                     ((r1:num->real->complex) n y +
                       (r2:num->real->complex) n y)`
   THEN REWRITE_TAC[] THEN CONJ_TAC THENL
   [GEN_TAC THEN ASM_REWRITE_TAC[] THEN AP_TERM_TAC THEN
    SUBGOAL_THEN
     `!t. ((k1:num->real->complex) 0 (y * drop t pow 2) +
           ii * Cx(drop t) * (k2:num->real->complex) 0 (y * drop t pow 2)) *
          (ph:real->complex)(drop t) =
          k1 0 (y * drop t pow 2) * ph(drop t) +
          k2 0 (y * drop t pow 2) * ii * Cx(drop t) * ph(drop t)`
    (fun th -> REWRITE_TAC[th]) THENL
    [GEN_TAC THEN CONV_TAC COMPLEX_RING; ALL_TAC] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC INTEGRAL_ADD THEN CONJ_TAC THEN
    MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE THENL
    [MP_TAC(ISPECL [`(k1:num->real->complex) 0`; `ph:real->complex`; `y:real`]
       WH_KERNEL_PRODUCT_ABSINT) THEN
     ASM_SIMP_TAC[SCHWARTZ_ABSINT; WH_CHAIN_CONT];
     MP_TAC(ISPECL [`(k2:num->real->complex) 0`;
                    `\t. ii * Cx t * (ph:real->complex) t`; `y:real`]
       WH_KERNEL_PRODUCT_ABSINT) THEN
     REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
     ASM_SIMP_TAC[WH_CHAIN_CONT] THEN
     MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_COMPLEX_LMUL THEN
     MP_TAC(SPEC `1` (MATCH_MP WH_XPOW_ABSINT
       (ASSUME `schwartz (ph:real->complex)`))) THEN
     REWRITE_TAC[COMPLEX_POW_1]];
    MAP_EVERY X_GEN_TAC [`n:num`; `y:real`] THEN
    MATCH_MP_TAC WH_VD_LMUL THEN MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_ADD THEN
    ASM_REWRITE_TAC[]]) in
  let WH_CHAIN_SMOOTH =
 prove
 (`!p:num->real->complex.
      (!n y. ((\z. p n (drop z)) has_vector_derivative p (SUC n) y)
             (at(lift y)))
      ==> !m. smooth_on (:real^1) (\x. p m (drop x))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_ON_INVARIANT_FAMILY THEN
  EXISTS_TAC `\g:real^1->complex. ?n. g = (\x.
    (p:num->real->complex) n (drop x))`
  THEN REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
  [EXISTS_TAC `m:num` THEN REWRITE_TAC[];
   REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
   FIRST_ASSUM(MP_TAC o SPECL [`n:num`; `drop x`]) THEN
   REWRITE_TAC[LIFT_DROP; has_vector_derivative] THEN
   MESON_TAC[differentiable];
   REPEAT GEN_TAC THEN REWRITE_TAC[DIMINDEX_1] THEN
   DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `n:num` SUBST1_TAC) MP_TAC) THEN
   DISCH_THEN(SUBST1_TAC o MATCH_MP (ARITH_RULE
     `1 <= i /\ i <= 1 ==> i = 1`)) THEN
   EXISTS_TAC `SUC n` THEN REWRITE_TAC[FUN_EQ_THM] THEN
   X_GEN_TAC `x:real^1` THEN
   FIRST_ASSUM(MP_TAC o SPECL [`n:num`; `drop x`]) THEN
   REWRITE_TAC[LIFT_DROP; has_vector_derivative] THEN
   DISCH_THEN(SUBST1_TAC o SYM o MATCH_MP FRECHET_DERIVATIVE_AT) THEN
   REWRITE_TAC[] THEN
   SIMP_TAC[drop; BASIS_COMPONENT; DIMINDEX_1; LE_REFL; VECTOR_MUL_LID]]) in
  let WH_W_SMOOTH =
 prove
 (`!(k1:num->real->complex) (k2:num->real->complex) (f:real^1->complex).
     (!n y. ((\z. k1 n (drop z)) has_vector_derivative k1 (SUC n) y)
            (at(lift y))) /\
     (!n. ?B. !w. norm(k1 n w) <= B) /\
     (!w. k1 0 w = Cx(rtheta(&3 + &2 * w)) * ccos(csqrt(Cx w))) /\
     (!n y. ((\z. k2 n (drop z)) has_vector_derivative k2 (SUC n) y)
            (at(lift y))) /\
     (!n. ?B. !w. norm(k2 n w) <= B) /\
     (!w. k2 0 w = Cx(rtheta(&3 + &2 * w)) *
                   (if Cx w = Cx(&0) then Cx(&1)
                    else csin(csqrt(Cx w)) / csqrt(Cx w))) /\
     smooth_on (:real^1) f /\
     (?k. compact k /\ !x. ~(x IN k) ==> f x = Cx(&0))
     ==> smooth_on (:real^1)
          (\y. Cx(rtheta(&3 + &4 * drop y)) * Cx(inv(sqrt(&2 * pi))) *
               integral (:real^1)
                (\t. (k1 0 (drop y * drop t pow 2) +
                      ii * Cx(drop t) * k2 0 (drop y * drop t pow 2)) *
                     fourier (\x. f(lift x)) (drop t))) /\
         (?k. compact k /\
              !y. ~(y IN k)
                  ==> Cx(rtheta(&3 + &4 * drop y)) * Cx(inv(sqrt(&2 * pi))) *
                      integral (:real^1)
                       (\t. (k1 0 (drop y * drop t pow 2) +
                             ii * Cx(drop t) * k2 0 (drop y * drop t pow 2)) *
                            fourier (\x. f(lift x)) (drop t)) = Cx(&0))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC ths THEN
    ASSUME_TAC(SPEC `0` (MATCH_MP WH_CHAIN_CONT (el 0 ths))) THEN
    ASSUME_TAC(SPEC `0` (el 1 ths)) THEN
    ASSUME_TAC(SPEC `0` (MATCH_MP WH_CHAIN_CONT (el 3 ths))) THEN
    ASSUME_TAC(SPEC `0` (el 4 ths)) THEN
    X_CHOOSE_THEN `R:real` STRIP_ASSUME_TAC
      (MATCH_MP WH_SMOOTH_SCHWARTZ (CONJ (el 6 ths) (el 7 ths)))) THEN
  MP_TAC(ISPECL [`k1:num->real->complex`; `k2:num->real->complex`;
                 `\x. (f:real^1->complex)(lift x)`] WH_RAW_CHAIN) THEN
  ANTS_TAC THENL
  [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
   DISCH_THEN(X_CHOOSE_THEN `r:num->real->complex` STRIP_ASSUME_TAC)] THEN
  CONJ_TAC THENL
  [X_CHOOSE_THEN `d:num->real->complex` STRIP_ASSUME_TAC RTHETA_CHAIN THEN
   MP_TAC(ISPECL [`d:num->real->complex`; `&3:real`; `&4:real`]
     AFFINE_CHAIN) THEN
   ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
   MP_TAC(ISPECL
    [`\n x. Cx(&4) pow n * (d:num->real->complex) n (&3 + &4 * x)`;
     `r:num->real->complex`] LEIBNIZ_CHAIN) THEN
   REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(X_CHOOSE_THEN `p:num->real->complex` STRIP_ASSUME_TAC)] THEN
   FIRST_X_ASSUM(MP_TAC o SPEC `0` o MATCH_MP WH_CHAIN_SMOOTH) THEN
   ASM_REWRITE_TAC[complex_pow; COMPLEX_MUL_LID];
   EXISTS_TAC `interval[lift(-- &1),lift(R pow 2)]` THEN
   REWRITE_TAC[COMPACT_INTERVAL; IN_INTERVAL_1; LIFT_DROP; DE_MORGAN_THM;
               REAL_NOT_LE] THEN
   X_GEN_TAC `y:real^1` THEN STRIP_TAC THENL
   [SUBGOAL_THEN `rtheta(&3 + &4 * drop y) = &0` SUBST1_TAC THENL
    [MATCH_MP_TAC RTHETA_ZERO THEN ASM_REAL_ARITH_TAC;
     REWRITE_TAC[COMPLEX_MUL_LZERO]];
    MP_TAC(ISPECL [`(k1:num->real->complex) 0`; `(k2:num->real->complex) 0`;
                   `\x. (f:real^1->complex)(lift x)`; `R:real`; `drop y`]
           WH_RAW_SUPPORT) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
    [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
     ASM_SIMP_TAC[REAL_LT_IMP_LE];
     DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[COMPLEX_MUL_RZERO]]]]) in
  let WH_W_INVERT =
 prove
 (`!(k1:num->real->complex) (k2:num->real->complex) (f:real^1->complex).
     (!n y. ((\z. k1 n (drop z)) has_vector_derivative k1 (SUC n) y)
            (at(lift y))) /\
     (!n. ?B. !w. norm(k1 n w) <= B) /\
     (!w. k1 0 w = Cx(rtheta(&3 + &2 * w)) * ccos(csqrt(Cx w))) /\
     (!n y. ((\z. k2 n (drop z)) has_vector_derivative k2 (SUC n) y)
            (at(lift y))) /\
     (!n. ?B. !w. norm(k2 n w) <= B) /\
     (!w. k2 0 w = Cx(rtheta(&3 + &2 * w)) *
                   (if Cx w = Cx(&0) then Cx(&1)
                    else csin(csqrt(Cx w)) / csqrt(Cx w))) /\
     smooth_on (:real^1) f /\
     (?k. compact k /\ !x. ~(x IN k) ==> f x = Cx(&0))
     ==> ((!x. f(--x) = f x)
          ==> !x. Cx(rtheta(&3 + &4 * x pow 2)) * Cx(inv(sqrt(&2 * pi))) *
            integral (:real^1)
             (\t. (k1 0 (x pow 2 * drop t pow 2) +
                   ii * Cx(drop t) * k2 0 (x pow 2 * drop t pow 2)) *
                  fourier (\x. f(lift x)) (drop t)) = f(lift x)) /\
         ((!x. f(--x) = --(f x))
          ==> !x. Cx x * Cx(rtheta(&3 + &4 * x pow 2)) *
            Cx(inv(sqrt(&2 * pi))) *
            integral (:real^1)
             (\t. (k1 0 (x pow 2 * drop t pow 2) +
                   ii * Cx(drop t) * k2 0 (x pow 2 * drop t pow 2)) *
                  fourier (\x. f(lift x)) (drop t)) = f(lift x))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC ths THEN
    ASSUME_TAC(SPEC `0` (MATCH_MP WH_CHAIN_CONT (el 0 ths))) THEN
    ASSUME_TAC(SPEC `0` (el 1 ths)) THEN
    ASSUME_TAC(SPEC `0` (MATCH_MP WH_CHAIN_CONT (el 3 ths))) THEN
    ASSUME_TAC(SPEC `0` (el 4 ths)) THEN
    X_CHOOSE_THEN `R:real` STRIP_ASSUME_TAC
      (MATCH_MP WH_SMOOTH_SCHWARTZ (CONJ (el 6 ths) (el 7 ths)))) THEN
  CONJ_TAC THEN DISCH_TAC THEN X_GEN_TAC `x:real` THEN
  (SUBGOAL_THEN `rtheta(&3 + &4 * x pow 2) = &1` SUBST1_TAC THENL
  [MATCH_MP_TAC RTHETA_ONE THEN MP_TAC(SPEC `x:real` REAL_LE_POW_2) THEN
   REAL_ARITH_TAC; REWRITE_TAC[COMPLEX_MUL_LID]]) THEN
  FIRST (map (fun th -> MATCH_MP_TAC (REWRITE_RULE[]
    (ISPECL [`(k1:num->real->complex) 0`; `(k2:num->real->complex) 0`;
             `\x. (f:real^1->complex)(lift x)`; `x:real`] th)))
    [WH_INVERT_EVEN; WH_INVERT_ODD]) THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  ASM_REWRITE_TAC[LIFT_NEG]) in
  let WH_W_LINEAR =
 prove
 (`!(k1:num->real->complex) (k2:num->real->complex) (f:real^1->complex)
    (g:real^1->complex) (a:complex) (b:complex) (y:real^1).
     (!n y. ((\z. k1 n (drop z)) has_vector_derivative k1 (SUC n) y)
            (at(lift y))) /\
     (!n. ?B. !w. norm(k1 n w) <= B) /\
     (!n y. ((\z. k2 n (drop z)) has_vector_derivative k2 (SUC n) y)
            (at(lift y))) /\
     (!n. ?B. !w. norm(k2 n w) <= B) /\
     smooth_on (:real^1) f /\
     (?k. compact k /\ !x. ~(x IN k) ==> f x = Cx(&0)) /\
     smooth_on (:real^1) g /\
     (?k. compact k /\ !x. ~(x IN k) ==> g x = Cx(&0))
     ==> Cx(rtheta(&3 + &4 * drop y)) * Cx(inv(sqrt(&2 * pi))) *
         integral (:real^1)
          (\t. (k1 0 (drop y * drop t pow 2) +
                ii * Cx(drop t) * k2 0 (drop y * drop t pow 2)) *
               fourier (\x. a * f(lift x) + b * g(lift x)) (drop t)) =
         a * (Cx(rtheta(&3 + &4 * drop y)) * Cx(inv(sqrt(&2 * pi))) *
         integral (:real^1)
          (\t. (k1 0 (drop y * drop t pow 2) +
                ii * Cx(drop t) * k2 0 (drop y * drop t pow 2)) *
               fourier (\x. f(lift x)) (drop t))) +
         b * (Cx(rtheta(&3 + &4 * drop y)) * Cx(inv(sqrt(&2 * pi))) *
         integral (:real^1)
          (\t. (k1 0 (drop y * drop t pow 2) +
                ii * Cx(drop t) * k2 0 (drop y * drop t pow 2)) *
               fourier (\x. g(lift x)) (drop t)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    ASSUME_TAC(SPEC `0` (MATCH_MP WH_CHAIN_CONT (el 0 ths))) THEN
    ASSUME_TAC(SPEC `0` (el 1 ths)) THEN
    ASSUME_TAC(SPEC `0` (MATCH_MP WH_CHAIN_CONT (el 2 ths))) THEN
    ASSUME_TAC(SPEC `0` (el 3 ths)) THEN
    X_CHOOSE_THEN `R1:real` STRIP_ASSUME_TAC
      (MATCH_MP WH_SMOOTH_SCHWARTZ (CONJ (el 4 ths) (el 5 ths))) THEN
    X_CHOOSE_THEN `R2:real` STRIP_ASSUME_TAC
      (MATCH_MP WH_SMOOTH_SCHWARTZ (CONJ (el 6 ths) (el 7 ths)))) THEN
  MP_TAC(ISPECL [`(k1:num->real->complex) 0`; `(k2:num->real->complex) 0`;
                 `\x. (f:real^1->complex)(lift x)`;
                 `\x. (g:real^1->complex)(lift x)`;
                 `a:complex`; `b:complex`; `drop y`] WH_RAW_LINEAR) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
  [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
   DISCH_THEN SUBST1_TAC THEN CONV_TAC COMPLEX_RING]) in
  let WH_SLICE_FOURIER_DX =
 prove
 (`!(G:real^(1,N)finite_sum->complex) (p:real^N) (t:real).
        smooth_on (:real^(1,N)finite_sum) G /\
        (?k. compact k /\ !z. ~(z IN k) ==> G z = Cx(&0))
        ==> fourier (\x. higher_partial [1] G (pastecart (lift x) p)) t =
            (ii * Cx t) * fourier (\x. G(pastecart (lift x) p)) t`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `R:real` STRIP_ASSUME_TAC o
    MATCH_MP WH_SLICE_SCHWARTZ) THEN
  MATCH_MP_TAC FOURIER_SCHWARTZ_DIFF THEN ASM_REWRITE_TAC[LIFT_DROP] THEN
  X_GEN_TAC `x:real` THEN
  MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_PASTECART_HIGHER_PARTIAL_1 THEN
  MATCH_MP_TAC SMOOTH_ON_IMP_DIFFERENTIABLE_AT THEN
  EXISTS_TAC `(:real^(1,N)finite_sum)` THEN
  ASM_REWRITE_TAC[OPEN_UNIV; IN_UNIV]) in
  let WH_RAW_SLICE_SPLIT =
 prove
 (`!(k1:real->complex) (k2:real->complex) (H:real^(1,N)finite_sum->complex)
    (p:real^N) (y:real).
     (\z. k1(drop z)) continuous_on (:real^1) /\ (?B. !w. norm(k1 w) <= B) /\
     (\z. k2(drop z)) continuous_on (:real^1) /\ (?B. !w. norm(k2 w) <= B) /\
     smooth_on (:real^(1,N)finite_sum) H /\
     (?k. compact k /\ !z. ~(z IN k) ==> H z = Cx(&0))
     ==> integral (:real^1)
          (\t. (k1(y * drop t pow 2) + ii * Cx(drop t) * k2(y * drop t pow 2)) *
               fourier (\x. H(pastecart (lift x) p)) (drop t)) =
         integral (:real^1)
          (\t. k1(y * drop t pow 2) *
               fourier (\x. H(pastecart (lift x) p)) (drop t)) +
         integral (:real^1)
          (\t. k2(y * drop t pow 2) *
               fourier (\x. higher_partial [1] H (pastecart (lift x) p))
                       (drop t))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    let hs = CONJ (el 4 ths) (el 5 ths) in
    let all1 = prove(`ALL (\i. 1 <= i /\ i <= dimindex(:(1,N)finite_sum)) [1]`,
                     REWRITE_TAC[ALL; DIMINDEX_FINITE_SUM; DIMINDEX_1] THEN
                     ARITH_TAC) in
    let hd = MATCH_MP WH_HP_SMOOTH_SUPPORT (CONJ (el 4 ths) (CONJ (el 5
      ths) all1)) in
    MAP_EVERY ASSUME_TAC ths THEN
    ASSUME_TAC(MATCH_MP WH_SLICE_FOURIER_DX hs) THEN
    X_CHOOSE_THEN `R1:real` STRIP_ASSUME_TAC (MATCH_MP
      WH_SLICE_SCHWARTZ hs) THEN
    X_CHOOSE_THEN `R2:real` STRIP_ASSUME_TAC (MATCH_MP
      WH_SLICE_SCHWARTZ hd)) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!t. ((k1:real->complex)(y * drop t pow 2) +
         ii * Cx(drop t) * (k2:real->complex)(y * drop t pow 2)) *
        fourier (\x. (H:real^(1,N)finite_sum->complex)(pastecart (lift x) p))
                (drop t) =
        k1(y * drop t pow 2) * fourier (\x. H(pastecart (lift x) p)) (drop t) +
        k2(y * drop t pow 2) * (ii * Cx(drop t)) *
        fourier (\x. H(pastecart (lift x) p)) (drop t)`
  (fun th -> REWRITE_TAC[th]) THENL
  [GEN_TAC THEN CONV_TAC COMPLEX_RING; ALL_TAC] THEN
  MATCH_MP_TAC INTEGRAL_ADD THEN CONJ_TAC THEN
  MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE THENL
  [MP_TAC(ISPECL [`k1:real->complex`;
                  `fourier (\x. (H:real^(1,N)finite_sum->complex)
                                  (pastecart (lift x) p))`; `y:real`]
     WH_KERNEL_PRODUCT_ABSINT);
   MP_TAC(ISPECL [`k2:real->complex`;
                  `fourier (\x. higher_partial [1]
                     (H:real^(1,N)finite_sum->complex) (pastecart (lift x) p))`;
                  `y:real`] WH_KERNEL_PRODUCT_ABSINT)] THEN
  ANTS_TAC THENL
  [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
   MATCH_MP_TAC SCHWARTZ_FHAT_ABSINT THEN ASM_REWRITE_TAC[];
   ASM_REWRITE_TAC[];
   REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
   MATCH_MP_TAC SCHWARTZ_FHAT_ABSINT THEN ASM_REWRITE_TAC[];
   ASM_REWRITE_TAC[]]) in
  let WH_SLICE_FOURIER_BOUND =
 prove
 (`!G:real^(1,N)finite_sum->complex.
        smooth_on (:real^(1,N)finite_sum) G /\
        (?k. compact k /\ !z. ~(z IN k) ==> G z = Cx(&0))
        ==> ?C. !p t. norm(fourier (\x. G(pastecart (lift x) p)) t) <= C`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP WH_SLICE_SCHWARTZ) THEN
  DISCH_THEN(X_CHOOSE_THEN `R:real` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `k:real^(1,N)finite_sum->bool` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `?M. &0 < M /\ !z. norm((G:real^(1,N)finite_sum->complex) z) <= M`
  STRIP_ASSUME_TAC THENL
  [SUBGOAL_THEN `(G:real^(1,N)finite_sum->complex) continuous_on k`
   ASSUME_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
    EXISTS_TAC `(:real^(1,N)finite_sum)` THEN REWRITE_TAC[SUBSET_UNIV] THEN
    UNDISCH_TAC
     `smooth_on (:real^(1,N)finite_sum) (G:real^(1,N)finite_sum->complex)` THEN
    REWRITE_TAC[smooth_on] THEN DISCH_THEN(MP_TAC o SPEC `[]:num list`) THEN
    SIMP_TAC[ALL; higher_partial; DIFFERENTIABLE_IMP_CONTINUOUS_ON];
    ALL_TAC] THEN
   MP_TAC(ISPECL [`G:real^(1,N)finite_sum->complex`;
                  `k:real^(1,N)finite_sum->bool`] COMPACT_CONTINUOUS_IMAGE) THEN
   ASM_REWRITE_TAC[] THEN
   DISCH_THEN(MP_TAC o MATCH_MP COMPACT_IMP_BOUNDED) THEN
   REWRITE_TAC[BOUNDED_POS; FORALL_IN_IMAGE] THEN
   DISCH_THEN(X_CHOOSE_THEN `M:real` STRIP_ASSUME_TAC) THEN
   EXISTS_TAC `M:real` THEN ASM_REWRITE_TAC[] THEN
   X_GEN_TAC `z:real^(1,N)finite_sum` THEN
   ASM_CASES_TAC `(z:real^(1,N)finite_sum) IN k` THEN
   ASM_SIMP_TAC[COMPLEX_NORM_CX; REAL_ABS_0; REAL_LT_IMP_LE];
   ALL_TAC] THEN
  EXISTS_TAC `&1 / sqrt(&2 * pi) *
              drop(integral (:real^1)
                (\x. lift((&2 * (M * (&1 + R pow 2) / &2)) *
                          inv(&1 + drop x pow 2))))` THEN
  MAP_EVERY X_GEN_TAC [`p:real^N`; `t:real`] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `&1 / sqrt(&2 * pi) *
              drop(integral (:real^1)
                (\x. lift(norm((\x. (G:real^(1,N)finite_sum->complex)
                                     (pastecart (lift x) p)) (drop x)))))` THEN
  CONJ_TAC THENL
  [MATCH_MP_TAC FOURIER_BOUND THEN CONJ_TAC THEN
   MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE THENL
   [MATCH_MP_TAC FOURIER_MODULATION_ABSINT THEN
    MATCH_MP_TAC SCHWARTZ_ABSINT THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPEC `\x. (G:real^(1,N)finite_sum->complex) (pastecart (lift x) p)`
      SCHWARTZ_ABSINT) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP ABSOLUTELY_INTEGRABLE_NORM) THEN
    REWRITE_TAC[o_DEF] THEN BETA_TAC THEN REWRITE_TAC[]];
   ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
  [MATCH_MP_TAC REAL_LE_DIV THEN REWRITE_TAC[REAL_POS] THEN
   MATCH_MP_TAC SQRT_POS_LE THEN MP_TAC PI_POS THEN REAL_ARITH_TAC;
   ALL_TAC] THEN
  MATCH_MP_TAC INTEGRAL_DROP_LE THEN REWRITE_TAC[DOMINATOR_SQ_INTEGRABLE] THEN
  CONJ_TAC THENL
  [MP_TAC(ISPEC `\x. (G:real^(1,N)finite_sum->complex) (pastecart (lift x) p)`
     SCHWARTZ_ABSINT) THEN
   ASM_REWRITE_TAC[] THEN
   DISCH_THEN(MP_TAC o MATCH_MP ABSOLUTELY_INTEGRABLE_NORM) THEN
   REWRITE_TAC[o_DEF] THEN BETA_TAC THEN
   MESON_TAC[ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE];
   ALL_TAC] THEN
  REWRITE_TAC[FORALL_LIFT; IN_UNIV; LIFT_DROP] THEN X_GEN_TAC `s:real` THEN
  SUBGOAL_THEN `(&2 * (M * (&1 + R pow 2) / &2)) * inv(&1 + s pow 2) =
                (M * (&1 + R pow 2)) / (&1 + s pow 2)` SUBST1_TAC THENL
  [REWRITE_TAC[real_div] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &1 + (s:real) pow 2` ASSUME_TAC THENL
  [MP_TAC(SPEC `s:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN
  ASM_CASES_TAC `R < abs(s:real)` THENL
  [ASM_SIMP_TAC[COMPLEX_NORM_CX; REAL_ABS_0; REAL_MUL_LZERO] THEN
   MATCH_MP_TAC REAL_LE_MUL THEN
   MP_TAC(SPEC `R:real` REAL_LE_POW_2) THEN UNDISCH_TAC `&0 < (M:real)` THEN
   REAL_ARITH_TAC;
   MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[NORM_POS_LE] THEN
   CONJ_TAC THENL
   [MP_TAC(SPEC `s:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC; ALL_TAC] THEN
   REWRITE_TAC[REAL_LE_LADD] THEN ONCE_REWRITE_TAC[GSYM REAL_POW2_ABS] THEN
   MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC]) in
  let WH_SLICE_FOURIER_DECAY =
 prove
 (`!G:real^(1,N)finite_sum->complex.
        smooth_on (:real^(1,N)finite_sum) G /\
        (?k. compact k /\ !z. ~(z IN k) ==> G z = Cx(&0))
        ==> ?C. !p t. norm(fourier (\x. G(pastecart (lift x) p)) t) <=
                      C * inv(&1 + t pow 2)`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(X_CHOOSE_TAC `K1:real` o MATCH_MP WH_SLICE_FOURIER_BOUND) THEN
  MP_TAC(ISPECL [`G:real^(1,N)finite_sum->complex`; `[1]`]
    WH_HP_SMOOTH_SUPPORT) THEN
  ASM_REWRITE_TAC[ALL; DIMINDEX_FINITE_SUM; DIMINDEX_1] THEN
  ANTS_TAC THENL [BETA_TAC THEN ARITH_TAC; DISCH_TAC] THEN
  MP_TAC(ISPECL [`higher_partial [1] (G:real^(1,N)finite_sum->complex)`; `[1]`]
    WH_HP_SMOOTH_SUPPORT) THEN
  ASM_REWRITE_TAC[ALL; DIMINDEX_FINITE_SUM; DIMINDEX_1] THEN
  ANTS_TAC THENL [BETA_TAC THEN ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `K2:real` o MATCH_MP WH_SLICE_FOURIER_BOUND) THEN
  EXISTS_TAC `&2 * max (K1:real) K2` THEN
  MAP_EVERY X_GEN_TAC [`p:real^N`; `t:real`] THEN
  MATCH_MP_TAC FHAT_DOMINATION_BOUND THEN CONJ_TAC THENL
  [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `K1:real` THEN
   ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
   ALL_TAC] THEN
  SUBGOAL_THEN
   `--Cx(t pow 2) *
    fourier (\x. (G:real^(1,N)finite_sum->complex)(pastecart (lift x) p)) t =
    fourier (\x. higher_partial [1] (higher_partial [1] G)
                   (pastecart (lift x) p)) t`
  SUBST1_TAC THENL
  [MP_TAC(ISPECL [`higher_partial [1] (G:real^(1,N)finite_sum->complex)`;
                  `p:real^N`; `t:real`] WH_SLICE_FOURIER_DX) THEN
   MP_TAC(ISPECL [`G:real^(1,N)finite_sum->complex`;
                  `p:real^N`; `t:real`] WH_SLICE_FOURIER_DX) THEN
   ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
   DISCH_THEN SUBST1_TAC THEN
   MP_TAC COMPLEX_POW_II_2 THEN REWRITE_TAC[CX_POW] THEN
   CONV_TAC COMPLEX_RING;
   MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `K2:real` THEN
   ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC]) in
  let WH_LINEAR_BASIS_NORM_LE =
 prove
 (`!(L:real^M->complex) v.
        linear L
        ==> norm(L v) <= norm v * sum(1..dimindex(:M)) (\j. norm(L(basis j)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `v:real^M` BASIS_EXPANSION) THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o RAND_CONV)
    [GSYM th]) THEN
  ASM_SIMP_TAC[LINEAR_VSUM; FINITE_NUMSEG; o_DEF; LINEAR_CMUL] THEN
  REWRITE_TAC[GSYM SUM_LMUL] THEN MATCH_MP_TAC VSUM_NORM_LE THEN
  REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG; NORM_MUL] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[NORM_POS_LE] THEN
  ASM_SIMP_TAC[COMPONENT_LE_NORM]) in
  let WH_FD_SLICE_DOMINATOR =
 prove
 (`!G:real^(1,N)finite_sum->complex.
        smooth_on (:real^(1,N)finite_sum) G /\
        (?k. compact k /\ !z. ~(z IN k) ==> G z = Cx(&0))
        ==> ?D. &0 <= D /\
                !p x v. norm(frechet_derivative G (at (pastecart (lift x) p)) v)
                        <= (D * inv(&1 + x pow 2)) * norm v`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `k:real^(1,N)finite_sum->bool` STRIP_ASSUME_TAC)) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP COMPACT_IMP_BOUNDED) THEN
  REWRITE_TAC[BOUNDED_POS] THEN
  DISCH_THEN(X_CHOOSE_THEN `R:real` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `!l p x. R < abs x
                ==> higher_partial l (G:real^(1,N)finite_sum->complex)
                      (pastecart (lift x) p) = Cx(&0)`
  ASSUME_TAC THENL
  [REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN
   MATCH_MP_TAC HIGHER_PARTIAL_EQ_0_OUTSIDE_CLOSURE_SUPPORT THEN DISCH_TAC THEN
   SUBGOAL_THEN
    `closure {y | ~((G:real^(1,N)finite_sum->complex) y = vec 0)} SUBSET k`
   MP_TAC THENL
   [MATCH_MP_TAC CLOSURE_MINIMAL THEN ASM_SIMP_TAC[COMPACT_IMP_CLOSED] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM; COMPLEX_VEC_0] THEN ASM_MESON_TAC[];
    REWRITE_TAC[SUBSET] THEN
    DISCH_THEN(MP_TAC o SPEC `pastecart (lift x) (p:real^N)`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `pastecart (lift x) (p:real^N)`) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPEC `pastecart (lift x) (p:real^N)` NORM_FSTCART) THEN
    REWRITE_TAC[FSTCART_PASTECART; NORM_LIFT] THEN ASM_REAL_ARITH_TAC];
   ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. ?B. 1 <= j /\ j <= dimindex(:(1,N)finite_sum)
            ==> &0 < B /\
                !z. norm(higher_partial [j] (G:real^(1,N)finite_sum->complex) z)
                    <= B`
  (X_CHOOSE_TAC `BB:num->real` o REWRITE_RULE[SKOLEM_THM]) THENL
  [X_GEN_TAC `j:num` THEN
   ASM_CASES_TAC `1 <= j /\ j <= dimindex(:(1,N)finite_sum)` THEN
   ASM_REWRITE_TAC[] THEN
   MATCH_MP_TAC WH_SMOOTH_CS_BOUNDED THEN REWRITE_TAC[ETA_AX] THEN
   MATCH_MP_TAC WH_HP_SMOOTH_SUPPORT THEN ASM_REWRITE_TAC[ALL] THEN
   ASM_MESON_TAC[];
   ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= sum(1..dimindex(:(1,N)finite_sum)) BB` ASSUME_TAC THENL
  [MATCH_MP_TAC SUM_POS_LE_NUMSEG THEN ASM_MESON_TAC[REAL_LT_IMP_LE];
   ALL_TAC] THEN
  EXISTS_TAC `sum(1..dimindex(:(1,N)finite_sum)) BB * (&1 + R pow 2)` THEN
  CONJ_TAC THENL
  [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
   MP_TAC(SPEC `R:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC;
   ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`p:real^N`; `x:real`; `v:real^(1,N)finite_sum`] THEN
  SUBGOAL_THEN `(G:real^(1,N)finite_sum->complex) differentiable
                at (pastecart (lift x) p)` ASSUME_TAC THENL
  [UNDISCH_TAC
    `smooth_on (:real^(1,N)finite_sum) (G:real^(1,N)finite_sum->complex)` THEN
   REWRITE_TAC[smooth_on] THEN DISCH_THEN(MP_TAC o SPEC `[]:num list`) THEN
   SIMP_TAC[ALL; higher_partial; DIFFERENTIABLE_ON_EQ_DIFFERENTIABLE_AT;
            OPEN_UNIV; IN_UNIV];
   ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC
   `norm(v:real^(1,N)finite_sum) *
    sum(1..dimindex(:(1,N)finite_sum))
     (\j. norm(higher_partial [j] (G:real^(1,N)finite_sum->complex)
                 (pastecart (lift x) p)))` THEN
  CONJ_TAC THENL
  [MP_TAC(ISPECL
    [`frechet_derivative (G:real^(1,N)finite_sum->complex)
        (at (pastecart (lift x) p))`; `v:real^(1,N)finite_sum`]
    WH_LINEAR_BASIS_NORM_LE) THEN
   ASM_SIMP_TAC[LINEAR_FRECHET_DERIVATIVE] THEN REWRITE_TAC[higher_partial];
   ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [REAL_MUL_SYM] THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[NORM_POS_LE] THEN
  SUBGOAL_THEN `&0 < &1 + (x:real) pow 2` ASSUME_TAC THENL
  [MP_TAC(SPEC `x:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `R < abs(x:real)` THENL
  [ASM_SIMP_TAC[COMPLEX_NORM_CX; REAL_ABS_0; SUM_0] THEN
   MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LE_INV_EQ;
     REAL_LT_IMP_LE] THEN
   MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
   MP_TAC(SPEC `R:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC;
   ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `sum(1..dimindex(:(1,N)finite_sum)) BB` THEN CONJ_TAC THENL
  [MATCH_MP_TAC SUM_LE_NUMSEG THEN REPEAT STRIP_TAC THEN BETA_TAC THEN
   ASM_MESON_TAC[];
   ALL_TAC] THEN
  REWRITE_TAC[GSYM real_div] THEN ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_LE_LADD] THEN
  ONCE_REWRITE_TAC[GSYM REAL_POW2_ABS] THEN
  MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC) in
  let WH_FD_SLICE_ABSINT =
 prove
 (`!(G:real^(1,N)finite_sum->complex) p v.
        smooth_on (:real^(1,N)finite_sum) G /\
        (?k. compact k /\ !z. ~(z IN k) ==> G z = Cx(&0))
        ==> (\z. frechet_derivative G (at (pastecart (lift(drop z)) p)) v)
            absolutely_integrable_on (:real^1)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `!z. (G:real^(1,N)finite_sum->complex) differentiable at z`
  ASSUME_TAC THENL
  [FIRST_X_ASSUM(MP_TAC o CONJUNCT1) THEN
   REWRITE_TAC[smooth_on] THEN DISCH_THEN(MP_TAC o SPEC `[]:num list`) THEN
   SIMP_TAC[ALL; higher_partial; DIFFERENTIABLE_ON_EQ_DIFFERENTIABLE_AT;
            OPEN_UNIV; IN_UNIV];
   ALL_TAC] THEN
  ASM_SIMP_TAC[FRECHET_DERIVATIVE_EQ_VSUM_HIGHER_PARTIAL] THEN
  MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_VSUM THEN
  REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN
  X_GEN_TAC `j:num` THEN STRIP_TAC THEN BETA_TAC THEN
  MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_CMUL THEN
  MP_TAC(ISPECL [`G:real^(1,N)finite_sum->complex`; `[j:num]`]
    WH_HP_SMOOTH_SUPPORT) THEN
  ASM_REWRITE_TAC[ALL] THEN
  DISCH_THEN(MP_TAC o MATCH_MP WH_SLICE_SCHWARTZ) THEN
  DISCH_THEN(X_CHOOSE_THEN `R:real` (MP_TAC o SPEC `p:real^N` o CONJUNCT2 o
    CONJUNCT2)) THEN
  DISCH_THEN(MP_TAC o MATCH_MP SCHWARTZ_ABSINT) THEN BETA_TAC THEN
  REWRITE_TAC[]) in
  let WH_SLICE_FOURIER_PDERIV =
  let WH_HD_LMUL = prove
   (`!(f:real^N->complex) f' (a:complex) (q:real^N).
        (f has_derivative f') (at q)
        ==> ((\q. a * f q) has_derivative (\u. a * f' u)) (at q)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`( * ):complex->complex->complex`; `\q:real^N. (a:complex)`;
                   `f:real^N->complex`; `\u:real^N. vec 0:complex`;
                   `f':real^N->complex`; `q:real^N`]
      HAS_DERIVATIVE_BILINEAR_AT) THEN
    ASM_REWRITE_TAC[HAS_DERIVATIVE_CONST; BILINEAR_COMPLEX_MUL] THEN
    REWRITE_TAC[COMPLEX_VEC_0; COMPLEX_MUL_LZERO; COMPLEX_ADD_RID]) in
  prove
  (`!(G:real^(1,N)finite_sum->complex) t p.
        smooth_on (:real^(1,N)finite_sum) G /\
        (?k. compact k /\ !z. ~(z IN k) ==> G z = Cx(&0))
        ==> ((\p. fourier (\x. G(pastecart (lift x) p)) t) has_derivative
             (\u. fourier (\x. frechet_derivative G (at (pastecart (lift x) p))
                                 (pastecart (vec 0) u)) t)) (at p)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `D:real` STRIP_ASSUME_TAC o
    MATCH_MP WH_FD_SLICE_DOMINATOR) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP WH_SLICE_SCHWARTZ) THEN
  DISCH_THEN(X_CHOOSE_THEN `R:real` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `!z. (G:real^(1,N)finite_sum->complex) differentiable at z`
  ASSUME_TAC THENL
  [FIRST_ASSUM(MP_TAC o CONJUNCT1) THEN
   REWRITE_TAC[smooth_on] THEN DISCH_THEN(MP_TAC o SPEC `[]:num list`) THEN
   SIMP_TAC[ALL; higher_partial; DIFFERENTIABLE_ON_EQ_DIFFERENTIABLE_AT;
            OPEN_UNIV; IN_UNIV];
   ALL_TAC] THEN
  SUBGOAL_THEN
   `(\p. fourier (\x. (G:real^(1,N)finite_sum->complex)
                        (pastecart (lift x) p)) t) =
    (\q. integral (:real^1)
          (\x. Cx(&1) / Cx(sqrt(&2 * pi)) *
               (cexp(--(ii * Cx t * Cx(drop x))) *
                G(pastecart (lift(drop x)) q))))`
  SUBST1_TAC THENL
  [REWRITE_TAC[FUN_EQ_THM; fourier] THEN X_GEN_TAC `q:real^N` THEN
   CONV_TAC SYM_CONV THEN MATCH_MP_TAC INTEGRAL_COMPLEX_LMUL THEN
   MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE THEN
   MP_TAC(ISPECL [`\x. (G:real^(1,N)finite_sum->complex)
     (pastecart (lift x) q)`;
                  `t:real`] FOURIER_MODULATION_ABSINT) THEN
   BETA_TAC THEN DISCH_THEN MATCH_MP_TAC THEN
   MP_TAC(ISPEC `\x. (G:real^(1,N)finite_sum->complex) (pastecart (lift x) q)`
     SCHWARTZ_ABSINT) THEN
   BETA_TAC THEN ASM_REWRITE_TAC[];
   ALL_TAC] THEN
  SUBGOAL_THEN
   `(\u. fourier (\x. frechet_derivative (G:real^(1,N)finite_sum->complex)
                        (at (pastecart (lift x) p)) (pastecart (vec 0) u)) t) =
    (\u. integral (:real^1)
          (\x. Cx(&1) / Cx(sqrt(&2 * pi)) *
               (cexp(--(ii * Cx t * Cx(drop x))) *
                frechet_derivative G (at (pastecart (lift(drop x)) p))
                  (pastecart (vec 0) u))))`
  SUBST1_TAC THENL
  [REWRITE_TAC[FUN_EQ_THM; fourier] THEN X_GEN_TAC `u:real^N` THEN
   CONV_TAC SYM_CONV THEN MATCH_MP_TAC INTEGRAL_COMPLEX_LMUL THEN
   MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE THEN
   MP_TAC(ISPECL
    [`\x. frechet_derivative (G:real^(1,N)finite_sum->complex)
            (at (pastecart (lift x) p)) (pastecart (vec 0) u)`;
     `t:real`] FOURIER_MODULATION_ABSINT) THEN
   BETA_TAC THEN DISCH_THEN MATCH_MP_TAC THEN
   MATCH_MP_TAC WH_FD_SLICE_ABSINT THEN ASM_REWRITE_TAC[];
   ALL_TAC] THEN
  MATCH_MP_TAC(BETA_RULE(ISPECL
   [`\q x. Cx(&1) / Cx(sqrt(&2 * pi)) *
           (cexp(--(ii * Cx t * Cx(drop x))) *
            (G:real^(1,N)finite_sum->complex)(pastecart (lift(drop x)) q))`;
    `\q x u. Cx(&1) / Cx(sqrt(&2 * pi)) *
             (cexp(--(ii * Cx t * Cx(drop x))) *
              frechet_derivative (G:real^(1,N)finite_sum->complex)
                (at (pastecart (lift(drop x)) q)) (pastecart (vec 0) u))`;
    `\x. (&2 * (norm(Cx(&1) / Cx(sqrt(&2 * pi))) * D / &2)) *
         inv(&1 + drop x pow 2)`;
    `p:real^N`] WH_DIFF_UNDER_INTEGRAL_M)) THEN
  REPEAT CONJ_TAC THENL
  [MAP_EVERY X_GEN_TAC [`q:real^N`; `x:real^1`] THEN
   MATCH_MP_TAC WH_HD_LMUL THEN MATCH_MP_TAC WH_HD_LMUL THEN
   MP_TAC(ISPECL [`\q:real^N. pastecart (lift(drop(x:real^1))) q`;
                  `G:real^(1,N)finite_sum->complex`;
                  `\u:real^N. pastecart (vec 0:real^1) u`;
                  `frechet_derivative (G:real^(1,N)finite_sum->complex)
                     (at (pastecart (lift(drop x)) q))`;
                  `q:real^N`] DIFF_CHAIN_AT) THEN
   REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC HAS_DERIVATIVE_PASTECART THEN
    REWRITE_TAC[HAS_DERIVATIVE_CONST; HAS_DERIVATIVE_ID];
    ASM_REWRITE_TAC[GSYM FRECHET_DERIVATIVE_WORKS]];
   X_GEN_TAC `q:real^N` THEN MATCH_MP_TAC
     ABSOLUTELY_INTEGRABLE_COMPLEX_LMUL THEN
   MP_TAC(ISPECL [`\x. (G:real^(1,N)finite_sum->complex)
     (pastecart (lift x) q)`;
                  `t:real`] FOURIER_MODULATION_ABSINT) THEN
   BETA_TAC THEN DISCH_THEN MATCH_MP_TAC THEN
   MP_TAC(ISPEC `\x. (G:real^(1,N)finite_sum->complex) (pastecart (lift x) q)`
     SCHWARTZ_ABSINT) THEN
   BETA_TAC THEN ASM_REWRITE_TAC[];
   X_GEN_TAC `u:real^N` THEN MATCH_MP_TAC
     ABSOLUTELY_INTEGRABLE_COMPLEX_LMUL THEN
   MP_TAC(ISPECL
    [`\x. frechet_derivative (G:real^(1,N)finite_sum->complex)
            (at (pastecart (lift x) p)) (pastecart (vec 0) u)`;
     `t:real`] FOURIER_MODULATION_ABSINT) THEN
   BETA_TAC THEN DISCH_THEN MATCH_MP_TAC THEN
   MATCH_MP_TAC WH_FD_SLICE_ABSINT THEN ASM_REWRITE_TAC[];
   MAP_EVERY X_GEN_TAC [`q:real^N`; `x:real^1`; `u:real^N`] THEN
   REWRITE_TAC[COMPLEX_NORM_MUL] THEN
   SUBGOAL_THEN `norm(cexp(--(ii * Cx t * Cx(drop(x:real^1))))) = &1`
   SUBST1_TAC THENL
   [REWRITE_TAC[NORM_CEXP; RE_NEG; RE_MUL_II; GSYM CX_MUL; IM_CX; REAL_NEG_0;
                REAL_EXP_0];
    ALL_TAC] THEN
   REWRITE_TAC[REAL_MUL_LID] THEN MATCH_MP_TAC REAL_LE_TRANS THEN
   EXISTS_TAC `norm(Cx(&1) / Cx(sqrt(&2 * pi))) *
               (D * inv(&1 + drop(x:real^1) pow 2)) * norm(u:real^N)` THEN
   CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[NORM_POS_LE] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `(D * inv(&1 + drop(x:real^1) pow 2)) *
                norm(pastecart (vec 0:real^1) (u:real^N))` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
    [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[REAL_LE_INV_EQ] THEN
     MP_TAC(SPEC `drop(x:real^1)` REAL_LE_POW_2) THEN REAL_ARITH_TAC;
     MP_TAC(ISPECL [`vec 0:real^1`; `u:real^N`] NORM_PASTECART_LE) THEN
     REWRITE_TAC[NORM_0] THEN REAL_ARITH_TAC];
    MATCH_MP_TAC REAL_EQ_IMP_LE THEN CONV_TAC REAL_FIELD];
   MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_INTEGRABLE_BOUND THEN
   EXISTS_TAC `\x:real^1. lift((&2 * (norm(Cx(&1) / Cx(sqrt(&2 * pi))) * D /
                                 &2)) * inv(&1 + drop x pow 2))` THEN
   REWRITE_TAC[DOMINATOR_SQ_INTEGRABLE; IN_UNIV; NORM_LIFT; LIFT_DROP] THEN
   GEN_TAC THEN MATCH_MP_TAC(REAL_ARITH `&0 <= (a:real) ==> abs a <= a`) THEN
   MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_POS] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN
    ASM_SIMP_TAC[NORM_POS_LE; REAL_LE_DIV; REAL_POS];
    REWRITE_TAC[REAL_LE_INV_EQ] THEN
    MP_TAC(SPEC `drop(x:real^1)` REAL_LE_POW_2) THEN REAL_ARITH_TAC]]) in
  let WH_KERNEL_QDERIV =
 prove
 (`!(k:num->real->complex) n c (q:real^(1,N)finite_sum).
        (!n y. ((\z. k n (drop z)) has_vector_derivative k (SUC n) y)
               (at(lift y)))
        ==> ((\q:real^(1,N)finite_sum. k n (drop(fstcart q) * c))
             has_derivative
             (\h. (drop(fstcart h) * c) % k (SUC n) (drop(fstcart q) * c)))
            (at q)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!x:real^(1,N)finite_sum. drop(fstcart x) * c = c *
    drop(fstcart x)`
   (fun th -> REWRITE_TAC[th]) THENL [REWRITE_TAC[REAL_MUL_SYM]; ALL_TAC] THEN
  MP_TAC(ISPECL [`\q:real^(1,N)finite_sum. c % fstcart q`;
                 `\z:real^1. (k:num->real->complex) n (drop z)`;
                 `\q:real^(1,N)finite_sum. c % fstcart q`;
                 `\x:real^1. drop x % (k:num->real->complex) (SUC n)
                                       (c *
                                        drop(fstcart(q:real^(1,N)finite_sum)))`;
                 `q:real^(1,N)finite_sum`] DIFF_CHAIN_AT) THEN
  REWRITE_TAC[o_DEF; DROP_CMUL] THEN DISCH_THEN MATCH_MP_TAC THEN
  CONJ_TAC THENL
  [MATCH_MP_TAC HAS_DERIVATIVE_LINEAR THEN
   MATCH_MP_TAC LINEAR_COMPOSE_CMUL THEN REWRITE_TAC[LINEAR_FSTCART];
   FIRST_X_ASSUM(MP_TAC o SPECL
     [`n:num`; `c * drop(fstcart(q:real^(1,N)finite_sum))`]) THEN
   REWRITE_TAC[has_vector_derivative; LIFT_CMUL; LIFT_DROP]]) in
  let WH_FD_FOURIER_EXPAND =
 prove
 (`!(G:real^(1,N)finite_sum->complex) (p:real^N) (w:real^N) (t:real).
        smooth_on (:real^(1,N)finite_sum) G /\
        (?k. compact k /\ !z. ~(z IN k) ==> G z = Cx(&0))
        ==> fourier (\x. frechet_derivative G (at (pastecart (lift x) p))
                           (pastecart (vec 0) w)) t =
            vsum (1..dimindex(:N))
                 (\j. w$j % fourier (\x. higher_partial [1 + j] G
                                           (pastecart (lift x) p)) t)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ABBREV_TAC
   `L = \u:real^N. fourier (\x. frechet_derivative
          (G:real^(1,N)finite_sum->complex) (at (pastecart (lift x) p))
          (pastecart (vec 0) u)) t` THEN
  SUBGOAL_THEN `linear(L:real^N->complex)` ASSUME_TAC THENL
  [EXPAND_TAC "L" THEN
   MP_TAC(SPECL [`G:real^(1,N)finite_sum->complex`; `t:real`; `p:real^N`]
     WH_SLICE_FOURIER_PDERIV) THEN
   ASM_SIMP_TAC[has_derivative];
   ALL_TAC] THEN
  SUBGOAL_THEN
   `fourier (\x. frechet_derivative (G:real^(1,N)finite_sum->complex)
       (at (pastecart (lift x) p)) (pastecart (vec 0) w)) t =
    (L:real^N->complex) w`
  SUBST1_TAC THENL [EXPAND_TAC "L" THEN REWRITE_TAC[]; ALL_TAC] THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [GSYM BASIS_EXPANSION] THEN
  ASM_SIMP_TAC[LINEAR_VSUM; FINITE_NUMSEG; o_DEF; LINEAR_CMUL] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `j:num` THEN
  REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN
  AP_TERM_TAC THEN EXPAND_TAC "L" THEN REWRITE_TAC[] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
  X_GEN_TAC `x:real` THEN
  ASM_SIMP_TAC[PASTECART_VEC_0_BASIS; DIMINDEX_1; higher_partial]) in
  let WH_FD_FOURIER_DECAY =
 prove
 (`!G:real^(1,N)finite_sum->complex.
        smooth_on (:real^(1,N)finite_sum) G /\
        (?k. compact k /\ !z. ~(z IN k) ==> G z = Cx(&0))
        ==> ?C. &0 <= C /\
                !p t w. norm(fourier (\x. frechet_derivative G
                                (at (pastecart (lift x) p))
                                (pastecart (vec 0) w)) t)
                        <= (C * inv(&1 + t pow 2)) * norm(w:real^N)`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!j. ?C. 1 <= j /\ j <= dimindex(:N)
            ==> !p t. norm(fourier (\x. higher_partial [1 + j]
                          (G:real^(1,N)finite_sum->complex)
                          (pastecart (lift x) p)) t)
                      <= C * inv(&1 + t pow 2)`
  MP_TAC THENL
  [X_GEN_TAC `j:num` THEN ASM_CASES_TAC `1 <= j /\ j <= dimindex(:N)` THEN
   ASM_REWRITE_TAC[] THEN MATCH_MP_TAC WH_SLICE_FOURIER_DECAY THEN
   MP_TAC(ISPECL [`G:real^(1,N)finite_sum->complex`; `[1 + j]`]
     WH_HP_SMOOTH_SUPPORT) THEN
   ASM_REWRITE_TAC[ALL; DIMINDEX_FINITE_SUM; DIMINDEX_1] THEN
   ANTS_TAC THENL [ASM_ARITH_TAC; REWRITE_TAC[ETA_AX]];
   REWRITE_TAC[SKOLEM_THM; LEFT_IMP_EXISTS_THM] THEN
   X_GEN_TAC `C:num->real` THEN DISCH_TAC] THEN
  EXISTS_TAC `sum (1..dimindex(:N)) (\j. abs((C:num->real) j))` THEN
  CONJ_TAC THENL
  [MATCH_MP_TAC SUM_POS_LE_NUMSEG THEN REWRITE_TAC[REAL_ABS_POS]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`p:real^N`; `t:real`; `w:real^N`] THEN
  ASM_SIMP_TAC[WH_FD_FOURIER_EXPAND] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `sum (1..dimindex(:N))
                (\j. (abs((C:num->real) j) * inv(&1 + t pow 2)) *
                     norm(w:real^N))` THEN
  CONJ_TAC THENL
  [MATCH_MP_TAC VSUM_NORM_LE THEN REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN
   X_GEN_TAC `j:num` THEN STRIP_TAC THEN REWRITE_TAC[NORM_MUL] THEN
   GEN_REWRITE_TAC RAND_CONV [REAL_MUL_SYM] THEN
   MATCH_MP_TAC REAL_LE_MUL2 THEN
   REWRITE_TAC[REAL_ABS_POS; NORM_POS_LE; COMPONENT_LE_NORM] THEN
   MATCH_MP_TAC REAL_LE_TRANS THEN
   EXISTS_TAC `(C:num->real) j * inv(&1 + t pow 2)` THEN
   ASM_SIMP_TAC[] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
   REWRITE_TAC[REAL_ABS_LE; REAL_LE_INV_EQ] THEN
   MP_TAC(SPEC `t:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC;
   REWRITE_TAC[SUM_RMUL; REAL_LE_REFL]]) in
  let WH_FD_FOURIER_ABSINT =
 prove
 (`!(G:real^(1,N)finite_sum->complex) (p:real^N) (w:real^N).
        smooth_on (:real^(1,N)finite_sum) G /\
        (?k. compact k /\ !z. ~(z IN k) ==> G z = Cx(&0))
        ==> (\z. fourier (\x. frechet_derivative G (at (pastecart (lift x) p))
                                (pastecart (vec 0) w)) (drop z))
            absolutely_integrable_on (:real^1)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[WH_FD_FOURIER_EXPAND] THEN
  MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_VSUM THEN
  REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN
  X_GEN_TAC `j:num` THEN STRIP_TAC THEN
  MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_CMUL THEN
  MP_TAC(ISPEC `\x. higher_partial [1 + j] (G:real^(1,N)finite_sum->complex)
                      (pastecart (lift x) p)` SCHWARTZ_FHAT_ABSINT) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  MP_TAC(ISPEC `higher_partial [1 + j] (G:real^(1,N)finite_sum->complex)`
    WH_SLICE_SCHWARTZ) THEN
  ANTS_TAC THENL
  [MP_TAC(ISPECL [`G:real^(1,N)finite_sum->complex`; `[1 + j]`]
     WH_HP_SMOOTH_SUPPORT) THEN
   ASM_REWRITE_TAC[ALL; DIMINDEX_FINITE_SUM; DIMINDEX_1] THEN
   ANTS_TAC THENL [ASM_ARITH_TAC; REWRITE_TAC[ETA_AX]];
   STRIP_TAC THEN ASM_REWRITE_TAC[]]) in
  let WH_SLICE_FOURIER_T2 =
 prove
 (`!(G:real^(1,N)finite_sum->complex) (p:real^N) (t:real) (a:real)
    (z:complex).
        smooth_on (:real^(1,N)finite_sum) G /\
        (?k. compact k /\ !z. ~(z IN k) ==> G z = Cx(&0))
        ==> ((a * t pow 2) % z) * fourier (\x. G(pastecart (lift x) p)) t =
            Cx(--a) * (z * fourier (\x. higher_partial [1]
              (higher_partial [1] G)
                                          (pastecart (lift x) p)) t)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`G:real^(1,N)finite_sum->complex`; `[1]`]
    WH_HP_SMOOTH_SUPPORT) THEN
  ASM_REWRITE_TAC[ALL; DIMINDEX_FINITE_SUM; DIMINDEX_1] THEN
  ANTS_TAC THENL [BETA_TAC THEN ARITH_TAC; DISCH_TAC] THEN
  MP_TAC(ISPECL [`higher_partial [1] (G:real^(1,N)finite_sum->complex)`;
                 `p:real^N`; `t:real`] WH_SLICE_FOURIER_DX) THEN
  MP_TAC(ISPECL [`G:real^(1,N)finite_sum->complex`;
                 `p:real^N`; `t:real`] WH_SLICE_FOURIER_DX) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC COMPLEX_POW_II_2 THEN REWRITE_TAC[COMPLEX_CMUL; CX_MUL;
    CX_POW; CX_NEG] THEN
  CONV_TAC COMPLEX_RING) in
  let WH_PHI_HAS_DERIVATIVE =
 prove
 (`!(k:num->real->complex) (G:real^(1,N)finite_sum->complex) (m:num)
    (q:real^(1,N)finite_sum).
     (!n y. ((\z. k n (drop z)) has_vector_derivative k (SUC n) y)
            (at(lift y))) /\
     (!n. ?B. !w. norm(k n w) <= B) /\
     smooth_on (:real^(1,N)finite_sum) G /\
     (?c. compact c /\ !z. ~(z IN c) ==> G z = Cx(&0))
     ==> ((\q. integral (:real^1)
                (\t. k m (drop(fstcart q) * drop t pow 2) *
                     fourier (\x. G(pastecart (lift x) (sndcart q))) (drop t)))
          has_derivative
          (\h. integral (:real^1)
                (\t. k m (drop(fstcart q) * drop t pow 2) *
                     fourier (\x. frechet_derivative G
                                    (at (pastecart (lift x) (sndcart q)))
                                    (pastecart (vec 0) (sndcart h))) (drop t) +
                     ((drop(fstcart h) * drop t pow 2) %
                      k (SUC m) (drop(fstcart q) * drop t pow 2)) *
                     fourier (\x. G(pastecart (lift x) (sndcart q))) (drop t))))
         (at q)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
    (X_CHOOSE_TAC `B:num->real` o REWRITE_RULE[SKOLEM_THM]) ASSUME_TAC)) THEN
  FIRST_ASSUM(X_CHOOSE_THEN `C1:real` STRIP_ASSUME_TAC o
    MATCH_MP WH_FD_FOURIER_DECAY) THEN
  FIRST_ASSUM(X_CHOOSE_THEN `R:real` STRIP_ASSUME_TAC o
    MATCH_MP WH_SLICE_SCHWARTZ) THEN
  MP_TAC(ISPECL [`G:real^(1,N)finite_sum->complex`; `[1]`]
    WH_HP_SMOOTH_SUPPORT) THEN
  ASM_REWRITE_TAC[ALL; DIMINDEX_FINITE_SUM; DIMINDEX_1] THEN
  ANTS_TAC THENL [BETA_TAC THEN ARITH_TAC; DISCH_TAC] THEN
  MP_TAC(ISPECL [`higher_partial [1] (G:real^(1,N)finite_sum->complex)`; `[1]`]
    WH_HP_SMOOTH_SUPPORT) THEN
  ASM_REWRITE_TAC[ALL; DIMINDEX_FINITE_SUM; DIMINDEX_1] THEN
  ANTS_TAC THENL [BETA_TAC THEN ARITH_TAC; DISCH_TAC] THEN
  FIRST_ASSUM(X_CHOOSE_TAC `C2:real` o MATCH_MP WH_SLICE_FOURIER_DECAY) THEN
  FIRST_ASSUM(X_CHOOSE_THEN `R2:real` STRIP_ASSUME_TAC o
    MATCH_MP WH_SLICE_SCHWARTZ) THEN
  MATCH_MP_TAC(BETA_RULE(ISPECL
   [`\(q:real^(1,N)finite_sum) (t:real^1).
       (k:num->real->complex) m (drop(fstcart q) * drop t pow 2) *
       fourier (\x. (G:real^(1,N)finite_sum->complex)
                      (pastecart (lift x) (sndcart q))) (drop t)`;
    `\(q:real^(1,N)finite_sum) (t:real^1) (h:real^(1,N)finite_sum).
       (k:num->real->complex) m (drop(fstcart q) * drop t pow 2) *
       fourier (\x. frechet_derivative (G:real^(1,N)finite_sum->complex)
                      (at (pastecart (lift x) (sndcart q)))
                      (pastecart (vec 0) (sndcart h))) (drop t) +
       ((drop(fstcart h) * drop t pow 2) %
        k (SUC m) (drop(fstcart q) * drop t pow 2)) *
       fourier (\x. G(pastecart (lift x) (sndcart q))) (drop t)`;
    `\t:real^1. (&2 * ((abs((B:num->real) m) * C1 +
                        abs(B(SUC m)) * abs C2) / &2)) *
                inv(&1 + drop t pow 2)`;
    `q:real^(1,N)finite_sum`] WH_DIFF_UNDER_INTEGRAL_M)) THEN
  REPEAT CONJ_TAC THENL
  [MAP_EVERY X_GEN_TAC [`r:real^(1,N)finite_sum`; `x:real^1`] THEN
   MP_TAC(ISPECL
    [`( * ):complex->complex->complex`;
     `\q:real^(1,N)finite_sum.
        (k:num->real->complex) m (drop(fstcart q) * drop(x:real^1) pow 2)`;
     `\q:real^(1,N)finite_sum.
        fourier (\y. (G:real^(1,N)finite_sum->complex)
                       (pastecart (lift y) (sndcart q))) (drop(x:real^1))`;
     `\h:real^(1,N)finite_sum. (drop(fstcart h) * drop(x:real^1) pow 2) %
        (k:num->real->complex) (SUC m)
          (drop(fstcart(r:real^(1,N)finite_sum)) * drop x pow 2)`;
     `\h:real^(1,N)finite_sum.
        fourier (\y. frechet_derivative (G:real^(1,N)finite_sum->complex)
                       (at (pastecart (lift y)
                         (sndcart(r:real^(1,N)finite_sum))))
                       (pastecart (vec 0) (sndcart h))) (drop(x:real^1))`;
     `r:real^(1,N)finite_sum`] HAS_DERIVATIVE_BILINEAR_AT) THEN
   REWRITE_TAC[BILINEAR_COMPLEX_MUL] THEN DISCH_THEN MATCH_MP_TAC THEN
   CONJ_TAC THENL
   [MATCH_MP_TAC WH_KERNEL_QDERIV THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL
     [`sndcart:real^(1,N)finite_sum->real^N`;
      `\p. fourier (\y. (G:real^(1,N)finite_sum->complex)
                          (pastecart (lift y) p)) (drop(x:real^1))`;
      `sndcart:real^(1,N)finite_sum->real^N`;
      `\u. fourier (\y. frechet_derivative (G:real^(1,N)finite_sum->complex)
                          (at (pastecart (lift y)
                                (sndcart(r:real^(1,N)finite_sum))))
                          (pastecart (vec 0) u)) (drop(x:real^1))`;
      `r:real^(1,N)finite_sum`] DIFF_CHAIN_AT) THEN
    REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
    [MATCH_MP_TAC HAS_DERIVATIVE_LINEAR THEN REWRITE_TAC[LINEAR_SNDCART];
     MP_TAC(SPECL [`G:real^(1,N)finite_sum->complex`; `drop(x:real^1)`;
                   `sndcart(r:real^(1,N)finite_sum)`]
       WH_SLICE_FOURIER_PDERIV) THEN
     ASM_REWRITE_TAC[]]];
   X_GEN_TAC `r:real^(1,N)finite_sum` THEN
   MP_TAC(ISPECL [`(k:num->real->complex) m`;
                  `fourier (\x. (G:real^(1,N)finite_sum->complex)
                     (pastecart (lift x) (sndcart(r:real^(1,N)finite_sum))))`;
                  `drop(fstcart(r:real^(1,N)finite_sum))`]
     WH_KERNEL_PRODUCT_ABSINT) THEN
   DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[WH_CHAIN_CONT] THEN
   CONJ_TAC THENL
   [EXISTS_TAC `(B:num->real) m` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC SCHWARTZ_FHAT_ABSINT THEN ASM_REWRITE_TAC[]];
   X_GEN_TAC `u:real^(1,N)finite_sum` THEN
   MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_ADD THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`(k:num->real->complex) m`;
                   `fourier (\x. frechet_derivative
                      (G:real^(1,N)finite_sum->complex)
                      (at (pastecart (lift x)
                        (sndcart(q:real^(1,N)finite_sum))))
                      (pastecart (vec 0) (sndcart(u:real^(1,N)finite_sum))))`;
                   `drop(fstcart(q:real^(1,N)finite_sum))`]
      WH_KERNEL_PRODUCT_ABSINT) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[WH_CHAIN_CONT;
      WH_FD_FOURIER_ABSINT] THEN
    EXISTS_TAC `(B:num->real) m` THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[WH_SLICE_FOURIER_T2] THEN
    MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_COMPLEX_LMUL THEN
    MP_TAC(ISPECL [`(k:num->real->complex) (SUC m)`;
                   `fourier (\x. higher_partial [1] (higher_partial [1]
                      (G:real^(1,N)finite_sum->complex))
                      (pastecart (lift x) (sndcart(q:real^(1,N)finite_sum))))`;
                   `drop(fstcart(q:real^(1,N)finite_sum))`]
      WH_KERNEL_PRODUCT_ABSINT) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[WH_CHAIN_CONT] THEN
    CONJ_TAC THENL
    [EXISTS_TAC `(B:num->real) (SUC m)` THEN ASM_REWRITE_TAC[];
     MATCH_MP_TAC SCHWARTZ_FHAT_ABSINT THEN ASM_REWRITE_TAC[]]];
   MAP_EVERY X_GEN_TAC
    [`r:real^(1,N)finite_sum`; `x:real^1`; `u:real^(1,N)finite_sum`] THEN
   ASM_SIMP_TAC[WH_SLICE_FOURIER_T2] THEN
   MATCH_MP_TAC(NORM_ARITH
    `!a b:complex x y z. norm a <= x /\ norm b <= y /\ x + y = z
                         ==> norm(a + b) <= z`) THEN
   EXISTS_TAC `abs((B:num->real) m) *
               ((C1 * inv(&1 + drop(x:real^1) pow 2)) *
                norm(u:real^(1,N)finite_sum))` THEN
   EXISTS_TAC `norm(u:real^(1,N)finite_sum) *
               (abs((B:num->real)(SUC m)) *
                (abs C2 * inv(&1 + drop(x:real^1) pow 2)))` THEN
   REPEAT CONJ_TAC THENL
   [REWRITE_TAC[COMPLEX_NORM_MUL] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
    REWRITE_TAC[NORM_POS_LE] THEN CONJ_TAC THENL
    [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(B:num->real) m` THEN
     ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
     MATCH_MP_TAC REAL_LE_TRANS THEN
     EXISTS_TAC `(C1 * inv(&1 + drop(x:real^1) pow 2)) *
                 norm(sndcart(u:real^(1,N)finite_sum))` THEN
     ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
     REWRITE_TAC[NORM_SNDCART] THEN MATCH_MP_TAC REAL_LE_MUL THEN
     ASM_REWRITE_TAC[REAL_LE_INV_EQ] THEN
     MP_TAC(SPEC `drop(x:real^1)` REAL_LE_POW_2) THEN REAL_ARITH_TAC];
    REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX; REAL_ABS_NEG] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC[REAL_ABS_POS] THEN
    CONJ_TAC THENL
    [MP_TAC(ISPEC `u:real^(1,N)finite_sum` NORM_FSTCART) THEN
     REWRITE_TAC[NORM_1];
     ALL_TAC] THEN
    CONJ_TAC THENL [SIMP_TAC[REAL_LE_MUL; NORM_POS_LE]; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC[NORM_POS_LE] THEN
    CONJ_TAC THENL
    [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(B:num->real)(SUC m)` THEN
     ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
     MATCH_MP_TAC REAL_LE_TRANS THEN
     EXISTS_TAC `C2 * inv(&1 + drop(x:real^1) pow 2)` THEN
     ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
     REWRITE_TAC[REAL_ABS_LE; REAL_LE_INV_EQ] THEN
     MP_TAC(SPEC `drop(x:real^1)` REAL_LE_POW_2) THEN REAL_ARITH_TAC];
    REAL_ARITH_TAC];
   MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_INTEGRABLE_BOUND THEN
   EXISTS_TAC `\x:real^1. lift((&2 * ((abs((B:num->real) m) * C1 +
                                       abs(B(SUC m)) * abs C2) / &2)) *
                               inv(&1 + drop x pow 2))` THEN
   REWRITE_TAC[DOMINATOR_SQ_INTEGRABLE; IN_UNIV; NORM_LIFT; LIFT_DROP] THEN
   GEN_TAC THEN MATCH_MP_TAC(REAL_ARITH `&0 <= (a:real) ==> abs a <= a`) THEN
   MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_POS] THEN
    MATCH_MP_TAC REAL_LE_DIV THEN REWRITE_TAC[REAL_POS] THEN
    MATCH_MP_TAC REAL_LE_ADD THEN CONJ_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN
    ASM_REWRITE_TAC[REAL_ABS_POS];
    REWRITE_TAC[REAL_LE_INV_EQ] THEN
    MP_TAC(SPEC `drop(x:real^1)` REAL_LE_POW_2) THEN REAL_ARITH_TAC]]) in
  let WH_PHI_SMOOTH =
 prove
 (`!(k:num->real->complex) (G:real^(1,N)finite_sum->complex) (m:num).
     (!n y. ((\z. k n (drop z)) has_vector_derivative k (SUC n) y)
            (at(lift y))) /\
     (!n. ?B. !w. norm(k n w) <= B) /\
     smooth_on (:real^(1,N)finite_sum) G /\
     (?c. compact c /\ !z. ~(z IN c) ==> G z = Cx(&0))
     ==> smooth_on (:real^(1,N)finite_sum)
          (\q. integral (:real^1)
                (\t. k m (drop(fstcart q) * drop t pow 2) *
                     fourier (\x. G(pastecart (lift x) (sndcart
                       q))) (drop t)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    ASSUME_TAC)) THEN
  MATCH_MP_TAC SMOOTH_ON_INVARIANT_FAMILY THEN
  EXISTS_TAC
   `\g:real^(1,N)finite_sum->complex.
      ?n H. smooth_on (:real^(1,N)finite_sum) H /\
            (?c. compact c /\ !z. ~(z IN c) ==> H z = Cx(&0)) /\
            g = (\q. integral (:real^1)
                      (\t. (k:num->real->complex) n
                             (drop(fstcart q) * drop t pow 2) *
                           fourier (\x. H(pastecart (lift x) (sndcart q)))
                                   (drop t)))` THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
  [MAP_EVERY EXISTS_TAC [`m:num`; `G:real^(1,N)finite_sum->complex`] THEN
   ASM_REWRITE_TAC[];
   GEN_TAC THEN
   DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN
     `H:real^(1,N)finite_sum->complex`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)))) THEN
   X_GEN_TAC `q:real^(1,N)finite_sum` THEN REWRITE_TAC[differentiable] THEN
   MP_TAC(ISPECL [`k:num->real->complex`; `H:real^(1,N)finite_sum->complex`;
                  `n:num`; `q:real^(1,N)finite_sum`] WH_PHI_HAS_DERIVATIVE) THEN
   ASM_REWRITE_TAC[] THEN SMT_TAC[];
   MAP_EVERY X_GEN_TAC [`g:real^(1,N)finite_sum->complex`; `i:num`] THEN
   REWRITE_TAC[DIMINDEX_FINITE_SUM; DIMINDEX_1] THEN
   DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `H:real^(1,N)finite_sum->complex`
        (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))))
     STRIP_ASSUME_TAC) THEN
   SUBGOAL_THEN `!z. (H:real^(1,N)finite_sum->complex) differentiable at z`
   ASSUME_TAC THENL
   [UNDISCH_TAC `smooth_on (:real^(1,N)finite_sum)
                   (H:real^(1,N)finite_sum->complex)` THEN
    REWRITE_TAC[smooth_on] THEN DISCH_THEN(MP_TAC o SPEC `[]:num list`) THEN
    SIMP_TAC[ALL; higher_partial; DIFFERENTIABLE_ON_EQ_DIFFERENTIABLE_AT;
             OPEN_UNIV; IN_UNIV];
    ALL_TAC] THEN
   MP_TAC(ISPECL [`k:num->real->complex`; `H:real^(1,N)finite_sum->complex`;
                  `n:num`] WH_PHI_HAS_DERIVATIVE) THEN
   ASM_REWRITE_TAC[] THEN
   DISCH_THEN(fun th -> REWRITE_TAC[GSYM(MATCH_MP FRECHET_DERIVATIVE_AT
     (SPEC `q:real^(1,N)finite_sum` th))]) THEN
   ASM_CASES_TAC `i = 1` THENL
   [POP_ASSUM SUBST1_TAC THEN
    SUBGOAL_THEN `basis 1:real^(1,N)finite_sum = pastecart (lift(&1)) (vec 0)`
    SUBST1_TAC THENL
    [REWRITE_TAC[PASTECART_VEC_0_EQ_DROP_MUL_BASIS_1; LIFT_DROP;
                 VECTOR_MUL_LID];
     ALL_TAC] THEN
    ASM_SIMP_TAC[FSTCART_PASTECART; SNDCART_PASTECART; LIFT_DROP; PASTECART_VEC;
                 LINEAR_FRECHET_DERIVATIVE; LINEAR_0] THEN
    SUBGOAL_THEN `!z. frechet_derivative (H:real^(1,N)finite_sum->complex)
                        (at z) (vec 0) = vec 0`
    (fun th -> REWRITE_TAC[th]) THENL
    [X_GEN_TAC `z:real^(1,N)finite_sum` THEN MATCH_MP_TAC(ISPEC
      `frechet_derivative (H:real^(1,N)finite_sum->complex) (at z)`
        LINEAR_0) THEN
     MATCH_MP_TAC LINEAR_FRECHET_DERIVATIVE THEN ASM_REWRITE_TAC[];
     ALL_TAC] THEN
    REWRITE_TAC[COMPLEX_VEC_0; FOURIER_0; COMPLEX_MUL_RZERO;
      COMPLEX_ADD_LID] THEN
    MP_TAC(ISPECL [`H:real^(1,N)finite_sum->complex`; `[1]`]
      WH_HP_SMOOTH_SUPPORT) THEN
    ASM_REWRITE_TAC[ALL; DIMINDEX_FINITE_SUM; DIMINDEX_1] THEN
    ANTS_TAC THENL [BETA_TAC THEN ARITH_TAC; DISCH_TAC] THEN
    MP_TAC(ISPECL [`higher_partial [1]
      (H:real^(1,N)finite_sum->complex)`; `[1]`]
      WH_HP_SMOOTH_SUPPORT) THEN
    ASM_REWRITE_TAC[ALL; DIMINDEX_FINITE_SUM; DIMINDEX_1] THEN
    ANTS_TAC THENL [BETA_TAC THEN ARITH_TAC; DISCH_TAC] THEN
    FIRST_ASSUM(X_CHOOSE_THEN `R:real` STRIP_ASSUME_TAC o
      MATCH_MP WH_SLICE_SCHWARTZ) THEN
    MAP_EVERY EXISTS_TAC
     [`SUC n`; `\z. Cx(-- &1) * higher_partial [1] (higher_partial [1]
                    (H:real^(1,N)finite_sum->complex)) z`] THEN
    REPEAT CONJ_TAC THENL
    [MATCH_MP_TAC SMOOTH_ON_COMPLEX_LMUL_UNIV THEN ASM_REWRITE_TAC[ETA_AX];
     REWRITE_TAC[] THEN ASM_SMT_TAC[COMPLEX_MUL_RZERO];
     REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `q:real^(1,N)finite_sum` THEN
     REWRITE_TAC[] THEN AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
     X_GEN_TAC `t:real^1` THEN REWRITE_TAC[] THEN
     ASM_SIMP_TAC[WH_SLICE_FOURIER_T2] THEN
     MP_TAC(ISPECL
      [`\x. higher_partial [1] (higher_partial [1]
             (H:real^(1,N)finite_sum->complex))
             (pastecart (lift x) (sndcart(q:real^(1,N)finite_sum)))`;
       `Cx(-- &1)`; `drop(t:real^1)`] FOURIER_LMUL) THEN
     BETA_TAC THEN ANTS_TAC THENL
     [MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE THEN
      MP_TAC(ISPECL
       [`\x. higher_partial [1] (higher_partial [1]
              (H:real^(1,N)finite_sum->complex))
              (pastecart (lift x) (sndcart(q:real^(1,N)finite_sum)))`;
        `drop(t:real^1)`] FOURIER_MODULATION_ABSINT) THEN
      BETA_TAC THEN DISCH_THEN MATCH_MP_TAC THEN
      MP_TAC(ISPEC
       `\x. higher_partial [1] (higher_partial [1]
             (H:real^(1,N)finite_sum->complex))
             (pastecart (lift x) (sndcart(q:real^(1,N)finite_sum)))`
       SCHWARTZ_ABSINT) THEN
      BETA_TAC THEN ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC THEN CONV_TAC COMPLEX_RING]];
    SUBGOAL_THEN `?j. i = 1 + j /\ 1 <= j /\ j <= dimindex(:N)` MP_TAC THENL
    [EXISTS_TAC `i - 1` THEN ASM_ARITH_TAC;
     DISCH_THEN(X_CHOOSE_THEN `j:num`
       (CONJUNCTS_THEN2 SUBST_ALL_TAC STRIP_ASSUME_TAC))] THEN
    SUBGOAL_THEN
     `basis(1 + j):real^(1,N)finite_sum = pastecart (vec 0:real^1) (basis j)`
    SUBST1_TAC THENL [ASM_SIMP_TAC[PASTECART_VEC_0_BASIS;
      DIMINDEX_1]; ALL_TAC] THEN
    REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART; DROP_VEC; REAL_MUL_LZERO;
                VECTOR_MUL_LZERO; COMPLEX_VEC_0; COMPLEX_MUL_LZERO;
                COMPLEX_ADD_RID] THEN
    MAP_EVERY EXISTS_TAC
     [`n:num`; `higher_partial [1 + j] (H:real^(1,N)finite_sum->complex)`] THEN
    REWRITE_TAC[CONJ_ASSOC] THEN CONJ_TAC THENL
    [MP_TAC(ISPECL [`H:real^(1,N)finite_sum->complex`; `[1 + j]`]
       WH_HP_SMOOTH_SUPPORT) THEN
     ASM_REWRITE_TAC[ALL; DIMINDEX_FINITE_SUM; DIMINDEX_1] THEN
     ANTS_TAC THENL [ASM_ARITH_TAC; SIMP_TAC[]];
     REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `q:real^(1,N)finite_sum` THEN
     REWRITE_TAC[] THEN AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
     X_GEN_TAC `t:real^1` THEN REWRITE_TAC[higher_partial] THEN
     ASM_SIMP_TAC[PASTECART_VEC_0_BASIS; DIMINDEX_1]]]]) in
  let WH_PSI_MUL_SMOOTH =
 prove
 (`!f:real^(1,N)finite_sum->complex.
        smooth_on (:real^(1,N)finite_sum) f
        ==> smooth_on (:real^(1,N)finite_sum)
             (\q. Cx(rtheta(&3 + &4 * drop(fstcart q))) * f q)`,
  GEN_TAC THEN DISCH_TAC THEN
  X_CHOOSE_THEN `d:num->real->complex` STRIP_ASSUME_TAC RTHETA_CHAIN THEN
  SUBGOAL_THEN `smooth_on (:real^1) (\x. Cx(rtheta(drop x)))` ASSUME_TAC THENL
  [MP_TAC(SPEC `d:num->real->complex` WH_CHAIN_SMOOTH) THEN
   ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `0`) THEN
   ASM_REWRITE_TAC[];
   ALL_TAC] THEN
  SUBGOAL_THEN
   `smooth_on (:real^(1,N)finite_sum)
      (\q. Cx(rtheta(&3 + &4 * drop(fstcart q))))`
  ASSUME_TAC THENL
  [MP_TAC(ISPECL [`\x:real^1. Cx(rtheta(drop x))`;
                  `\q:real^(1,N)finite_sum. &4 % fstcart q`; `lift(&3)`]
     SMOOTH_ON_COMPOSE_AFFINE_UNIV) THEN
   ASM_REWRITE_TAC[DROP_ADD; DROP_CMUL; LIFT_DROP] THEN
   DISCH_THEN MATCH_MP_TAC THEN
   MATCH_MP_TAC LINEAR_COMPOSE_CMUL THEN REWRITE_TAC[LINEAR_FSTCART];
   ALL_TAC] THEN
  SUBGOAL_THEN
   `smooth_on (:real^(1,N)finite_sum)
      (\q. lift(rtheta(&3 + &4 * drop(fstcart q))))`
  ASSUME_TAC THENL
  [MP_TAC(ISPECL [`\q:real^(1,N)finite_sum. Cx(rtheta(&3 + &4 *
    drop(fstcart q)))`;
                  `\z:complex. lift(Re z)`]
     SMOOTH_ON_LINEAR_COMPOSE_LEFT_UNIV) THEN
   ASM_REWRITE_TAC[RE_CX] THEN DISCH_THEN MATCH_MP_TAC THEN
   REWRITE_TAC[linear; RE_ADD; RE_CMUL; LIFT_ADD; LIFT_CMUL];
   ALL_TAC] THEN
  MP_TAC(ISPECL [`\q:real^(1,N)finite_sum. lift(rtheta(&3 + &4 *
    drop(fstcart q)))`;
                 `f:real^(1,N)finite_sum->complex`]
                   SMOOTH_ON_DROP_MUL_UNIV) THEN
  ASM_REWRITE_TAC[LIFT_DROP; COMPLEX_CMUL]) in
  let WH_WPARAM_SMOOTH =
 prove
 (`!(k1:num->real->complex) (k2:num->real->complex)
    (H:real^(1,N)finite_sum->complex).
     (!n y. ((\z. k1 n (drop z)) has_vector_derivative k1 (SUC n) y)
            (at(lift y))) /\
     (!n. ?B. !w. norm(k1 n w) <= B) /\
     (!n y. ((\z. k2 n (drop z)) has_vector_derivative k2 (SUC n) y)
            (at(lift y))) /\
     (!n. ?B. !w. norm(k2 n w) <= B) /\
     smooth_on (:real^(1,N)finite_sum) H /\
     (?c. compact c /\ !z. ~(z IN c) ==> H z = Cx(&0))
     ==> smooth_on (:real^(1,N)finite_sum)
          (\q. Cx(rtheta(&3 + &4 * drop(fstcart q))) *
               Cx(inv(sqrt(&2 * pi))) *
               integral (:real^1)
                (\t. (k1 0 (drop(fstcart q) * drop t pow 2) +
                      ii * Cx(drop t) * k2 0 (drop(fstcart q) * drop t pow 2)) *
                     fourier (\x. H(pastecart (lift x) (sndcart
                       q))) (drop t)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)))) THEN
  MP_TAC(ISPECL [`H:real^(1,N)finite_sum->complex`; `[1]`]
    WH_HP_SMOOTH_SUPPORT) THEN
  ASM_REWRITE_TAC[ALL; DIMINDEX_FINITE_SUM; DIMINDEX_1] THEN
  ANTS_TAC THENL [BETA_TAC THEN ARITH_TAC; DISCH_TAC] THEN
  SUBGOAL_THEN
   `!q:real^(1,N)finite_sum.
      integral (:real^1)
       (\t. ((k1:num->real->complex) 0 (drop(fstcart q) * drop t pow 2) +
             ii * Cx(drop t) * (k2:num->real->complex) 0
                                  (drop(fstcart q) * drop t pow 2)) *
            fourier (\x. (H:real^(1,N)finite_sum->complex)
                           (pastecart (lift x) (sndcart q))) (drop t)) =
      integral (:real^1)
       (\t. k1 0 (drop(fstcart q) * drop t pow 2) *
            fourier (\x. H(pastecart (lift x) (sndcart q))) (drop t)) +
      integral (:real^1)
       (\t. k2 0 (drop(fstcart q) * drop t pow 2) *
            fourier (\x. higher_partial [1] H (pastecart (lift x) (sndcart q)))
                    (drop t))`
  (fun th -> REWRITE_TAC[th]) THENL
  [GEN_TAC THEN MATCH_MP_TAC WH_RAW_SLICE_SPLIT THEN
   ASM_SIMP_TAC[WH_CHAIN_CONT] THEN ASM_MESON_TAC[];
   ALL_TAC] THEN
  MATCH_MP_TAC WH_PSI_MUL_SMOOTH THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC SMOOTH_ON_COMPLEX_LMUL_UNIV THEN
  MATCH_MP_TAC SMOOTH_ON_ADD THEN REWRITE_TAC[OPEN_UNIV] THEN
  CONJ_TAC THEN MATCH_MP_TAC WH_PHI_SMOOTH THEN ASM_REWRITE_TAC[]) in
  let WH_WPARAM_SUPPORT =
 prove
 (`!(k1:num->real->complex) (k2:num->real->complex)
    (H:real^(1,N)finite_sum->complex).
     (!n y. ((\z. k1 n (drop z)) has_vector_derivative k1 (SUC n) y)
            (at(lift y))) /\
     (!n. ?B. !w. norm(k1 n w) <= B) /\
     (!w. k1 0 w = Cx(rtheta(&3 + &2 * w)) * ccos(csqrt(Cx w))) /\
     (!n y. ((\z. k2 n (drop z)) has_vector_derivative k2 (SUC n) y)
            (at(lift y))) /\
     (!n. ?B. !w. norm(k2 n w) <= B) /\
     (!w. k2 0 w = Cx(rtheta(&3 + &2 * w)) *
                   (if Cx w = Cx(&0) then Cx(&1)
                    else csin(csqrt(Cx w)) / csqrt(Cx w))) /\
     smooth_on (:real^(1,N)finite_sum) H /\
     (?c. compact c /\ !z. ~(z IN c) ==> H z = Cx(&0))
     ==> ?c. compact c /\
             !q. ~(q IN c)
                 ==> Cx(rtheta(&3 + &4 * drop(fstcart q))) *
                     Cx(inv(sqrt(&2 * pi))) *
                     integral (:real^1)
                      (\t. (k1 0 (drop(fstcart q) * drop t pow 2) +
                            ii * Cx(drop t) *
                            k2 0 (drop(fstcart q) * drop t pow 2)) *
                           fourier (\x. H(pastecart (lift x) (sndcart q)))
                                   (drop t)) = Cx(&0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      ASSUME_TAC)))))) THEN
  FIRST_ASSUM(X_CHOOSE_THEN `R:real` STRIP_ASSUME_TAC o
    MATCH_MP WH_SLICE_SCHWARTZ) THEN
  FIRST_ASSUM(X_CHOOSE_THEN `K:real^(1,N)finite_sum->bool` STRIP_ASSUME_TAC o
    CONJUNCT2) THEN
  EXISTS_TAC `interval[lift(-- &1),lift(R pow 2)] PCROSS
              IMAGE (sndcart:real^(1,N)finite_sum->real^N) K` THEN
  CONJ_TAC THENL
  [MATCH_MP_TAC COMPACT_PCROSS THEN REWRITE_TAC[COMPACT_INTERVAL] THEN
   MATCH_MP_TAC COMPACT_LINEAR_IMAGE THEN ASM_REWRITE_TAC[LINEAR_SNDCART];
   ALL_TAC] THEN
  REWRITE_TAC[FORALL_PASTECART; PASTECART_IN_PCROSS; FSTCART_PASTECART;
              SNDCART_PASTECART; IN_INTERVAL_1; LIFT_DROP; DE_MORGAN_THM;
              REAL_NOT_LE] THEN
  MAP_EVERY X_GEN_TAC [`y:real^1`; `p:real^N`] THEN STRIP_TAC THENL
  [SUBGOAL_THEN `rtheta(&3 + &4 * drop(y:real^1)) = &0` SUBST1_TAC THENL
   [MATCH_MP_TAC RTHETA_ZERO THEN ASM_REAL_ARITH_TAC;
    REWRITE_TAC[COMPLEX_MUL_LZERO]];
   MP_TAC(ISPECL [`(k1:num->real->complex) 0`; `(k2:num->real->complex) 0`;
                  `\x. (H:real^(1,N)finite_sum->complex)(pastecart (lift x) p)`;
                  `R:real`; `drop(y:real^1)`] WH_RAW_SUPPORT) THEN
   REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[WH_CHAIN_CONT; REAL_LT_IMP_LE] THEN ASM_MESON_TAC[];
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[COMPLEX_MUL_RZERO]];
   SUBGOAL_THEN
    `(\x. (H:real^(1,N)finite_sum->complex)(pastecart (lift x) p)) =
     (\x. Cx(&0))`
   SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:real` THEN
    ASM_SMT_TAC[IN_IMAGE; SNDCART_PASTECART];
    REWRITE_TAC[FOURIER_0; COMPLEX_MUL_RZERO] THEN
    REWRITE_TAC[GSYM COMPLEX_VEC_0; INTEGRAL_0] THEN
    REWRITE_TAC[COMPLEX_VEC_0; COMPLEX_MUL_RZERO]]]) in
 prove
 (`?W:(real^1->complex)->real^1->complex.
     (!f g a b.
        smooth_on (:real^1) f /\
        (?k. compact k /\ !x. ~(x IN k) ==> f x = Cx(&0)) /\
        smooth_on (:real^1) g /\
        (?k. compact k /\ !x. ~(x IN k) ==> g x = Cx(&0))
        ==> W (\x. a * f x + b * g x) = (\x. a * W f x + b * W g x)) /\
     (!f. smooth_on (:real^1) f /\
          (?k. compact k /\ !x. ~(x IN k) ==> f x = Cx(&0))
          ==> smooth_on (:real^1) (W f) /\
              (?k. compact k /\ !x. ~(x IN k) ==> W f x = Cx(&0)) /\
              ((!x. f(--x) = f x) ==> !x. W f (lift(x pow 2)) = f(lift x)) /\
              ((!x. f(--x) = --(f x))
               ==> !x. Cx x * W f (lift(x pow 2)) = f(lift x))) /\
     (!H:real^(1,N)finite_sum->complex.
          smooth_on (:real^(1,N)finite_sum) H /\
          (?k. compact k /\ !z. ~(z IN k) ==> H z = Cx(&0))
          ==> smooth_on (:real^(1,N)finite_sum)
                (\q. W (\x. H(pastecart x (sndcart q))) (fstcart q)) /\
              (?k. compact k /\
                   !q. ~(q IN k)
                       ==> W (\x. H(pastecart x (sndcart q))) (fstcart q) =
                           Cx(&0)))`,
  MP_TAC(ISPEC `\z. ccos(csqrt z)` WH_KERNEL_CHAIN) THEN
  REWRITE_TAC[WH_CCOS_CSQRT_HOLO; WH_KC_HCD_BOUND] THEN
  DISCH_THEN(X_CHOOSE_THEN `k1:num->real->complex` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPEC `\z. if z = Cx(&0) then Cx(&1) else csin(csqrt z) / csqrt z`
    WH_KERNEL_CHAIN) THEN
  REWRITE_TAC[WH_CSINC_CSQRT_HOLO; WH_KS_HCD_BOUND] THEN
  DISCH_THEN(X_CHOOSE_THEN `k2:num->real->complex` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC
   `\(f:real^1->complex) (y:real^1).
      Cx(rtheta(&3 + &4 * drop y)) * Cx(inv(sqrt(&2 * pi))) *
      integral (:real^1)
       (\t. ((k1:num->real->complex) 0 (drop y * drop t pow 2) +
             ii * Cx(drop t) * (k2:num->real->complex) 0
                                  (drop y * drop t pow 2)) *
            fourier (\x. f(lift x)) (drop t))` THEN
  REWRITE_TAC[LIFT_DROP] THEN REPEAT CONJ_TAC THENL
  [REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
   X_GEN_TAC `y:real^1` THEN MATCH_MP_TAC WH_W_LINEAR THEN ASM_REWRITE_TAC[];
   GEN_TAC THEN DISCH_TAC THEN
   MP_TAC(SPECL [`k1:num->real->complex`; `k2:num->real->complex`;
                 `f:real^1->complex`] WH_W_SMOOTH) THEN
   MP_TAC(SPECL [`k1:num->real->complex`; `k2:num->real->complex`;
                 `f:real^1->complex`] WH_W_INVERT) THEN
   ASM_REWRITE_TAC[] THEN SMT_TAC[];
   GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC WH_WPARAM_SMOOTH; MATCH_MP_TAC WH_WPARAM_SUPPORT] THEN
   ASM_REWRITE_TAC[]]);;

