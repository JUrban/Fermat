(* ========================================================================= *)
(* L-functions of forms with character: Hecke bound, Euler product of a      *)
(* normalized newform, the Fricke involution and the functional equation,    *)
(* for S_k(N,chi) with chi a Dirichlet character mod N. Write a(n) for       *)
(* qcoefficient (&1) f n.                                                    *)
(*                                                                           *)
(* Hecke bound and L-series. |f|^2 y^k is bounded for f in S_k(N,chi)        *)
(* (CUSP_FORM_CHAR_PETERSSON_BOUNDED), so the path integral for a(n) gives   *)
(* |a(n)|^2 <= C n^k (HECKE_BOUND_CHAR) and L(f,s) = sum a(n) n^(-s)         *)
(* converges absolutely for Re s > k/2 + 1 (LSERIES_ABSCONV_CHAR,            *)
(* LSERIES_SUMS_CHAR).                                                       *)
(*                                                                           *)
(* The Euler product. For a normalized newform, a(mn) = a(m) a(n) when       *)
(* (m,n) = 1 (NORMNEW_CHAR_MULTIPLICATIVE), and for every prime p,           *)
(* a(p^(r+1)) = a(p) a(p^r) - chi(p) p^(k-1) a(p^(r-1)), from T_p f = a(p) f *)
(* for p not dividing N and from U_p f = a(p) f with chi(p) = 0 for p | N    *)
(* (HECKEWCOEFF_PRIME_PRIMEPOW, NORMNEW_CHAR_PRIME_POWER). Hence, for        *)
(* Re s > k/2 + 1 (NEWFORM_CHAR_EULER_PRODUCT),                              *)
(*   L(f,s) = prod_p (1 - a(p) p^(-s) + chi(p) p^(k-1) p^(-2s))^(-1).        *)
(*                                                                           *)
(* The Fricke involution. For A in Gamma0(N) and the Fricke matrix           *)
(* W = (0 -1; N 0), W A = B W with B                                         *)
(* in Gamma0(N) and d_B = a_A (FRICKE_CONJ), and chi(a_A) = cnj(chi(d_A))    *)
(* since a_A d_A == 1 (mod N) (ZCHAR_FRICKE). So fricke_involution N (&k)    *)
(* maps S_k(N,chi)                                                           *)
(* to S_k(N,cnj chi) (WFRICKE_CUSP_FORM_CHAR).                               *)
(*                                                                           *)
(* The functional equation. The decay and Mellin lemmas of mf_lfunlevel.ml   *)
(* hold for chi-forms (CUSP_FORM_CHAR_IMAGDECAY_SCALE,                       *)
(* CUSP_FORM_CHAR_IMAG_SERIES_SCALE, CUSP_FORM_CHAR_MELLIN_SCALE), and also  *)
(* for fricke_involution N (&k) f, which is a form with character cnj chi    *)
(* (HLAMBDA0_IMAGDECAY_CHAR). So hlambda0 N k f is entire                    *)
(* (LAMBDA0_HOLOMORPHIC_CHAR), equals (lam / 2 pi)^s Gamma(s) L(f,s) with    *)
(* lam = sqrt N for Re s > k/2 + 1 (LAMBDA0_MELLIN_CHAR), lfunction0 N k f   *)
(* is an entire continuation of L(f,s) (LFUNCTION0_HOLOMORPHIC_CHAR,         *)
(* LFUNCTION0_LSERIES_CHAR), and                                             *)
(*   hlambda0 N k f s =                                                      *)
(*     i^k hlambda0 N k (fricke_involution N (&k) f) (k - s)                 *)
(* (LAMBDA0_FUNCTIONAL_EQUATION_CHAR), relating L(f,s) to the L-function of  *)
(* a form with character cnj chi.                                            *)
(* ========================================================================= *)
(* Pruned for this repository: 13 of the 19 theorems of this file are kept.  *)

needs "FLT/mf_newform_transport.ml";;
needs "FLT/mf_lfunlevel.ml";;
let mf_lfunchar_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* Hecke's bound and the L-series for S_k(N,chi).                            *)
(* ------------------------------------------------------------------------- *)


let HECKE_BOUND_CHAR = prove
 (`!N k chi f.
        ~(N = 0) /\ dirichlet_character N chi /\ cusp_form_char k N chi f
        ==> ?C. !n. ~(n = 0)
                       ==> norm(qcoefficient (&1) f n) pow 2 <= C * &n pow k`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`N:num`; `k:num`; `chi:num->complex`; `f:complex->complex`]
    CUSP_FORM_CHAR_PETERSSON_BOUNDED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `M:real`) THEN
  SUBGOAL_THEN `&0 <= M` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPEC `ii`) THEN
    REWRITE_TAC[IN_UPPER_HALFPLANE; IM_II; REAL_LT_01; REAL_POW_ONE;
                REAL_MUL_RID] THEN
    MP_TAC(SPEC `norm((f:complex->complex) ii)` REAL_LE_POW_2) THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  EXISTS_TAC `(M:real) * exp(&4 * pi)` THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < &n` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_OF_NUM_LT; LT_NZ]; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:complex->complex`; `qcoefficient (&1) f`; `inv(&n):real`;
                 `n:num`]
    QCOEFF_PATH_INTEGRAL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[REAL_LT_INV_EQ] THEN
    MATCH_MP_TAC MODULAR_FORM_CHAR_QEXPANSION THEN
    MAP_EVERY EXISTS_TAC [`k:num`; `N:num`; `chi:num->complex`] THEN
    ASM_SIMP_TAC[CUSP_FORM_CHAR_IMP_MODULAR_FORM_CHAR];
    ALL_TAC] THEN
  ABBREV_TAC `y = inv(&n):real` THEN
  SUBGOAL_THEN `&0 < y /\ &n * y = &1` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "y" THEN
    ASM_SIMP_TAC[REAL_LT_INV_EQ; REAL_MUL_RINV; REAL_LT_IMP_NZ];
    ALL_TAC] THEN
  ABBREV_TAC `B = sqrt(M * inv(y pow k)) * exp(&2 * pi * &n * y)` THEN
  SUBGOAL_THEN `&0 <= M * inv(y pow k)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[REAL_LE_INV_EQ] THEN
    MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `B:real` o MATCH_MP (REWRITE_RULE[IMP_CONJ]
    HAS_PATH_INTEGRAL_BOUND_LINEPATH)) THEN
  ANTS_TAC THENL
   [EXPAND_TAC "B" THEN MATCH_MP_TAC REAL_LE_MUL THEN
    ASM_SIMP_TAC[SQRT_POS_LE; REAL_EXP_POS_LE];
    ALL_TAC] THEN
  ANTS_TAC THENL
   [X_GEN_TAC `x:complex` THEN DISCH_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP IM_HORIZONTAL_SEGMENT) THEN
    EXPAND_TAC "B" THEN REWRITE_TAC[COMPLEX_NORM_MUL; NORM_CEXP] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN
    REWRITE_TAC[NORM_POS_LE; REAL_EXP_POS_LE] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_RSQRT THEN REWRITE_TAC[GSYM real_div] THEN
      SUBGOAL_THEN `&0 < y pow k` ASSUME_TAC THENL
       [MATCH_MP_TAC REAL_POW_LT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `x:complex` o
        check (is_forall o concl)) THEN
      ASM_REWRITE_TAC[IN_UPPER_HALFPLANE];
      MATCH_MP_TAC REAL_EQ_IMP_LE THEN AP_TERM_TAC THEN
      REWRITE_TAC[RE_NEG; RE_MUL_CX; RE_MUL_II; IM_MUL_CX] THEN
      ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_RING `(Cx(&1) + w) - w = Cx(&1)`; COMPLEX_NORM_CX;
              REAL_ABS_NUM; REAL_MUL_RID] THEN
  DISCH_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `(B:real) pow 2` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[NORM_POS_LE]; ALL_TAC] THEN
  EXPAND_TAC "B" THEN REWRITE_TAC[REAL_POW_MUL] THEN
  ASM_SIMP_TAC[SQRT_POW_2; GSYM REAL_EXP_N] THEN
  MATCH_MP_TAC REAL_EQ_IMP_LE THEN
  EXPAND_TAC "y" THEN REWRITE_TAC[REAL_POW_INV; REAL_INV_INV] THEN
  SUBGOAL_THEN `exp(&2 * &2 * pi * &1) = exp(&4 * pi)` SUBST1_TAC THENL
   [AP_TERM_TAC THEN REAL_ARITH_TAC; REAL_ARITH_TAC]);;

let LSERIES_ABSCONV_CHAR = prove
 (`!N k chi f s.
        ~(N = 0) /\ dirichlet_character N chi /\ cusp_form_char k N chi f /\
        &k / &2 + &1 < Re s
           ==> summable (from 1)
                 (\n. lift(norm(qcoefficient (&1) f n / Cx(&n) cpow s)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`N:num`; `k:num`; `chi:num->complex`; `f:complex->complex`]
    HECKE_BOUND_CHAR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `C:real`) THEN
  SUBGOAL_THEN `&0 <= C` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPEC `1`) THEN
    REWRITE_TAC[ARITH_EQ; REAL_POW_ONE; REAL_MUL_RID] THEN
    MP_TAC(SPEC `norm(qcoefficient (&1) f 1)` REAL_LE_POW_2) THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[summable] THEN MATCH_MP_TAC SERIES_COMPARISON THEN
  EXISTS_TAC `\n. sqrt C * inv(&n rpow (Re s - &k / &2))` THEN CONJ_TAC THENL
   [MP_TAC(SPECL [`1`; `Re s - &k / &2`] REAL_SUMMABLE_ZETA) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `sqrt C` o MATCH_MP REAL_SUMMABLE_LMUL) THEN
    REWRITE_TAC[real_summable; REAL_SUMS; o_DEF] THEN MESON_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `1` THEN X_GEN_TAC `n:num` THEN REWRITE_TAC[GE; IN_FROM] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `&0 < &n` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LT] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[NORM_LIFT; REAL_ABS_NORM; COMPLEX_NORM_DIV] THEN
  SUBGOAL_THEN `norm(Cx(&n) cpow s) = &n rpow (Re s)` SUBST1_TAC THENL
   [ASM_SIMP_TAC[NORM_CPOW_REAL; REAL_CX; RE_CX; rpow]; ALL_TAC] THEN
  ASM_SIMP_TAC[RPOW_SUB; REAL_INV_DIV] THEN
  SUBGOAL_THEN
   `sqrt C * &n rpow (&k / &2) / &n rpow Re s =
    (sqrt C * &n rpow (&k / &2)) / &n rpow Re s`
  SUBST1_TAC THENL [REWRITE_TAC[real_div; REAL_MUL_ASSOC]; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_DIV2_EQ; RPOW_POS_LT] THEN
  ASM_SIMP_TAC[GSYM SQRT_POW_RPOW; REAL_LT_IMP_LE; GSYM SQRT_MUL] THEN
  MATCH_MP_TAC REAL_LE_RSQRT THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_ARITH_TAC);;

let LSERIES_SUMS_CHAR = prove
 (`!N k chi f s.
        ~(N = 0) /\ dirichlet_character N chi /\ cusp_form_char k N chi f /\
        &k / &2 + &1 < Re s
           ==> ((\n. qcoefficient (&1) f n / Cx(&n) cpow s) sums lseries f s)
               (from 1)`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP LSERIES_ABSCONV_CHAR) THEN
  DISCH_TAC THEN REWRITE_TAC[lseries; SUMS_INFSUM; summable] THEN
  MATCH_MP_TAC SERIES_COMPARISON THEN
  EXISTS_TAC `\n. norm(qcoefficient (&1) f n / Cx(&n) cpow s)` THEN
  ASM_REWRITE_TAC[o_DEF; GSYM summable; REAL_LE_REFL] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The Fricke involution maps S_k(N,chi) to S_k(N,cnj chi).                  *)
(* ------------------------------------------------------------------------- *)

let FRICKE_CONJ = prove
 (`!N A. A IN congruence_subgroup_0 N
         ==> ?B. B IN congruence_subgroup_0 N /\ B$2$2 = A$1$1 /\
                 ring_matrix_mul integer_ring
                     (ring_mat2 (&0) (-- &1) (&N) (&0)) A =
                         ring_matrix_mul integer_ring B
                             (ring_mat2 (&0) (-- &1) (&N) (&0))`,
  GEN_TAC THEN
  REWRITE_TAC[FORALL_MAT2; IN_CONGRUENCE_SUBGROUP_0_MAT2; RING_MAT2_COMPONENT]
  THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN
  REWRITE_TAC[int_divides] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `e:int` SUBST_ALL_TAC)) THEN
  EXISTS_TAC `(ring_mat2 d (--e) (--(&N * b)) a:mat2)` THEN
  REWRITE_TAC[IN_CONGRUENCE_SUBGROUP_0_MAT2; INTEGER_MATRIX_MUL_MAT2; MAT2_EQ;
              RING_MAT2_COMPONENT] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
  CONV_TAC INTEGER_RULE);;

let ZCHAR_FRICKE = prove
 (`!N chi A.
        ~(N = 0) /\ dirichlet_character N chi /\ A IN congruence_subgroup_0 N
        ==> chi (num_of_int ((A$1$1) rem &N)) =
            cnj(chi (num_of_int ((A$2$2) rem &N)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `chi (num_of_int (((A:mat2)$1$1) rem &N)) *
       chi (num_of_int ((A$2$2) rem &N)) = Cx(&1)`
  MP_TAC THENL
   [ASM_SIMP_TAC[GSYM DIRICHLET_CHARACTER_NUM_OF_INT_REM_MUL] THEN
    SUBGOAL_THEN `(chi:num->complex)
        (num_of_int (((A:mat2)$1$1 * A$2$2) rem &N)) =
            chi (num_of_int ((&1) rem &N))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC ZCHAR_CONG_INT THEN
      UNDISCH_TAC `A IN congruence_subgroup_0 N` THEN
      SPEC_TAC(`A:mat2`,`A:mat2`) THEN
      REWRITE_TAC[FORALL_MAT2; IN_CONGRUENCE_SUBGROUP_0_MAT2;
                  RING_MAT2_COMPONENT]
      THEN
      CONV_TAC INTEGER_RULE;
      ASM_SIMP_TAC[ZCHAR_NUM] THEN ASM_MESON_TAC[DIRICHLET_CHARACTER_EQ_1]];
    ALL_TAC] THEN
  MP_TAC(SPECL [`N:num`; `chi:num->complex`; `A:mat2`] ZCHAR_GAMMA0_CNJ) THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`(chi:num->complex)
           (num_of_int (((A:mat2)$1$1) rem &N))`,`u:complex`) THEN
  SPEC_TAC(`(chi:num->complex)
           (num_of_int (((A:mat2)$2$2) rem &N))`,`v:complex`) THEN
  CONV_TAC COMPLEX_RING);;

let WFRICKE_CUSP_FORM_CHAR = prove
 (`!N k chi f.
        ~(N = 0) /\ dirichlet_character N chi /\ cusp_form_char k N chi f
        ==> cusp_form_char k N (\n. cnj(chi n)) (fricke_involution N (&k) f)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FRICKE_INVOLUTION_NUM] THEN
  MATCH_MP_TAC CUSP_FORM_CHAR_CMUL THEN REWRITE_TAC[ETA_AX] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CUSP_FORM_CHAR_INVARIANT) THEN
  UNDISCH_TAC `cusp_form_char k N chi f` THEN
  REWRITE_TAC[CUSP_FORM_CHAR_MULT; cusp_form_mult] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 <
      ring_matrix_det integer_ring (ring_mat2 (&0) (-- &1) (&N) (&0):mat2)`
      ASSUME_TAC THENL
   [ASM_SIMP_TAC[FRICKE_DET_POS]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC HOLOMORPHIC_ON_SLASH THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`A:mat2`; `z:complex`] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`N:num`; `A:mat2`] FRICKE_CONJ) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `B:mat2` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `&0 < ring_matrix_det integer_ring (A:mat2) /\
        &0 < ring_matrix_det integer_ring (B:mat2)` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC SL2Z_DET_POS THEN
      MATCH_MP_TAC GAMMA0_IN_SL2Z THEN EXISTS_TAC `N:num` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[GSYM SLASH_MUL] THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[SLASH_MUL] THEN
    TRANS_TAC EQ_TRANS
     `modular_slash (&k) (ring_mat2 (&0) (-- &1) (&N) (&0):mat2)
         (\w. chi (num_of_int (((B:mat2)$2$2) rem &N)) *
          (f:complex->complex) w) z` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SLASH_UHP_EQ THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[SLASH_CMUL] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC ZCHAR_FRICKE THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `A:mat2` THEN DISCH_TAC THEN
    MP_TAC(SPECL
           [`k:num`; `(ring_mat2 (&0) (-- &1) (&N) (&0):mat2)`;
            `f:complex->complex`]
      SLASH_AT_INFINITY_ALL) THEN
    ASM_SIMP_TAC[]]);;
(* ------------------------------------------------------------------------- *)
(* Chi-forms on the rescaled imaginary axis: decay, q-series and Mellin.     *)
(* ------------------------------------------------------------------------- *)


let CUSP_FORM_CHAR_IMAGDECAY_SCALE = prove
 (`!k N chi f lam.
        ~(N = 0) /\ dirichlet_character N chi /\ cusp_form_char k N chi f /\
        &0 < lam
        ==> imagdecay (\z. f(z / Cx lam))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `modular_form_char k N chi f /\ qcoefficient (&1) f 0 = Cx(&0)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[CUSP_FORM_CHAR_IMP_MODULAR_FORM_CHAR] THEN
    MATCH_MP_TAC CUSP_FORM_CHAR_QCOEFF_0 THEN
    MAP_EVERY EXISTS_TAC [`k:num`; `N:num`; `chi:num->complex`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`&1`; `f:complex->complex`; `qcoefficient (&1) f`; `1`]
    QEXPANSION_ORDER_BOUND) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[REAL_LT_01; ARITH_RULE `n < 1 <=> n = 0`] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC MODULAR_FORM_CHAR_QEXPANSION THEN
      MAP_EVERY EXISTS_TAC [`k:num`; `N:num`; `chi:num->complex`] THEN
      ASM_REWRITE_TAC[];
      GEN_TAC THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_POW_1] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:real` (X_CHOOSE_THEN `B0:real`
    STRIP_ASSUME_TAC)) THEN
  MATCH_MP_TAC IMAGDECAY_EVENTUALLY THEN
  MAP_EVERY EXISTS_TAC [`B0:real`; `&2 * pi / lam`; `lam * c:real`] THEN
  REPEAT CONJ_TAC THENL
   [SUBGOAL_THEN
     `(\z. f(z / Cx lam)) = (f:complex->complex) o (\z. z / Cx lam)`
    SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL
     [REWRITE_TAC[complex_div] THEN
      MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_RMUL THEN
      REWRITE_TAC[CONTINUOUS_ON_ID];
      ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `upper_halfplane` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC HOLOMORPHIC_ON_IMP_CONTINUOUS_ON THEN
      MATCH_MP_TAC CUSP_FORM_CHAR_HOLOMORPHIC THEN
      MAP_EVERY EXISTS_TAC [`k:num`; `N:num`; `chi:num->complex`] THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_UPPER_HALFPLANE; IM_DIV_CX] THEN
      ASM_SIMP_TAC[REAL_LT_DIV]];
    ASM_SIMP_TAC[TWOPI_DIV_POS];
    X_GEN_TAC `y:real` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `(ii * Cx y) / Cx lam` o check (fun th ->
      can (find_term ((=) `B0:real`)) (concl th))) THEN
    REWRITE_TAC[IM_DIV_CX; IM_MUL_II; RE_CX; NORM_NOME; REAL_DIV_1] THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN ASM_REAL_ARITH_TAC;
                    ALL_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH `b = c ==> a <= b ==> a <= c`) THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    UNDISCH_TAC `&0 < lam` THEN CONV_TAC REAL_FIELD]);;

let CUSP_FORM_CHAR_IMAG_SERIES_SCALE = prove
 (`!k N chi f lam y.
        ~(N = 0) /\ dirichlet_character N chi /\ cusp_form_char k N chi f /\
        &0 < lam /\ &0 < y
        ==> ((\n. qcoefficient (&1) f n *
                  cexp(--(Cx((&2 * pi / lam) * &n) * Cx y)))
             sums f((ii * Cx y) / Cx lam)) (from 1) /\
            real_summable (from 1)
              (\n. norm(qcoefficient (&1) f n *
                        cexp(--(Cx((&2 * pi / lam) * &n) * Cx y))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(ii * Cx y) / Cx lam IN upper_halfplane` ASSUME_TAC THENL
   [REWRITE_TAC[IN_UPPER_HALFPLANE; IM_DIV_CX; IM_MUL_II; RE_CX] THEN
    ASM_SIMP_TAC[REAL_LT_DIV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. cexp(--(Cx((&2 * pi / lam) * &n) * Cx y)) =
        nome (&1) ((ii * Cx y) / Cx lam) pow n`
  (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN REWRITE_TAC[nome; GSYM CEXP_N] THEN AP_TERM_TAC THEN
    REWRITE_TAC[CX_MUL; CX_DIV; complex_div; COMPLEX_INV_1] THEN
    SUBGOAL_THEN `~(Cx lam = Cx(&0))` MP_TAC THENL
     [REWRITE_TAC[CX_INJ] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MP_TAC COMPLEX_POW_II_2 THEN CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN `modular_form_char k N chi f /\ qcoefficient (&1) f 0 = Cx(&0)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[CUSP_FORM_CHAR_IMP_MODULAR_FORM_CHAR] THEN
    MATCH_MP_TAC CUSP_FORM_CHAR_QCOEFF_0 THEN
    MAP_EVERY EXISTS_TAC [`k:num`; `N:num`; `chi:num->complex`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`k:num`; `N:num`; `chi:num->complex`; `f:complex->complex`]
    MODULAR_FORM_CHAR_QEXPANSION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `(ii * Cx y) / Cx lam`) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `1` o MATCH_MP (REWRITE_RULE[IMP_CONJ]
      SUMS_OFFSET)) THEN
    ASM_REWRITE_TAC[ARITH; NUMSEG_SING; VSUM_SING; COMPLEX_MUL_LZERO;
                    COMPLEX_SUB_RZERO];
    MP_TAC(ISPECL [`&1`; `f:complex->complex`; `qcoefficient (&1) f`;
                   `(ii * Cx y) / Cx lam`] QEXPANSION_ABSCONV) THEN
    ASM_REWRITE_TAC[REAL_LT_01] THEN
    DISCH_THEN(MP_TAC o SPEC `1` o MATCH_MP SUMMABLE_FROM_ELSEWHERE) THEN
    REWRITE_TAC[REAL_SUMMABLE; o_DEF] THEN DISCH_THEN ACCEPT_TAC]);;

let CUSP_FORM_CHAR_MELLIN_SCALE = prove
 (`!N k chi f lam s.
        ~(N = 0) /\ dirichlet_character N chi /\ cusp_form_char k N chi f /\
        &0 < lam /\
        &k / &2 + &1 < Re s
        ==> (\t. f((ii * Cx(drop t)) / Cx lam) * Cx(drop t) cpow (s - Cx(&1)))
            absolutely_integrable_on {t | &0 <= drop t} /\
            integral {t | &0 <= drop t}
              (\t. f((ii * Cx(drop t)) / Cx lam) *
                   Cx(drop t) cpow (s - Cx(&1))) =
            cgamma s / Cx(&2 * pi / lam) cpow s * lseries f s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < Re s` ASSUME_TAC THENL
   [MP_TAC(SPEC `k:num` REAL_POS) THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &2 * pi / lam` ASSUME_TAC THENL
   [ASM_SIMP_TAC[TWOPI_DIV_POS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. 1 <= n
        ==> ((\t. qcoefficient (&1) f n *
                  (cexp(--(Cx((&2 * pi / lam) * &n) * Cx(drop t))) *
                   Cx(drop t) cpow (s - Cx(&1))))
             has_integral
             (qcoefficient (&1) f n *
              (cgamma s / Cx((&2 * pi / lam) * &n) cpow s)))
            {t | &0 <= drop t} /\
            ((\t. lift(norm(qcoefficient (&1) f n *
                            (cexp(--(Cx((&2 * pi / lam) * &n) * Cx(drop t))) *
                             Cx(drop t) cpow (s - Cx(&1))))))
             has_integral
             lift(norm(qcoefficient (&1) f n) *
                  Re(cgamma(Cx(Re s)) /
                     Cx((&2 * pi / lam) * &n) cpow Cx(Re s))))
            {t | &0 <= drop t}`
  (LABEL_TAC "term") THENL
   [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC MELLIN_EXP_TERM THEN
    ASM_SIMP_TAC[REAL_LT_MUL; REAL_OF_NUM_LT; ARITH_RULE `1 <= n ==> 0 < n`];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n w. 1 <= n
          ==> Cx((&2 * pi / lam) * &n) cpow w =
              Cx(&2 * pi / lam) cpow w * Cx(&n) cpow w`
  (LABEL_TAC "split") THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `Cx((&2 * pi / lam) * &n) = Cx(&2 * pi / lam) * Cx(&n)`
    SUBST1_TAC THENL [REWRITE_TAC[GSYM CX_MUL]; ALL_TAC] THEN
    MATCH_MP_TAC CPOW_MUL_REAL THEN
    REWRITE_TAC[REAL_CX; RE_CX; REAL_POS] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\n t. qcoefficient (&1) f n *
           (cexp(--(Cx((&2 * pi / lam) * &n) * Cx(drop t))) *
            Cx(drop t) cpow (s - Cx(&1)))`;
    `\t. f((ii * Cx(drop t)) / Cx lam) * Cx(drop t) cpow (s - Cx(&1))`;
    `{t:real^1 | &0 <= drop t}`; `from 1`;
    `\n. norm(qcoefficient (&1) f n) *
         Re(cgamma(Cx(Re s)) / Cx((&2 * pi / lam) * &n) cpow Cx(Re s))`]
   SERIES_INTEGRAL_NORM) THEN
  REWRITE_TAC[IN_FROM] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [X_GEN_TAC `n:num` THEN DISCH_TAC THEN
      USE_THEN "term" (MP_TAC o C MATCH_MP (ASSUME `1 <= n`)) THEN
      REWRITE_TAC[absolutely_integrable_on] THEN STRIP_TAC THEN CONJ_TAC THEN
      FIRST_ASSUM(ACCEPT_TAC o MATCH_MP HAS_INTEGRAL_INTEGRABLE);
      X_GEN_TAC `n:num` THEN DISCH_TAC THEN MATCH_MP_TAC INTEGRAL_UNIQUE THEN
      USE_THEN "term" (ACCEPT_TAC o CONJUNCT2 o C MATCH_MP (ASSUME `1 <= n`));
      SUBGOAL_THEN
       `real_summable (from 1)
          (\n. norm(qcoefficient (&1) f n / Cx(&n) cpow Cx(Re s)))`
      MP_TAC THENL
       [REWRITE_TAC[REAL_SUMMABLE; o_DEF] THEN
        MATCH_MP_TAC LSERIES_ABSCONV_CHAR THEN
        MAP_EVERY EXISTS_TAC [`N:num`; `k:num`; `chi:num->complex`] THEN
        ASM_REWRITE_TAC[RE_CX];
        ALL_TAC] THEN
      DISCH_THEN(MP_TAC o
        SPEC `Re(cgamma(Cx(Re s)) / Cx(&2 * pi / lam) cpow Cx(Re s))` o
        MATCH_MP REAL_SUMMABLE_LMUL) THEN
      MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] REAL_SUMMABLE_EQ) THEN
      X_GEN_TAC `n:num` THEN REWRITE_TAC[IN_FROM] THEN DISCH_TAC THEN
      ASM_SIMP_TAC[] THEN
      SUBGOAL_THEN `Cx(&n) cpow Cx(Re s) = Cx(exp(Re s * log(&n)))`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[CPOW_REAL_REAL; REAL_CX; RE_CX; REAL_OF_NUM_LT;
                     ARITH_RULE `1 <= n ==> 0 < n`];
        ALL_TAC] THEN
      REWRITE_TAC[complex_div; COMPLEX_INV_MUL; COMPLEX_MUL_ASSOC] THEN
      REWRITE_TAC[GSYM complex_div; RE_DIV_CX; COMPLEX_NORM_DIV;
                  COMPLEX_NORM_CX; REAL_ABS_EXP] THEN
      REWRITE_TAC[real_div; REAL_MUL_AC];
      X_GEN_TAC `t:real^1` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
      ASM_CASES_TAC `drop t = &0` THENL
       [ASM_REWRITE_TAC[cpow; COMPLEX_MUL_RZERO; COMPLEX_NORM_0;
                        REAL_SUMMABLE_0];
        ALL_TAC] THEN
      SUBGOAL_THEN `&0 < drop t` ASSUME_TAC THENL
       [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MP_TAC(SPECL [`k:num`; `N:num`; `chi:num->complex`; `f:complex->complex`;
                    `lam:real`; `drop t`]
        CUSP_FORM_CHAR_IMAG_SERIES_SCALE) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPEC `norm(Cx(drop t) cpow (s - Cx(&1)))` o
        MATCH_MP REAL_SUMMABLE_RMUL o CONJUNCT2) THEN
      REWRITE_TAC[COMPLEX_NORM_MUL; REAL_MUL_ASSOC];
      X_GEN_TAC `t:real^1` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
      ASM_CASES_TAC `drop t = &0` THENL
       [ASM_REWRITE_TAC[cpow; COMPLEX_MUL_RZERO] THEN
        REWRITE_TAC[GSYM COMPLEX_VEC_0; SERIES_0];
        ALL_TAC] THEN
      SUBGOAL_THEN `&0 < drop t` ASSUME_TAC THENL
       [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MP_TAC(SPECL [`k:num`; `N:num`; `chi:num->complex`; `f:complex->complex`;
                    `lam:real`; `drop t`]
        CUSP_FORM_CHAR_IMAG_SERIES_SCALE) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPEC `Cx(drop t) cpow (s - Cx(&1))` o
        MATCH_MP SERIES_COMPLEX_RMUL o CONJUNCT1) THEN
      REWRITE_TAC[GSYM COMPLEX_MUL_ASSOC]];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN MATCH_MP_TAC SERIES_UNIQUE THEN
  EXISTS_TAC
   `\n. integral {t | &0 <= drop t}
          (\t. qcoefficient (&1) f n *
               (cexp(--(Cx((&2 * pi / lam) * &n) * Cx(drop t))) *
                Cx(drop t) cpow (s - Cx(&1))))` THEN
  EXISTS_TAC `from 1` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`N:num`; `k:num`; `chi:num->complex`; `f:complex->complex`;
                `s:complex`] LSERIES_SUMS_CHAR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `cgamma s / Cx(&2 * pi / lam) cpow s` o
    MATCH_MP SERIES_COMPLEX_LMUL) THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] SUMS_EQ) THEN
  X_GEN_TAC `n:num` THEN REWRITE_TAC[IN_FROM] THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  USE_THEN "term" (SUBST1_TAC o MATCH_MP INTEGRAL_UNIQUE o CONJUNCT1 o
    C MATCH_MP (ASSUME `1 <= n`)) THEN
  ASM_SIMP_TAC[] THEN REWRITE_TAC[complex_div; COMPLEX_INV_MUL] THEN
  CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* The completed L-function of a chi-form: continuation and functional       *)
(* equation.                                                                 *)
(* ------------------------------------------------------------------------- *)

let HLAMBDA0_IMAGDECAY_CHAR = prove
 (`!N k chi f.
        ~(N = 0) /\ dirichlet_character N chi /\ cusp_form_char k N chi f
        ==> imagdecay (\z. f(z / Cx(sqrt(&N)))) /\
            imagdecay (\z. fricke_involution N (&k) f (z / Cx(sqrt(&N))))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CUSP_FORM_CHAR_IMAGDECAY_SCALE THENL
   [MAP_EVERY EXISTS_TAC [`k:num`; `N:num`; `chi:num->complex`] THEN
    ASM_SIMP_TAC[SQRT_NUM_POS];
    MAP_EVERY EXISTS_TAC
     [`k:num`; `N:num`; `\n. cnj((chi:num->complex) n)`] THEN
    ASM_SIMP_TAC[SQRT_NUM_POS; WFRICKE_CUSP_FORM_CHAR;
                 DIRICHLET_CHARACTER_CNJ]]);;

let LAMBDA0_HOLOMORPHIC_CHAR = prove
 (`!N k chi f.
        ~(N = 0) /\ dirichlet_character N chi /\ cusp_form_char k N chi f
        ==> (hlambda0 N k f) holomorphic_on (:complex)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[hlambda0] THEN
  MATCH_MP_TAC HLAMBDA2_HOLOMORPHIC THEN
  MATCH_MP_TAC HLAMBDA0_IMAGDECAY_CHAR THEN
  EXISTS_TAC `chi:num->complex` THEN ASM_REWRITE_TAC[]);;


let LAMBDA0_MELLIN_CHAR = prove
 (`!N k chi f s.
        ~(N = 0) /\ dirichlet_character N chi /\ cusp_form_char k N chi f /\
        &k / &2 + &1 < Re s
        ==> hlambda0 N k f s =
            cgamma s / Cx(&2 * pi / sqrt(&N)) cpow s * lseries f s`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`N:num`; `k:num`; `chi:num->complex`; `f:complex->complex`;
                `sqrt(&N)`; `s:complex`] CUSP_FORM_CHAR_MELLIN_SCALE) THEN
  ASM_SIMP_TAC[SQRT_NUM_POS] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
  REWRITE_TAC[hlambda0] THEN
  MP_TAC(SPECL [`N:num`; `k:num`; `chi:num->complex`; `f:complex->complex`]
    HLAMBDA0_IMAGDECAY_CHAR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:num`; `\z. (f:complex->complex)(z / Cx(sqrt(&N)))`;
                 `\z. fricke_involution N (&k) f (z / Cx(sqrt(&N)))`;
                 `s:complex`]
    HLAMBDA2_MELLIN) THEN
  ASM_SIMP_TAC[] THEN ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC FRICKE_IMAG_INVERSION THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN ACCEPT_TAC]);;

let LAMBDA0_FUNCTIONAL_EQUATION_CHAR = prove
 (`!N k chi f s.
        ~(N = 0) /\ dirichlet_character N chi /\ cusp_form_char k N chi f
        ==> hlambda0 N k f s =
            ii pow k * hlambda0 N k (fricke_involution N (&k) f) (Cx(&k) - s)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[hlambda0] THEN
  MP_TAC(SPECL [`N:num`; `k:num`; `chi:num->complex`; `f:complex->complex`]
    HLAMBDA0_IMAGDECAY_CHAR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:num`; `\z. (f:complex->complex)(z / Cx(sqrt(&N)))`;
                `\z. fricke_involution N (&k) f (z / Cx(sqrt(&N)))`;
                `s:complex`]
    HLAMBDA2_FUNCTIONAL_EQUATION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  AP_TERM_TAC THEN AP_THM_TAC THEN MATCH_MP_TAC HLAMBDA2_UHP_EQ THEN
  REWRITE_TAC[] THEN X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC WFRICKE_WFRICKE THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `(z:complex) IN upper_halfplane` THEN
  REWRITE_TAC[IN_UPPER_HALFPLANE; IM_DIV_CX] THEN
  ASM_SIMP_TAC[REAL_LT_DIV; SQRT_NUM_POS]);;
the_interface := mf_lfunchar_saved_interface;;
