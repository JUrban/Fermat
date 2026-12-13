(* ========================================================================= *)
(* The Petersson inner product on cusp forms of level one.                   *)
(*                                                                           *)
(* For an integer k and functions f and g on the upper half-plane,           *)
(*                                                                           *)
(*   petersson_product k f g =                                               *)
(*     integral modular_fundamental_domain                                   *)
(*       (\z. f z * cnj(g z) * Cx(Im z zpow (k - &2)))                       *)
(*                                                                           *)
(* is the integral of f cnj(g) y^k over the standard fundamental domain of   *)
(* the modular group with respect to the hyperbolic area element             *)
(* dx dy / y^2. The integral is the one of Multivariate/integration.ml over  *)
(* a subset of complex = real^2, and y^k is the integer power Im z zpow k    *)
(* of a real number. Below, L is group_carrier modular_group, D is           *)
(* modular_fundamental_domain, and g z is fractional_linear g z.             *)
(*                                                                           *)
(* Main results:                                                             *)
(*   HAS_ABSOLUTE_INTEGRAL_FRACTIONAL_LINEAR_IMAGE (and _GEN for             *)
(*     vector-valued functions), ABSOLUTELY_INTEGRABLE_FRACTIONAL_LINEAR_    *)
(*     IMAGE, INTEGRAL_FRACTIONAL_LINEAR_IMAGE: the area element             *)
(*     dx dy / y^2 is invariant under every integer matrix g of nonzero      *)
(*     determinant. For a measurable subset s of the upper half-plane,       *)
(*     h(g z) / Im(z)^2 is absolutely integrable over s iff h(w) / Im(w)^2   *)
(*     is so over the image g(s), and the integrals are equal. This is the   *)
(*     change of variables formula: the real Jacobian of z |-> g z is        *)
(*     |det g / (c z + d)^2|^2, by DET_MATRIX_COMPLEX_MUL.                   *)
(*   MODULAR_FUNDAMENTAL_DOMAIN_FINITE_AREA: 1 / y^2 is integrable over D    *)
(*     (ABSOLUTELY_INTEGRABLE_INV_IM_POW_2_STRIP: over every strip           *)
(*     a <= Re z <= b, c <= Im z with c > 0).                                *)
(*   MODULAR_SLASH_MUL_CNJ_ADJUGATE (and _ADJUGATE_RIGHT): the function      *)
(*     u cnj(v) y^k and the slash operator of weight k, continuing           *)
(*     MODULAR_SLASH_MUL_CNJ of Modular/modular_forms.ml. For an integer     *)
(*     matrix of nonzero determinant the slash moves from one argument to    *)
(*     the other with the adjugate matrix.                                   *)
(*   ABSOLUTELY_INTEGRABLE_PETERSSON_PRODUCT: the integrand of the           *)
(*     Petersson product is absolutely integrable over D if f and g are      *)
(*     modular forms of weight k and level one of which at least one is a    *)
(*     cusp form (ABSOLUTELY_INTEGRABLE_PETERSSON_INTEGRAND is the general   *)
(*     criterion: continuity and a bound for |u| |v| y^k on a measurable     *)
(*     set of finite hyperbolic area). ABSOLUTELY_INTEGRABLE_PETERSSON_      *)
(*     PRODUCT_SLASH: the same for two cusp forms slashed by integer         *)
(*     matrices of positive determinant.                                     *)
(*   PETERSSON_PRODUCT_CNJ, PETERSSON_PRODUCT_LADD, _LSUB, _LMUL, _LNEG,     *)
(*     _RADD, _RSUB, _RMUL, _RNEG: on modular forms of weight k and level    *)
(*     one of which at least one is a cusp form, the product is Hermitian,   *)
(*     linear in f and conjugate linear in g. PETERSSON_PRODUCT_EQ: it       *)
(*     depends only on the values of f and g on the upper half-plane.        *)
(*   PETERSSON_PRODUCT_POS_LE, PETERSSON_PRODUCT_EQ_0, PETERSSON_PRODUCT_    *)
(*     POS_LT: for a cusp form f the product of f with itself is real and    *)
(*     nonnegative, and it is zero only if f vanishes on the upper           *)
(*     half-plane (the integrand is continuous and nonnegative, and f is     *)
(*     holomorphic).                                                         *)
(*   PETERSSON_PRODUCT_FRACTIONAL_LINEAR_IMAGE: the integral over the        *)
(*     translate g(D) of the fundamental domain by g in L is the same;       *)
(*     HAS_ABSOLUTE_INTEGRAL_PETERSSON_FRACTIONAL_LINEAR_IMAGE: so it is     *)
(*     for the integrals over s and g(s), for every measurable subset s of   *)
(*     the upper half-plane and all modular forms f1 and f2.                 *)
(*   ABSOLUTELY_INTEGRABLE_PETERSSON_INTEGRAND_IMAGE: for an integer matrix  *)
(*     g of nonzero determinant, if h(g z) = u(z) cnj(v(z)) y^k on a         *)
(*     measurable subset s of the upper half-plane and u cnj(v) y^(k-2) is   *)
(*     absolutely integrable over s, then h(w) / Im(w)^2 is absolutely       *)
(*     integrable over g(s), with the same integral.                         *)
(*   ABSOLUTELY_INTEGRABLE_PETERSSON_INTEGRAND_ALT: the integrand of the     *)
(*     Petersson product with the factor y^k / y^2 in place of y^(k-2) has   *)
(*     the same integrability and the same integral, over every subset of    *)
(*     the upper half-plane.                                                 *)
(*   ABSOLUTELY_INTEGRABLE_INV_IM_POW_2_FRACTIONAL_LINEAR_IMAGE: a           *)
(*     measurable subset of the upper half-plane of finite hyperbolic area   *)
(*     is mapped by an integer matrix of nonzero determinant to a set of the *)
(*     same area.                                                            *)
(*   MODULAR_FUNDAMENTAL_DOMAIN_AREA, MODULAR_FUNDAMENTAL_DOMAIN_AREA_POS:   *)
(*     the hyperbolic area of D, the integral of dx dy / y^2, is pi / 3      *)
(*     (MODULAR_FUNDAMENTAL_DOMAIN_AREA_LEMMA: the change of variables       *)
(*     w |-> Re w + i / Im w turns dx dy / y^2 into the Lebesgue measure     *)
(*     and D into the region |Re w| <= 1/2, 0 < Im w,                        *)
(*     (Im w)^2 (1 - (Re w)^2) <= 1, whose closure is compact of measure     *)
(*     pi / 3).                                                              *)
(*   PETERSSON_PRODUCT_CNJ_GEN, PETERSSON_PRODUCT_LADD_GEN,                  *)
(*     PETERSSON_PRODUCT_LMUL_GEN, PETERSSON_PRODUCT_LVSUM_GEN,              *)
(*     PETERSSON_PRODUCT_POS_LE_GEN, PETERSSON_PRODUCT_EQ_0_GEN: the         *)
(*     integral petersson_product k u v for arbitrary functions u and v with *)
(*     integrable integrands: it is Hermitian and linear in u, the product   *)
(*     of u with itself is real and nonnegative, and for a holomorphic u it  *)
(*     is zero only if u vanishes on the upper half-plane (the theorems      *)
(*     above on forms of level one are special cases).                       *)
(*                                                                           *)
(* The general facts used here are in earlier files.                         *)
(* Modular/modular_action.ml has the geometry: images of measurable and of   *)
(* negligible subsets of the upper half-plane under g                        *)
(* (LEBESGUE_MEASURABLE_FRACTIONAL_LINEAR_IMAGE,                             *)
(* NEGLIGIBLE_FRACTIONAL_LINEAR_IMAGE), the interior of D and its frontier,  *)
(* which is negligible (INTERIOR_MODULAR_FUNDAMENTAL_DOMAIN,                 *)
(* NEGLIGIBLE_FRONTIER_MODULAR_FUNDAMENTAL_DOMAIN), and the translates g(D): *)
(* a point of the upper half-plane outside the translates of the frontier of *)
(* D, which form a negligible set, lies in g(D) for exactly two g in L, a    *)
(* matrix h and its negative (MODULAR_FUNDAMENTAL_DOMAIN_IMAGES).            *)
(* Modular/modular_forms.ml has the invariance of f1 cnj(f2) y^k for forms   *)
(* f1 and f2 of weight k (MODULAR_FORMS_MUL_CNJ_INVARIANT, from              *)
(* MODULAR_SLASH_MUL_CNJ), and the bound for |f| |g| y^k on the upper        *)
(* half-plane when f is a cusp form and g a modular form of weight k and     *)
(* level one (CUSP_FORMS_MUL_BOUNDED).                                       *)
(* ========================================================================= *)

needs "Modular/modular_forms.ml";;
needs "Modular/modular_action.ml";;

prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* The hyperbolic area element dx dy / y^2 is invariant: the real Jacobian   *)
(* of z |-> g z is |det g / (c z + d)^2|^2, and Im(g z)^2 is                 *)
(* (det g)^2 Im(z)^2 / |c z + d|^4.                                          *)
(* ------------------------------------------------------------------------- *)

let HAS_ABSOLUTE_INTEGRAL_FRACTIONAL_LINEAR_IMAGE_GEN = prove
 (`!g (h:complex->real^N) s b.
        ~(ring_matrix_det integer_ring g = &0) /\
        lebesgue_measurable s /\ s SUBSET upper_halfplane
        ==> ((\z. inv(Im z pow 2) % h(fractional_linear g z))
             absolutely_integrable_on s /\
             integral s (\z. inv(Im z pow 2) % h(fractional_linear g z)) =
             b <=>
             (\w. inv(Im w pow 2) % h w)
             absolutely_integrable_on IMAGE (fractional_linear g) s /\
             integral (IMAGE (fractional_linear g) s)
                      (\w. inv(Im w pow 2) % h w) = b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\w. inv(Im w pow 2) % (h:complex->real^N) w`;
    `fractional_linear g`;
    `\z w. Cx(real_of_int(ring_matrix_det integer_ring (g:int^2^2))) /
           automorphy_factor g z pow 2 * w`;
    `s:complex->bool`; `b:real^N`]
    HAS_ABSOLUTE_INTEGRAL_CHANGE_OF_VARIABLES) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      MATCH_MP_TAC HAS_DERIVATIVE_AT_WITHIN THEN
      REWRITE_TAC[GSYM has_complex_derivative] THEN
      MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_FRACTIONAL_LINEAR THEN
      MATCH_MP_TAC AUTOMORPHY_FACTOR_NONZERO THEN
      ASM_REWRITE_TAC[GSYM IN_UPPER_HALFPLANE] THEN ASM SET_TAC[];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC FRACTIONAL_LINEAR_INJECTIVE THEN
      EXISTS_TAC `g:int^2^2` THEN ASM_REWRITE_TAC[] THEN ASM SET_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[DET_MATRIX_COMPLEX_MUL] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN
   `!z. z IN s
        ==> abs(norm(Cx(real_of_int(ring_matrix_det integer_ring
                                      (g:int^2^2))) /
                     automorphy_factor g z pow 2) pow 2) %
            inv(Im(fractional_linear g z) pow 2) %
            (h:complex->real^N)(fractional_linear g z) =
            inv(Im z pow 2) % h(fractional_linear g z)`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN `&0 < Im z` ASSUME_TAC THENL
     [REWRITE_TAC[GSYM IN_UPPER_HALFPLANE] THEN ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `~(real_of_int(ring_matrix_det integer_ring (g:int^2^2)) = &0)`
    ASSUME_TAC THENL [ASM_REWRITE_TAC[REAL_OF_INT_CLAUSES]; ALL_TAC] THEN
    SUBGOAL_THEN `~(norm(automorphy_factor g z) = &0)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[COMPLEX_NORM_ZERO; AUTOMORPHY_FACTOR_NONZERO];
      ALL_TAC] THEN
    REWRITE_TAC[VECTOR_MUL_ASSOC] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[IM_FRACTIONAL_LINEAR; COMPLEX_NORM_DIV; COMPLEX_NORM_POW;
                COMPLEX_NORM_CX; REAL_ABS_POW; REAL_ABS_DIV; REAL_ABS_ABS;
                REAL_ABS_NORM; REAL_POW_DIV; REAL_POW2_ABS] THEN
    UNDISCH_TAC `~(norm(automorphy_factor g z) = &0)` THEN
    UNDISCH_TAC
     `~(real_of_int(ring_matrix_det integer_ring (g:int^2^2)) = &0)` THEN
    UNDISCH_TAC `&0 < Im z` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  EQ_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_EQ THEN
    EXISTS_TAC
     `\z. inv(Im z pow 2) % (h:complex->real^N)(fractional_linear g z)` THEN
    ASM_SIMP_TAC[];
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN MATCH_MP_TAC INTEGRAL_EQ THEN
    ASM_SIMP_TAC[];
    MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_EQ THEN
    EXISTS_TAC
     `\z. abs(norm(Cx(real_of_int(ring_matrix_det integer_ring
                                   (g:int^2^2))) /
                   automorphy_factor g z pow 2) pow 2) %
          inv(Im(fractional_linear g z) pow 2) %
          (h:complex->real^N)(fractional_linear g z)` THEN
    ASM_SIMP_TAC[];
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN MATCH_MP_TAC INTEGRAL_EQ THEN
    ASM_SIMP_TAC[]]);;

let HAS_ABSOLUTE_INTEGRAL_FRACTIONAL_LINEAR_IMAGE = prove
 (`!g h s b.
        ~(ring_matrix_det integer_ring g = &0) /\
        lebesgue_measurable s /\ s SUBSET upper_halfplane
        ==> ((\z. h(fractional_linear g z) / Cx(Im z pow 2))
             absolutely_integrable_on s /\
             integral s (\z. h(fractional_linear g z) / Cx(Im z pow 2)) =
             b <=>
             (\w. h w / Cx(Im w pow 2))
             absolutely_integrable_on IMAGE (fractional_linear g) s /\
             integral (IMAGE (fractional_linear g) s)
                      (\w. h w / Cx(Im w pow 2)) = b)`,
  let lemma = prove
   (`!w y. w / Cx(y pow 2) = inv(y pow 2) % w`,
    REWRITE_TAC[COMPLEX_CMUL; CX_INV; complex_div] THEN
    MATCH_ACCEPT_TAC COMPLEX_MUL_SYM) in
  REWRITE_TAC[lemma] THEN
  MATCH_ACCEPT_TAC HAS_ABSOLUTE_INTEGRAL_FRACTIONAL_LINEAR_IMAGE_GEN);;

let ABSOLUTELY_INTEGRABLE_FRACTIONAL_LINEAR_IMAGE = prove
 (`!g h s.
        ~(ring_matrix_det integer_ring g = &0) /\
        lebesgue_measurable s /\ s SUBSET upper_halfplane
        ==> ((\w. h w / Cx(Im w pow 2))
             absolutely_integrable_on IMAGE (fractional_linear g) s <=>
             (\z. h(fractional_linear g z) / Cx(Im z pow 2))
             absolutely_integrable_on s)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`g:int^2^2`; `h:complex->complex`; `s:complex->bool`]
    HAS_ABSOLUTE_INTEGRAL_FRACTIONAL_LINEAR_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[]);;

let INTEGRAL_FRACTIONAL_LINEAR_IMAGE = prove
 (`!g h s.
        ~(ring_matrix_det integer_ring g = &0) /\
        lebesgue_measurable s /\ s SUBSET upper_halfplane /\
        ((\w. h w / Cx(Im w pow 2))
         absolutely_integrable_on IMAGE (fractional_linear g) s \/
         (\z. h(fractional_linear g z) / Cx(Im z pow 2))
         absolutely_integrable_on s)
        ==> integral (IMAGE (fractional_linear g) s)
                     (\w. h w / Cx(Im w pow 2)) =
            integral s (\z. h(fractional_linear g z) / Cx(Im z pow 2))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[TAUT `p /\ q /\ r /\ s <=> (p /\ q /\ r) /\ s`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  MP_TAC(ISPECL [`g:int^2^2`; `h:complex->complex`; `s:complex->bool`]
    HAS_ABSOLUTE_INTEGRAL_FRACTIONAL_LINEAR_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The fundamental domain has finite hyperbolic area: 1 / y^2 is integrable  *)
(* over every strip a <= Re z <= b, c <= Im z with c > 0, by the             *)
(* substitution z = x + i / t from a bounded box.                            *)
(* ------------------------------------------------------------------------- *)

let ABSOLUTELY_INTEGRABLE_INV_IM_POW_2_STRIP = prove
 (`!a b c. &0 < c
           ==> (\z. lift(inv(Im z pow 2))) absolutely_integrable_on
               {z | a <= Re z /\ Re z <= b /\ c <= Im z}`,
  let lemma1 = prove
   (`!w. &0 < Im w
         ==> ((\w. Cx(Re w) + ii * inv(Cx(Im w))) has_derivative
              (\h. Cx(Re h) + (ii * --inv(Cx(Im w) pow 2)) * Cx(Im h)))
             (at w)`,
    REPEAT STRIP_TAC THEN MATCH_MP_TAC HAS_DERIVATIVE_ADD THEN CONJ_TAC THENL
     [SUBGOAL_THEN `(\h. Cx(Re h)) = Cx o Re` SUBST1_TAC THENL
       [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
      MATCH_MP_TAC HAS_DERIVATIVE_LINEAR THEN REWRITE_TAC[LINEAR_CX_RE];
      SUBGOAL_THEN
       `(\w. ii * inv(Cx(Im w))) = (\z. ii * inv z) o (Cx o Im) /\
        (\h. (ii * --inv(Cx(Im w) pow 2)) * Cx(Im h)) =
        (\z. (ii * --inv(Cx(Im w) pow 2)) * z) o (Cx o Im)`
      (CONJUNCTS_THEN SUBST1_TAC) THENL
       [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
      MATCH_MP_TAC DIFF_CHAIN_AT THEN CONJ_TAC THENL
       [MATCH_MP_TAC HAS_DERIVATIVE_LINEAR THEN REWRITE_TAC[LINEAR_CX_IM];
        REWRITE_TAC[GSYM has_complex_derivative; o_THM] THEN
        MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_LMUL_AT THEN
        MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_INV_BASIC THEN
        REWRITE_TAC[CX_INJ] THEN ASM_REAL_ARITH_TAC]])
  and lemma2 = prove
   (`!t. det(matrix(\h. Cx(Re h) + (ii * --inv(Cx t pow 2)) * Cx(Im h))) =
         --inv(t pow 2)`,
    GEN_TAC THEN
    SIMP_TAC[matrix; DET_2; LAMBDA_BETA; DIMINDEX_2; ARITH;
             COMPLEX_BASIS] THEN
    REWRITE_TAC[GSYM RE_DEF; GSYM IM_DEF] THEN
    REWRITE_TAC[RE_CX; IM_CX; RE_II; IM_II; COMPLEX_MUL_RZERO;
                COMPLEX_MUL_RID; COMPLEX_ADD_RID; COMPLEX_ADD_LID] THEN
    REWRITE_TAC[GSYM CX_POW; GSYM CX_INV; GSYM CX_NEG; RE_MUL_II;
                IM_MUL_II; RE_CX; IM_CX] THEN
    REAL_ARITH_TAC) in
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `r = {w | a <= Re w /\ Re w <= b /\ &0 < Im w /\ Im w <= inv c}` THEN
  SUBGOAL_THEN `lebesgue_measurable(r:complex->bool)` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `r = {w | Re w >= a} INTER {w | Re w <= b} INTER
          {w | Im w > &0} INTER {w | Im w <= inv c}`
    SUBST1_TAC THENL
     [EXPAND_TAC "r" THEN REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM] THEN
      GEN_TAC THEN REAL_ARITH_TAC;
      MATCH_MP_TAC LEBESGUE_MEASURABLE_INTER THEN
      SIMP_TAC[LEBESGUE_MEASURABLE_CLOSED; CLOSED_HALFSPACE_RE_GE] THEN
      MATCH_MP_TAC LEBESGUE_MEASURABLE_INTER THEN
      SIMP_TAC[LEBESGUE_MEASURABLE_CLOSED; CLOSED_HALFSPACE_RE_LE] THEN
      MATCH_MP_TAC LEBESGUE_MEASURABLE_INTER THEN
      SIMP_TAC[LEBESGUE_MEASURABLE_OPEN; OPEN_HALFSPACE_IM_GT;
               LEBESGUE_MEASURABLE_CLOSED; CLOSED_HALFSPACE_IM_LE]];
    ALL_TAC] THEN
  SUBGOAL_THEN `measurable(r:complex->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC MEASURABLE_LEBESGUE_MEASURABLE_SUBSET THEN
    EXISTS_TAC `cball(vec 0:complex,abs a + abs b + inv c)` THEN
    ASM_REWRITE_TAC[MEASURABLE_CBALL] THEN
    EXPAND_TAC "r" THEN REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_CBALL_0] THEN
    X_GEN_TAC `w:complex` THEN STRIP_TAC THEN
    MP_TAC(SPEC `w:complex` COMPLEX_NORM_LE_RE_IM) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\z:complex. lift(inv(Im z pow 2))`;
    `\w. Cx(Re w) + ii * inv(Cx(Im w))`;
    `\w h. Cx(Re h) + (ii * --inv(Cx(Im w) pow 2)) * Cx(Im h)`;
    `r:complex->bool`; `integral r (\w:complex. lift(&1))`]
   HAS_ABSOLUTE_INTEGRAL_CHANGE_OF_VARIABLES) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `w:complex` THEN EXPAND_TAC "r" THEN
      REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
      MATCH_MP_TAC HAS_DERIVATIVE_AT_WITHIN THEN
      MATCH_MP_TAC lemma1 THEN ASM_REWRITE_TAC[];
      MAP_EVERY X_GEN_TAC [`x:complex`; `y:complex`] THEN
      EXPAND_TAC "r" THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
      FIRST_X_ASSUM(fun th -> MP_TAC(AP_TERM `Re` th) THEN
                              MP_TAC(AP_TERM `Im` th)) THEN
      REWRITE_TAC[GSYM CX_INV; RE_ADD; IM_ADD; RE_CX; IM_CX; RE_MUL_II;
                  IM_MUL_II] THEN
      REWRITE_TAC[REAL_NEG_0; REAL_ADD_LID; REAL_ADD_RID] THEN
      DISCH_THEN(MP_TAC o AP_TERM `inv:real->real`) THEN
      REWRITE_TAC[REAL_INV_INV; COMPLEX_EQ] THEN MESON_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[lemma2] THEN
  MATCH_MP_TAC(TAUT `p /\ (q ==> s) ==> (p <=> q /\ r) ==> s`) THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN
     `!x. x IN r
          ==> abs(--inv(Im x pow 2)) %
              lift(inv(Im(Cx(Re x) + ii * inv(Cx(Im x))) pow 2)) = lift(&1)`
    ASSUME_TAC THENL
     [EXPAND_TAC "r" THEN REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
      REWRITE_TAC[GSYM CX_INV; IM_ADD; IM_CX; IM_MUL_II; RE_CX;
                  REAL_ADD_LID] THEN
      REWRITE_TAC[REAL_POW_INV; REAL_INV_INV; REAL_ABS_NEG; REAL_ABS_INV;
                  REAL_ABS_POW; REAL_POW2_ABS; GSYM LIFT_CMUL] THEN
      AP_TERM_TAC THEN MATCH_MP_TAC REAL_MUL_LINV THEN
      REWRITE_TAC[REAL_POW_EQ_0; ARITH_EQ] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_EQ THEN
      EXISTS_TAC `\w:complex. lift(&1)` THEN
      ASM_SIMP_TAC[ABSOLUTELY_INTEGRABLE_ON_CONST];
      MATCH_MP_TAC INTEGRAL_EQ THEN ASM_SIMP_TAC[]];
    DISCH_TAC THEN
    MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_ON_LEBESGUE_MEASURABLE_SUBSET THEN
    EXISTS_TAC `IMAGE (\w. Cx(Re w) + ii * inv(Cx(Im w))) r` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; IN_IMAGE; IN_ELIM_THM] THEN
      X_GEN_TAC `z:complex` THEN STRIP_TAC THEN
      EXISTS_TAC `Cx(Re z) + ii * Cx(inv(Im z))` THEN
      EXPAND_TAC "r" THEN REWRITE_TAC[IN_ELIM_THM] THEN
      REWRITE_TAC[RE_ADD; IM_ADD; RE_CX; IM_CX; RE_MUL_II; IM_MUL_II;
                  REAL_NEG_0; REAL_ADD_RID; REAL_ADD_LID] THEN
      REWRITE_TAC[GSYM CX_INV; REAL_INV_INV; GSYM COMPLEX_EXPAND] THEN
      ASM_REWRITE_TAC[REAL_LT_INV_EQ] THEN CONJ_TAC THENL
       [ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REWRITE_TAC[]];
      SUBGOAL_THEN
       `{z | a <= Re z /\ Re z <= b /\ c <= Im z} =
        {z | Re z >= a} INTER {z | Re z <= b} INTER {z | Im z >= c}`
      SUBST1_TAC THENL
       [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM] THEN
        GEN_TAC THEN REAL_ARITH_TAC;
        MATCH_MP_TAC LEBESGUE_MEASURABLE_CLOSED THEN
        REPEAT(MATCH_MP_TAC CLOSED_INTER THEN CONJ_TAC) THEN
        REWRITE_TAC[CLOSED_HALFSPACE_RE_GE; CLOSED_HALFSPACE_RE_LE;
                    CLOSED_HALFSPACE_IM_GE]]]]);;

let MODULAR_FUNDAMENTAL_DOMAIN_FINITE_AREA = prove
 (`(\z. lift(inv(Im z pow 2))) absolutely_integrable_on
   modular_fundamental_domain`,
  MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_ON_LEBESGUE_MEASURABLE_SUBSET THEN
  EXISTS_TAC
   `{z | --(&1 / &2) <= Re z /\ Re z <= &1 / &2 /\ &1 / &2 <= Im z}` THEN
  REWRITE_TAC[LEBESGUE_MEASURABLE_MODULAR_FUNDAMENTAL_DOMAIN] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_INV_IM_POW_2_STRIP THEN
    CONV_TAC REAL_RAT_REDUCE_CONV;
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `z:complex` THEN
    DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP MODULAR_FUNDAMENTAL_DOMAIN_IM_HALF) THEN
    POP_ASSUM MP_TAC THEN REWRITE_TAC[IN_MODULAR_FUNDAMENTAL_DOMAIN] THEN
    REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The function u cnj(v) y^k and the slash operator of weight k, continuing  *)
(* MODULAR_SLASH_MUL_CNJ of Modular/modular_forms.ml: the slash moved from   *)
(* one argument to the other with the adjugate matrix.                       *)
(* ------------------------------------------------------------------------- *)

let MODULAR_SLASH_MUL_CNJ_ADJUGATE = prove
 (`!k a b c d u v z.
        ~(a * d - b * c = &0) /\ z IN upper_halfplane
        ==> modular_slash k (ring_mat2 a b c d) u z * cnj(v z) *
            Cx(Im z zpow k) =
            u(fractional_linear (ring_mat2 a b c d) z) *
            cnj(modular_slash k (ring_mat2 d (--b) (--c) a) v
                  (fractional_linear (ring_mat2 a b c d) z)) *
            Cx(Im(fractional_linear (ring_mat2 a b c d) z) zpow k)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(automorphy_factor (ring_mat2 a b c d) z = Cx(&0))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC AUTOMORPHY_FACTOR_NONZERO THEN
    ASM_REWRITE_TAC[INTEGER_MATRIX_DET_MAT2; GSYM IN_UPPER_HALFPLANE];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(Cx(real_of_int(a * d - b * c)) = Cx(&0))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[CX_INJ; REAL_OF_INT_CLAUSES]; ALL_TAC] THEN
  SUBGOAL_THEN
   `fractional_linear (ring_mat2 d (--b) (--c) a)
      (fractional_linear (ring_mat2 a b c d) z) = z /\
    automorphy_factor (ring_mat2 d (--b) (--c) a)
      (fractional_linear (ring_mat2 a b c d) z) =
    Cx(real_of_int(a * d - b * c)) / automorphy_factor (ring_mat2 a b c d) z`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `~(Cx(real_of_int(a * d - b * c)) = Cx(&0))` THEN
    UNDISCH_TAC `~(automorphy_factor (ring_mat2 a b c d) z = Cx(&0))` THEN
    REWRITE_TAC[FRACTIONAL_LINEAR_MAT2; AUTOMORPHY_FACTOR_MAT2; int_sub_th;
                int_mul_th; int_neg_th; CX_SUB; CX_MUL; CX_NEG] THEN
    CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[modular_slash; CNJ_DIV; CNJ_ZPOW; CNJ_CX; CX_ZPOW] THEN
  SUBGOAL_THEN
   `Cx(Im(fractional_linear (ring_mat2 a b c d) z)) =
    (Cx(Im z) / automorphy_factor (ring_mat2 a b c d) z) *
    (Cx(real_of_int(a * d - b * c)) /
     cnj(automorphy_factor (ring_mat2 a b c d) z))`
  SUBST1_TAC THENL
   [REWRITE_TAC[IM_FRACTIONAL_LINEAR; INTEGER_MATRIX_DET_MAT2; CX_MUL;
                CX_DIV; CX_POW;
                GSYM(CONJUNCT2(SPEC_ALL COMPLEX_MUL_CNJ))] THEN
    SUBGOAL_THEN `~(cnj(automorphy_factor (ring_mat2 a b c d) z) = Cx(&0))`
    MP_TAC THENL [ASM_REWRITE_TAC[CNJ_EQ_0]; ALL_TAC] THEN
    UNDISCH_TAC `~(automorphy_factor (ring_mat2 a b c d) z = Cx(&0))` THEN
    CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_ZPOW_MUL] THEN
  SUBGOAL_THEN
   `~(complex_zpow (Cx(real_of_int(a * d - b * c)) /
                    cnj(automorphy_factor (ring_mat2 a b c d) z)) k =
      Cx(&0))`
  MP_TAC THENL
   [REWRITE_TAC[COMPLEX_ZPOW_EQ_0; COMPLEX_DIV_EQ_0; CNJ_EQ_0] THEN
    ASM_REWRITE_TAC[];
    SPEC_TAC(`complex_zpow (Cx(real_of_int(a * d - b * c)) /
                            cnj(automorphy_factor (ring_mat2 a b c d) z)) k`,
             `q:complex`) THEN
    REWRITE_TAC[COMPLEX_ZPOW_DIV] THEN CONV_TAC COMPLEX_FIELD]);;

let MODULAR_SLASH_MUL_CNJ_ADJUGATE_RIGHT = prove
 (`!k a b c d u v z.
        ~(a * d - b * c = &0) /\ z IN upper_halfplane
        ==> u z * cnj(modular_slash k (ring_mat2 a b c d) v z) *
            Cx(Im z zpow k) =
            modular_slash k (ring_mat2 d (--b) (--c) a) u
              (fractional_linear (ring_mat2 a b c d) z) *
            cnj(v(fractional_linear (ring_mat2 a b c d) z)) *
            Cx(Im(fractional_linear (ring_mat2 a b c d) z) zpow k)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL
   [`k:int`; `a:int`; `b:int`; `c:int`; `d:int`; `v:complex->complex`;
    `u:complex->complex`; `z:complex`] MODULAR_SLASH_MUL_CNJ_ADJUGATE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o AP_TERM `cnj`) THEN
  REWRITE_TAC[CNJ_MUL; CNJ_CNJ; CNJ_CX] THEN REWRITE_TAC[COMPLEX_MUL_AC]);;

(* ------------------------------------------------------------------------- *)
(* Integrability of u cnj(v) y^(k-2) over sets of finite hyperbolic area on  *)
(* which |u| |v| y^k is bounded, and of the integrand of the Petersson       *)
(* product over the fundamental domain (also for slashed cusp forms).        *)
(* ------------------------------------------------------------------------- *)

let ABSOLUTELY_INTEGRABLE_PETERSSON_INTEGRAND = prove
 (`!k u v s B.
        lebesgue_measurable s /\ s SUBSET upper_halfplane /\
        (\z. lift(inv(Im z pow 2))) absolutely_integrable_on s /\
        u continuous_on s /\ v continuous_on s /\
        (!z. z IN s ==> norm(u z) * norm(v z) * Im z zpow k <= B)
        ==> (\z. u z * cnj(v z) * Cx(Im z zpow (k - &2)))
            absolutely_integrable_on s`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC MEASURABLE_BOUNDED_BY_INTEGRABLE_IMP_ABSOLUTELY_INTEGRABLE THEN
  EXISTS_TAC `\z:complex. B % lift(inv(Im z pow 2))` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_IMP_MEASURABLE_ON_LEBESGUE_MEASURABLE_SUBSET THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_MUL THEN CONJ_TAC THENL
     [SUBGOAL_THEN `(\z. cnj((v:complex->complex) z)) = cnj o v`
      SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN
      ASM_REWRITE_TAC[CONTINUOUS_ON_CNJ];
      REWRITE_TAC[CX_ZPOW] THEN MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_ZPOW THEN
      REWRITE_TAC[CX_INJ; REWRITE_RULE[o_DEF] CONTINUOUS_ON_CX_IM] THEN
      X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      MATCH_MP_TAC REAL_LT_IMP_NZ THEN
      REWRITE_TAC[GSYM IN_UPPER_HALFPLANE] THEN ASM SET_TAC[]];
    MATCH_MP_TAC INTEGRABLE_CMUL THEN
    ASM_SIMP_TAC[ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE];
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN `&0 < Im z` ASSUME_TAC THENL
     [REWRITE_TAC[GSYM IN_UPPER_HALFPLANE] THEN ASM SET_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[DROP_CMUL; LIFT_DROP; COMPLEX_NORM_MUL; COMPLEX_NORM_CNJ;
                COMPLEX_NORM_CX; REAL_ABS_ZPOW] THEN
    ASM_SIMP_TAC[REAL_ARITH `&0 < y ==> abs y = y`; REAL_ZPOW_SUB;
                 REAL_LT_IMP_NZ; REAL_ZPOW_NUM] THEN
    REWRITE_TAC[real_div; REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
    ASM_SIMP_TAC[GSYM REAL_MUL_ASSOC; REAL_LE_INV_EQ; REAL_LE_POW_2]]);;

let ABSOLUTELY_INTEGRABLE_PETERSSON_PRODUCT = prove
 (`!k f g.
        f IN modular_forms k (group_carrier modular_group) /\
        g IN modular_forms k (group_carrier modular_group) /\
        (f IN cusp_forms k (group_carrier modular_group) \/
         g IN cusp_forms k (group_carrier modular_group))
        ==> (\z. f z * cnj(g z) * Cx(Im z zpow (k - &2)))
            absolutely_integrable_on modular_fundamental_domain`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    MP_TAC)) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `?B. !z. z IN upper_halfplane
            ==> norm((f:complex->complex) z) * norm((g:complex->complex) z) *
                Im z zpow k <= B`
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM DISJ_CASES_TAC THENL
     [MATCH_MP_TAC CUSP_FORMS_MUL_BOUNDED THEN ASM_REWRITE_TAC[];
      MP_TAC(SPECL [`k:int`; `g:complex->complex`; `f:complex->complex`]
        CUSP_FORMS_MUL_BOUNDED) THEN
      ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[REAL_ARITH `(a:real) * b * c = b * a * c`]];
    ALL_TAC] THEN
  MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_PETERSSON_INTEGRAND THEN
  EXISTS_TAC `B:real` THEN
  REWRITE_TAC[LEBESGUE_MEASURABLE_MODULAR_FUNDAMENTAL_DOMAIN;
              MODULAR_FUNDAMENTAL_DOMAIN_SUBSET_UPPER_HALFPLANE;
              MODULAR_FUNDAMENTAL_DOMAIN_FINITE_AREA] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `upper_halfplane` THEN
    REWRITE_TAC[MODULAR_FUNDAMENTAL_DOMAIN_SUBSET_UPPER_HALFPLANE] THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_IMP_CONTINUOUS_ON THEN
    ASM_SMT_TAC[IN_MODULAR_FORMS];
    MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `upper_halfplane` THEN
    REWRITE_TAC[MODULAR_FUNDAMENTAL_DOMAIN_SUBSET_UPPER_HALFPLANE] THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_IMP_CONTINUOUS_ON THEN
    ASM_SMT_TAC[IN_MODULAR_FORMS];
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_MESON_TAC[MODULAR_FUNDAMENTAL_DOMAIN_SUBSET_UPPER_HALFPLANE;
                  SUBSET]]);;

let ABSOLUTELY_INTEGRABLE_PETERSSON_PRODUCT_SLASH = prove
 (`!k f1 f2 g1 g2.
        f1 IN cusp_forms k (group_carrier modular_group) /\
        f2 IN cusp_forms k (group_carrier modular_group) /\
        &0 < ring_matrix_det integer_ring g1 /\
        &0 < ring_matrix_det integer_ring g2
        ==> (\z. modular_slash k g1 f1 z * cnj(modular_slash k g2 f2 z) *
                 Cx(Im z zpow (k - &2)))
            absolutely_integrable_on modular_fundamental_domain`,
  let lemma1 = prove
   (`!k f g. f IN cusp_forms k (group_carrier modular_group) /\
             &0 < ring_matrix_det integer_ring g
             ==> modular_slash k g f continuous_on
                 modular_fundamental_domain /\
                 ?B. !z. z IN modular_fundamental_domain
                         ==> norm(modular_slash k g f z) pow 2 * Im z zpow k
                             <= B`,
    REPEAT STRIP_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `upper_halfplane` THEN
      REWRITE_TAC[MODULAR_FUNDAMENTAL_DOMAIN_SUBSET_UPPER_HALFPLANE] THEN
      MATCH_MP_TAC HOLOMORPHIC_ON_IMP_CONTINUOUS_ON THEN
      MATCH_MP_TAC HOLOMORPHIC_ON_MODULAR_SLASH THEN
      ASM_SMT_TAC[IN_CUSP_FORMS];
      FIRST_ASSUM(X_CHOOSE_TAC `B:real` o
        MATCH_MP CUSP_FORMS_NORM_POW_2_BOUNDED) THEN
      EXISTS_TAC
       `B / real_of_int(ring_matrix_det integer_ring (g:int^2^2)) zpow k` THEN
      X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      SUBGOAL_THEN `z IN upper_halfplane` ASSUME_TAC THENL
       [ASM_MESON_TAC[MODULAR_FUNDAMENTAL_DOMAIN_SUBSET_UPPER_HALFPLANE;
                      SUBSET];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `&0 < real_of_int(ring_matrix_det integer_ring (g:int^2^2)) zpow k`
      ASSUME_TAC THENL
       [MATCH_MP_TAC REAL_ZPOW_LT THEN ASM_REWRITE_TAC[REAL_OF_INT_CLAUSES];
        ALL_TAC] THEN
      SUBGOAL_THEN `~(ring_matrix_det integer_ring (g:int^2^2) = &0)`
      ASSUME_TAC THENL [ASM_INT_ARITH_TAC; ALL_TAC] THEN
      ASM_SIMP_TAC[MODULAR_SLASH_NORM_POW_2] THEN
      REWRITE_TAC[real_div; REAL_MUL_ASSOC] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN
      ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LT_IMP_LE] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      MATCH_MP_TAC FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE THEN
      ASM_REWRITE_TAC[]]) in
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`k:int`; `f1:complex->complex`; `g1:int^2^2`] lemma1) THEN
  MP_TAC(SPECL [`k:int`; `f2:complex->complex`; `g2:int^2^2`] lemma1) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `B2:real`)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `B1:real`)) THEN
  MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_PETERSSON_INTEGRAND THEN
  EXISTS_TAC `(B1 + B2) / &2` THEN
  ASM_REWRITE_TAC[LEBESGUE_MEASURABLE_MODULAR_FUNDAMENTAL_DOMAIN;
                  MODULAR_FUNDAMENTAL_DOMAIN_SUBSET_UPPER_HALFPLANE;
                  MODULAR_FUNDAMENTAL_DOMAIN_FINITE_AREA; ETA_AX] THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 <= Im z zpow k` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_ZPOW_LE THEN
    UNDISCH_TAC `z IN modular_fundamental_domain` THEN
    REWRITE_TAC[IN_MODULAR_FUNDAMENTAL_DOMAIN] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o SPEC `z:complex` o check
   (is_forall o concl))) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`(norm(modular_slash k g1 f1 z) - norm(modular_slash k g2 f2 z)) pow 2`;
    `Im z zpow k`] REAL_LE_MUL) THEN
  ASM_REWRITE_TAC[REAL_LE_POW_2] THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The Petersson product of two forms of weight k and level one. It depends  *)
(* only on the values of the two functions on the upper half-plane.          *)
(* ------------------------------------------------------------------------- *)

let petersson_product = new_definition
 `petersson_product (k:int) (f:complex->complex) (g:complex->complex) =
        integral modular_fundamental_domain
          (\z. f z * cnj(g z) * Cx(Im z zpow (k - &2)))`;;

let PETERSSON_PRODUCT_EQ = prove
 (`!k f f' g g'.
        (!z. z IN upper_halfplane ==> f' z = f z) /\
        (!z. z IN upper_halfplane ==> g' z = g z)
        ==> petersson_product k f' g' = petersson_product k f g`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[petersson_product] THEN
  MATCH_MP_TAC INTEGRAL_EQ THEN X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  SUBGOAL_THEN `z IN upper_halfplane` ASSUME_TAC THENL
   [ASM_MESON_TAC[MODULAR_FUNDAMENTAL_DOMAIN_SUBSET_UPPER_HALFPLANE; SUBSET];
    ASM_SIMP_TAC[]]);;

let PETERSSON_PRODUCT_LZERO = prove
 (`!k g. petersson_product k (\z. Cx(&0)) g = Cx(&0)`,
  REWRITE_TAC[petersson_product; COMPLEX_MUL_LZERO] THEN
  REWRITE_TAC[GSYM COMPLEX_VEC_0; INTEGRAL_0]);;

let PETERSSON_PRODUCT_RZERO = prove
 (`!k f. petersson_product k f (\z. Cx(&0)) = Cx(&0)`,
  REWRITE_TAC[petersson_product; CNJ_CX; COMPLEX_MUL_LZERO;
              COMPLEX_MUL_RZERO] THEN
  REWRITE_TAC[GSYM COMPLEX_VEC_0; INTEGRAL_0]);;

(* ------------------------------------------------------------------------- *)
(* The product is Hermitian, linear in the first argument and conjugate      *)
(* linear in the second, for modular forms of which one is a cusp form.      *)
(* ------------------------------------------------------------------------- *)

let PETERSSON_PRODUCT_CNJ = prove
 (`!k f g.
        f IN modular_forms k (group_carrier modular_group) /\
        g IN modular_forms k (group_carrier modular_group) /\
        (f IN cusp_forms k (group_carrier modular_group) \/
         g IN cusp_forms k (group_carrier modular_group))
        ==> petersson_product k g f = cnj(petersson_product k f g)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[petersson_product] THEN
  MP_TAC(ISPECL
   [`\z. (f:complex->complex) z * cnj(g z) * Cx(Im z zpow (k - &2))`;
    `modular_fundamental_domain`; `cnj`] INTEGRAL_LINEAR) THEN
  ASM_SIMP_TAC[ABSOLUTELY_INTEGRABLE_PETERSSON_PRODUCT;
               ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE; LINEAR_CNJ] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; o_THM; CNJ_MUL; CNJ_CNJ; CNJ_CX] THEN
  REWRITE_TAC[COMPLEX_MUL_AC]);;

let PETERSSON_PRODUCT_LADD = prove
 (`!k f1 f2 g.
        f1 IN modular_forms k (group_carrier modular_group) /\
        f2 IN modular_forms k (group_carrier modular_group) /\
        g IN modular_forms k (group_carrier modular_group) /\
        (f1 IN cusp_forms k (group_carrier modular_group) /\
         f2 IN cusp_forms k (group_carrier modular_group) \/
         g IN cusp_forms k (group_carrier modular_group))
        ==> petersson_product k (\z. f1 z + f2 z) g =
            petersson_product k f1 g + petersson_product k f2 g`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[petersson_product] THEN
  SUBGOAL_THEN
   `(\z. (f1:complex->complex) z * cnj(g z) * Cx(Im z zpow (k - &2)))
    integrable_on modular_fundamental_domain /\
    (\z. (f2:complex->complex) z * cnj(g z) * Cx(Im z zpow (k - &2)))
    integrable_on modular_fundamental_domain`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE THEN
    MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_PETERSSON_PRODUCT THEN
    ASM_MESON_TAC[];
    ASM_SIMP_TAC[GSYM INTEGRAL_ADD] THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM] THEN CONV_TAC COMPLEX_RING]);;

let PETERSSON_PRODUCT_LSUB = prove
 (`!k f1 f2 g.
        f1 IN modular_forms k (group_carrier modular_group) /\
        f2 IN modular_forms k (group_carrier modular_group) /\
        g IN modular_forms k (group_carrier modular_group) /\
        (f1 IN cusp_forms k (group_carrier modular_group) /\
         f2 IN cusp_forms k (group_carrier modular_group) \/
         g IN cusp_forms k (group_carrier modular_group))
        ==> petersson_product k (\z. f1 z - f2 z) g =
            petersson_product k f1 g - petersson_product k f2 g`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[petersson_product] THEN
  SUBGOAL_THEN
   `(\z. (f1:complex->complex) z * cnj(g z) * Cx(Im z zpow (k - &2)))
    integrable_on modular_fundamental_domain /\
    (\z. (f2:complex->complex) z * cnj(g z) * Cx(Im z zpow (k - &2)))
    integrable_on modular_fundamental_domain`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE THEN
    MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_PETERSSON_PRODUCT THEN
    ASM_MESON_TAC[];
    ASM_SIMP_TAC[GSYM INTEGRAL_SUB] THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM] THEN CONV_TAC COMPLEX_RING]);;

let PETERSSON_PRODUCT_LMUL = prove
 (`!k c f g.
        f IN modular_forms k (group_carrier modular_group) /\
        g IN modular_forms k (group_carrier modular_group) /\
        (f IN cusp_forms k (group_carrier modular_group) \/
         g IN cusp_forms k (group_carrier modular_group))
        ==> petersson_product k (\z. c * f z) g =
            c * petersson_product k f g`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[petersson_product] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE o
    MATCH_MP ABSOLUTELY_INTEGRABLE_PETERSSON_PRODUCT) THEN
  ASM_SIMP_TAC[GSYM INTEGRAL_COMPLEX_LMUL] THEN
  REWRITE_TAC[COMPLEX_MUL_ASSOC]);;

let PETERSSON_PRODUCT_LNEG = prove
 (`!k f g.
        f IN modular_forms k (group_carrier modular_group) /\
        g IN modular_forms k (group_carrier modular_group) /\
        (f IN cusp_forms k (group_carrier modular_group) \/
         g IN cusp_forms k (group_carrier modular_group))
        ==> petersson_product k (\z. --(f z)) g =
            --(petersson_product k f g)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`k:int`; `--Cx(&1)`; `f:complex->complex`;
                `g:complex->complex`] PETERSSON_PRODUCT_LMUL) THEN
  ASM_REWRITE_TAC[COMPLEX_MUL_LNEG; COMPLEX_MUL_LID]);;

let PETERSSON_PRODUCT_RADD = prove
 (`!k f g1 g2.
        f IN modular_forms k (group_carrier modular_group) /\
        g1 IN modular_forms k (group_carrier modular_group) /\
        g2 IN modular_forms k (group_carrier modular_group) /\
        (f IN cusp_forms k (group_carrier modular_group) \/
         g1 IN cusp_forms k (group_carrier modular_group) /\
         g2 IN cusp_forms k (group_carrier modular_group))
        ==> petersson_product k f (\z. g1 z + g2 z) =
            petersson_product k f g1 + petersson_product k f g2`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[petersson_product] THEN
  SUBGOAL_THEN
   `(\z. (f:complex->complex) z * cnj(g1 z) * Cx(Im z zpow (k - &2)))
    integrable_on modular_fundamental_domain /\
    (\z. (f:complex->complex) z * cnj(g2 z) * Cx(Im z zpow (k - &2)))
    integrable_on modular_fundamental_domain`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE THEN
    MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_PETERSSON_PRODUCT THEN
    ASM_MESON_TAC[];
    ASM_SIMP_TAC[GSYM INTEGRAL_ADD] THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM; CNJ_ADD] THEN CONV_TAC COMPLEX_RING]);;

let PETERSSON_PRODUCT_RSUB = prove
 (`!k f g1 g2.
        f IN modular_forms k (group_carrier modular_group) /\
        g1 IN modular_forms k (group_carrier modular_group) /\
        g2 IN modular_forms k (group_carrier modular_group) /\
        (f IN cusp_forms k (group_carrier modular_group) \/
         g1 IN cusp_forms k (group_carrier modular_group) /\
         g2 IN cusp_forms k (group_carrier modular_group))
        ==> petersson_product k f (\z. g1 z - g2 z) =
            petersson_product k f g1 - petersson_product k f g2`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[petersson_product] THEN
  SUBGOAL_THEN
   `(\z. (f:complex->complex) z * cnj(g1 z) * Cx(Im z zpow (k - &2)))
    integrable_on modular_fundamental_domain /\
    (\z. (f:complex->complex) z * cnj(g2 z) * Cx(Im z zpow (k - &2)))
    integrable_on modular_fundamental_domain`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE THEN
    MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_PETERSSON_PRODUCT THEN
    ASM_MESON_TAC[];
    ASM_SIMP_TAC[GSYM INTEGRAL_SUB] THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM; CNJ_SUB] THEN CONV_TAC COMPLEX_RING]);;

let PETERSSON_PRODUCT_RMUL = prove
 (`!k c f g.
        f IN modular_forms k (group_carrier modular_group) /\
        g IN modular_forms k (group_carrier modular_group) /\
        (f IN cusp_forms k (group_carrier modular_group) \/
         g IN cusp_forms k (group_carrier modular_group))
        ==> petersson_product k f (\z. c * g z) =
            cnj c * petersson_product k f g`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[petersson_product] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE o
    MATCH_MP ABSOLUTELY_INTEGRABLE_PETERSSON_PRODUCT) THEN
  ASM_SIMP_TAC[GSYM INTEGRAL_COMPLEX_LMUL] THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; CNJ_MUL] THEN CONV_TAC COMPLEX_RING);;

let PETERSSON_PRODUCT_RNEG = prove
 (`!k f g.
        f IN modular_forms k (group_carrier modular_group) /\
        g IN modular_forms k (group_carrier modular_group) /\
        (f IN cusp_forms k (group_carrier modular_group) \/
         g IN cusp_forms k (group_carrier modular_group))
        ==> petersson_product k f (\z. --(g z)) =
            --(petersson_product k f g)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`k:int`; `--Cx(&1)`; `f:complex->complex`;
                `g:complex->complex`] PETERSSON_PRODUCT_RMUL) THEN
  ASM_REWRITE_TAC[CNJ_NEG; CNJ_CX; COMPLEX_MUL_LNEG; COMPLEX_MUL_LID]);;

(* ------------------------------------------------------------------------- *)
(* The Petersson product is positive definite on cusp forms.                 *)
(* ------------------------------------------------------------------------- *)

let PETERSSON_PRODUCT_POS_LE = prove
 (`!k f. f IN cusp_forms k (group_carrier modular_group)
         ==> real(petersson_product k f f) /\
             &0 <= Re(petersson_product k f f)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CUSP_FORMS_IMP_MODULAR_FORMS) THEN
  CONJ_TAC THENL
   [REWRITE_TAC[REAL_CNJ] THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC PETERSSON_PRODUCT_CNJ THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[petersson_product; RE_DEF] THEN
    MATCH_MP_TAC INTEGRAL_COMPONENT_POS THEN
    REWRITE_TAC[DIMINDEX_2; ARITH] THEN CONJ_TAC THENL
     [MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE THEN
      MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_PETERSSON_PRODUCT THEN
      ASM_REWRITE_TAC[];
      X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      REWRITE_TAC[GSYM RE_DEF; COMPLEX_MUL_ASSOC; COMPLEX_MUL_CNJ;
                  GSYM CX_POW; GSYM CX_MUL; RE_CX] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_LE_POW_2] THEN
      MATCH_MP_TAC REAL_ZPOW_LE THEN
      FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I
       [IN_MODULAR_FUNDAMENTAL_DOMAIN]) THEN
      REAL_ARITH_TAC]]);;

let PETERSSON_PRODUCT_EQ_0 = prove
 (`!k f. f IN cusp_forms k (group_carrier modular_group)
         ==> (petersson_product k f f = Cx(&0) <=>
              !z. z IN upper_halfplane ==> f z = Cx(&0))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CUSP_FORMS_IMP_MODULAR_FORMS) THEN
  EQ_TAC THEN DISCH_TAC THENL
   [ALL_TAC;
    MP_TAC(ISPECL
     [`k:int`; `\z:complex. Cx(&0)`; `f:complex->complex`;
      `\z:complex. Cx(&0)`; `f:complex->complex`] PETERSSON_PRODUCT_EQ) THEN
    ASM_SIMP_TAC[PETERSSON_PRODUCT_LZERO]] THEN
  SUBGOAL_THEN `(f:complex->complex) holomorphic_on upper_halfplane`
  ASSUME_TAC THENL [ASM_SMT_TAC[IN_MODULAR_FORMS]; ALL_TAC] THEN
  ABBREV_TAC
   `p = \z. (f:complex->complex) z * cnj(f z) * Cx(Im z zpow (k - &2))` THEN
  SUBGOAL_THEN
   `!z. (p:complex->complex) z =
        Cx(norm((f:complex->complex) z) pow 2 * Im z zpow (k - &2))`
  ASSUME_TAC THENL
   [EXPAND_TAC "p" THEN
    REWRITE_TAC[COMPLEX_MUL_ASSOC; COMPLEX_MUL_CNJ; GSYM CX_POW;
                GSYM CX_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `negligible {z | z IN modular_fundamental_domain /\
                    ~((p:complex->complex) z = vec 0)}`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`p:complex->complex`; `modular_fundamental_domain`]
      HAS_INTEGRAL_NEGLIGIBLE_EQ) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[DIMINDEX_2] THEN
      MAP_EVERY X_GEN_TAC [`z:complex`; `i:num`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `i = 1 \/ i = 2` MP_TAC THENL
       [ASM_ARITH_TAC; STRIP_TAC] THEN
      ASM_REWRITE_TAC[GSYM RE_DEF; GSYM IM_DEF; RE_CX; IM_CX;
                      REAL_LE_REFL] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_LE_POW_2] THEN
      MATCH_MP_TAC REAL_ZPOW_LE THEN
      UNDISCH_TAC `z IN modular_fundamental_domain` THEN
      REWRITE_TAC[IN_MODULAR_FUNDAMENTAL_DOMAIN] THEN REAL_ARITH_TAC;
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      SUBGOAL_THEN
       `(p:complex->complex) integrable_on modular_fundamental_domain`
      MP_TAC THENL
       [EXPAND_TAC "p" THEN
        MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE THEN
        MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_PETERSSON_PRODUCT THEN
        ASM_REWRITE_TAC[];
        DISCH_THEN(MP_TAC o MATCH_MP INTEGRABLE_INTEGRAL) THEN
        UNDISCH_TAC `petersson_product k f f = Cx(&0)` THEN
        ASM_REWRITE_TAC[petersson_product; COMPLEX_VEC_0] THEN
        DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN interior modular_fundamental_domain
        ==> (f:complex->complex) z = Cx(&0)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`f:complex->complex`; `interior modular_fundamental_domain`;
      `(:complex) DIFF {Cx(&0)}`] CONTINUOUS_OPEN_PREIMAGE) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[OPEN_INTERIOR] THEN CONJ_TAC THENL
       [MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
        EXISTS_TAC `upper_halfplane` THEN
        ASM_SIMP_TAC[HOLOMORPHIC_ON_IMP_CONTINUOUS_ON] THEN
        MATCH_MP_TAC SUBSET_TRANS THEN
        EXISTS_TAC `modular_fundamental_domain` THEN
        REWRITE_TAC[INTERIOR_SUBSET;
                    MODULAR_FUNDAMENTAL_DOMAIN_SUBSET_UPPER_HALFPLANE];
        MATCH_MP_TAC OPEN_DIFF THEN REWRITE_TAC[OPEN_UNIV; CLOSED_SING]];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o MATCH_MP
      (REWRITE_RULE[IMP_CONJ] OPEN_NOT_NEGLIGIBLE)) THEN
    MATCH_MP_TAC(TAUT `(q ==> r) /\ p ==> (~q ==> ~p) ==> r`) THEN
    CONJ_TAC THENL
     [REWRITE_TAC[EXTENSION; NOT_IN_EMPTY; IN_ELIM_THM; IN_DIFF; IN_UNIV;
                  IN_SING] THEN
      MESON_TAC[];
      MATCH_MP_TAC NEGLIGIBLE_SUBSET THEN EXISTS_TAC
       `{z | z IN modular_fundamental_domain /\
             ~((p:complex->complex) z = vec 0)}` THEN
      ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_DIFF; IN_UNIV; IN_SING] THEN
      X_GEN_TAC `z:complex` THEN STRIP_TAC THEN
      SUBGOAL_THEN `z IN modular_fundamental_domain` ASSUME_TAC THENL
       [ASM_SMT_TAC[INTERIOR_SUBSET; SUBSET]; ALL_TAC] THEN
      SUBGOAL_THEN `&0 < Im z` ASSUME_TAC THENL
       [ASM_MESON_TAC[IN_MODULAR_FUNDAMENTAL_DOMAIN]; ALL_TAC] THEN
      ASM_REWRITE_TAC[COMPLEX_VEC_0; CX_INJ; REAL_ENTIRE; REAL_POW_EQ_0;
                      COMPLEX_NORM_ZERO; REAL_ZPOW_EQ_0] THEN
      ASM_SIMP_TAC[REAL_LT_IMP_NZ]];
    ALL_TAC] THEN
  SUBGOAL_THEN `Cx(&2) * ii IN interior modular_fundamental_domain`
  ASSUME_TAC THENL
   [REWRITE_TAC[INTERIOR_MODULAR_FUNDAMENTAL_DOMAIN; IN_ELIM_THM; RE_MUL_CX;
                IM_MUL_CX; RE_II; IM_II; COMPLEX_NORM_MUL; COMPLEX_NORM_CX;
                COMPLEX_NORM_II] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC ANALYTIC_CONTINUATION THEN
  MAP_EVERY EXISTS_TAC
   [`interior modular_fundamental_domain`; `Cx(&2) * ii`] THEN
  ASM_SIMP_TAC[OPEN_UPPER_HALFPLANE; CONNECTED_UPPER_HALFPLANE;
               LIMPT_OF_OPEN; OPEN_INTERIOR] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUBSET_TRANS THEN
    EXISTS_TAC `modular_fundamental_domain` THEN
    REWRITE_TAC[INTERIOR_SUBSET;
                MODULAR_FUNDAMENTAL_DOMAIN_SUBSET_UPPER_HALFPLANE];
    ASM_SMT_TAC[INTERIOR_SUBSET; SUBSET;
                  MODULAR_FUNDAMENTAL_DOMAIN_SUBSET_UPPER_HALFPLANE]]);;

let PETERSSON_PRODUCT_POS_LT = prove
 (`!k f. f IN cusp_forms k (group_carrier modular_group)
         ==> (&0 < Re(petersson_product k f f) <=>
              ~(!z. z IN upper_halfplane ==> f z = Cx(&0)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(SUBST1_TAC o SYM o MATCH_MP PETERSSON_PRODUCT_EQ_0) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP PETERSSON_PRODUCT_POS_LE) THEN
  REWRITE_TAC[REAL; COMPLEX_EQ; RE_CX; IM_CX] THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Translates: the integral of f1 cnj(f2) y^(k-2) over the image g(s) of a   *)
(* measurable set s is the integral over s, since the integrand comes from   *)
(* an invariant function and the invariant area element. In particular the   *)
(* Petersson product can be computed on any translate of the fundamental     *)
(* domain.                                                                   *)
(* ------------------------------------------------------------------------- *)

let HAS_ABSOLUTE_INTEGRAL_PETERSSON_FRACTIONAL_LINEAR_IMAGE = prove
 (`!k f1 f2 g s b.
        f1 IN modular_forms k (group_carrier modular_group) /\
        f2 IN modular_forms k (group_carrier modular_group) /\
        g IN group_carrier modular_group /\
        lebesgue_measurable s /\ s SUBSET upper_halfplane
        ==> ((\z. f1 z * cnj(f2 z) * Cx(Im z zpow (k - &2)))
             absolutely_integrable_on IMAGE (fractional_linear g) s /\
             integral (IMAGE (fractional_linear g) s)
                      (\z. f1 z * cnj(f2 z) * Cx(Im z zpow (k - &2))) = b <=>
             (\z. f1 z * cnj(f2 z) * Cx(Im z zpow (k - &2)))
             absolutely_integrable_on s /\
             integral s (\z. f1 z * cnj(f2 z) * Cx(Im z zpow (k - &2))) = b)`,
  let lemma1 = prove
   (`!(f:real^M->real^N) g s b.
          (!x. x IN s ==> f x = g x)
          ==> (f absolutely_integrable_on s /\ integral s f = b <=>
               g absolutely_integrable_on s /\ integral s g = b)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `integral s (f:real^M->real^N) = integral s g`
    SUBST1_TAC THENL
     [MATCH_MP_TAC INTEGRAL_EQ THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN EQ_TAC THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] ABSOLUTELY_INTEGRABLE_EQ) THEN
    ASM_SIMP_TAC[])
  and lemma2 = prove
   (`!k (u:complex->complex) (v:complex->complex) z.
          &0 < Im z
          ==> (u z * cnj(v z) * Cx(Im z zpow k)) / Cx(Im z pow 2) =
              u z * cnj(v z) * Cx(Im z zpow (k - &2))`,
    REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[REAL_ZPOW_SUB; REAL_LT_IMP_NZ; REAL_ZPOW_NUM; CX_DIV] THEN
    REWRITE_TAC[complex_div; GSYM COMPLEX_MUL_ASSOC]) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`g:int^2^2`;
    `\w. (f1:complex->complex) w * cnj(f2 w) * Cx(Im w zpow k)`;
    `s:complex->bool`; `b:complex`]
   HAS_ABSOLUTE_INTEGRAL_FRACTIONAL_LINEAR_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[IN_MODULAR_GROUP]) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC INT_REDUCE_CONV;
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT
   `(a1 <=> g1) /\ (a2 <=> g2) ==> (a1 <=> a2) ==> (g2 <=> g1)`) THEN
  CONJ_TAC THEN MATCH_MP_TAC lemma1 THEN REWRITE_TAC[FORALL_IN_IMAGE] THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  (SUBGOAL_THEN `z IN upper_halfplane` ASSUME_TAC THENL
    [ASM SET_TAC[]; ALL_TAC]) THEN
  (SUBGOAL_THEN `fractional_linear g z IN upper_halfplane` ASSUME_TAC THENL
    [ASM_SIMP_TAC[FRACTIONAL_LINEAR_MODULAR_IN_UPPER_HALFPLANE];
     ALL_TAC]) THENL
   [MP_TAC(ISPECL
     [`k:int`; `group_carrier modular_group`; `f1:complex->complex`;
      `f2:complex->complex`; `g:int^2^2`; `z:complex`]
     MODULAR_FORMS_MUL_CNJ_INVARIANT) THEN
    ASM_REWRITE_TAC[SUBSET_REFL] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC lemma2 THEN ASM_REWRITE_TAC[GSYM IN_UPPER_HALFPLANE];
    MATCH_MP_TAC lemma2 THEN ASM_REWRITE_TAC[GSYM IN_UPPER_HALFPLANE]]);;

let PETERSSON_PRODUCT_FRACTIONAL_LINEAR_IMAGE = prove
 (`!k f1 f2 g.
        f1 IN modular_forms k (group_carrier modular_group) /\
        f2 IN modular_forms k (group_carrier modular_group) /\
        (f1 IN cusp_forms k (group_carrier modular_group) \/
         f2 IN cusp_forms k (group_carrier modular_group)) /\
        g IN group_carrier modular_group
        ==> (\z. f1 z * cnj(f2 z) * Cx(Im z zpow (k - &2)))
            absolutely_integrable_on
            IMAGE (fractional_linear g) modular_fundamental_domain /\
            integral (IMAGE (fractional_linear g) modular_fundamental_domain)
                     (\z. f1 z * cnj(f2 z) * Cx(Im z zpow (k - &2))) =
            petersson_product k f1 f2`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))) THEN
  MP_TAC(ISPECL
   [`k:int`; `f1:complex->complex`; `f2:complex->complex`; `g:int^2^2`;
    `modular_fundamental_domain`; `petersson_product k f1 f2`]
   HAS_ABSOLUTE_INTEGRAL_PETERSSON_FRACTIONAL_LINEAR_IMAGE) THEN
  ASM_REWRITE_TAC[LEBESGUE_MEASURABLE_MODULAR_FUNDAMENTAL_DOMAIN;
                  MODULAR_FUNDAMENTAL_DOMAIN_SUBSET_UPPER_HALFPLANE] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[petersson_product] THEN
  MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_PETERSSON_PRODUCT THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Integrals over the image g(s) of a measurable subset s of the upper       *)
(* half-plane under an integer matrix g of nonzero determinant: if           *)
(* h(g z) = u(z) cnj(v(z)) y^k, with y = Im z, for the points z of s, and    *)
(* u cnj(v) y^(k-2) is absolutely integrable over s, then h(w) / Im(w)^2 is  *)
(* absolutely integrable over g(s), with the same integral.                  *)
(* ------------------------------------------------------------------------- *)

let ABSOLUTELY_INTEGRABLE_PETERSSON_INTEGRAND_IMAGE = prove
 (`!k u v (h:complex->complex) g s.
        ~(ring_matrix_det integer_ring g = &0) /\
        lebesgue_measurable s /\ s SUBSET upper_halfplane /\
        (!z. z IN s
             ==> h(fractional_linear g z) =
                 u z * cnj(v z) * Cx(Im z zpow k)) /\
        (\z. u z * cnj(v z) * Cx(Im z zpow (k - &2)))
        absolutely_integrable_on s
        ==> (\w. h w / Cx(Im w pow 2)) absolutely_integrable_on
            IMAGE (fractional_linear g) s /\
            integral (IMAGE (fractional_linear g) s)
                     (\w. h w / Cx(Im w pow 2)) =
            integral s (\z. u z * cnj(v z) * Cx(Im z zpow (k - &2)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`g:int^2^2`; `h:complex->complex`; `s:complex->bool`;
    `integral s (\z. (u:complex->complex) z * cnj(v z) *
                     Cx(Im z zpow (k - &2)))`]
   HAS_ABSOLUTE_INTEGRAL_FRACTIONAL_LINEAR_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN
   `!z. z IN s
        ==> (h:complex->complex)(fractional_linear g z) / Cx(Im z pow 2) =
            u z * cnj(v z) * Cx(Im z zpow (k - &2))`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN `&0 < Im z` ASSUME_TAC THENL
     [REWRITE_TAC[GSYM IN_UPPER_HALFPLANE] THEN ASM SET_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_ZPOW_SUB; REAL_LT_IMP_NZ; REAL_ZPOW_NUM; CX_DIV] THEN
    REWRITE_TAC[complex_div; GSYM COMPLEX_MUL_ASSOC];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_EQ THEN
    EXISTS_TAC
     `\z. (u:complex->complex) z * cnj(v z) * Cx(Im z zpow (k - &2))` THEN
    ASM_SIMP_TAC[];
    MATCH_MP_TAC INTEGRAL_EQ THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The integrand of the Petersson product with the factor y^k / y^2 in place *)
(* of y^(k-2).                                                               *)
(* ------------------------------------------------------------------------- *)

let ABSOLUTELY_INTEGRABLE_PETERSSON_INTEGRAND_ALT = prove
 (`!k (u:complex->complex) (v:complex->complex) s.
        s SUBSET upper_halfplane
        ==> ((\z. (u z * cnj(v z) * Cx(Im z zpow k)) / Cx(Im z pow 2))
             absolutely_integrable_on s <=>
             (\z. u z * cnj(v z) * Cx(Im z zpow (k - &2)))
             absolutely_integrable_on s) /\
            integral s
             (\z. (u z * cnj(v z) * Cx(Im z zpow k)) / Cx(Im z pow 2)) =
            integral s (\z. u z * cnj(v z) * Cx(Im z zpow (k - &2)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!z. z IN s
        ==> ((u:complex->complex) z * cnj(v z) * Cx(Im z zpow k)) /
            Cx(Im z pow 2) =
            u z * cnj(v z) * Cx(Im z zpow (k - &2))`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN `&0 < Im z` ASSUME_TAC THENL
     [REWRITE_TAC[GSYM IN_UPPER_HALFPLANE] THEN ASM SET_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_ZPOW_SUB; REAL_LT_IMP_NZ; REAL_ZPOW_NUM; CX_DIV] THEN
    REWRITE_TAC[complex_div; GSYM COMPLEX_MUL_ASSOC];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [EQ_TAC THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] ABSOLUTELY_INTEGRABLE_EQ) THEN
    ASM_SIMP_TAC[];
    MATCH_MP_TAC INTEGRAL_EQ THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The hyperbolic area: a measurable subset of the upper half-plane of       *)
(* finite area is mapped by an integer matrix of nonzero determinant to a    *)
(* set of the same area.                                                     *)
(* ------------------------------------------------------------------------- *)

let ABSOLUTELY_INTEGRABLE_INV_IM_POW_2_FRACTIONAL_LINEAR_IMAGE = prove
 (`!g s. ~(ring_matrix_det integer_ring g = &0) /\
         lebesgue_measurable s /\ s SUBSET upper_halfplane /\
         (\z. lift(inv(Im z pow 2))) absolutely_integrable_on s
         ==> (\z. lift(inv(Im z pow 2))) absolutely_integrable_on
             IMAGE (fractional_linear g) s /\
             integral (IMAGE (fractional_linear g) s)
                      (\z. lift(inv(Im z pow 2))) =
             integral s (\z. lift(inv(Im z pow 2)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`g:int^2^2`; `\z:complex. lift(&1)`; `s:complex->bool`;
    `integral s (\z. lift(inv(Im z pow 2)))`]
   HAS_ABSOLUTE_INTEGRAL_FRACTIONAL_LINEAR_IMAGE_GEN) THEN
  ASM_REWRITE_TAC[GSYM LIFT_CMUL; REAL_MUL_RID]);;

(* ------------------------------------------------------------------------- *)
(* The area of the fundamental domain is pi / 3. The change of variables     *)
(* w |-> Re w + i / Im w (the one in the proof of                            *)
(* ABSOLUTELY_INTEGRABLE_INV_IM_POW_2_STRIP) turns dx dy / y^2 into the      *)
(* Lebesgue measure and maps the region                                      *)
(*   |Re w| <= 1/2,  0 < Im w,  (Im w)^2 (1 - (Re w)^2) <= 1                 *)
(* onto the fundamental domain. The measure of the region (of its closure,   *)
(* in the lemma) is the integral of 1 / sqrt(1 - t^2) over [-1/2,1/2] by     *)
(* FUBINI_SIMPLE_COMPACT, that is, asn(1/2) - asn(-1/2) = pi / 3.            *)
(* ------------------------------------------------------------------------- *)

let MODULAR_FUNDAMENTAL_DOMAIN_AREA_LEMMA = prove
 (`compact {w | abs(Re w) <= &1 / &2 /\ &0 <= Im w /\
                Im w pow 2 * (&1 - Re w pow 2) <= &1} /\
   measure {w | abs(Re w) <= &1 / &2 /\ &0 <= Im w /\
                Im w pow 2 * (&1 - Re w pow 2) <= &1} = pi / &3`,
  let lemma1 = prove
   (`((\t. if abs t <= &1 / &2 then inv(sqrt(&1 - t pow 2)) else &0)
      has_real_integral pi / &3) (:real)`,
    SUBGOAL_THEN
     `!t. abs t <= &1 / &2 <=> t IN real_interval[--(&1 / &2),&1 / &2]`
     (fun th -> REWRITE_TAC[th])
    THENL [REWRITE_TAC[IN_REAL_INTERVAL] THEN REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[HAS_REAL_INTEGRAL_RESTRICT_UNIV] THEN
    MP_TAC(ISPECL
     [`asn`; `\x. inv(sqrt(&1 - x pow 2))`; `--(&1 / &2)`; `&1 / &2`]
     REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[IN_REAL_INTERVAL] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN
      MATCH_MP_TAC HAS_REAL_DERIVATIVE_ASN THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    SUBGOAL_THEN `asn(&1 / &2) = pi / &6` ASSUME_TAC THENL
     [REWRITE_TAC[GSYM SIN_PI6] THEN MATCH_MP_TAC ASN_SIN THEN
      MP_TAC PI_POS THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `asn(--(&1 / &2)) = --(pi / &6)` SUBST1_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN MATCH_MP_TAC ASN_NEG THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC)
  and lemma2 = prove
   (`!u c. &0 <= u /\ &0 < c
           ==> (u pow 2 * c <= &1 <=> u <= inv(sqrt c))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `&0 < sqrt c` ASSUME_TAC THENL
     [ASM_SIMP_TAC[SQRT_POS_LT]; ALL_TAC] THEN
    SUBGOAL_THEN `c = sqrt c pow 2`
     (fun th -> GEN_REWRITE_TAC (LAND_CONV o LAND_CONV o RAND_CONV) [th])
    THENL [ASM_SIMP_TAC[SQRT_POW_2; REAL_LT_IMP_LE]; ALL_TAC] THEN
    REWRITE_TAC[GSYM REAL_POW_MUL] THEN
    SUBGOAL_THEN `&0 <= u * sqrt c` ASSUME_TAC THENL
     [ASM_SIMP_TAC[REAL_LE_MUL; REAL_LT_IMP_LE]; ALL_TAC] THEN
    MP_TAC(SPECL [`u * sqrt c`; `&1`] REAL_LE_SQUARE_ABS) THEN
    REWRITE_TAC[REAL_POW_ONE] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(SPECL [`u:real`; `&1`; `sqrt c`] REAL_LE_RDIV_EQ) THEN
    ASM_REWRITE_TAC[real_div; REAL_MUL_LID] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_REAL_ARITH_TAC)
  and lemma3 = prove
   (`!t. abs t <= &1 / &2 ==> &0 < &1 - t pow 2`,
    GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(SPECL [`t:real`; `&1 / &2`] REAL_LE_SQUARE_ABS) THEN
    ASM_REWRITE_TAC[REAL_ARITH `abs(&1 / &2) = &1 / &2`] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN REAL_ARITH_TAC) in
  let lemma4 = prove
   (`!t. measure(slice 1 t
                  {w | abs(Re w) <= &1 / &2 /\ &0 <= Im w /\
                       Im w pow 2 * (&1 - Re w pow 2) <= &1}
                 :real^1->bool) =
         if abs t <= &1 / &2 then inv(sqrt(&1 - t pow 2)) else &0`,
    GEN_TAC THEN
    SUBGOAL_THEN
     `slice 1 t {w | abs(Re w) <= &1 / &2 /\ &0 <= Im w /\
                     Im w pow 2 * (&1 - Re w pow 2) <= &1}
      :real^1->bool =
      if abs t <= &1 / &2
      then interval[vec 0,lift(inv(sqrt(&1 - t pow 2)))] else {}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION] THEN X_GEN_TAC `y:real^1` THEN
      SIMP_TAC[IN_SLICE; DIMINDEX_1; DIMINDEX_2; ARITH] THEN
      REWRITE_TAC[IN_ELIM_THM] THEN
      SUBGOAL_THEN
       `Re(pushin 1 t (y:real^1)) = t /\
        Im(pushin 1 t (y:real^1)) = drop y`
       (fun th -> REWRITE_TAC[th])
      THENL
       [SIMP_TAC[RE_DEF; IM_DEF; pushin; LAMBDA_BETA; DIMINDEX_2; ARITH;
                 drop];
        ALL_TAC] THEN
      COND_CASES_TAC THEN
      ASM_REWRITE_TAC[NOT_IN_EMPTY; IN_INTERVAL_1; DROP_VEC; LIFT_DROP] THEN
      ASM_CASES_TAC `&0 <= drop y` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC lemma2 THEN ASM_SIMP_TAC[lemma3];
      ALL_TAC] THEN
    COND_CASES_TAC THEN
    REWRITE_TAC[MEASURE_EMPTY; MEASURE_INTERVAL_1; DROP_VEC; LIFT_DROP] THEN
    ASM_SIMP_TAC[REAL_LE_INV_EQ; SQRT_POS_LE; REAL_LT_IMP_LE; lemma3;
                 REAL_SUB_RZERO])
  and lemma5 = prove
   (`compact {w | abs(Re w) <= &1 / &2 /\ &0 <= Im w /\
                  Im w pow 2 * (&1 - Re w pow 2) <= &1}`,
    REWRITE_TAC[COMPACT_EQ_BOUNDED_CLOSED] THEN CONJ_TAC THENL
     [MATCH_MP_TAC BOUNDED_SUBSET THEN EXISTS_TAC `cball(Cx(&0),&3)` THEN
      REWRITE_TAC[BOUNDED_CBALL; SUBSET; IN_ELIM_THM; IN_CBALL; dist;
                  COMPLEX_SUB_LZERO; NORM_NEG] THEN
      X_GEN_TAC `w:complex` THEN STRIP_TAC THEN
      MP_TAC(SPEC `w:complex` COMPLEX_NORM_LE_RE_IM) THEN
      SUBGOAL_THEN `Im w <= &2` MP_TAC THENL
       [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
      REWRITE_TAC[GSYM REAL_NOT_LT] THEN DISCH_TAC THEN
      SUBGOAL_THEN `&4 <= Im w pow 2` ASSUME_TAC THENL
       [REWRITE_TAC[REAL_POW_2] THEN
        MATCH_MP_TAC(REAL_ARITH `&2 * &2 <= a ==> &4 <= a`) THEN
        MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN
       `Im w pow 2 * (&3 / &4) <= Im w pow 2 * (&1 - Re w pow 2)`
      MP_TAC THENL
       [MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_LE_POW_2] THEN
        MP_TAC(SPECL [`Re w`; `&1 / &2`] REAL_LE_SQUARE_ABS) THEN
        ASM_REWRITE_TAC[REAL_ARITH `abs(&1 / &2) = &1 / &2`] THEN
        CONV_TAC REAL_RAT_REDUCE_CONV THEN REAL_ARITH_TAC;
        ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `{w | abs(Re w) <= &1 / &2 /\ &0 <= Im w /\
           Im w pow 2 * (&1 - Re w pow 2) <= &1} =
      {w | Re w >= --(&1 / &2)} INTER {w | Re w <= &1 / &2} INTER
      {w | Im w >= &0} INTER
      {w | lift(Im w pow 2 * (&1 - Re w pow 2)) IN {y | y$1 <= &1}}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM; GSYM drop;
                  LIFT_DROP] THEN
      GEN_TAC THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    REPEAT(MATCH_MP_TAC CLOSED_INTER THEN CONJ_TAC) THEN
    REWRITE_TAC[CLOSED_HALFSPACE_RE_GE; CLOSED_HALFSPACE_RE_LE;
                CLOSED_HALFSPACE_IM_GE] THEN
    MATCH_MP_TAC CONTINUOUS_CLOSED_PREIMAGE_UNIV THEN
    REWRITE_TAC[CLOSED_HALFSPACE_COMPONENT_LE] THEN
    X_GEN_TAC `w:complex` THEN
    SUBGOAL_THEN
     `(\w. lift(Im w pow 2 * (&1 - Re w pow 2))) =
      lift o (\w. Im w pow 2 * (&1 - Re w pow 2))`
    SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
    REWRITE_TAC[GSYM REAL_CONTINUOUS_CONTINUOUS1] THEN
    MATCH_MP_TAC REAL_CONTINUOUS_MUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_CONTINUOUS_POW;
      MATCH_MP_TAC REAL_CONTINUOUS_SUB THEN
      REWRITE_TAC[REAL_CONTINUOUS_CONST] THEN
      MATCH_MP_TAC REAL_CONTINUOUS_POW] THEN
    REWRITE_TAC[ETA_AX; REAL_CONTINUOUS_COMPLEX_COMPONENTS_AT]) in
  REWRITE_TAC[lemma5] THEN
  MATCH_MP_TAC(INST_TYPE [`:1`,`:M`; `:2`,`:N`] FUBINI_SIMPLE_COMPACT) THEN
  EXISTS_TAC `1` THEN
  REWRITE_TAC[DIMINDEX_1; DIMINDEX_2; ARITH; lemma5; lemma4; lemma1]);;

let MODULAR_FUNDAMENTAL_DOMAIN_AREA = prove
 (`integral modular_fundamental_domain (\z. lift(inv(Im z pow 2))) =
   lift(pi / &3)`,
  let lemma1 = prove
   (`!w. &0 < Im w
         ==> ((\w. Cx(Re w) + ii * inv(Cx(Im w))) has_derivative
              (\h. Cx(Re h) + (ii * --inv(Cx(Im w) pow 2)) * Cx(Im h)))
             (at w)`,
    REPEAT STRIP_TAC THEN MATCH_MP_TAC HAS_DERIVATIVE_ADD THEN CONJ_TAC THENL
     [SUBGOAL_THEN `(\h. Cx(Re h)) = Cx o Re` SUBST1_TAC THENL
       [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
      MATCH_MP_TAC HAS_DERIVATIVE_LINEAR THEN REWRITE_TAC[LINEAR_CX_RE];
      SUBGOAL_THEN
       `(\w. ii * inv(Cx(Im w))) = (\z. ii * inv z) o (Cx o Im) /\
        (\h. (ii * --inv(Cx(Im w) pow 2)) * Cx(Im h)) =
        (\z. (ii * --inv(Cx(Im w) pow 2)) * z) o (Cx o Im)`
      (CONJUNCTS_THEN SUBST1_TAC) THENL
       [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
      MATCH_MP_TAC DIFF_CHAIN_AT THEN CONJ_TAC THENL
       [MATCH_MP_TAC HAS_DERIVATIVE_LINEAR THEN REWRITE_TAC[LINEAR_CX_IM];
        REWRITE_TAC[GSYM has_complex_derivative; o_THM] THEN
        MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_LMUL_AT THEN
        MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_INV_BASIC THEN
        REWRITE_TAC[CX_INJ] THEN ASM_REAL_ARITH_TAC]])
  and lemma2 = prove
   (`!t. det(matrix(\h. Cx(Re h) + (ii * --inv(Cx t pow 2)) * Cx(Im h))) =
         --inv(t pow 2)`,
    GEN_TAC THEN
    SIMP_TAC[matrix; DET_2; LAMBDA_BETA; DIMINDEX_2; ARITH;
             COMPLEX_BASIS] THEN
    REWRITE_TAC[GSYM RE_DEF; GSYM IM_DEF] THEN
    REWRITE_TAC[RE_CX; IM_CX; RE_II; IM_II; COMPLEX_MUL_RZERO;
                COMPLEX_MUL_RID; COMPLEX_ADD_RID; COMPLEX_ADD_LID] THEN
    REWRITE_TAC[GSYM CX_POW; GSYM CX_INV; GSYM CX_NEG; RE_MUL_II;
                IM_MUL_II; RE_CX; IM_CX] THEN
    REAL_ARITH_TAC)
  and lemma3 = prove
   (`!x t. &0 < t
           ==> (t pow 2 * (&1 - x pow 2) <= &1 <=>
                &1 <= x pow 2 + inv t pow 2)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`&1 - x pow 2`; `&1`; `(t:real) pow 2`]
      REAL_LE_RDIV_EQ) THEN
    ASM_SIMP_TAC[REAL_POW_LT; real_div; REAL_MUL_LID;
                 GSYM REAL_POW_INV] THEN
    REAL_ARITH_TAC) in
  ABBREV_TAC
   `rc = {w | abs(Re w) <= &1 / &2 /\ &0 <= Im w /\
              Im w pow 2 * (&1 - Re w pow 2) <= &1}` THEN
  ABBREV_TAC
   `r = {w | abs(Re w) <= &1 / &2 /\ &0 < Im w /\
             Im w pow 2 * (&1 - Re w pow 2) <= &1}` THEN
  SUBGOAL_THEN `compact(rc:complex->bool) /\ measure rc = pi / &3`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "rc" THEN REWRITE_TAC[MODULAR_FUNDAMENTAL_DOMAIN_AREA_LEMMA];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `lebesgue_measurable(r:complex->bool) /\ r SUBSET rc /\
    rc DIFF r SUBSET {w:complex | w$2 = &0}`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `r = rc INTER {w | Im w > &0}` SUBST1_TAC THENL
     [MAP_EVERY EXPAND_TAC ["r"; "rc"] THEN
      REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM] THEN GEN_TAC THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC LEBESGUE_MEASURABLE_INTER THEN
      ASM_SIMP_TAC[LEBESGUE_MEASURABLE_CLOSED; COMPACT_IMP_CLOSED;
                   LEBESGUE_MEASURABLE_OPEN; OPEN_HALFSPACE_IM_GT];
      REWRITE_TAC[INTER_SUBSET];
      REWRITE_TAC[SUBSET; IN_DIFF; IN_INTER; IN_ELIM_THM; GSYM IM_DEF] THEN
      EXPAND_TAC "rc" THEN REWRITE_TAC[IN_ELIM_THM] THEN GEN_TAC THEN
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `measurable(r:complex->bool) /\ measure r = pi / &3`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC MEASURABLE_LEBESGUE_MEASURABLE_SUBSET THEN
      EXISTS_TAC `rc:complex->bool` THEN ASM_SIMP_TAC[MEASURABLE_COMPACT];
      TRANS_TAC EQ_TRANS `measure(rc:complex->bool)` THEN
      CONJ_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
      MATCH_MP_TAC MEASURE_NEGLIGIBLE_SYMDIFF THEN
      MATCH_MP_TAC NEGLIGIBLE_SUBSET THEN
      EXISTS_TAC `{w:complex | w$2 = &0}` THEN
      SIMP_TAC[NEGLIGIBLE_STANDARD_HYPERPLANE; DIMINDEX_2; ARITH] THEN
      MATCH_MP_TAC(SET_RULE
       `(s:A->bool) SUBSET t /\ t DIFF s SUBSET u
        ==> s DIFF t UNION t DIFF s SUBSET u`) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\z:complex. lift(inv(Im z pow 2))`;
    `\w. Cx(Re w) + ii * inv(Cx(Im w))`;
    `\w h. Cx(Re h) + (ii * --inv(Cx(Im w) pow 2)) * Cx(Im h)`;
    `r:complex->bool`; `integral r (\w:complex. lift(&1))`]
   HAS_ABSOLUTE_INTEGRAL_CHANGE_OF_VARIABLES) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `w:complex` THEN EXPAND_TAC "r" THEN
      REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
      MATCH_MP_TAC HAS_DERIVATIVE_AT_WITHIN THEN
      MATCH_MP_TAC lemma1 THEN ASM_REWRITE_TAC[];
      MAP_EVERY X_GEN_TAC [`x:complex`; `y:complex`] THEN
      EXPAND_TAC "r" THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
      FIRST_X_ASSUM(fun th -> MP_TAC(AP_TERM `Re` th) THEN
                              MP_TAC(AP_TERM `Im` th)) THEN
      REWRITE_TAC[GSYM CX_INV; RE_ADD; IM_ADD; RE_CX; IM_CX; RE_MUL_II;
                  IM_MUL_II] THEN
      REWRITE_TAC[REAL_NEG_0; REAL_ADD_LID; REAL_ADD_RID] THEN
      DISCH_THEN(MP_TAC o AP_TERM `inv:real->real`) THEN
      REWRITE_TAC[REAL_INV_INV; COMPLEX_EQ] THEN MESON_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[lemma2] THEN
  MATCH_MP_TAC(TAUT `p /\ (q ==> s) ==> (p <=> q) ==> s`) THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN
     `!x. x IN r
          ==> abs(--inv(Im x pow 2)) %
              lift(inv(Im(Cx(Re x) + ii * inv(Cx(Im x))) pow 2)) = lift(&1)`
    ASSUME_TAC THENL
     [EXPAND_TAC "r" THEN REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
      REWRITE_TAC[GSYM CX_INV; IM_ADD; IM_CX; IM_MUL_II; RE_CX;
                  REAL_ADD_LID] THEN
      REWRITE_TAC[REAL_POW_INV; REAL_INV_INV; REAL_ABS_NEG; REAL_ABS_INV;
                  REAL_ABS_POW; REAL_POW2_ABS; GSYM LIFT_CMUL] THEN
      AP_TERM_TAC THEN MATCH_MP_TAC REAL_MUL_LINV THEN
      REWRITE_TAC[REAL_POW_EQ_0; ARITH_EQ] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_EQ THEN
      EXISTS_TAC `\w:complex. lift(&1)` THEN
      ASM_SIMP_TAC[ABSOLUTELY_INTEGRABLE_ON_CONST];
      MATCH_MP_TAC INTEGRAL_EQ THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (\w. Cx(Re w) + ii * inv(Cx(Im w))) r = modular_fundamental_domain`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_MODULAR_FUNDAMENTAL_DOMAIN] THEN
    X_GEN_TAC `z:complex` THEN
    SUBGOAL_THEN
     `&1 <= norm(z:complex) <=> &1 <= Re z pow 2 + Im z pow 2`
    SUBST1_TAC THENL
     [MP_TAC(SPECL [`&1`; `norm(z:complex)`] REAL_LE_SQUARE_ABS) THEN
      REWRITE_TAC[REAL_ABS_NORM; REAL_ABS_NUM; REAL_POW_ONE;
                  COMPLEX_SQNORM];
      ALL_TAC] THEN
    EXPAND_TAC "r" THEN REWRITE_TAC[IN_ELIM_THM] THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `w:complex`
       (CONJUNCTS_THEN2 SUBST1_TAC STRIP_ASSUME_TAC)) THEN
      REWRITE_TAC[GSYM CX_INV; RE_ADD; IM_ADD; RE_CX; IM_CX; RE_MUL_II;
                  IM_MUL_II; REAL_NEG_0; REAL_ADD_LID; REAL_ADD_RID] THEN
      ASM_SIMP_TAC[REAL_LT_INV_EQ; GSYM lemma3];
      STRIP_TAC THEN EXISTS_TAC `Cx(Re z) + ii * Cx(inv(Im z))` THEN
      REWRITE_TAC[RE_ADD; IM_ADD; RE_CX; IM_CX; RE_MUL_II; IM_MUL_II;
                  REAL_NEG_0; REAL_ADD_RID; REAL_ADD_LID] THEN
      REWRITE_TAC[GSYM CX_INV; REAL_INV_INV; GSYM COMPLEX_EXPAND] THEN
      ASM_SIMP_TAC[REAL_LT_INV_EQ; lemma3; REAL_INV_INV]];
    ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  MP_TAC(ISPEC `r:complex->bool` MEASURE_INTEGRAL) THEN
  ASM_REWRITE_TAC[LIFT_NUM] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[LIFT_DROP]);;

let MODULAR_FUNDAMENTAL_DOMAIN_AREA_POS = prove
 (`&0 < drop(integral modular_fundamental_domain
                      (\z. lift(inv(Im z pow 2))))`,
  REWRITE_TAC[MODULAR_FUNDAMENTAL_DOMAIN_AREA; LIFT_DROP] THEN
  MP_TAC PI_POS THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The integral petersson_product k u v for arbitrary functions u and v:     *)
(* when the integrands exist it is Hermitian and linear in u, the product of *)
(* u with itself is real and nonnegative, and for a holomorphic u it is zero *)
(* only if u vanishes on the upper half-plane. (The theorems above on forms  *)
(* of level one are special cases.)                                          *)
(* ------------------------------------------------------------------------- *)

let PETERSSON_PRODUCT_CNJ_GEN = prove
 (`!k u v.
        (\z. u z * cnj(v z) * Cx(Im z zpow (k - &2))) integrable_on
        modular_fundamental_domain
        ==> petersson_product k v u = cnj(petersson_product k u v)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[petersson_product] THEN
  MP_TAC(ISPECL
   [`\z. (u:complex->complex) z * cnj(v z) * Cx(Im z zpow (k - &2))`;
    `modular_fundamental_domain`; `cnj`] INTEGRAL_LINEAR) THEN
  ASM_REWRITE_TAC[LINEAR_CNJ] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; o_THM; CNJ_MUL; CNJ_CNJ; CNJ_CX] THEN
  REWRITE_TAC[COMPLEX_MUL_AC]);;

let PETERSSON_PRODUCT_LADD_GEN = prove
 (`!k u1 u2 v.
        (\z. u1 z * cnj(v z) * Cx(Im z zpow (k - &2))) integrable_on
        modular_fundamental_domain /\
        (\z. u2 z * cnj(v z) * Cx(Im z zpow (k - &2))) integrable_on
        modular_fundamental_domain
        ==> petersson_product k (\z. u1 z + u2 z) v =
            petersson_product k u1 v + petersson_product k u2 v`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[petersson_product] THEN
  ASM_SIMP_TAC[GSYM INTEGRAL_ADD] THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN CONV_TAC COMPLEX_RING);;

let PETERSSON_PRODUCT_LMUL_GEN = prove
 (`!k c u v.
        (\z. u z * cnj(v z) * Cx(Im z zpow (k - &2))) integrable_on
        modular_fundamental_domain
        ==> petersson_product k (\z. c * u z) v =
            c * petersson_product k u v`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[petersson_product] THEN
  ASM_SIMP_TAC[GSYM INTEGRAL_COMPLEX_LMUL] THEN
  REWRITE_TAC[COMPLEX_MUL_ASSOC]);;

let PETERSSON_PRODUCT_LVSUM_GEN = prove
 (`!k (u:A->complex->complex) v t.
        FINITE t /\
        (!i. i IN t
             ==> (\z. u i z * cnj(v z) * Cx(Im z zpow (k - &2)))
                 integrable_on modular_fundamental_domain)
        ==> petersson_product k (\z. vsum t (\i. u i z)) v =
            vsum t (\i. petersson_product k (u i) v)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[petersson_product] THEN
  MP_TAC(ISPECL
   [`\i z. (u:A->complex->complex) i z * cnj(v z) *
           Cx(Im z zpow (k - &2))`;
    `modular_fundamental_domain`; `t:A->bool`] INTEGRAL_VSUM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN ASM_SIMP_TAC[VSUM_COMPLEX_RMUL]);;

let PETERSSON_PRODUCT_POS_LE_GEN = prove
 (`!k u. (\z. u z * cnj(u z) * Cx(Im z zpow (k - &2))) integrable_on
         modular_fundamental_domain
         ==> real(petersson_product k u u) /\
             &0 <= Re(petersson_product k u u)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[REAL_CNJ] THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC PETERSSON_PRODUCT_CNJ_GEN THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[petersson_product; RE_DEF] THEN
    MATCH_MP_TAC INTEGRAL_COMPONENT_POS THEN
    ASM_REWRITE_TAC[DIMINDEX_2; ARITH] THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    REWRITE_TAC[GSYM RE_DEF; COMPLEX_MUL_ASSOC; COMPLEX_MUL_CNJ;
                GSYM CX_POW; GSYM CX_MUL; RE_CX] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_LE_POW_2] THEN
    MATCH_MP_TAC REAL_ZPOW_LE THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I
     [IN_MODULAR_FUNDAMENTAL_DOMAIN]) THEN
    REAL_ARITH_TAC]);;

let PETERSSON_PRODUCT_EQ_0_GEN = prove
 (`!k f. f holomorphic_on upper_halfplane /\
         (\z. f z * cnj(f z) * Cx(Im z zpow (k - &2))) integrable_on
         modular_fundamental_domain
         ==> (petersson_product k f f = Cx(&0) <=>
              !z. z IN upper_halfplane ==> f z = Cx(&0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN EQ_TAC THEN DISCH_TAC THENL
   [ALL_TAC;
    MP_TAC(ISPECL
     [`k:int`; `\z:complex. Cx(&0)`; `f:complex->complex`;
      `\z:complex. Cx(&0)`; `f:complex->complex`] PETERSSON_PRODUCT_EQ) THEN
    ASM_SIMP_TAC[PETERSSON_PRODUCT_LZERO]] THEN
  ABBREV_TAC
   `p = \z. (f:complex->complex) z * cnj(f z) * Cx(Im z zpow (k - &2))` THEN
  SUBGOAL_THEN
   `!z. (p:complex->complex) z =
        Cx(norm((f:complex->complex) z) pow 2 * Im z zpow (k - &2))`
  ASSUME_TAC THENL
   [EXPAND_TAC "p" THEN
    REWRITE_TAC[COMPLEX_MUL_ASSOC; COMPLEX_MUL_CNJ; GSYM CX_POW;
                GSYM CX_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `negligible {z | z IN modular_fundamental_domain /\
                    ~((p:complex->complex) z = vec 0)}`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`p:complex->complex`; `modular_fundamental_domain`]
      HAS_INTEGRAL_NEGLIGIBLE_EQ) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[DIMINDEX_2] THEN
      MAP_EVERY X_GEN_TAC [`z:complex`; `i:num`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `i = 1 \/ i = 2` MP_TAC THENL
       [ASM_ARITH_TAC; STRIP_TAC] THEN
      ASM_REWRITE_TAC[GSYM RE_DEF; GSYM IM_DEF; RE_CX; IM_CX;
                      REAL_LE_REFL] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_LE_POW_2] THEN
      MATCH_MP_TAC REAL_ZPOW_LE THEN
      UNDISCH_TAC `z IN modular_fundamental_domain` THEN
      REWRITE_TAC[IN_MODULAR_FUNDAMENTAL_DOMAIN] THEN REAL_ARITH_TAC;
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      UNDISCH_TAC
       `(p:complex->complex) integrable_on modular_fundamental_domain` THEN
      DISCH_THEN(MP_TAC o MATCH_MP INTEGRABLE_INTEGRAL) THEN
      UNDISCH_TAC `petersson_product k f f = Cx(&0)` THEN
      ASM_REWRITE_TAC[petersson_product; COMPLEX_VEC_0] THEN
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN interior modular_fundamental_domain
        ==> (f:complex->complex) z = Cx(&0)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`f:complex->complex`; `interior modular_fundamental_domain`;
      `(:complex) DIFF {Cx(&0)}`] CONTINUOUS_OPEN_PREIMAGE) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[OPEN_INTERIOR] THEN CONJ_TAC THENL
       [MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
        EXISTS_TAC `upper_halfplane` THEN
        ASM_SIMP_TAC[HOLOMORPHIC_ON_IMP_CONTINUOUS_ON] THEN
        MATCH_MP_TAC SUBSET_TRANS THEN
        EXISTS_TAC `modular_fundamental_domain` THEN
        REWRITE_TAC[INTERIOR_SUBSET;
                    MODULAR_FUNDAMENTAL_DOMAIN_SUBSET_UPPER_HALFPLANE];
        MATCH_MP_TAC OPEN_DIFF THEN REWRITE_TAC[OPEN_UNIV; CLOSED_SING]];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o MATCH_MP
      (REWRITE_RULE[IMP_CONJ] OPEN_NOT_NEGLIGIBLE)) THEN
    MATCH_MP_TAC(TAUT `(q ==> r) /\ p ==> (~q ==> ~p) ==> r`) THEN
    CONJ_TAC THENL
     [REWRITE_TAC[EXTENSION; NOT_IN_EMPTY; IN_ELIM_THM; IN_DIFF; IN_UNIV;
                  IN_SING] THEN
      MESON_TAC[];
      MATCH_MP_TAC NEGLIGIBLE_SUBSET THEN EXISTS_TAC
       `{z | z IN modular_fundamental_domain /\
             ~((p:complex->complex) z = vec 0)}` THEN
      ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_DIFF; IN_UNIV; IN_SING] THEN
      X_GEN_TAC `z:complex` THEN STRIP_TAC THEN
      SUBGOAL_THEN `z IN modular_fundamental_domain` ASSUME_TAC THENL
       [ASM_MESON_TAC[INTERIOR_SUBSET; SUBSET]; ALL_TAC] THEN
      SUBGOAL_THEN `&0 < Im z` ASSUME_TAC THENL
       [ASM_MESON_TAC[IN_MODULAR_FUNDAMENTAL_DOMAIN]; ALL_TAC] THEN
      ASM_REWRITE_TAC[COMPLEX_VEC_0; CX_INJ; REAL_ENTIRE; REAL_POW_EQ_0;
                      COMPLEX_NORM_ZERO; REAL_ZPOW_EQ_0] THEN
      ASM_SIMP_TAC[REAL_LT_IMP_NZ]];
    ALL_TAC] THEN
  SUBGOAL_THEN `Cx(&2) * ii IN interior modular_fundamental_domain`
  ASSUME_TAC THENL
   [REWRITE_TAC[INTERIOR_MODULAR_FUNDAMENTAL_DOMAIN; IN_ELIM_THM; RE_MUL_CX;
                IM_MUL_CX; RE_II; IM_II; COMPLEX_NORM_MUL; COMPLEX_NORM_CX;
                COMPLEX_NORM_II] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC ANALYTIC_CONTINUATION THEN
  MAP_EVERY EXISTS_TAC
   [`interior modular_fundamental_domain`; `Cx(&2) * ii`] THEN
  ASM_SIMP_TAC[OPEN_UPPER_HALFPLANE; CONNECTED_UPPER_HALFPLANE;
               LIMPT_OF_OPEN; OPEN_INTERIOR] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUBSET_TRANS THEN
    EXISTS_TAC `modular_fundamental_domain` THEN
    REWRITE_TAC[INTERIOR_SUBSET;
                MODULAR_FUNDAMENTAL_DOMAIN_SUBSET_UPPER_HALFPLANE];
    ASM_MESON_TAC[INTERIOR_SUBSET; SUBSET;
                  MODULAR_FUNDAMENTAL_DOMAIN_SUBSET_UPPER_HALFPLANE]]);;
