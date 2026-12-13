(* ========================================================================= *)
(* The Petersson product on subgroups of finite index of the modular group.  *)
(*                                                                           *)
(* For a subgroup G of finite index of the modular group, an integer k and   *)
(* functions f1 and f2 on the upper half-plane,                              *)
(*                                                                           *)
(*   petersson_product_on G k f1 f2 =                                        *)
(*     inv(Cx(&(CARD(group_cosets modular_group G)))) *                      *)
(*     vsum (group_cosets modular_group G)                                   *)
(*          (\s. petersson_product k (modular_slash k (@x. x IN s) f1)       *)
(*                                   (modular_slash k (@x. x IN s) f2))      *)
(*                                                                           *)
(* is the mean, over the cosets G x, of the Petersson products of f1 | x     *)
(* and f2 | x. For forms f1 and f2 of weight k for G, one of them a cusp     *)
(* form, the product of f1 | x and f2 | x is the integral of                 *)
(* f1 cnj(f2) y^k dx dy / y^2 over the translate x(D) of the fundamental     *)
(* domain, so that petersson_product_on G k f1 f2 is the integral over a     *)
(* fundamental domain of G divided by the index of G in the modular group    *)
(* (by half the index if -I is not in G, when x and -x lie in different      *)
(* cosets and give the same translate): the normalization in which the       *)
(* product does not change when G is replaced by a smaller subgroup.         *)
(* Below, L is group_carrier modular_group, D is                             *)
(* modular_fundamental_domain, f | x is modular_slash k x f, <f1,f2> is      *)
(* petersson_product k f1 f2 (the integral over D), <f1,f2>_G is             *)
(* petersson_product_on G k f1 f2, "G of finite index" is                    *)
(* G subgroup_of modular_group /\ FINITE(group_cosets modular_group G), and  *)
(* the adjugate of the matrix with the rows (a,b) and (c,d) is the matrix    *)
(* with the rows (d,-b) and (-c,a).                                          *)
(*                                                                           *)
(* Main results, for G of finite index:                                      *)
(*   ABSOLUTELY_INTEGRABLE_PETERSSON_PRODUCT_GEN, _SLASH_GEN,                *)
(*   PETERSSON_PRODUCT_SLASH_FRACTIONAL_LINEAR_IMAGE: for forms f1 and f2    *)
(*     for G, one of them a cusp form, f1 cnj(f2) y^(k-2) is absolutely      *)
(*     integrable over every measurable subset of the upper half-plane of    *)
(*     finite hyperbolic area, <f1 | x, f2 | x> exists for x in L, and it    *)
(*     is the integral of f1 cnj(f2) y^(k-2) over x(D).                      *)
(*   PETERSSON_PRODUCT_ON_REPRESENTATIVES, _LEVEL_ONE, _EQ: for functions    *)
(*     that are invariant under G the product is the mean of the             *)
(*     <f1 | x, f2 | x> over any set r of representatives of the cosets G x; *)
(*     for G = L it is <f1,f2>; it depends only on the values on the upper   *)
(*     half-plane.                                                           *)
(*   PETERSSON_PRODUCT_ON_CNJ, _LADD, _LSUB, _LMUL, _LNEG, _LVSUM, _LZERO,   *)
(*   _RADD, _RSUB, _RMUL, _RNEG, _RVSUM, _RZERO: the product is Hermitian,   *)
(*     linear in f1 and conjugate linear in f2, on forms for G of which one  *)
(*     is a cusp form.                                                       *)
(*   PETERSSON_PRODUCT_ON_POS_LE, _EQ_0, _POS_LT, _NONDEGENERATE,            *)
(*   _CAUCHY_SCHWARZ: on cusp forms <f,f>_G is real and nonnegative, it is   *)
(*     0 only if f vanishes on the upper half-plane, a cusp form that is     *)
(*     orthogonal to all cusp forms vanishes, and                            *)
(*     |<f,g>_G|^2 <= <f,f>_G <g,g>_G.                                       *)
(*   PETERSSON_PRODUCT_ON_SUBGROUP, PETERSSON_PRODUCT_ON_TRACE: for          *)
(*     subgroups G' SUBSET G, <f1,f2>_G' = <f1,f2>_G for functions that are  *)
(*     invariant under G, and <f1,f2>_G' = <Tr f1,f2>_G / CARD r for a form  *)
(*     f1 for G' and a form f2 for G, where Tr f1 is the sum of the f1 | x   *)
(*     over a set r of representatives of the cosets G' x in G.              *)
(*   PETERSSON_PRODUCT_ON_SLASH_ADJOINT: the adjoint of the slash. If h is   *)
(*     an integer matrix of positive determinant with h G' = G h, then       *)
(*     <f1 | h, f2>_G' = <f1, f2 | h'>_G for the adjugate h' of h, for a     *)
(*     form f1 for G and a form f2 for G', one of them a cusp form. (No      *)
(*     power of the determinant appears, since modular_slash has none.)      *)
(*   PETERSSON_PRODUCT_ON_CONJUGATE, _SLASH_NORMALIZER, _SLASH_UNITARY,      *)
(*   _SLASH_SCALAR: for x in L, <f1 | x, f2 | x> for the conjugate subgroup  *)
(*     x^-1 G x is <f1,f2>_G; if x G = G x, the slash by x is unitary and    *)
(*     its adjoint is the slash by the inverse of x; the slash by a scalar   *)
(*     matrix is its own adjoint.                                            *)
(*   PETERSSON_PRODUCT_ON_TILING: if the measurable sets D j, j in J, form   *)
(*     a tiling of multiplicity m > 0 for G (modular_tiling m G J D of       *)
(*     Modular/hecke_adjoint.ml), the integrals of f1 cnj(f2) y^(k-2) over   *)
(*     the D j add up to (m * index) / 2 times <f1,f2>_G. For a single       *)
(*     tile that is a fundamental domain of G in the usual sense, m is 2 if  *)
(*     -I is in G and 1 otherwise, so no case distinction is needed.         *)
(*   PETERSSON_PRODUCT_ON_DOUBLE_COSET_ADJOINT: if the double coset G h G    *)
(*     is the disjoint union of the cosets G y, y in a finite set s, then    *)
(*     the adjoint of the operator f |-> sum of the f | y on the forms for G *)
(*     is the operator of the double coset of the adjugate of h. This is the *)
(*     general form of HECKE_DOUBLE_COSET_ADJOINT.                           *)
(*   PETERSSON_PRODUCT_ON_DOUBLE_COSETS_ADJOINT: the same for unions of      *)
(*     double cosets. For a set D of integer matrices of positive            *)
(*     determinant that is mapped to itself by multiplication with elements  *)
(*     of G on either side, the operator f |-> sum of the f | y over         *)
(*     representatives y of the cosets G y in D has as adjoint the same      *)
(*     operator for the set of the adjugates of the elements of D.           *)
(*   MODULE_HOMOMORPHISM_PETERSSON_PRODUCT_ON: the product with a cusp form  *)
(*     g is a linear functional f |-> <f,g>_G on cusp_forms_module k G.      *)
(*                                                                           *)
(* A general fact proved on the way:                                         *)
(*   MODULAR_TILING_AREA, CARD_GROUP_COSETS_MODULAR_CONJUGATE: twice the     *)
(*     hyperbolic area of the tiles of a tiling of multiplicity m for G is m *)
(*     times the index times the area of D; hence two subgroups of finite    *)
(*     index with h G' = G h have the same index.                            *)
(*                                                                           *)
(* The other general facts that the proofs use are in earlier files: towers  *)
(* of subgroups in Library/grouptheory.ml; the area of D, the area element   *)
(* and the integral petersson_product k u v for arbitrary functions in       *)
(* Modular/petersson.ml; tilings by the translates of D and the comparison   *)
(* of tilings of different multiplicities in Modular/hecke_adjoint.ml; the   *)
(* decay of cusp forms at the cusps, the bound for |f| |g| y^k and the       *)
(* operators of double cosets on forms in Modular/subgroup_forms.ml.         *)
(*                                                                           *)
(* Method. The bound for |f| |g| y^k on the upper half-plane, for a cusp     *)
(* form f and a modular form g for G (Modular/subgroup_forms.ml), gives the  *)
(* integrability over sets of finite area. The adjoint formula is a          *)
(* comparison of two tilings for G by MODULAR_TILING_INTEGRAL: with          *)
(* F = f1 cnj(f2 | h') y^k, which is invariant under G,                      *)
(* <(f1 | h) | x, f2 | x> is the integral of F over h x(D) by                *)
(* MODULAR_SLASH_MUL_CNJ_ADJUGATE and the invariance of dx dy / y^2, the     *)
(* sets h x(D), x a representative for G', form a tiling for G by            *)
(* MODULAR_TILING_FRACTIONAL_LINEAR_IMAGE, and <f1 | y, (f2 | h') | y> is    *)
(* the integral of F over y(D), y a representative for G. The same           *)
(* comparison for the function 1 gives the equality of the indices. For a    *)
(* double coset, the sum of the f | y is the trace from K to G of f | h,     *)
(* with K the intersection of G with h^-1 G h (Modular/subgroup_forms.ml);   *)
(* the trace formula moves it to <f1 | h, f2> for K, the adjoint formula to  *)
(* the intersection K' of G with h G h^-1, and the trace formula for K'      *)
(* back to G; K and K' have the same index.                                  *)
(*                                                                           *)
(* The theorems of Modular/petersson.ml and Modular/hecke_adjoint.ml on      *)
(* forms of level one are the case G = L.                                    *)
(* ========================================================================= *)

needs "Modular/hecke_adjoint.ml";;
needs "Modular/subgroup_forms.ml";;

prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* Integrability. For forms f1 and f2 of weight k for a subgroup of finite   *)
(* index, one of them a cusp form, f1 cnj(f2) y^(k-2) is absolutely          *)
(* integrable over every measurable subset of the upper half-plane of        *)
(* finite hyperbolic area; in particular the Petersson product of f1 | x     *)
(* and f2 | x exists for every x in the modular group.                       *)
(* ------------------------------------------------------------------------- *)

let ABSOLUTELY_INTEGRABLE_PETERSSON_PRODUCT_GEN = prove
 (`!k G f1 f2 s.
        G subgroup_of modular_group /\
        FINITE(group_cosets modular_group G) /\
        f1 IN modular_forms k G /\ f2 IN modular_forms k G /\
        (f1 IN cusp_forms k G \/ f2 IN cusp_forms k G) /\
        lebesgue_measurable s /\ s SUBSET upper_halfplane /\
        (\z. lift(inv(Im z pow 2))) absolutely_integrable_on s
        ==> (\z. f1 z * cnj(f2 z) * Cx(Im z zpow (k - &2)))
            absolutely_integrable_on s`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC))))) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `?B. !z. z IN upper_halfplane
            ==> norm((f1:complex->complex) z) *
                norm((f2:complex->complex) z) * Im z zpow k <= B`
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM DISJ_CASES_TAC THENL
     [MATCH_MP_TAC CUSP_FORMS_MUL_BOUNDED_GEN THEN
      EXISTS_TAC `G:int^2^2->bool` THEN ASM_REWRITE_TAC[];
      MP_TAC(SPECL
       [`k:int`; `G:int^2^2->bool`; `f2:complex->complex`;
        `f1:complex->complex`] CUSP_FORMS_MUL_BOUNDED_GEN) THEN
      ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[REAL_ARITH `(a:real) * b * c = b * a * c`]];
    ALL_TAC] THEN
  MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_PETERSSON_INTEGRAND THEN
  EXISTS_TAC `B:real` THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `upper_halfplane` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HOLOMORPHIC_ON_IMP_CONTINUOUS_ON THEN
    ASM_SMT_TAC[IN_MODULAR_FORMS];
    MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `upper_halfplane` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HOLOMORPHIC_ON_IMP_CONTINUOUS_ON THEN
    ASM_SMT_TAC[IN_MODULAR_FORMS];
    ASM SET_TAC[]]);;

let ABSOLUTELY_INTEGRABLE_PETERSSON_PRODUCT_SLASH_GEN = prove
 (`!k G f1 f2 x.
        G subgroup_of modular_group /\
        FINITE(group_cosets modular_group G) /\
        f1 IN modular_forms k G /\ f2 IN modular_forms k G /\
        (f1 IN cusp_forms k G \/ f2 IN cusp_forms k G) /\
        x IN group_carrier modular_group
        ==> (\z. modular_slash k x f1 z * cnj(modular_slash k x f2 z) *
                 Cx(Im z zpow (k - &2)))
            absolutely_integrable_on modular_fundamental_domain`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:int`;
    `IMAGE (group_conjugation modular_group (group_inv modular_group x)) G`;
    `modular_slash k x f1`; `modular_slash k x f2`;
    `modular_fundamental_domain`]
   ABSOLUTELY_INTEGRABLE_PETERSSON_PRODUCT_GEN) THEN
  ASM_SIMP_TAC[SUBGROUP_OF_IMAGE_GROUP_CONJUGATION;
               FINITE_GROUP_COSETS_CONJUGATION; GROUP_INV;
               MODULAR_SLASH_MODULAR_FORMS_CONJUGATE;
               MODULAR_SLASH_CUSP_FORMS_CONJUGATE; SUBGROUP_OF_IMP_SUBSET;
               LEBESGUE_MEASURABLE_MODULAR_FUNDAMENTAL_DOMAIN;
               MODULAR_FUNDAMENTAL_DOMAIN_SUBSET_UPPER_HALFPLANE;
               MODULAR_FUNDAMENTAL_DOMAIN_FINITE_AREA]);;

let PETERSSON_PRODUCT_SLASH_FRACTIONAL_LINEAR_IMAGE = prove
 (`!k G f1 f2 x.
        G subgroup_of modular_group /\
        FINITE(group_cosets modular_group G) /\
        f1 IN modular_forms k G /\ f2 IN modular_forms k G /\
        (f1 IN cusp_forms k G \/ f2 IN cusp_forms k G) /\
        x IN group_carrier modular_group
        ==> (\z. f1 z * cnj(f2 z) * Cx(Im z zpow (k - &2)))
            absolutely_integrable_on
            IMAGE (fractional_linear x) modular_fundamental_domain /\
            integral (IMAGE (fractional_linear x) modular_fundamental_domain)
                     (\z. f1 z * cnj(f2 z) * Cx(Im z zpow (k - &2))) =
            petersson_product k (modular_slash k x f1)
                                (modular_slash k x f2)`,
  REPEAT GEN_TAC THEN
  REPEAT(DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN DISCH_TAC THEN
  SUBGOAL_THEN `ring_matrix_det integer_ring (x:int^2^2) = &1`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[GSYM IN_MODULAR_GROUP]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:int`; `modular_slash k x f1`; `modular_slash k x f2`;
    `\z. (f1:complex->complex) z * cnj(f2 z) * Cx(Im z zpow k)`;
    `x:int^2^2`; `modular_fundamental_domain`]
   ABSOLUTELY_INTEGRABLE_PETERSSON_INTEGRAND_IMAGE) THEN
  ASM_REWRITE_TAC[LEBESGUE_MEASURABLE_MODULAR_FUNDAMENTAL_DOMAIN;
                  MODULAR_FUNDAMENTAL_DOMAIN_SUBSET_UPPER_HALFPLANE;
                  GSYM petersson_product] THEN
  ANTS_TAC THENL
   [CONV_TAC INT_REDUCE_CONV THEN CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC MODULAR_SLASH_MUL_CNJ_MODULAR THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_PETERSSON_PRODUCT_SLASH_GEN THEN
      EXISTS_TAC `G:int^2^2->bool` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:int`; `f1:complex->complex`; `f2:complex->complex`;
    `IMAGE (fractional_linear x) modular_fundamental_domain`]
   ABSOLUTELY_INTEGRABLE_PETERSSON_INTEGRAND_ALT) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC IMAGE_FRACTIONAL_LINEAR_SUBSET_UPPER_HALFPLANE THEN
    ASM_REWRITE_TAC[MODULAR_FUNDAMENTAL_DOMAIN_SUBSET_UPPER_HALFPLANE] THEN
    CONV_TAC INT_REDUCE_CONV;
    DISCH_THEN(fun th -> REWRITE_TAC[th; ETA_AX])]);;

(* ------------------------------------------------------------------------- *)
(* The area of the tiles. For a subgroup G of finite index and a tiling of   *)
(* multiplicity m for G, twice the total hyperbolic area of the tiles is m   *)
(* times the index times the area of the fundamental domain. Hence two       *)
(* subgroups of finite index that are conjugate under an integer matrix of   *)
(* positive determinant have the same index.                                 *)
(* ------------------------------------------------------------------------- *)

let MODULAR_TILING_AREA = prove
 (`!G m (J:A->bool) D.
        G subgroup_of modular_group /\
        FINITE(group_cosets modular_group G) /\
        ~(m = 0) /\ modular_tiling m G J D /\
        (!j. j IN J
             ==> (\z. lift(inv(Im z pow 2))) absolutely_integrable_on D j)
        ==> &2 % vsum J (\j. integral (D j) (\z. lift(inv(Im z pow 2)))) =
            &(m * CARD(group_cosets modular_group G)) %
            integral modular_fundamental_domain (\z. lift(inv(Im z pow 2)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `G:int^2^2->bool` MODULAR_COSET_REPRESENTATIVES_EXIST) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:int^2^2->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!x. x IN r
        ==> (\z. lift(inv(Im z pow 2))) absolutely_integrable_on
            IMAGE (fractional_linear x) modular_fundamental_domain /\
            integral (IMAGE (fractional_linear x) modular_fundamental_domain)
                     (\z. lift(inv(Im z pow 2))) =
            integral modular_fundamental_domain (\z. lift(inv(Im z pow 2)))`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:int^2^2` THEN DISCH_TAC THEN
    MATCH_MP_TAC
      ABSOLUTELY_INTEGRABLE_INV_IM_POW_2_FRACTIONAL_LINEAR_IMAGE THEN
    REWRITE_TAC[LEBESGUE_MEASURABLE_MODULAR_FUNDAMENTAL_DOMAIN;
                MODULAR_FUNDAMENTAL_DOMAIN_SUBSET_UPPER_HALFPLANE;
                MODULAR_FUNDAMENTAL_DOMAIN_FINITE_AREA] THEN
    SUBGOAL_THEN `x IN group_carrier modular_group` MP_TAC THENL
     [ASM SET_TAC[]; SIMP_TAC[IN_MODULAR_GROUP] THEN INT_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`m:num`; `2`; `G:int^2^2->bool`; `J:A->bool`; `D:A->complex->bool`;
    `r:int^2^2->bool`;
    `\x. IMAGE (fractional_linear x) modular_fundamental_domain`;
    `\z:complex. lift(&1)`] MODULAR_TILING_INTEGRAL_MULTIPLICITY_GEN) THEN
  ASM_SIMP_TAC[GSYM LIFT_CMUL; REAL_MUL_RID; ARITH_EQ;
               SUBGROUP_OF_IMP_SUBSET; MODULAR_TILING_REPRESENTATIVES;
               VSUM_CONST; VECTOR_MUL_ASSOC; REAL_OF_NUM_MUL] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_MESON_TAC[IN_SUBGROUP_INV]);;

let CARD_GROUP_COSETS_MODULAR_CONJUGATE = prove
 (`!G G' h.
        G subgroup_of modular_group /\
        FINITE(group_cosets modular_group G) /\
        G' subgroup_of modular_group /\
        FINITE(group_cosets modular_group G') /\
        &0 < ring_matrix_det integer_ring h /\
        (!g'. g' IN G'
              ==> ?g. g IN G /\
                      ring_matrix_mul integer_ring h g' =
                      ring_matrix_mul integer_ring g h) /\
        (!g. g IN G
             ==> ?g'. g' IN G' /\
                      ring_matrix_mul integer_ring h g' =
                      ring_matrix_mul integer_ring g h)
        ==> CARD(group_cosets modular_group G') =
            CARD(group_cosets modular_group G)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `G':int^2^2->bool` MODULAR_COSET_REPRESENTATIVES_EXIST) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:int^2^2->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `~(ring_matrix_det integer_ring (h:int^2^2) = &0)`
  ASSUME_TAC THENL [ASM_INT_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN r
        ==> (\z. lift(inv(Im z pow 2))) absolutely_integrable_on
            IMAGE (fractional_linear h)
                  (IMAGE (fractional_linear x) modular_fundamental_domain) /\
            integral
             (IMAGE (fractional_linear h)
                    (IMAGE (fractional_linear x) modular_fundamental_domain))
             (\z. lift(inv(Im z pow 2))) =
            integral modular_fundamental_domain (\z. lift(inv(Im z pow 2)))`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:int^2^2` THEN DISCH_TAC THEN
    SUBGOAL_THEN `ring_matrix_det integer_ring (x:int^2^2) = &1`
    ASSUME_TAC THENL
     [REWRITE_TAC[GSYM IN_MODULAR_GROUP] THEN ASM SET_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`x:int^2^2`; `modular_fundamental_domain`]
      ABSOLUTELY_INTEGRABLE_INV_IM_POW_2_FRACTIONAL_LINEAR_IMAGE) THEN
    ASM_REWRITE_TAC[LEBESGUE_MEASURABLE_MODULAR_FUNDAMENTAL_DOMAIN;
                    MODULAR_FUNDAMENTAL_DOMAIN_SUBSET_UPPER_HALFPLANE;
                    MODULAR_FUNDAMENTAL_DOMAIN_FINITE_AREA] THEN
    CONV_TAC INT_REDUCE_CONV THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`h:int^2^2`;
      `IMAGE (fractional_linear x) modular_fundamental_domain`]
     ABSOLUTELY_INTEGRABLE_INV_IM_POW_2_FRACTIONAL_LINEAR_IMAGE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC LEBESGUE_MEASURABLE_FRACTIONAL_LINEAR_IMAGE;
      MATCH_MP_TAC IMAGE_FRACTIONAL_LINEAR_SUBSET_UPPER_HALFPLANE] THEN
    ASM_REWRITE_TAC[LEBESGUE_MEASURABLE_MODULAR_FUNDAMENTAL_DOMAIN;
                    MODULAR_FUNDAMENTAL_DOMAIN_SUBSET_UPPER_HALFPLANE] THEN
    CONV_TAC INT_REDUCE_CONV;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`2`; `G':int^2^2->bool`; `G:int^2^2->bool`; `r:int^2^2->bool`;
    `\x. IMAGE (fractional_linear x) modular_fundamental_domain`;
    `h:int^2^2`] MODULAR_TILING_FRACTIONAL_LINEAR_IMAGE) THEN
  ASM_SIMP_TAC[MODULAR_TILING_REPRESENTATIVES; SUBGROUP_OF_IMP_SUBSET] THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`G:int^2^2->bool`; `2`; `r:int^2^2->bool`;
    `\x. IMAGE (fractional_linear h)
               (IMAGE (fractional_linear x) modular_fundamental_domain)`]
   MODULAR_TILING_AREA) THEN
  ASM_SIMP_TAC[ARITH_EQ; VSUM_CONST] THEN
  MP_TAC MODULAR_FUNDAMENTAL_DOMAIN_AREA_POS THEN
  REWRITE_TAC[GSYM DROP_EQ; DROP_CMUL; GSYM REAL_OF_NUM_MUL] THEN
  SPEC_TAC(`drop(integral modular_fundamental_domain
                   (\z. lift(inv(Im z pow 2))))`,`a:real`) THEN
  GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_EQ] THEN
  UNDISCH_TAC `&0 < a` THEN CONV_TAC REAL_FIELD);;

(* ------------------------------------------------------------------------- *)
(* The Petersson product for a subgroup G of finite index, normalized by     *)
(* the index: the mean over the cosets G x of the Petersson products of      *)
(* f1 | x and f2 | x. For functions that are invariant under G the terms do  *)
(* not depend on the elements x chosen in the cosets, so the sum can be      *)
(* taken over any set of representatives.                                    *)
(* ------------------------------------------------------------------------- *)

let petersson_product_on = new_definition
 `petersson_product_on (G:int^2^2->bool) (k:int)
                       (f1:complex->complex) (f2:complex->complex) =
        inv(Cx(&(CARD(group_cosets modular_group G)))) *
        vsum (group_cosets modular_group G)
             (\s. petersson_product k
                    (modular_slash k (@x. x IN s) f1)
                    (modular_slash k (@x. x IN s) f2))`;;

let PETERSSON_PRODUCT_SLASH_RIGHT_COSET = prove
 (`!k G f1 f2 x y.
        G SUBSET group_carrier modular_group /\
        (!g z. g IN G /\ z IN upper_halfplane
               ==> modular_slash k g f1 z = f1 z) /\
        (!g z. g IN G /\ z IN upper_halfplane
               ==> modular_slash k g f2 z = f2 z) /\
        x IN group_carrier modular_group /\
        y IN right_coset modular_group G x
        ==> petersson_product k (modular_slash k y f1)
                                (modular_slash k y f2) =
            petersson_product k (modular_slash k x f1)
                                (modular_slash k x f2)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC PETERSSON_PRODUCT_EQ THEN
  CONJ_TAC THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC MODULAR_SLASH_RIGHT_COSET THEN
  EXISTS_TAC `G:int^2^2->bool` THEN ASM_REWRITE_TAC[]);;

let PETERSSON_PRODUCT_ON_REPRESENTATIVES = prove
 (`!G k r f1 f2.
        G subgroup_of modular_group /\
        FINITE r /\ r SUBSET group_carrier modular_group /\
        (!g. g IN group_carrier modular_group
             ==> ?!x. x IN r /\ g IN right_coset modular_group G x) /\
        (!g z. g IN G /\ z IN upper_halfplane
               ==> modular_slash k g f1 z = f1 z) /\
        (!g z. g IN G /\ z IN upper_halfplane
               ==> modular_slash k g f2 z = f2 z)
        ==> petersson_product_on G k f1 f2 =
            inv(Cx(&(CARD r))) *
            vsum r (\x. petersson_product k (modular_slash k x f1)
                                            (modular_slash k x f2))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[petersson_product_on] THEN
  MP_TAC(ISPECL [`modular_group`; `G:int^2^2->bool`; `r:int^2^2->bool`]
    RIGHT_COSET_REPRESENTATIVES_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (SUBST1_TAC o SYM) (LABEL_TAC "inj")) THEN
  MP_TAC(ISPECL [`right_coset modular_group (G:int^2^2->bool)`;
                 `r:int^2^2->bool`] CARD_IMAGE_INJ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) VSUM_IMAGE o lhand o snd) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REMOVE_THEN "inj" (K ALL_TAC) THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `x:int^2^2` THEN DISCH_TAC THEN
  REWRITE_TAC[o_THM] THEN
  MATCH_MP_TAC PETERSSON_PRODUCT_SLASH_RIGHT_COSET THEN
  EXISTS_TAC `G:int^2^2->bool` THEN
  ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET] THEN
  SUBGOAL_THEN `x IN group_carrier modular_group` ASSUME_TAC THENL
   [ASM SET_TAC[]; ASM_REWRITE_TAC[]] THEN
  CONV_TAC SELECT_CONV THEN EXISTS_TAC `x:int^2^2` THEN
  ASM_SIMP_TAC[IN_RIGHT_COSET_SELF]);;

let PETERSSON_PRODUCT_ON_LEVEL_ONE = prove
 (`!k f1 f2.
        (!g z. g IN group_carrier modular_group /\ z IN upper_halfplane
               ==> modular_slash k g f1 z = f1 z) /\
        (!g z. g IN group_carrier modular_group /\ z IN upper_halfplane
               ==> modular_slash k g f2 z = f2 z)
        ==> petersson_product_on (group_carrier modular_group) k f1 f2 =
            petersson_product k f1 f2`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`group_carrier modular_group`; `k:int`; `{group_id modular_group}`;
    `f1:complex->complex`; `f2:complex->complex`]
   PETERSSON_PRODUCT_ON_REPRESENTATIVES) THEN
  ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF; FINITE_SING; SING_SUBSET; GROUP_ID;
                  CARD_SING; VSUM_SING; COMPLEX_INV_1; COMPLEX_MUL_LID] THEN
  REWRITE_TAC[MODULAR_GROUP_ID; MODULAR_SLASH_ID] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[GSYM MODULAR_GROUP_ID; IN_SING] THEN
  SIMP_TAC[EXISTS_UNIQUE_THM; RIGHT_COSET_CARRIER; GROUP_ID] THEN
  MESON_TAC[RIGHT_COSET_CARRIER; GROUP_ID]);;

let PETERSSON_PRODUCT_ON_EQ = prove
 (`!G k f1 f1' f2 f2'.
        G subgroup_of modular_group /\
        (!z. z IN upper_halfplane ==> f1' z = f1 z) /\
        (!z. z IN upper_halfplane ==> f2' z = f2 z)
        ==> petersson_product_on G k f1' f2' =
            petersson_product_on G k f1 f2`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[petersson_product_on] THEN
  AP_TERM_TAC THEN MATCH_MP_TAC VSUM_EQ THEN
  X_GEN_TAC `s:int^2^2->bool` THEN REWRITE_TAC[IN_GROUP_COSETS] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:int^2^2`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC PETERSSON_PRODUCT_EQ THEN
  CONJ_TAC THEN REPEAT STRIP_TAC THEN MATCH_MP_TAC MODULAR_SLASH_EQ THEN
  ASM_SIMP_TAC[RIGHT_COSET_REPRESENTATIVE]);;

let PETERSSON_PRODUCT_ON_LZERO = prove
 (`!G k f. petersson_product_on G k (\z. Cx(&0)) f = Cx(&0)`,
  REWRITE_TAC[petersson_product_on; MODULAR_SLASH_0;
              PETERSSON_PRODUCT_LZERO] THEN
  REWRITE_TAC[GSYM COMPLEX_VEC_0; VSUM_0] THEN
  REWRITE_TAC[COMPLEX_VEC_0; COMPLEX_MUL_RZERO]);;

let PETERSSON_PRODUCT_ON_RZERO = prove
 (`!G k f. petersson_product_on G k f (\z. Cx(&0)) = Cx(&0)`,
  REWRITE_TAC[petersson_product_on; MODULAR_SLASH_0;
              PETERSSON_PRODUCT_RZERO] THEN
  REWRITE_TAC[GSYM COMPLEX_VEC_0; VSUM_0] THEN
  REWRITE_TAC[COMPLEX_VEC_0; COMPLEX_MUL_RZERO]);;

(* ------------------------------------------------------------------------- *)
(* The product is Hermitian, linear in the first argument and conjugate      *)
(* linear in the second, for forms of weight k for G of which one is a cusp  *)
(* form (the others are then only modular forms).                            *)
(* ------------------------------------------------------------------------- *)

let PETERSSON_PRODUCT_ON_CNJ = prove
 (`!G k f g.
        G subgroup_of modular_group /\
        FINITE(group_cosets modular_group G) /\
        f IN modular_forms k G /\ g IN modular_forms k G /\
        (f IN cusp_forms k G \/ g IN cusp_forms k G)
        ==> petersson_product_on G k g f =
            cnj(petersson_product_on G k f g)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[petersson_product_on; CNJ_MUL; CNJ_INV; CNJ_CX] THEN
  AP_TERM_TAC THEN ASM_SIMP_TAC[CNJ_VSUM] THEN MATCH_MP_TAC VSUM_EQ THEN
  X_GEN_TAC `s:int^2^2->bool` THEN REWRITE_TAC[IN_GROUP_COSETS] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:int^2^2`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC PETERSSON_PRODUCT_CNJ_GEN THEN
  MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE THEN
  MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_PETERSSON_PRODUCT_SLASH_GEN THEN
  EXISTS_TAC `G:int^2^2->bool` THEN
  ASM_SIMP_TAC[RIGHT_COSET_REPRESENTATIVE]);;

let PETERSSON_PRODUCT_ON_LADD = prove
 (`!G k f1 f2 g.
        G subgroup_of modular_group /\
        FINITE(group_cosets modular_group G) /\
        f1 IN modular_forms k G /\ f2 IN modular_forms k G /\
        g IN modular_forms k G /\
        (f1 IN cusp_forms k G /\ f2 IN cusp_forms k G \/
         g IN cusp_forms k G)
        ==> petersson_product_on G k (\z. f1 z + f2 z) g =
            petersson_product_on G k f1 g + petersson_product_on G k f2 g`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[petersson_product_on; MODULAR_SLASH_ADD;
              GSYM COMPLEX_ADD_LDISTRIB] THEN
  AP_TERM_TAC THEN ASM_SIMP_TAC[GSYM VSUM_ADD] THEN MATCH_MP_TAC VSUM_EQ THEN
  X_GEN_TAC `s:int^2^2->bool` THEN REWRITE_TAC[IN_GROUP_COSETS] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:int^2^2`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC PETERSSON_PRODUCT_LADD_GEN THEN
  CONJ_TAC THEN MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE THEN
  MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_PETERSSON_PRODUCT_SLASH_GEN THEN
  EXISTS_TAC `G:int^2^2->bool` THEN
  ASM_SIMP_TAC[RIGHT_COSET_REPRESENTATIVE] THEN ASM_MESON_TAC[]);;

let PETERSSON_PRODUCT_ON_LMUL = prove
 (`!G k c f g.
        G subgroup_of modular_group /\
        FINITE(group_cosets modular_group G) /\
        f IN modular_forms k G /\ g IN modular_forms k G /\
        (f IN cusp_forms k G \/ g IN cusp_forms k G)
        ==> petersson_product_on G k (\z. c * f z) g =
            c * petersson_product_on G k f g`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[petersson_product_on; MODULAR_SLASH_CMUL] THEN
  GEN_REWRITE_TAC RAND_CONV [COMPLEX_RING `c * i * v:complex = i * c * v`] THEN
  AP_TERM_TAC THEN ASM_SIMP_TAC[GSYM VSUM_COMPLEX_LMUL] THEN
  MATCH_MP_TAC VSUM_EQ THEN
  X_GEN_TAC `s:int^2^2->bool` THEN REWRITE_TAC[IN_GROUP_COSETS] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:int^2^2`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC PETERSSON_PRODUCT_LMUL_GEN THEN
  MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE THEN
  MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_PETERSSON_PRODUCT_SLASH_GEN THEN
  EXISTS_TAC `G:int^2^2->bool` THEN
  ASM_SIMP_TAC[RIGHT_COSET_REPRESENTATIVE]);;

let PETERSSON_PRODUCT_ON_LNEG = prove
 (`!G k f g.
        G subgroup_of modular_group /\
        FINITE(group_cosets modular_group G) /\
        f IN modular_forms k G /\ g IN modular_forms k G /\
        (f IN cusp_forms k G \/ g IN cusp_forms k G)
        ==> petersson_product_on G k (\z. --(f z)) g =
            --(petersson_product_on G k f g)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL
   [`G:int^2^2->bool`; `k:int`; `--Cx(&1)`; `f:complex->complex`;
    `g:complex->complex`] PETERSSON_PRODUCT_ON_LMUL) THEN
  ASM_REWRITE_TAC[COMPLEX_MUL_LNEG; COMPLEX_MUL_LID]);;

let PETERSSON_PRODUCT_ON_LSUB = prove
 (`!G k f1 f2 g.
        G subgroup_of modular_group /\
        FINITE(group_cosets modular_group G) /\
        f1 IN modular_forms k G /\ f2 IN modular_forms k G /\
        g IN modular_forms k G /\
        (f1 IN cusp_forms k G /\ f2 IN cusp_forms k G \/
         g IN cusp_forms k G)
        ==> petersson_product_on G k (\z. f1 z - f2 z) g =
            petersson_product_on G k f1 g - petersson_product_on G k f2 g`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[complex_sub] THEN
  MP_TAC(SPECL
   [`G:int^2^2->bool`; `k:int`; `f1:complex->complex`;
    `\z. --((f2:complex->complex) z)`; `g:complex->complex`]
   PETERSSON_PRODUCT_ON_LADD) THEN
  MP_TAC(SPECL
   [`G:int^2^2->bool`; `k:int`; `f2:complex->complex`;
    `g:complex->complex`] PETERSSON_PRODUCT_ON_LNEG) THEN
  ASM_SIMP_TAC[MODULAR_FORMS_NEG] THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_MESON_TAC[CUSP_FORMS_NEG]);;

let PETERSSON_PRODUCT_ON_LVSUM = prove
 (`!G k (f:A->complex->complex) g t.
        G subgroup_of modular_group /\
        FINITE(group_cosets modular_group G) /\
        FINITE t /\
        (!i. i IN t ==> f i IN modular_forms k G) /\
        g IN modular_forms k G /\
        ((!i. i IN t ==> f i IN cusp_forms k G) \/ g IN cusp_forms k G)
        ==> petersson_product_on G k (\z. vsum t (\i. f i z)) g =
            vsum t (\i. petersson_product_on G k (f i) g)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[petersson_product_on] THEN
  ASM_SIMP_TAC[MODULAR_SLASH_VSUM; VSUM_COMPLEX_LMUL] THEN AP_TERM_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) VSUM_SWAP o rand o snd) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC VSUM_EQ THEN
  X_GEN_TAC `s:int^2^2->bool` THEN REWRITE_TAC[IN_GROUP_COSETS] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:int^2^2`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`k:int`;
    `\i. modular_slash k (@y. y IN right_coset modular_group G x)
                         ((f:A->complex->complex) i)`;
    `modular_slash k (@y. y IN right_coset modular_group G x) g`;
    `t:A->bool`] PETERSSON_PRODUCT_LVSUM_GEN) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `i:A` THEN DISCH_TAC THEN
  MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE THEN
  MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_PETERSSON_PRODUCT_SLASH_GEN THEN
  EXISTS_TAC `G:int^2^2->bool` THEN
  ASM_SIMP_TAC[RIGHT_COSET_REPRESENTATIVE] THEN ASM_MESON_TAC[]);;

let PETERSSON_PRODUCT_ON_RADD = prove
 (`!G k f g1 g2.
        G subgroup_of modular_group /\
        FINITE(group_cosets modular_group G) /\
        f IN modular_forms k G /\ g1 IN modular_forms k G /\
        g2 IN modular_forms k G /\
        (f IN cusp_forms k G \/
         g1 IN cusp_forms k G /\ g2 IN cusp_forms k G)
        ==> petersson_product_on G k f (\z. g1 z + g2 z) =
            petersson_product_on G k f g1 + petersson_product_on G k f g2`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `petersson_product_on G k f (\z. g1 z + g2 z) =
    cnj(petersson_product_on G k (\z. g1 z + g2 z) f) /\
    petersson_product_on G k f g1 = cnj(petersson_product_on G k g1 f) /\
    petersson_product_on G k f g2 = cnj(petersson_product_on G k g2 f)`
  (REPEAT_TCL CONJUNCTS_THEN SUBST1_TAC) THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC PETERSSON_PRODUCT_ON_CNJ THEN
    ASM_SIMP_TAC[MODULAR_FORMS_ADD] THEN ASM_SMT_TAC[CUSP_FORMS_ADD];
    REWRITE_TAC[GSYM CNJ_ADD] THEN AP_TERM_TAC THEN
    MATCH_MP_TAC PETERSSON_PRODUCT_ON_LADD THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[]]);;

let PETERSSON_PRODUCT_ON_RMUL = prove
 (`!G k c f g.
        G subgroup_of modular_group /\
        FINITE(group_cosets modular_group G) /\
        f IN modular_forms k G /\ g IN modular_forms k G /\
        (f IN cusp_forms k G \/ g IN cusp_forms k G)
        ==> petersson_product_on G k f (\z. c * g z) =
            cnj c * petersson_product_on G k f g`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `petersson_product_on G k f (\z. c * g z) =
    cnj(petersson_product_on G k (\z. c * g z) f) /\
    petersson_product_on G k f g = cnj(petersson_product_on G k g f)`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [CONJ_TAC THEN MATCH_MP_TAC PETERSSON_PRODUCT_ON_CNJ THEN
    ASM_SIMP_TAC[MODULAR_FORMS_CMUL] THEN ASM_MESON_TAC[CUSP_FORMS_CMUL];
    REWRITE_TAC[GSYM CNJ_MUL] THEN AP_TERM_TAC THEN
    MATCH_MP_TAC PETERSSON_PRODUCT_ON_LMUL THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[]]);;

let PETERSSON_PRODUCT_ON_RNEG = prove
 (`!G k f g.
        G subgroup_of modular_group /\
        FINITE(group_cosets modular_group G) /\
        f IN modular_forms k G /\ g IN modular_forms k G /\
        (f IN cusp_forms k G \/ g IN cusp_forms k G)
        ==> petersson_product_on G k f (\z. --(g z)) =
            --(petersson_product_on G k f g)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL
   [`G:int^2^2->bool`; `k:int`; `--Cx(&1)`; `f:complex->complex`;
    `g:complex->complex`] PETERSSON_PRODUCT_ON_RMUL) THEN
  ASM_REWRITE_TAC[CNJ_NEG; CNJ_CX; COMPLEX_MUL_LNEG; COMPLEX_MUL_LID]);;

let PETERSSON_PRODUCT_ON_RSUB = prove
 (`!G k f g1 g2.
        G subgroup_of modular_group /\
        FINITE(group_cosets modular_group G) /\
        f IN modular_forms k G /\ g1 IN modular_forms k G /\
        g2 IN modular_forms k G /\
        (f IN cusp_forms k G \/
         g1 IN cusp_forms k G /\ g2 IN cusp_forms k G)
        ==> petersson_product_on G k f (\z. g1 z - g2 z) =
            petersson_product_on G k f g1 - petersson_product_on G k f g2`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[complex_sub] THEN
  MP_TAC(SPECL
   [`G:int^2^2->bool`; `k:int`; `f:complex->complex`;
    `g1:complex->complex`; `\z. --((g2:complex->complex) z)`]
   PETERSSON_PRODUCT_ON_RADD) THEN
  MP_TAC(SPECL
   [`G:int^2^2->bool`; `k:int`; `f:complex->complex`;
    `g2:complex->complex`] PETERSSON_PRODUCT_ON_RNEG) THEN
  ASM_SIMP_TAC[MODULAR_FORMS_NEG] THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_MESON_TAC[CUSP_FORMS_NEG]);;

let PETERSSON_PRODUCT_ON_RVSUM = prove
 (`!G k f (g:A->complex->complex) t.
        G subgroup_of modular_group /\
        FINITE(group_cosets modular_group G) /\
        FINITE t /\
        f IN modular_forms k G /\
        (!i. i IN t ==> g i IN modular_forms k G) /\
        (f IN cusp_forms k G \/ (!i. i IN t ==> g i IN cusp_forms k G))
        ==> petersson_product_on G k f (\z. vsum t (\i. g i z)) =
            vsum t (\i. petersson_product_on G k f (g i))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  TRANS_TAC EQ_TRANS
   `cnj(petersson_product_on G k
         (\z. vsum t (\i. (g:A->complex->complex) i z)) f)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC PETERSSON_PRODUCT_ON_CNJ THEN
    ASM_SIMP_TAC[MODULAR_FORMS_VSUM] THEN ASM_SMT_TAC[CUSP_FORMS_VSUM];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`G:int^2^2->bool`; `k:int`; `g:A->complex->complex`;
    `f:complex->complex`; `t:A->bool`] PETERSSON_PRODUCT_ON_LVSUM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[CNJ_VSUM] THEN MATCH_MP_TAC VSUM_EQ THEN
  X_GEN_TAC `i:A` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC PETERSSON_PRODUCT_ON_CNJ THEN
  ASM_SIMP_TAC[] THEN ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The product is positive definite on cusp forms, which gives the           *)
(* Cauchy-Schwarz inequality.                                                *)
(* ------------------------------------------------------------------------- *)

let PETERSSON_PRODUCT_ON_POS_LE = prove
 (`!G k f. G subgroup_of modular_group /\
           FINITE(group_cosets modular_group G) /\
           f IN cusp_forms k G
           ==> real(petersson_product_on G k f f) /\
               &0 <= Re(petersson_product_on G k f f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CUSP_FORMS_IMP_MODULAR_FORMS) THEN
  CONJ_TAC THENL
   [REWRITE_TAC[REAL_CNJ] THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC PETERSSON_PRODUCT_ON_CNJ THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[petersson_product_on; GSYM CX_INV; RE_MUL_CX] THEN
  MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_LE_INV_EQ; REAL_POS] THEN
  ASM_SIMP_TAC[RE_VSUM] THEN MATCH_MP_TAC SUM_POS_LE THEN
  ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `s:int^2^2->bool` THEN REWRITE_TAC[IN_GROUP_COSETS] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:int^2^2`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  MP_TAC(ISPECL
   [`k:int`;
    `modular_slash k (@y. y IN right_coset modular_group G x) f`]
   PETERSSON_PRODUCT_POS_LE_GEN) THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE THEN
  MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_PETERSSON_PRODUCT_SLASH_GEN THEN
  EXISTS_TAC `G:int^2^2->bool` THEN
  ASM_SIMP_TAC[RIGHT_COSET_REPRESENTATIVE]);;

let PETERSSON_PRODUCT_ON_EQ_0 = prove
 (`!G k f. G subgroup_of modular_group /\
           FINITE(group_cosets modular_group G) /\
           f IN cusp_forms k G
           ==> (petersson_product_on G k f f = Cx(&0) <=>
                !z. z IN upper_halfplane ==> f z = Cx(&0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CUSP_FORMS_IMP_MODULAR_FORMS) THEN
  EQ_TAC THEN DISCH_TAC THENL
   [ALL_TAC;
    MP_TAC(ISPECL
     [`G:int^2^2->bool`; `k:int`; `\z:complex. Cx(&0)`;
      `f:complex->complex`; `\z:complex. Cx(&0)`; `f:complex->complex`]
     PETERSSON_PRODUCT_ON_EQ) THEN
    ASM_SIMP_TAC[PETERSSON_PRODUCT_ON_LZERO]] THEN
  SUBGOAL_THEN
   `!s. s IN group_cosets modular_group G
        ==> (@x. x IN s) IN group_carrier modular_group /\
            real(petersson_product k (modular_slash k (@x. x IN s) f)
                                     (modular_slash k (@x. x IN s) f)) /\
            &0 <= Re(petersson_product k (modular_slash k (@x. x IN s) f)
                                         (modular_slash k (@x. x IN s) f))`
  ASSUME_TAC THENL
   [X_GEN_TAC `s:int^2^2->bool` THEN REWRITE_TAC[IN_GROUP_COSETS] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:int^2^2`
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    ASM_SIMP_TAC[RIGHT_COSET_REPRESENTATIVE] THEN
    MATCH_MP_TAC PETERSSON_PRODUCT_POS_LE_GEN THEN
    MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE THEN
    MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_PETERSSON_PRODUCT_SLASH_GEN THEN
    EXISTS_TAC `G:int^2^2->bool` THEN
    ASM_SIMP_TAC[RIGHT_COSET_REPRESENTATIVE];
    ALL_TAC] THEN
  SUBGOAL_THEN `?s:int^2^2->bool. s IN group_cosets modular_group G`
  (X_CHOOSE_TAC `s0:int^2^2->bool`) THENL
   [REWRITE_TAC[IN_GROUP_COSETS] THEN MESON_TAC[GROUP_ID]; ALL_TAC] THEN
  SUBGOAL_THEN
   `petersson_product k (modular_slash k (@x. x IN s0) f)
                        (modular_slash k (@x. x IN s0) f) = Cx(&0)`
  MP_TAC THENL
   [UNDISCH_TAC `petersson_product_on G k f f = Cx(&0)` THEN
    REWRITE_TAC[petersson_product_on; COMPLEX_ENTIRE; COMPLEX_INV_EQ_0;
                CX_INJ; REAL_OF_NUM_EQ] THEN
    ASM_SIMP_TAC[CARD_EQ_0] THEN
    STRIP_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`\s. Re(petersson_product k (modular_slash k (@x. x IN s) f)
                                  (modular_slash k (@x. x IN s) f))`;
      `group_cosets modular_group G`] SUM_POS_EQ_0) THEN
    ASM_SIMP_TAC[] THEN ANTS_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o AP_TERM `Re` o check (is_eq o concl)) THEN
      ASM_SIMP_TAC[RE_VSUM; RE_CX];
      DISCH_THEN(MP_TAC o SPEC `s0:int^2^2->bool`) THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `s0:int^2^2->bool` o
        check (is_forall o concl)) THEN
      ASM_REWRITE_TAC[] THEN
      SIMP_TAC[real; COMPLEX_EQ; RE_CX; IM_CX]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `s0:int^2^2->bool` o
    check (is_forall o concl)) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `x0:int^2^2 = @x. x IN s0` THEN STRIP_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) PETERSSON_PRODUCT_EQ_0_GEN o
    lhand o snd) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC HOLOMORPHIC_ON_MODULAR_SLASH THEN CONJ_TAC THENL
       [UNDISCH_TAC `x0 IN group_carrier modular_group` THEN
        SIMP_TAC[IN_MODULAR_GROUP; INT_LT_01];
        ASM_SMT_TAC[IN_MODULAR_FORMS]];
      MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE THEN
      MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_PETERSSON_PRODUCT_SLASH_GEN THEN
      EXISTS_TAC `G:int^2^2->bool` THEN ASM_REWRITE_TAC[]];
    DISCH_THEN SUBST1_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC MODULAR_SLASH_EQ_0 THEN
    MAP_EVERY EXISTS_TAC [`k:int`; `x0:int^2^2`] THEN ASM_REWRITE_TAC[]]);;

let PETERSSON_PRODUCT_ON_POS_LT = prove
 (`!G k f. G subgroup_of modular_group /\
           FINITE(group_cosets modular_group G) /\
           f IN cusp_forms k G
           ==> (&0 < Re(petersson_product_on G k f f) <=>
                ~(!z. z IN upper_halfplane ==> f z = Cx(&0)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(SUBST1_TAC o SYM o MATCH_MP PETERSSON_PRODUCT_ON_EQ_0) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP PETERSSON_PRODUCT_ON_POS_LE) THEN
  REWRITE_TAC[REAL; COMPLEX_EQ; RE_CX; IM_CX] THEN REAL_ARITH_TAC);;

let PETERSSON_PRODUCT_ON_NONDEGENERATE = prove
 (`!G k f. G subgroup_of modular_group /\
           FINITE(group_cosets modular_group G) /\
           f IN cusp_forms k G
           ==> ((!g. g IN cusp_forms k G
                     ==> petersson_product_on G k f g = Cx(&0)) <=>
                !z. z IN upper_halfplane ==> f z = Cx(&0))`,
  REPEAT STRIP_TAC THEN EQ_TAC THEN DISCH_TAC THENL
   [MP_TAC(SPECL [`G:int^2^2->bool`; `k:int`; `f:complex->complex`]
      PETERSSON_PRODUCT_ON_EQ_0) THEN
    ASM_SIMP_TAC[];
    X_GEN_TAC `g:complex->complex` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`G:int^2^2->bool`; `k:int`; `\z:complex. Cx(&0)`;
      `f:complex->complex`; `g:complex->complex`; `g:complex->complex`]
     PETERSSON_PRODUCT_ON_EQ) THEN
    ASM_SIMP_TAC[PETERSSON_PRODUCT_ON_LZERO]]);;

let PETERSSON_PRODUCT_ON_CAUCHY_SCHWARZ = prove
 (`!G k f g.
        G subgroup_of modular_group /\
        FINITE(group_cosets modular_group G) /\
        f IN cusp_forms k G /\ g IN cusp_forms k G
        ==> norm(petersson_product_on G k f g) pow 2 <=
            Re(petersson_product_on G k f f) *
            Re(petersson_product_on G k g g)`,
  REPEAT STRIP_TAC THEN
  MAP_EVERY ABBREV_TAC
   [`a = Re(petersson_product_on G k f f)`;
    `b = Re(petersson_product_on G k g g)`;
    `c = petersson_product_on G k f g`] THEN
  SUBGOAL_THEN
   `f IN modular_forms k G /\ g IN modular_forms k G`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[CUSP_FORMS_IMP_MODULAR_FORMS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `petersson_product_on G k f f = Cx a /\
    petersson_product_on G k g g = Cx b /\ &0 <= a /\ &0 <= b`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`G:int^2^2->bool`; `k:int`; `f:complex->complex`]
      PETERSSON_PRODUCT_ON_POS_LE) THEN
    MP_TAC(SPECL [`G:int^2^2->bool`; `k:int`; `g:complex->complex`]
      PETERSSON_PRODUCT_ON_POS_LE) THEN
    ASM_REWRITE_TAC[REAL] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `petersson_product_on G k g f = cnj c` ASSUME_TAC THENL
   [EXPAND_TAC "c" THEN MATCH_MP_TAC PETERSSON_PRODUCT_ON_CNJ THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `b = &0` THENL
   [MP_TAC(SPECL [`G:int^2^2->bool`; `k:int`; `g:complex->complex`]
      PETERSSON_PRODUCT_ON_EQ_0) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `c = Cx(&0)` SUBST1_TAC THENL
     [EXPAND_TAC "c" THEN
      MP_TAC(ISPECL
       [`G:int^2^2->bool`; `k:int`; `f:complex->complex`;
        `f:complex->complex`; `\z:complex. Cx(&0)`; `g:complex->complex`]
       PETERSSON_PRODUCT_ON_EQ) THEN
      ASM_SIMP_TAC[PETERSSON_PRODUCT_ON_RZERO];
      REWRITE_TAC[COMPLEX_NORM_0; REAL_MUL_RZERO] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  ABBREV_TAC `h = \z. Cx b * (f:complex->complex) z - c * g z` THEN
  SUBGOAL_THEN `h IN cusp_forms k G` ASSUME_TAC THENL
   [EXPAND_TAC "h" THEN MATCH_MP_TAC CUSP_FORMS_SUB THEN
    ASM_SIMP_TAC[CUSP_FORMS_CMUL];
    ALL_TAC] THEN
  MP_TAC(SPECL [`G:int^2^2->bool`; `k:int`; `h:complex->complex`]
    PETERSSON_PRODUCT_ON_POS_LE) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `petersson_product_on G k h h =
    Cx(b * (a * b - norm(c:complex) pow 2))`
  SUBST1_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[RE_CX; REAL_CX] THEN DISCH_TAC THEN
    MP_TAC(SPECL [`b:real`; `a * b - norm(c:complex) pow 2`]
      (CONJUNCT1 REAL_LE_MUL_EQ)) THEN
    ASM_REAL_ARITH_TAC] THEN
  SUBGOAL_THEN
   `(\z. Cx b * (f:complex->complex) z) IN cusp_forms k G /\
    (\z. c * (g:complex->complex) z) IN cusp_forms k G`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[CUSP_FORMS_CMUL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `petersson_product_on G k h h =
    (Cx b * (cnj(Cx b) * Cx a - cnj c * c) -
     c * (cnj(Cx b) * cnj c - cnj c * Cx b))`
  SUBST1_TAC THENL
   [EXPAND_TAC "h" THEN
    ASM_SIMP_TAC[PETERSSON_PRODUCT_ON_LSUB; PETERSSON_PRODUCT_ON_RSUB;
                 PETERSSON_PRODUCT_ON_LMUL; PETERSSON_PRODUCT_ON_RMUL;
                 CUSP_FORMS_IMP_MODULAR_FORMS; CUSP_FORMS_SUB];
    REWRITE_TAC[CNJ_CX; CX_MUL; CX_SUB; CX_POW; COMPLEX_POW_2;
                GSYM COMPLEX_MUL_CNJ] THEN
    CONV_TAC COMPLEX_RING]);;

(* ------------------------------------------------------------------------- *)
(* Independence of the group. For subgroups G' SUBSET G, with s a set of     *)
(* representatives of the cosets G' y in G and r one of the cosets G x, the  *)
(* products y x represent the cosets of G'. So the product for G' of two     *)
(* functions that are invariant under G is their product for G, and the      *)
(* product for G' of f1 with a form f2 for G is the product for G of the     *)
(* trace of f1 with f2, divided by the index of G' in G.                     *)
(* ------------------------------------------------------------------------- *)

let PETERSSON_PRODUCT_ON_REPRESENTATIVES_MUL = prove
 (`!G G' k s r f1 f2.
        G subgroup_of modular_group /\ G' subgroup_of modular_group /\
        G' SUBSET G /\
        FINITE s /\ s SUBSET G /\
        (!g. g IN G
             ==> ?!y. y IN s /\ g IN right_coset modular_group G' y) /\
        FINITE r /\ r SUBSET group_carrier modular_group /\
        (!g. g IN group_carrier modular_group
             ==> ?!x. x IN r /\ g IN right_coset modular_group G x) /\
        (!g z. g IN G' /\ z IN upper_halfplane
               ==> modular_slash k g f1 z = f1 z) /\
        (!g z. g IN G' /\ z IN upper_halfplane
               ==> modular_slash k g f2 z = f2 z)
        ==> petersson_product_on G' k f1 f2 =
            inv(Cx(&(CARD s * CARD r))) *
            vsum r (\x. vsum s
              (\y. petersson_product k
                     (modular_slash k (group_mul modular_group y x) f1)
                     (modular_slash k (group_mul modular_group y x) f2)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `FINITE((s:int^2^2->bool) CROSS (r:int^2^2->bool))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[FINITE_CROSS]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`modular_group`; `G:int^2^2->bool`; `G':int^2^2->bool`;
    `s:int^2^2->bool`; `r:int^2^2->bool`]
   RIGHT_COSET_REPRESENTATIVES_MUL) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `t = {group_mul modular_group y x | y IN s /\ x IN r}` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (LABEL_TAC "inj"))) THEN
  SUBGOAL_THEN
   `t = IMAGE (\p. group_mul modular_group (FST p) (SND p))
              ((s:int^2^2->bool) CROSS (r:int^2^2->bool))`
  (LABEL_TAC "img") THENL
   [EXPAND_TAC "t" THEN
    REWRITE_TAC[EXTENSION; IN_IMAGE; EXISTS_PAIR_THM; IN_CROSS;
                IN_ELIM_THM] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p q. p IN (s:int^2^2->bool) CROSS (r:int^2^2->bool) /\
          q IN s CROSS r /\
          group_mul modular_group (FST p) (SND p) =
          group_mul modular_group (FST q) (SND q)
          ==> p = q`
  (LABEL_TAC "inj2") THENL
   [REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; PAIR_EQ] THEN
    REMOVE_THEN "inj" MP_TAC THEN MESON_TAC[];
    REMOVE_THEN "inj" (K ALL_TAC)] THEN
  SUBGOAL_THEN
   `FINITE(t:int^2^2->bool) /\ CARD t = CARD(s:int^2^2->bool) * CARD r /\
    !f:int^2^2->complex.
        vsum t f =
        vsum s (\y. vsum r (\x. f(group_mul modular_group y x)))`
  STRIP_ASSUME_TAC THENL
   [REMOVE_THEN "img" SUBST1_TAC THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_IMAGE THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL
       [`\p. group_mul modular_group (FST p) (SND p)`;
        `(s:int^2^2->bool) CROSS (r:int^2^2->bool)`] CARD_IMAGE_INJ) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      MATCH_MP_TAC CARD_CROSS THEN ASM_REWRITE_TAC[];
      GEN_TAC THEN
      MP_TAC(ISPECL
       [`\p. group_mul modular_group (FST p) (SND p)`;
        `f:int^2^2->complex`;
        `(s:int^2^2->bool) CROSS (r:int^2^2->bool)`] VSUM_IMAGE) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      MP_TAC(ISPECL
       [`s:int^2^2->bool`; `r:int^2^2->bool`;
        `(f:int^2^2->complex) o
         (\p. group_mul modular_group (FST p) (SND p))`] VSUM_CROSS) THEN
      ASM_REWRITE_TAC[o_THM]];
    REMOVE_THEN "inj2" (K ALL_TAC) THEN REMOVE_THEN "img" (K ALL_TAC)] THEN
  MP_TAC(ISPECL
   [`G':int^2^2->bool`; `k:int`; `t:int^2^2->bool`;
    `f1:complex->complex`; `f2:complex->complex`]
   PETERSSON_PRODUCT_ON_REPRESENTATIVES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) VSUM_SWAP o lhand o snd) THEN
  ASM_REWRITE_TAC[]);;

let PETERSSON_PRODUCT_ON_SUBGROUP = prove
 (`!G G' k f1 f2.
        G subgroup_of modular_group /\ G' subgroup_of modular_group /\
        G' SUBSET G /\ FINITE(group_cosets modular_group G') /\
        (!g z. g IN G /\ z IN upper_halfplane
               ==> modular_slash k g f1 z = f1 z) /\
        (!g z. g IN G /\ z IN upper_halfplane
               ==> modular_slash k g f2 z = f2 z)
        ==> petersson_product_on G' k f1 f2 =
            petersson_product_on G k f1 f2`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`subgroup_generated modular_group (G:int^2^2->bool)`;
    `G':int^2^2->bool`] RIGHT_COSET_REPRESENTATIVES_EXIST) THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               SUBGROUP_OF_SUBGROUP_GENERATED_SUBGROUP_EQ;
               RIGHT_COSET_SUBGROUP_GENERATED] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:int^2^2->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `~(s:int^2^2->bool = {})` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPEC `group_id modular_group` o
      check (free_in `s:int^2^2->bool` o concl) o
      check (is_forall o concl)) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[IN_SUBGROUP_ID];
      REWRITE_TAC[EXISTS_UNIQUE_THM] THEN SET_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`modular_group`; `G:int^2^2->bool`]
    RIGHT_COSET_REPRESENTATIVES_EXIST) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:int^2^2->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `FINITE(s:int^2^2->bool) /\ FINITE(r:int^2^2->bool)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`modular_group`; `G:int^2^2->bool`; `G':int^2^2->bool`;
      `s:int^2^2->bool`; `r:int^2^2->bool`]
     RIGHT_COSET_REPRESENTATIVES_MUL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (SUBST1_TAC o SYM o CONJUNCT2))) THEN
    MP_TAC(ISPECL
     [`modular_group`; `G':int^2^2->bool`;
      `{group_mul modular_group y x |
        y IN (s:int^2^2->bool) /\ x IN (r:int^2^2->bool)}`]
     RIGHT_COSET_REPRESENTATIVES_CARD) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!g z. g IN G' /\ z IN upper_halfplane
           ==> modular_slash k g f1 z = f1 z) /\
    (!g z. g IN G' /\ z IN upper_halfplane
           ==> modular_slash k g f2 z = f2 z)`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`G:int^2^2->bool`; `G':int^2^2->bool`; `k:int`; `s:int^2^2->bool`;
    `r:int^2^2->bool`; `f1:complex->complex`; `f2:complex->complex`]
   PETERSSON_PRODUCT_ON_REPRESENTATIVES_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`G:int^2^2->bool`; `k:int`; `r:int^2^2->bool`;
    `f1:complex->complex`; `f2:complex->complex`]
   PETERSSON_PRODUCT_ON_REPRESENTATIVES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `!x y. x IN r /\ y IN s
          ==> petersson_product k
                (modular_slash k (group_mul modular_group y x) f1)
                (modular_slash k (group_mul modular_group y x) f2) =
              petersson_product k (modular_slash k x f1)
                                  (modular_slash k x f2)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC PETERSSON_PRODUCT_SLASH_RIGHT_COSET THEN
    EXISTS_TAC `G:int^2^2->bool` THEN
    ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET] THEN
    SUBGOAL_THEN
     `(!x. x IN r ==> x IN group_carrier modular_group) /\
      (!y:int^2^2. y IN s ==> y IN G)`
    STRIP_ASSUME_TAC THENL
     [ASM_REWRITE_TAC[GSYM SUBSET]; ALL_TAC] THEN
    ASM_SIMP_TAC[RIGHT_COSET_AS_IMAGE; IN_IMAGE] THEN
    EXISTS_TAC `y:int^2^2` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `vsum r (\x. vsum s
      (\y. petersson_product k
             (modular_slash k (group_mul modular_group y x) f1)
             (modular_slash k (group_mul modular_group y x) f2))) =
    Cx(&(CARD(s:int^2^2->bool))) *
    vsum r (\x. petersson_product k (modular_slash k x f1)
                                    (modular_slash k x f2))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[GSYM VSUM_COMPLEX_LMUL] THEN MATCH_MP_TAC VSUM_EQ THEN
    X_GEN_TAC `x:int^2^2` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    TRANS_TAC EQ_TRANS
     `vsum s (\y:int^2^2. petersson_product k (modular_slash k x f1)
                                              (modular_slash k x f2))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC VSUM_EQ THEN ASM_SIMP_TAC[];
      ASM_SIMP_TAC[VSUM_CONST; COMPLEX_CMUL]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(CARD(s:int^2^2->bool) = 0)` MP_TAC THENL
   [ASM_SIMP_TAC[CARD_EQ_0];
    REWRITE_TAC[GSYM REAL_OF_NUM_MUL; CX_MUL; GSYM REAL_OF_NUM_EQ;
                GSYM CX_INJ] THEN
    CONV_TAC COMPLEX_FIELD]);;

let PETERSSON_PRODUCT_ON_TRACE = prove
 (`!G G' k r f1 f2.
        G subgroup_of modular_group /\
        FINITE(group_cosets modular_group G) /\
        G' subgroup_of modular_group /\ G' SUBSET G /\
        FINITE r /\ r SUBSET G /\
        (!g. g IN G
             ==> ?!x. x IN r /\ g IN right_coset modular_group G' x) /\
        f1 IN modular_forms k G' /\ f2 IN modular_forms k G /\
        (f1 IN cusp_forms k G' \/ f2 IN cusp_forms k G)
        ==> petersson_product_on G' k f1 f2 =
            inv(Cx(&(CARD r))) *
            petersson_product_on G k
              (\z. vsum r (\x. modular_slash k x f1 z)) f2`,
  REPEAT GEN_TAC THEN
  REPEAT(DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN DISCH_TAC THEN
  MP_TAC(SPEC `G:int^2^2->bool` MODULAR_COSET_REPRESENTATIVES_EXIST) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `r0:int^2^2->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `(!x. x IN r0 ==> x IN group_carrier modular_group) /\
    (!y:int^2^2. y IN r ==> y IN G) /\
    (!y. y IN G ==> y IN group_carrier modular_group)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[GSYM SUBSET; SUBGROUP_OF_IMP_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(group_cosets modular_group G')` ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`modular_group`; `G:int^2^2->bool`; `G':int^2^2->bool`;
      `r:int^2^2->bool`; `r0:int^2^2->bool`]
     RIGHT_COSET_REPRESENTATIVES_MUL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (ASSUME_TAC o CONJUNCT2))) THEN
    MP_TAC(ISPECL
     [`modular_group`; `G':int^2^2->bool`;
      `{group_mul modular_group y x |
        y IN (r:int^2^2->bool) /\ x IN (r0:int^2^2->bool)}`]
     RIGHT_COSET_REPRESENTATIVES_CARD) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `f2 IN modular_forms k G' /\
    (f1 IN cusp_forms k G' \/ f2 IN cusp_forms k G')`
  (CONJUNCTS_THEN ASSUME_TAC) THENL
   [ASM_SMT_TAC[MODULAR_FORMS_MONO; CUSP_FORMS_MONO; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!g z. g IN G' /\ z IN upper_halfplane
           ==> modular_slash k g f1 z = f1 z) /\
    (!g z. g IN G' /\ z IN upper_halfplane
           ==> modular_slash k g f2 z = f2 z) /\
    (!g z. g IN G /\ z IN upper_halfplane
           ==> modular_slash k g f2 z = f2 z)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_MODULAR_FORMS]; ALL_TAC] THEN
  ABBREV_TAC `tr = \z. vsum r (\x. modular_slash k x f1 z)` THEN
  SUBGOAL_THEN `tr IN modular_forms k G` ASSUME_TAC THENL
   [EXPAND_TAC "tr" THEN MATCH_MP_TAC MODULAR_FORMS_TRACE_GEN THEN
    EXISTS_TAC `G':int^2^2->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`G:int^2^2->bool`; `G':int^2^2->bool`; `k:int`; `r:int^2^2->bool`;
    `r0:int^2^2->bool`; `f1:complex->complex`; `f2:complex->complex`]
   PETERSSON_PRODUCT_ON_REPRESENTATIVES_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`G:int^2^2->bool`; `k:int`; `r0:int^2^2->bool`;
    `tr:complex->complex`; `f2:complex->complex`]
   PETERSSON_PRODUCT_ON_REPRESENTATIVES) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[IN_MODULAR_FORMS]; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_MUL; CX_MUL; COMPLEX_INV_MUL;
              GSYM COMPLEX_MUL_ASSOC] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC VSUM_EQ THEN
  X_GEN_TAC `x:int^2^2` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  EXPAND_TAC "tr" THEN ASM_SIMP_TAC[MODULAR_SLASH_VSUM] THEN
  REWRITE_TAC[ETA_AX] THEN
  SUBGOAL_THEN
   `!y z. y IN r /\ z IN upper_halfplane
          ==> modular_slash k (group_mul modular_group y x) f1 z =
              modular_slash k x (modular_slash k y f1) z /\
              modular_slash k (group_mul modular_group y x) f2 z =
              modular_slash k x f2 z`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THENL
     [MATCH_MP_TAC MODULAR_SLASH_MUL_MODULAR THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC MODULAR_SLASH_RIGHT_COSET THEN
      EXISTS_TAC `G:int^2^2->bool` THEN
      ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET; RIGHT_COSET_AS_IMAGE; IN_IMAGE] THEN
      EXISTS_TAC `y:int^2^2` THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:int`; `\y. modular_slash k x (modular_slash k y f1)`;
    `modular_slash k x f2`; `r:int^2^2->bool`]
   PETERSSON_PRODUCT_LVSUM_GEN) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `y:int^2^2` THEN DISCH_TAC THEN
    MATCH_MP_TAC INTEGRABLE_EQ THEN
    EXISTS_TAC
     `\z. modular_slash k (group_mul modular_group y x) f1 z *
          cnj(modular_slash k (group_mul modular_group y x) f2 z) *
          Cx(Im z zpow (k - &2))` THEN
    CONJ_TAC THENL
     [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      SUBGOAL_THEN `z IN upper_halfplane` ASSUME_TAC THENL
       [ASM_SMT_TAC[MODULAR_FUNDAMENTAL_DOMAIN_SUBSET_UPPER_HALFPLANE;
                      SUBSET];
        ASM_SIMP_TAC[]];
      MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE THEN
      MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_PETERSSON_PRODUCT_SLASH_GEN THEN
      EXISTS_TAC `G':int^2^2->bool` THEN ASM_SIMP_TAC[GROUP_MUL]];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `y:int^2^2` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC PETERSSON_PRODUCT_EQ THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The adjoint of the slash operator. Let h be an integer matrix of          *)
(* positive determinant with h G' = G h, so that the slash by h maps forms   *)
(* for G to forms for G' and the slash by the adjugate h' of h maps forms    *)
(* for G' to forms for G. Then the product for G' of f1 | h with f2 is the   *)
(* product for G of f1 with f2 | h'. Both are means of integrals of          *)
(* f1 cnj(f2 | h') y^k over tilings of multiplicity 2 for G: the images      *)
(* under h of the translates of the fundamental domain by representatives    *)
(* for G', and the translates by representatives for G; and the two          *)
(* subgroups have the same index.                                            *)
(* ------------------------------------------------------------------------- *)

let PETERSSON_PRODUCT_ON_SLASH_ADJOINT = prove
 (`!G G' k a b c d f1 f2.
        G subgroup_of modular_group /\
        FINITE(group_cosets modular_group G) /\
        G' subgroup_of modular_group /\
        FINITE(group_cosets modular_group G') /\
        &0 < a * d - b * c /\
        (!g'. g' IN G'
              ==> ?g. g IN G /\
                      ring_matrix_mul integer_ring (ring_mat2 a b c d) g' =
                      ring_matrix_mul integer_ring g (ring_mat2 a b c d)) /\
        (!g. g IN G
             ==> ?g'. g' IN G' /\
                      ring_matrix_mul integer_ring (ring_mat2 a b c d) g' =
                      ring_matrix_mul integer_ring g (ring_mat2 a b c d)) /\
        f1 IN modular_forms k G /\ f2 IN modular_forms k G' /\
        (f1 IN cusp_forms k G \/ f2 IN cusp_forms k G')
        ==> petersson_product_on G' k
              (modular_slash k (ring_mat2 a b c d) f1) f2 =
            petersson_product_on G k
              f1 (modular_slash k (ring_mat2 d (--b) (--c) a) f2)`,
  let lemma = prove
   (`!a b c d (g:int^2^2) (g':int^2^2).
          ~(a * d - b * c = &0) /\
          ring_matrix_mul integer_ring (ring_mat2 a b c d) g' =
          ring_matrix_mul integer_ring g (ring_mat2 a b c d)
          ==> ring_matrix_mul integer_ring (ring_mat2 d (--b) (--c) a) g =
              ring_matrix_mul integer_ring g' (ring_mat2 d (--b) (--c) a)`,
    REWRITE_TAC[FORALL_RING_MAT2; INTEGER_MATRIX_MUL_MAT2; RING_MAT2_EQ] THEN
    REPEAT GEN_TAC THEN CONV_TAC INT_RING) in
  REPEAT GEN_TAC THEN
  REPEAT(DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `G SUBSET group_carrier modular_group /\
    G' SUBSET group_carrier modular_group /\
    ~(a * d - b * c:int = &0) /\
    &0 < ring_matrix_det integer_ring (ring_mat2 a b c d) /\
    ~(ring_matrix_det integer_ring (ring_mat2 a b c d) = &0) /\
    &0 < ring_matrix_det integer_ring (ring_mat2 d (--b) (--c) a)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET; INTEGER_MATRIX_DET_MAT2] THEN
    ASM_INT_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `F1 = modular_slash k (ring_mat2 a b c d) f1` THEN
  ABBREV_TAC `F2 = modular_slash k (ring_mat2 d (--b) (--c) a) f2` THEN
  SUBGOAL_THEN
   `F1 IN modular_forms k G' /\ F2 IN modular_forms k G /\
    (F1 IN cusp_forms k G' \/ f2 IN cusp_forms k G') /\
    (f1 IN cusp_forms k G \/ F2 IN cusp_forms k G)`
  (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THENL
   [SUBGOAL_THEN
     `!g. g IN G
          ==> ?g'. g' IN G' /\
                   ring_matrix_mul integer_ring
                     (ring_mat2 d (--b) (--c) a) g =
                   ring_matrix_mul integer_ring g'
                     (ring_mat2 d (--b) (--c) a)`
    ASSUME_TAC THENL [ASM_MESON_TAC[lemma]; ALL_TAC] THEN
    MAP_EVERY EXPAND_TAC ["F1"; "F2"] THEN
    FIRST_X_ASSUM(DISJ_CASES_TAC o check (is_disj o concl)) THEN
    ASM_SMT_TAC[MODULAR_SLASH_MODULAR_FORMS; MODULAR_SLASH_CUSP_FORMS];
    ALL_TAC] THEN
  MP_TAC(SPEC `G:int^2^2->bool` MODULAR_COSET_REPRESENTATIVES_EXIST) THEN
  MP_TAC(SPEC `G':int^2^2->bool` MODULAR_COSET_REPRESENTATIVES_EXIST) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `r':int^2^2->bool` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `r:int^2^2->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `(!x. x IN r ==> x IN group_carrier modular_group) /\
    (!x. x IN r' ==> x IN group_carrier modular_group)`
  STRIP_ASSUME_TAC THENL [ASM_REWRITE_TAC[GSYM SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`G':int^2^2->bool`; `k:int`; `r':int^2^2->bool`;
    `F1:complex->complex`; `f2:complex->complex`]
   PETERSSON_PRODUCT_ON_REPRESENTATIVES) THEN
  MP_TAC(ISPECL
   [`G:int^2^2->bool`; `k:int`; `r:int^2^2->bool`;
    `f1:complex->complex`; `F2:complex->complex`]
   PETERSSON_PRODUCT_ON_REPRESENTATIVES) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [ASM_SMT_TAC[IN_MODULAR_FORMS]; DISCH_THEN SUBST1_TAC] THEN
  ANTS_TAC THENL [ASM_SMT_TAC[IN_MODULAR_FORMS]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL
   [`G:int^2^2->bool`; `G':int^2^2->bool`; `ring_mat2 a b c d:int^2^2`]
   CARD_GROUP_COSETS_MODULAR_CONJUGATE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN
  ABBREV_TAC
   `fc = \z. (f1:complex->complex) z * cnj(F2 z) * Cx(Im z zpow k)` THEN
  SUBGOAL_THEN
   `!x. x IN r'
        ==> (\w. (fc:complex->complex) w / Cx(Im w pow 2))
            absolutely_integrable_on
            IMAGE (fractional_linear (ring_mat2 a b c d))
                  (IMAGE (fractional_linear x) modular_fundamental_domain) /\
            integral
             (IMAGE (fractional_linear (ring_mat2 a b c d))
                    (IMAGE (fractional_linear x) modular_fundamental_domain))
             (\w. fc w / Cx(Im w pow 2)) =
            petersson_product k (modular_slash k x F1) (modular_slash k x f2)`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:int^2^2` THEN DISCH_TAC THEN
    SUBGOAL_THEN `ring_matrix_det integer_ring (x:int^2^2) = &1`
    ASSUME_TAC THENL [ASM_SIMP_TAC[GSYM IN_MODULAR_GROUP]; ALL_TAC] THEN
    MP_TAC(SPECL
     [`ring_mat2 a b c d:int^2^2`; `x:int^2^2`;
      `modular_fundamental_domain`] IMAGE_FRACTIONAL_LINEAR_MUL) THEN
    ASM_REWRITE_TAC[MODULAR_FUNDAMENTAL_DOMAIN_SUBSET_UPPER_HALFPLANE;
                    INT_LT_01] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[petersson_product] THEN
    MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_PETERSSON_INTEGRAND_IMAGE THEN
    REWRITE_TAC[LEBESGUE_MEASURABLE_MODULAR_FUNDAMENTAL_DOMAIN;
                MODULAR_FUNDAMENTAL_DOMAIN_SUBSET_UPPER_HALFPLANE] THEN
    REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[INTEGER_MATRIX_DET_MUL; INT_MUL_RID];
      X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      SUBGOAL_THEN `z IN upper_halfplane` ASSUME_TAC THENL
       [ASM_SMT_TAC[MODULAR_FUNDAMENTAL_DOMAIN_SUBSET_UPPER_HALFPLANE;
                      SUBSET];
        ALL_TAC] THEN
      SUBGOAL_THEN `fractional_linear x z IN upper_halfplane`
      ASSUME_TAC THENL
       [ASM_SIMP_TAC[FRACTIONAL_LINEAR_MODULAR_IN_UPPER_HALFPLANE];
        ALL_TAC] THEN
      ASM_SIMP_TAC[MODULAR_SLASH_MUL_CNJ_MODULAR;
                   FRACTIONAL_LINEAR_MUL_POS; INT_LT_01] THEN
      MAP_EVERY EXPAND_TAC ["fc"; "F1"; "F2"] THEN REWRITE_TAC[] THEN
      CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC MODULAR_SLASH_MUL_CNJ_ADJUGATE THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_PETERSSON_PRODUCT_SLASH_GEN THEN
      EXISTS_TAC `G':int^2^2->bool` THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN r
        ==> (\w. (fc:complex->complex) w / Cx(Im w pow 2))
            absolutely_integrable_on
            IMAGE (fractional_linear y) modular_fundamental_domain /\
            integral (IMAGE (fractional_linear y) modular_fundamental_domain)
                     (\w. fc w / Cx(Im w pow 2)) =
            petersson_product k (modular_slash k y f1) (modular_slash k y F2)`
  ASSUME_TAC THENL
   [X_GEN_TAC `y:int^2^2` THEN DISCH_TAC THEN
    REWRITE_TAC[petersson_product] THEN
    MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_PETERSSON_INTEGRAND_IMAGE THEN
    REWRITE_TAC[LEBESGUE_MEASURABLE_MODULAR_FUNDAMENTAL_DOMAIN;
                MODULAR_FUNDAMENTAL_DOMAIN_SUBSET_UPPER_HALFPLANE] THEN
    REPEAT CONJ_TAC THENL
     [SUBGOAL_THEN `y IN group_carrier modular_group` MP_TAC THENL
       [ASM_SIMP_TAC[]; SIMP_TAC[IN_MODULAR_GROUP] THEN INT_ARITH_TAC];
      X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[MODULAR_SLASH_MUL_CNJ_MODULAR] THEN
      EXPAND_TAC "fc" THEN REWRITE_TAC[];
      MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_PETERSSON_PRODUCT_SLASH_GEN THEN
      EXISTS_TAC `G:int^2^2->bool` THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`2`; `G':int^2^2->bool`; `G:int^2^2->bool`; `r':int^2^2->bool`;
    `\x. IMAGE (fractional_linear x) modular_fundamental_domain`;
    `ring_mat2 a b c d:int^2^2`] MODULAR_TILING_FRACTIONAL_LINEAR_IMAGE) THEN
  ASM_SIMP_TAC[MODULAR_TILING_REPRESENTATIVES] THEN
  ANTS_TAC THENL [ASM_SMT_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`2`; `G:int^2^2->bool`; `r':int^2^2->bool`;
    `\x. IMAGE (fractional_linear (ring_mat2 a b c d))
               (IMAGE (fractional_linear x) modular_fundamental_domain)`;
    `r:int^2^2->bool`;
    `\y. IMAGE (fractional_linear y) modular_fundamental_domain`;
    `fc:complex->complex`] MODULAR_TILING_INTEGRAL) THEN
  ASM_SIMP_TAC[MODULAR_TILING_REPRESENTATIVES; ARITH_EQ] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [ASM_SMT_TAC[IN_SUBGROUP_INV]; ALL_TAC] THEN
    EXPAND_TAC "fc" THEN REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC MODULAR_FORMS_MUL_CNJ_INVARIANT THEN
    EXISTS_TAC `G:int^2^2->bool` THEN ASM_REWRITE_TAC[];
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC VSUM_EQ THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Conjugate subgroups. For x in the modular group, the product of f1 | x    *)
(* and f2 | x for the conjugate subgroup x^-1 G x is the product of f1 and   *)
(* f2 for G: if r represents the cosets of G, the x^-1 y, y in r, represent  *)
(* those of x^-1 G x.                                                        *)
(* ------------------------------------------------------------------------- *)

let PETERSSON_PRODUCT_ON_CONJUGATE = prove
 (`!G k x f1 f2.
        G subgroup_of modular_group /\
        FINITE(group_cosets modular_group G) /\
        x IN group_carrier modular_group /\
        (!g z. g IN G /\ z IN upper_halfplane
               ==> modular_slash k g f1 z = f1 z) /\
        (!g z. g IN G /\ z IN upper_halfplane
               ==> modular_slash k g f2 z = f2 z)
        ==> petersson_product_on
              (IMAGE (group_conjugation modular_group
                       (group_inv modular_group x)) G) k
              (modular_slash k x f1) (modular_slash k x f2) =
            petersson_product_on G k f1 f2`,
  let lemma1 = prove
   (`!(f:A->B) r P.
          (?!y. y IN r /\ P(f y)) ==> ?!z. z IN IMAGE f r /\ P z`,
    REWRITE_TAC[EXISTS_UNIQUE_THM; IN_IMAGE] THEN MESON_TAC[])
  and lemma2 = prove
   (`!r P Q. (!y:A. y IN r ==> (P y <=> Q y))
             ==> ((?!y. y IN r /\ P y) <=> (?!y. y IN r /\ Q y))`,
    REWRITE_TAC[EXISTS_UNIQUE_THM] THEN MESON_TAC[])
  and lemma3 = prove
   (`!M (h:A->bool) x g y.
          h SUBSET group_carrier M /\ x IN group_carrier M /\
          g IN group_carrier M /\ y IN group_carrier M
          ==> (g IN right_coset M
                      (IMAGE (group_conjugation M (group_inv M x)) h)
                      (group_mul M (group_inv M x) y) <=>
               group_mul M x g IN right_coset M h y)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `group_inv M (x:A) IN group_carrier M /\
      group_mul M (group_inv M x) y IN group_carrier M`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_INV; GROUP_MUL]; ALL_TAC] THEN
    ASM_SIMP_TAC[IN_RIGHT_COSET; IMAGE_GROUP_CONJUGATION_SUBSET; GROUP_INV;
                 GROUP_MUL; IN_IMAGE_GROUP_CONJUGATION; GROUP_INV_INV] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[group_conjugation] THEN
    MATCH_MP_TAC(GROUP_RULE
     `!M x g y:A.
          x IN group_carrier M /\ g IN group_carrier M /\
          y IN group_carrier M
          ==> group_mul M x
               (group_mul M
                 (group_mul M g
                   (group_inv M (group_mul M (group_inv M x) y)))
                 (group_inv M x)) =
              group_mul M (group_mul M x g) (group_inv M y)`) THEN
    ASM_REWRITE_TAC[]) in
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `G:int^2^2->bool` MODULAR_COSET_REPRESENTATIVES_EXIST) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:int^2^2->bool` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  SUBGOAL_THEN `!y. y IN r ==> y IN group_carrier modular_group`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[GSYM SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `group_inv modular_group x IN group_carrier modular_group`
  ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`IMAGE (group_conjugation modular_group (group_inv modular_group x)) G`;
    `k:int`;
    `IMAGE (\y. group_mul modular_group (group_inv modular_group x) y)
           (r:int^2^2->bool)`;
    `modular_slash k x f1`; `modular_slash k x f2`]
   PETERSSON_PRODUCT_ON_REPRESENTATIVES) THEN
  ASM_SIMP_TAC[FINITE_IMAGE; SUBGROUP_OF_IMAGE_GROUP_CONJUGATION] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[GROUP_MUL];
      X_GEN_TAC `g:int^2^2` THEN DISCH_TAC THEN
      MATCH_MP_TAC lemma1 THEN REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `group_mul modular_group x g` o
        check (is_forall o concl) o
        check (free_in `right_coset modular_group (G:int^2^2->bool)` o
               concl)) THEN
      ASM_SIMP_TAC[GROUP_MUL] THEN MATCH_MP_TAC EQ_IMP THEN
      MATCH_MP_TAC lemma2 THEN X_GEN_TAC `y:int^2^2` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC lemma3 THEN
      ASM_SIMP_TAC[];
      MATCH_MP_TAC MODULAR_SLASH_INVARIANT_SLASH THEN
      EXISTS_TAC `G:int^2^2->bool` THEN
      ASM_SIMP_TAC[IMAGE_GROUP_CONJUGATION_SUBSET; FORALL_IN_IMAGE] THEN
      CONJ_TAC THENL
       [UNDISCH_TAC `x IN group_carrier modular_group` THEN
        SIMP_TAC[IN_MODULAR_GROUP; INT_LT_01];
        X_GEN_TAC `g:int^2^2` THEN DISCH_TAC THEN
        EXISTS_TAC `g:int^2^2` THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC MODULAR_GROUP_MUL_CONJUGATION_INV THEN
        ASM SET_TAC[]];
      MATCH_MP_TAC MODULAR_SLASH_INVARIANT_SLASH THEN
      EXISTS_TAC `G:int^2^2->bool` THEN
      ASM_SIMP_TAC[IMAGE_GROUP_CONJUGATION_SUBSET; FORALL_IN_IMAGE] THEN
      CONJ_TAC THENL
       [UNDISCH_TAC `x IN group_carrier modular_group` THEN
        SIMP_TAC[IN_MODULAR_GROUP; INT_LT_01];
        X_GEN_TAC `g:int^2^2` THEN DISCH_TAC THEN
        EXISTS_TAC `g:int^2^2` THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC MODULAR_GROUP_MUL_CONJUGATION_INV THEN
        ASM SET_TAC[]]];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL
   [`G:int^2^2->bool`; `k:int`; `r:int^2^2->bool`;
    `f1:complex->complex`; `f2:complex->complex`]
   PETERSSON_PRODUCT_ON_REPRESENTATIVES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `!y y'. y IN r /\ y' IN r /\
           group_mul modular_group (group_inv modular_group x) y =
           group_mul modular_group (group_inv modular_group x) y'
           ==> y = y'`
  (LABEL_TAC "inj") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`modular_group`; `group_inv modular_group x`; `y:int^2^2`;
      `y':int^2^2`] GROUP_MUL_LCANCEL) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\y. group_mul modular_group (group_inv modular_group x) y`;
    `r:int^2^2->bool`] CARD_IMAGE_INJ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) VSUM_IMAGE o lhand o snd) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REMOVE_THEN "inj" (K ALL_TAC) THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `y:int^2^2` THEN DISCH_TAC THEN
  REWRITE_TAC[o_THM] THEN MATCH_MP_TAC PETERSSON_PRODUCT_EQ THEN
  CONJ_TAC THEN X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[GSYM MODULAR_SLASH_MUL_MODULAR; GROUP_MUL] THEN
  AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_MUL_RINV; GROUP_MUL_LID]);;

(* ------------------------------------------------------------------------- *)
(* The product as an integral over a fundamental domain. If the measurable   *)
(* sets D j, j in J, form a tiling of multiplicity m for G, the integrals    *)
(* of f1 cnj(f2) y^(k-2) over the D j add up to m / 2 times the index of G   *)
(* times the product for G. (For one tile that is a fundamental domain of G  *)
(* in the usual sense, m is 2 if -I is in G and 1 otherwise.)                *)
(* ------------------------------------------------------------------------- *)

let PETERSSON_PRODUCT_ON_TILING = prove
 (`!G k m (J:A->bool) D f1 f2.
        G subgroup_of modular_group /\
        FINITE(group_cosets modular_group G) /\
        f1 IN modular_forms k G /\ f2 IN modular_forms k G /\
        (f1 IN cusp_forms k G \/ f2 IN cusp_forms k G) /\
        ~(m = 0) /\ modular_tiling m G J D /\
        (!j. j IN J
             ==> (\z. f1 z * cnj(f2 z) * Cx(Im z zpow (k - &2)))
                 absolutely_integrable_on D j)
        ==> vsum J (\j. integral (D j)
                          (\z. f1 z * cnj(f2 z) * Cx(Im z zpow (k - &2)))) =
            Cx(&(m * CARD(group_cosets modular_group G)) / &2) *
            petersson_product_on G k f1 f2`,
  REPEAT GEN_TAC THEN
  REPEAT(DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN DISCH_TAC THEN
  MP_TAC(SPEC `G:int^2^2->bool` MODULAR_COSET_REPRESENTATIVES_EXIST) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:int^2^2->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `!x. x IN r ==> x IN group_carrier modular_group`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[GSYM SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `~(CARD(r:int^2^2->bool) = 0)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARD_EQ_0] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `group_id modular_group` o
      check (is_forall o concl) o
      check (free_in `right_coset modular_group (G:int^2^2->bool)` o
             concl)) THEN
    REWRITE_TAC[GROUP_ID; EXISTS_UNIQUE_THM] THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE(J:A->bool) /\
    !j. j IN J ==> (D:A->complex->bool) j SUBSET upper_halfplane`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `modular_tiling m G (J:A->bool) D` THEN
    REWRITE_TAC[modular_tiling] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. j IN J
        ==> (\z. ((f1:complex->complex) z * cnj(f2 z) * Cx(Im z zpow k)) /
                 Cx(Im z pow 2))
            absolutely_integrable_on (D:A->complex->bool) j /\
            integral (D j)
             (\z. (f1 z * cnj(f2 z) * Cx(Im z zpow k)) / Cx(Im z pow 2)) =
            integral (D j) (\z. f1 z * cnj(f2 z) * Cx(Im z zpow (k - &2)))`
  ASSUME_TAC THENL
   [X_GEN_TAC `j:A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:int`; `f1:complex->complex`; `f2:complex->complex`;
      `(D:A->complex->bool) j`]
     ABSOLUTELY_INTEGRABLE_PETERSSON_INTEGRAND_ALT) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN r
        ==> (\z. ((f1:complex->complex) z * cnj(f2 z) * Cx(Im z zpow k)) /
                 Cx(Im z pow 2))
            absolutely_integrable_on
            IMAGE (fractional_linear x) modular_fundamental_domain /\
            integral (IMAGE (fractional_linear x) modular_fundamental_domain)
             (\z. (f1 z * cnj(f2 z) * Cx(Im z zpow k)) / Cx(Im z pow 2)) =
            petersson_product k (modular_slash k x f1)
                                (modular_slash k x f2)`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:int^2^2` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:int`; `f1:complex->complex`; `f2:complex->complex`;
      `IMAGE (fractional_linear x) modular_fundamental_domain`]
     ABSOLUTELY_INTEGRABLE_PETERSSON_INTEGRAND_ALT) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC IMAGE_FRACTIONAL_LINEAR_SUBSET_UPPER_HALFPLANE THEN
      REWRITE_TAC[MODULAR_FUNDAMENTAL_DOMAIN_SUBSET_UPPER_HALFPLANE] THEN
      SUBGOAL_THEN `x IN group_carrier modular_group` MP_TAC THENL
       [ASM_SIMP_TAC[]; SIMP_TAC[IN_MODULAR_GROUP; INT_LT_01]];
      DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
    MATCH_MP_TAC PETERSSON_PRODUCT_SLASH_FRACTIONAL_LINEAR_IMAGE THEN
    EXISTS_TAC `G:int^2^2->bool` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`G:int^2^2->bool`; `k:int`; `r:int^2^2->bool`;
    `f1:complex->complex`; `f2:complex->complex`]
   PETERSSON_PRODUCT_ON_REPRESENTATIVES) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [ASM_SMT_TAC[IN_MODULAR_FORMS]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL
   [`m:num`; `2`; `G:int^2^2->bool`; `J:A->bool`; `D:A->complex->bool`;
    `r:int^2^2->bool`;
    `\x. IMAGE (fractional_linear x) modular_fundamental_domain`;
    `\z. (f1:complex->complex) z * cnj(f2 z) * Cx(Im z zpow k)`]
   MODULAR_TILING_INTEGRAL_MULTIPLICITY) THEN
  ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET; MODULAR_TILING_REPRESENTATIVES;
               ARITH_EQ] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [ASM_SMT_TAC[IN_SUBGROUP_INV]; ALL_TAC] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC MODULAR_FORMS_MUL_CNJ_INVARIANT THEN
    EXISTS_TAC `G:int^2^2->bool` THEN
    ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `vsum J (\j. integral ((D:A->complex->bool) j)
      (\z. ((f1:complex->complex) z * cnj(f2 z) * Cx(Im z zpow k)) /
           Cx(Im z pow 2))) =
    vsum J (\j. integral (D j)
      (\z. f1 z * cnj(f2 z) * Cx(Im z zpow (k - &2)))) /\
    vsum r (\x. integral
      (IMAGE (fractional_linear x) modular_fundamental_domain)
      (\z. ((f1:complex->complex) z * cnj(f2 z) * Cx(Im z zpow k)) /
           Cx(Im z pow 2))) =
    vsum r (\x. petersson_product k (modular_slash k x f1)
                                    (modular_slash k x f2))`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [CONJ_TAC THEN MATCH_MP_TAC VSUM_EQ THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check
   (fun th -> is_eq(concl th) &&
              lhand(concl th) = `CARD(r:int^2^2->bool)`)) THEN
  UNDISCH_TAC `~(CARD(r:int^2^2->bool) = 0)` THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_MUL; CX_DIV; CX_MUL; GSYM REAL_OF_NUM_EQ;
              GSYM CX_INJ] THEN
  SPEC_TAC(`vsum r (\x. petersson_product k (modular_slash k x f1)
                                            (modular_slash k x f2))`,
           `v:complex`) THEN
  SPEC_TAC(`vsum J (\j. integral ((D:A->complex->bool) j)
              (\z. (f1:complex->complex) z * cnj(f2 z) *
                   Cx(Im z zpow (k - &2))))`,
           `s:complex`) THEN
  SPEC_TAC(`Cx(&(CARD(r:int^2^2->bool)))`,`c:complex`) THEN
  CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* Consequences for matrices that normalize G. For x in the modular group    *)
(* with x G = G x the slash by x is unitary: its adjoint is the slash by     *)
(* the inverse of x. The slash by a scalar matrix is its own adjoint.        *)
(* ------------------------------------------------------------------------- *)

let PETERSSON_PRODUCT_ON_SLASH_NORMALIZER = prove
 (`!G k x f1 f2.
        G subgroup_of modular_group /\
        FINITE(group_cosets modular_group G) /\
        x IN group_carrier modular_group /\
        (!g. g IN G ==> group_conjugation modular_group x g IN G) /\
        (!g. g IN G
             ==> group_conjugation modular_group
                   (group_inv modular_group x) g IN G) /\
        f1 IN modular_forms k G /\ f2 IN modular_forms k G /\
        (f1 IN cusp_forms k G \/ f2 IN cusp_forms k G)
        ==> petersson_product_on G k (modular_slash k x f1) f2 =
            petersson_product_on G k
              f1 (modular_slash k (group_inv modular_group x) f2)`,
  GEN_TAC THEN GEN_TAC THEN GEN_REWRITE_TAC I [FORALL_RING_MAT2] THEN
  MAP_EVERY X_GEN_TAC
   [`a:int`; `b:int`; `c:int`; `d:int`; `f1:complex->complex`;
    `f2:complex->complex`] THEN
  REPEAT(DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN DISCH_TAC THEN
  SUBGOAL_THEN `a * d - b * c:int = &1` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM IN_MODULAR_GROUP_MAT2]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_inv modular_group (ring_mat2 a b c d) = ring_mat2 d (--b) (--c) a`
  SUBST1_TAC THENL [ASM_SIMP_TAC[MODULAR_GROUP]; ALL_TAC] THEN
  MATCH_MP_TAC PETERSSON_PRODUCT_ON_SLASH_ADJOINT THEN
  ASM_REWRITE_TAC[INT_LT_01] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  CONJ_TAC THEN X_GEN_TAC `g:int^2^2` THEN DISCH_TAC THEN
  (SUBGOAL_THEN `g IN group_carrier modular_group` ASSUME_TAC THENL
    [ASM SET_TAC[]; ALL_TAC])
  THENL
   [EXISTS_TAC `group_conjugation modular_group (ring_mat2 a b c d) g` THEN
    ASM_SIMP_TAC[] THEN
    REWRITE_TAC[GSYM MODULAR_GROUP_MUL; group_conjugation] THEN
    MATCH_MP_TAC(GROUP_RULE
     `!M x g:A.
          x IN group_carrier M /\ g IN group_carrier M
          ==> group_mul M x g =
              group_mul M
               (group_mul M x (group_mul M g (group_inv M x))) x`) THEN
    ASM_REWRITE_TAC[];
    EXISTS_TAC
     `group_conjugation modular_group
        (group_inv modular_group (ring_mat2 a b c d)) g` THEN
    ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC MODULAR_GROUP_MUL_CONJUGATION_INV THEN
    ASM_REWRITE_TAC[]]);;

let PETERSSON_PRODUCT_ON_SLASH_UNITARY = prove
 (`!G k x f1 f2.
        G subgroup_of modular_group /\
        FINITE(group_cosets modular_group G) /\
        x IN group_carrier modular_group /\
        (!g. g IN G ==> group_conjugation modular_group x g IN G) /\
        (!g. g IN G
             ==> group_conjugation modular_group
                   (group_inv modular_group x) g IN G) /\
        (!g z. g IN G /\ z IN upper_halfplane
               ==> modular_slash k g f1 z = f1 z) /\
        (!g z. g IN G /\ z IN upper_halfplane
               ==> modular_slash k g f2 z = f2 z)
        ==> petersson_product_on G k (modular_slash k x f1)
                                     (modular_slash k x f2) =
            petersson_product_on G k f1 f2`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL
   [`G:int^2^2->bool`; `k:int`; `x:int^2^2`; `f1:complex->complex`;
    `f2:complex->complex`] PETERSSON_PRODUCT_ON_CONJUGATE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  AP_THM_TAC THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[] THEN
  X_GEN_TAC `g:int^2^2` THEN DISCH_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
  EXISTS_TAC `group_conjugation modular_group x g` THEN ASM_SIMP_TAC[] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC GROUP_CONJUGATION_LINV THEN
  ASM_REWRITE_TAC[] THEN ASM SET_TAC[]);;

let PETERSSON_PRODUCT_ON_SLASH_SCALAR = prove
 (`!G k n f1 f2.
        G subgroup_of modular_group /\
        FINITE(group_cosets modular_group G) /\
        ~(n = &0) /\
        f1 IN modular_forms k G /\ f2 IN modular_forms k G /\
        (f1 IN cusp_forms k G \/ f2 IN cusp_forms k G)
        ==> petersson_product_on G k
              (modular_slash k (ring_mat2 n (&0) (&0) n) f1) f2 =
            petersson_product_on G k
              f1 (modular_slash k (ring_mat2 n (&0) (&0) n) f2)`,
  REPEAT GEN_TAC THEN
  REPEAT(DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`G:int^2^2->bool`; `G:int^2^2->bool`; `k:int`; `n:int`; `&0:int`;
    `&0:int`; `n:int`; `f1:complex->complex`; `f2:complex->complex`]
   PETERSSON_PRODUCT_ON_SLASH_ADJOINT) THEN
  REWRITE_TAC[INT_NEG_0] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[INT_MUL_RZERO; INT_SUB_RZERO; INT_LT_SQUARE] THEN
  CONJ_TAC THEN X_GEN_TAC `g:int^2^2` THEN DISCH_TAC THEN
  EXISTS_TAC `g:int^2^2` THEN ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`g:int^2^2`,`g:int^2^2`) THEN
  REWRITE_TAC[FORALL_RING_MAT2; INTEGER_MATRIX_MUL_MAT2; RING_MAT2_EQ] THEN
  INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The adjoint of a double coset operator. If G h G is the disjoint union    *)
(* of the G y, y in s, and G h' G that of the G y, y in s', for the          *)
(* adjugate h' of h, then the operators that send f to the sum of the        *)
(* f | y over s and over s' are adjoint to each other. With K the            *)
(* intersection of G and h^-1 G h and K' that of G and h G h^-1, the first   *)
(* is the trace from K to G after the slash by h and the second the trace    *)
(* from K' to G after the slash by h'; h K = K' h, and K and K' have the     *)
(* same index in G.                                                          *)
(* ------------------------------------------------------------------------- *)

let PETERSSON_PRODUCT_ON_DOUBLE_COSET_ADJOINT = prove
 (`!G k a b c d s s' f1 f2.
        G subgroup_of modular_group /\
        FINITE(group_cosets modular_group G) /\
        &0 < a * d - b * c /\
        FINITE s /\
        (!y. y IN s
             ==> ?g1 g2. g1 IN G /\ g2 IN G /\
                         y = ring_matrix_mul integer_ring g1
                               (ring_matrix_mul integer_ring
                                 (ring_mat2 a b c d) g2)) /\
        (!g. g IN G
             ==> ?y g'. y IN s /\ g' IN G /\
                        ring_matrix_mul integer_ring (ring_mat2 a b c d) g =
                        ring_matrix_mul integer_ring g' y) /\
        (!y y' g g'.
             y IN s /\ y' IN s /\ g IN G /\ g' IN G /\
             ring_matrix_mul integer_ring g y =
             ring_matrix_mul integer_ring g' y'
             ==> y = y') /\
        FINITE s' /\
        (!y. y IN s'
             ==> ?g1 g2. g1 IN G /\ g2 IN G /\
                         y = ring_matrix_mul integer_ring g1
                               (ring_matrix_mul integer_ring
                                 (ring_mat2 d (--b) (--c) a) g2)) /\
        (!g. g IN G
             ==> ?y g'. y IN s' /\ g' IN G /\
                        ring_matrix_mul integer_ring
                          (ring_mat2 d (--b) (--c) a) g =
                        ring_matrix_mul integer_ring g' y) /\
        (!y y' g g'.
             y IN s' /\ y' IN s' /\ g IN G /\ g' IN G /\
             ring_matrix_mul integer_ring g y =
             ring_matrix_mul integer_ring g' y'
             ==> y = y') /\
        f1 IN modular_forms k G /\ f2 IN modular_forms k G /\
        (f1 IN cusp_forms k G \/ f2 IN cusp_forms k G)
        ==> petersson_product_on G k
              (\z. vsum s (\y. modular_slash k y f1 z)) f2 =
            petersson_product_on G k
              f1 (\z. vsum s' (\y. modular_slash k y f2 z))`,
  let lemma = prove
   (`!a b c d (g:int^2^2) (g':int^2^2).
          ~(a * d - b * c = &0)
          ==> (ring_matrix_mul integer_ring (ring_mat2 a b c d) g' =
               ring_matrix_mul integer_ring g (ring_mat2 a b c d) <=>
               ring_matrix_mul integer_ring (ring_mat2 d (--b) (--c) a) g =
               ring_matrix_mul integer_ring g' (ring_mat2 d (--b) (--c) a))`,
    REWRITE_TAC[FORALL_RING_MAT2; INTEGER_MATRIX_MUL_MAT2; RING_MAT2_EQ] THEN
    REPEAT GEN_TAC THEN DISCH_TAC THEN EQ_TAC THEN POP_ASSUM MP_TAC THEN
    CONV_TAC INT_RING) in
  REPEAT GEN_TAC THEN
  REPEAT(DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN DISCH_TAC THEN
  MP_TAC(SPECL
   [`G:int^2^2->bool`; `k:int`; `ring_mat2 a b c d:int^2^2`;
    `s:int^2^2->bool`] MODULAR_DOUBLE_COSET_TRACE) THEN
  MP_TAC(SPECL
   [`G:int^2^2->bool`; `k:int`; `ring_mat2 d (--b) (--c) a:int^2^2`;
    `s':int^2^2->bool`] MODULAR_DOUBLE_COSET_TRACE) THEN
  ASM_REWRITE_TAC[INTEGER_MATRIX_DET_MAT2] THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o
    check (is_eq o rand o snd o strip_forall o concl))) THEN
  ANTS_TAC THENL [ASM_INT_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC
   `Gh' = {g | g IN G /\
              ?g'. g' IN G /\
                   ring_matrix_mul integer_ring
                     (ring_mat2 d (--b) (--c) a) g =
                   ring_matrix_mul integer_ring g'
                     (ring_mat2 d (--b) (--c) a)}` THEN
  ABBREV_TAC
   `Gh = {g | g IN G /\
             ?g'. g' IN G /\
                  ring_matrix_mul integer_ring (ring_mat2 a b c d) g =
                  ring_matrix_mul integer_ring g' (ring_mat2 a b c d)}` THEN
  DISCH_THEN(X_CHOOSE_THEN `r':int^2^2->bool` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `r:int^2^2->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `Gh subgroup_of modular_group /\ Gh' subgroup_of modular_group /\
    Gh SUBSET G /\ Gh' SUBSET (G:int^2^2->bool)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["Gh"; "Gh'"] THEN
    REPEAT CONJ_TAC THEN
    TRY(MATCH_MP_TAC MODULAR_SUBGROUP_INTER_CONJUGATE THEN
        FIRST_ASSUM ACCEPT_TAC) THEN
    SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(a * d - b * c:int = &0) /\
    &0 < ring_matrix_det integer_ring (ring_mat2 a b c d) /\
    &0 < ring_matrix_det integer_ring (ring_mat2 d (--b) (--c) a)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[INTEGER_MATRIX_DET_MAT2] THEN ASM_INT_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!g'. g' IN Gh
          ==> ?g. g IN Gh' /\
                  ring_matrix_mul integer_ring (ring_mat2 a b c d) g' =
                  ring_matrix_mul integer_ring g (ring_mat2 a b c d)) /\
    (!g. g IN Gh'
         ==> ?g'. g' IN Gh /\
                  ring_matrix_mul integer_ring (ring_mat2 a b c d) g' =
                  ring_matrix_mul integer_ring g (ring_mat2 a b c d)) /\
    (!g'. g' IN Gh
          ==> ?g. g IN G /\
                  ring_matrix_mul integer_ring (ring_mat2 a b c d) g' =
                  ring_matrix_mul integer_ring g (ring_mat2 a b c d)) /\
    (!g'. g' IN Gh'
          ==> ?g. g IN G /\
                  ring_matrix_mul integer_ring
                    (ring_mat2 d (--b) (--c) a) g' =
                  ring_matrix_mul integer_ring g
                    (ring_mat2 d (--b) (--c) a))`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["Gh"; "Gh'"] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    MP_TAC(SPECL [`a:int`; `b:int`; `c:int`; `d:int`] lemma) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `F1 = modular_slash k (ring_mat2 a b c d) f1` THEN
  ABBREV_TAC `F2 = modular_slash k (ring_mat2 d (--b) (--c) a) f2` THEN
  ABBREV_TAC
   `tr1 = \z. vsum r (\x. modular_slash k x (F1:complex->complex) z)` THEN
  ABBREV_TAC
   `tr2 = \z. vsum r' (\x. modular_slash k x (F2:complex->complex) z)` THEN
  SUBGOAL_THEN
   `G SUBSET group_carrier modular_group /\
    Gh SUBSET group_carrier modular_group /\
    Gh' SUBSET group_carrier modular_group`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `F1 IN modular_forms k Gh /\ F2 IN modular_forms k Gh' /\
    f1 IN modular_forms k Gh' /\ f2 IN modular_forms k Gh`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["F1"; "F2"] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC MODULAR_SLASH_MODULAR_FORMS THEN
      EXISTS_TAC `G:int^2^2->bool` THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC MODULAR_SLASH_MODULAR_FORMS THEN
      EXISTS_TAC `G:int^2^2->bool` THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`k:int`; `G:int^2^2->bool`; `Gh':int^2^2->bool`]
        MODULAR_FORMS_MONO) THEN
      ASM_REWRITE_TAC[] THEN REWRITE_TAC[SUBSET] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`k:int`; `G:int^2^2->bool`; `Gh:int^2^2->bool`]
        MODULAR_FORMS_MONO) THEN
      ASM_REWRITE_TAC[] THEN REWRITE_TAC[SUBSET] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `tr1 IN modular_forms k G /\ tr2 IN modular_forms k G`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["tr1"; "tr2"] THEN CONJ_TAC THEN
    MATCH_MP_TAC MODULAR_FORMS_TRACE_GEN THENL
     [EXISTS_TAC `Gh:int^2^2->bool`; EXISTS_TAC `Gh':int^2^2->bool`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(F1 IN cusp_forms k Gh \/ f2 IN cusp_forms k G) /\
    (F2 IN cusp_forms k Gh' \/ f1 IN cusp_forms k G) /\
    (f1 IN cusp_forms k Gh' \/ f2 IN cusp_forms k Gh) /\
    (F2 IN cusp_forms k Gh' \/ f1 IN cusp_forms k Gh') /\
    (tr2 IN cusp_forms k G \/ f1 IN cusp_forms k G)`
  (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THENL
   [FIRST_X_ASSUM(DISJ_CASES_TAC o check (is_disj o concl)) THENL
     [SUBGOAL_THEN
       `F1 IN cusp_forms k Gh /\ f1 IN cusp_forms k Gh'`
       (fun th -> ASM_REWRITE_TAC[th]) THEN
      EXPAND_TAC "F1" THEN CONJ_TAC THENL
       [MATCH_MP_TAC MODULAR_SLASH_CUSP_FORMS THEN
        EXISTS_TAC `G:int^2^2->bool` THEN ASM_REWRITE_TAC[];
        MP_TAC(ISPECL [`k:int`; `G:int^2^2->bool`; `Gh':int^2^2->bool`]
          CUSP_FORMS_MONO) THEN
        ASM_REWRITE_TAC[] THEN REWRITE_TAC[SUBSET] THEN
        DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      SUBGOAL_THEN
       `F2 IN cusp_forms k Gh' /\ f2 IN cusp_forms k Gh`
      STRIP_ASSUME_TAC THENL
       [EXPAND_TAC "F2" THEN CONJ_TAC THENL
         [MATCH_MP_TAC MODULAR_SLASH_CUSP_FORMS THEN
          EXISTS_TAC `G:int^2^2->bool` THEN ASM_REWRITE_TAC[];
          MP_TAC(ISPECL [`k:int`; `G:int^2^2->bool`; `Gh:int^2^2->bool`]
            CUSP_FORMS_MONO) THEN
          ASM_REWRITE_TAC[] THEN REWRITE_TAC[SUBSET] THEN
          DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
        ASM_REWRITE_TAC[] THEN DISJ1_TAC THEN EXPAND_TAC "tr2" THEN
        MATCH_MP_TAC CUSP_FORMS_TRACE_GEN THEN
        EXISTS_TAC `Gh':int^2^2->bool` THEN ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!H q. H subgroup_of modular_group /\ H SUBSET G /\ FINITE q /\
          q SUBSET G /\
          (!g. g IN G
               ==> ?!x. x IN q /\ g IN right_coset modular_group H x)
          ==> FINITE(group_cosets modular_group H) /\
              CARD(group_cosets modular_group H) =
              CARD q * CARD(group_cosets modular_group (G:int^2^2->bool))`
  (fun th ->
    MP_TAC(SPECL [`Gh':int^2^2->bool`; `r':int^2^2->bool`] th) THEN
    MP_TAC(SPECL [`Gh:int^2^2->bool`; `r:int^2^2->bool`] th))
  THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`modular_group`; `G:int^2^2->bool`; `H:int^2^2->bool`]
     CARD_GROUP_COSETS_TOWER) THEN
    MP_TAC(ISPECL
     [`subgroup_generated modular_group (G:int^2^2->bool)`;
      `H:int^2^2->bool`; `q:int^2^2->bool`]
     RIGHT_COSET_REPRESENTATIVES_CARD) THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 SUBGROUP_OF_SUBGROUP_GENERATED_SUBGROUP_EQ;
                 RIGHT_COSET_SUBGROUP_GENERATED] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (SUBST1_TAC o SYM) (SUBST1_TAC o SYM)) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`Gh':int^2^2->bool`; `Gh:int^2^2->bool`; `ring_mat2 a b c d:int^2^2`]
   CARD_GROUP_COSETS_MODULAR_CONJUGATE) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `~(CARD(group_cosets modular_group (G:int^2^2->bool)) = 0)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARD_EQ_0] THEN
    REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_GROUP_COSETS] THEN
    MESON_TAC[GROUP_ID];
    ASM_REWRITE_TAC[EQ_MULT_RCANCEL] THEN DISCH_TAC] THEN
  SUBGOAL_THEN `~(CARD(s':int^2^2->bool) = 0)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPEC `group_cosets modular_group (Gh':int^2^2->bool)`
      CARD_EQ_0) THEN
    ASM_REWRITE_TAC[MULT_CLAUSES] THEN
    REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_GROUP_COSETS] THEN
    MESON_TAC[GROUP_ID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `petersson_product_on G k (\z. vsum s (\y. modular_slash k y f1 z)) f2 =
    petersson_product_on G k tr1 f2 /\
    petersson_product_on G k f1 (\z. vsum s' (\y. modular_slash k y f2 z)) =
    petersson_product_on G k f1 tr2`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [CONJ_TAC THEN MATCH_MP_TAC PETERSSON_PRODUCT_ON_EQ THEN
    ASM_REWRITE_TAC[] THEN
    MAP_EVERY EXPAND_TAC ["tr1"; "tr2"; "F1"; "F2"] THEN REWRITE_TAC[] THEN
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THENL
     [UNDISCH_TAC `f1 IN modular_forms k G`;
      UNDISCH_TAC `f2 IN modular_forms k G`] THEN
    SIMP_TAC[IN_MODULAR_FORMS];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`G:int^2^2->bool`; `Gh:int^2^2->bool`; `k:int`; `r:int^2^2->bool`;
    `F1:complex->complex`; `f2:complex->complex`]
   PETERSSON_PRODUCT_ON_TRACE) THEN
  MP_TAC(ISPECL
   [`G:int^2^2->bool`; `Gh':int^2^2->bool`; `k:int`; `r':int^2^2->bool`;
    `F2:complex->complex`; `f1:complex->complex`]
   PETERSSON_PRODUCT_ON_TRACE) THEN
  MP_TAC(ISPECL
   [`Gh':int^2^2->bool`; `Gh:int^2^2->bool`; `k:int`; `a:int`; `b:int`;
    `c:int`; `d:int`; `f1:complex->complex`; `f2:complex->complex`]
   PETERSSON_PRODUCT_ON_SLASH_ADJOINT) THEN
  MP_TAC(ISPECL
   [`Gh':int^2^2->bool`; `k:int`; `F2:complex->complex`;
    `f1:complex->complex`] PETERSSON_PRODUCT_ON_CNJ) THEN
  MP_TAC(ISPECL
   [`G:int^2^2->bool`; `k:int`; `tr2:complex->complex`;
    `f1:complex->complex`] PETERSSON_PRODUCT_ON_CNJ) THEN
  ASM_REWRITE_TAC[] THEN
  REPLICATE_TAC 4 (DISCH_THEN SUBST1_TAC) THEN
  REWRITE_TAC[CNJ_MUL; CNJ_INV; CNJ_CX] THEN
  UNDISCH_TAC `~(CARD(s':int^2^2->bool) = 0)` THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_EQ; GSYM CX_INJ] THEN
  SPEC_TAC(`cnj(petersson_product_on G k tr2 f1)`,`y:complex`) THEN
  SPEC_TAC(`petersson_product_on G k tr1 f2`,`x:complex`) THEN
  SPEC_TAC(`Cx(&(CARD(s':int^2^2->bool)))`,`n:complex`) THEN
  CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* Unions of double cosets. Let G be a subgroup of finite index of the       *)
(* modular group and D a set of integer matrices of positive determinant     *)
(* that is mapped to itself by multiplication with the elements of G on      *)
(* either side, so that D is a union of double cosets G h G. If the finite   *)
(* set s represents the cosets G y in D, and s' those in the set D' of the   *)
(* adjugates of the elements of D, then the operator f |-> sum of the f | y, *)
(* y in s, has as adjoint the operator of s'. The sums over s and s' are     *)
(* split into the sums over the double cosets, each y with the weight        *)
(* 1 / (number of the elements of s in its double coset), and                *)
(* PETERSSON_PRODUCT_ON_DOUBLE_COSET_ADJOINT is used on each double coset:   *)
(* being in the same double coset is an equivalence relation, and the        *)
(* adjugate respects it.                                                     *)
(* ------------------------------------------------------------------------- *)

let PETERSSON_PRODUCT_ON_DOUBLE_COSETS_ADJOINT = prove
 (`!G k D D' s s' f1 f2.
        G subgroup_of modular_group /\
        FINITE(group_cosets modular_group G) /\
        (!x. x IN D ==> &0 < ring_matrix_det integer_ring x) /\
        (!x g. x IN D /\ g IN G
               ==> ring_matrix_mul integer_ring g x IN D /\
                   ring_matrix_mul integer_ring x g IN D) /\
        (!a b c d. ring_mat2 a b c d IN D' <=>
                   ring_mat2 d (--b) (--c) a IN D) /\
        FINITE s /\ s SUBSET D /\
        (!x. x IN D
             ==> ?!y. y IN s /\
                      ?g. g IN G /\ x = ring_matrix_mul integer_ring g y) /\
        FINITE s' /\ s' SUBSET D' /\
        (!x. x IN D'
             ==> ?!y. y IN s' /\
                      ?g. g IN G /\ x = ring_matrix_mul integer_ring g y) /\
        f1 IN modular_forms k G /\ f2 IN modular_forms k G /\
        (f1 IN cusp_forms k G \/ f2 IN cusp_forms k G)
        ==> petersson_product_on G k
              (\z. vsum s (\y. modular_slash k y f1 z)) f2 =
            petersson_product_on G k
              f1 (\z. vsum s' (\y. modular_slash k y f2 z))`,
  let lemma1 = prove
   (`!(s:A->bool) (t:B->bool) R (w:A->real) (f:B->real^N).
          FINITE s /\ FINITE t /\
          (!y. y IN t ==> sum {x | x IN s /\ R x y} w = &1)
          ==> vsum s (\x. w x % vsum {y | y IN t /\ R x y} f) = vsum t f`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM VSUM_LMUL; VSUM_RESTRICT_SET] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) VSUM_SWAP o lhand o snd) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[GSYM VSUM_RESTRICT_SET; VSUM_RMUL] THEN
    MATCH_MP_TAC VSUM_EQ THEN ASM_SIMP_TAC[VECTOR_MUL_LID])
  and lemma2 = prove
   (`!(s:A->bool) R c.
          FINITE c /\ ~(c = {}) /\
          (!x. x IN c ==> {y | y IN s /\ R x y} = c)
          ==> sum c (\x. inv(&(CARD {y | y IN s /\ R x y}))) = &1`,
    REPEAT STRIP_TAC THEN MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `sum (c:A->bool) (\x. inv(&(CARD c)))` THEN CONJ_TAC THENL
     [MATCH_MP_TAC SUM_EQ THEN ASM_SIMP_TAC[];
      ASM_SIMP_TAC[SUM_CONST] THEN MATCH_MP_TAC REAL_MUL_RINV THEN
      ASM_SIMP_TAC[REAL_OF_NUM_EQ; CARD_EQ_0]])
  and lemma3 = prove
   (`!G R. G subgroup_of modular_group /\
           (!x y. R x y <=>
                  ?g g'. g IN G /\ g' IN G /\
                         ring_matrix_mul integer_ring x g =
                         ring_matrix_mul integer_ring g' y)
           ==> (!x:int^2^2. R x x) /\
               (!x y. R x y ==> R y x) /\
               (!x y z. R x y /\ R y z ==> R x z) /\
               (!a b c d a' b' c' d'.
                    R (ring_mat2 a b c d) (ring_mat2 a' b' c' d')
                    ==> R (ring_mat2 d (--b) (--c) a)
                          (ring_mat2 d' (--b') (--c') a'))`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (fun th -> REWRITE_TAC[th])) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
    REPEAT CONJ_TAC THENL
     [GEN_TAC THEN REPEAT(EXISTS_TAC `group_id modular_group`) THEN
      ASM_SIMP_TAC[IN_SUBGROUP_ID] THEN
      REWRITE_TAC[MODULAR_GROUP_ID; INTEGER_MATRIX_MUL_LID;
                  INTEGER_MATRIX_MUL_RID];
      MAP_EVERY X_GEN_TAC [`x:int^2^2`; `y:int^2^2`] THEN
      DISCH_THEN(X_CHOOSE_THEN `g:int^2^2` (X_CHOOSE_THEN `g':int^2^2`
        STRIP_ASSUME_TAC)) THEN
      MAP_EVERY EXISTS_TAC
       [`group_inv modular_group g`; `group_inv modular_group g'`] THEN
      ASM_SIMP_TAC[IN_SUBGROUP_INV] THEN
      SUBGOAL_THEN
       `g IN group_carrier modular_group /\
        g' IN group_carrier modular_group`
      STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
      TRANS_TAC EQ_TRANS
       `ring_matrix_mul integer_ring (group_inv modular_group g')
         (ring_matrix_mul integer_ring
           (ring_matrix_mul integer_ring g' y)
           (group_inv modular_group g))` THEN
      CONJ_TAC THENL
       [REWRITE_TAC[GSYM INTEGER_MATRIX_MUL_ASSOC] THEN
        ASM_SIMP_TAC[MODULAR_GROUP_MATRIX_MUL_CANCEL];
        FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN
        ASM_SIMP_TAC[MODULAR_GROUP_MATRIX_MUL_CANCEL]];
      MAP_EVERY X_GEN_TAC [`x:int^2^2`; `y:int^2^2`; `z:int^2^2`] THEN
      DISCH_THEN(CONJUNCTS_THEN2
       (X_CHOOSE_THEN `g:int^2^2` (X_CHOOSE_THEN `g':int^2^2`
         STRIP_ASSUME_TAC))
       (X_CHOOSE_THEN `h:int^2^2` (X_CHOOSE_THEN `h':int^2^2`
         STRIP_ASSUME_TAC))) THEN
      MAP_EVERY EXISTS_TAC
       [`group_mul modular_group g h`; `group_mul modular_group g' h'`] THEN
      ASM_SIMP_TAC[IN_SUBGROUP_MUL] THEN
      ASM_REWRITE_TAC[MODULAR_GROUP_MUL; INTEGER_MATRIX_MUL_ASSOC] THEN
      ASM_REWRITE_TAC[GSYM INTEGER_MATRIX_MUL_ASSOC];
      REWRITE_TAC[LEFT_IMP_EXISTS_THM; FORALL_RING_MAT2;
                  INTEGER_MATRIX_MUL_MAT2; RING_MAT2_EQ] THEN
      MAP_EVERY X_GEN_TAC
       [`a:int`; `b:int`; `c:int`; `d:int`; `a':int`; `b':int`; `c':int`;
        `d':int`; `p:int`; `q:int`; `r:int`; `s:int`;
        `p':int`; `q':int`; `r':int`; `s':int`] THEN
      STRIP_TAC THEN
      SUBGOAL_THEN `p * s - q * r:int = &1 /\ p' * s' - q' * r':int = &1`
      STRIP_ASSUME_TAC THENL
       [REWRITE_TAC[GSYM IN_MODULAR_GROUP_MAT2] THEN ASM SET_TAC[];
        ALL_TAC] THEN
      MAP_EVERY EXISTS_TAC
       [`ring_mat2 p' q' r' s':int^2^2`; `ring_mat2 p q r s:int^2^2`] THEN
      CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      REWRITE_TAC[INTEGER_MATRIX_MUL_MAT2; RING_MAT2_EQ] THEN
      REPEAT CONJ_TAC THEN
      REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
      CONV_TAC INT_RING])
  and lemma4 = prove
   (`!G D s (R:int^2^2->int^2^2->bool) h.
          G subgroup_of modular_group /\
          (!x y. R x y <=>
                 ?g g'. g IN G /\ g' IN G /\
                        ring_matrix_mul integer_ring x g =
                        ring_matrix_mul integer_ring g' y) /\
          (!x g. x IN D /\ g IN G
                 ==> ring_matrix_mul integer_ring g x IN D /\
                     ring_matrix_mul integer_ring x g IN D) /\
          s SUBSET D /\
          (!x. x IN D
               ==> ?!y. y IN s /\
                        ?g. g IN G /\ x = ring_matrix_mul integer_ring g y) /\
          h IN D
          ==> (!y. y IN {y | y IN s /\ R h y}
                   ==> ?g1 g2. g1 IN G /\ g2 IN G /\
                               y = ring_matrix_mul integer_ring g1
                                     (ring_matrix_mul integer_ring h g2)) /\
              (!g. g IN G
                   ==> ?y g'. y IN {y | y IN s /\ R h y} /\ g' IN G /\
                              ring_matrix_mul integer_ring h g =
                              ring_matrix_mul integer_ring g' y) /\
              (!y y' g g'.
                   y IN {y | y IN s /\ R h y} /\
                   y' IN {y | y IN s /\ R h y} /\ g IN G /\ g' IN G /\
                   ring_matrix_mul integer_ring g y =
                   ring_matrix_mul integer_ring g' y'
                   ==> y = y')`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
     (fun th -> REWRITE_TAC[th]) (CONJUNCTS_THEN2 (LABEL_TAC "cl")
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "rep")
         ASSUME_TAC))))) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN REPEAT CONJ_TAC THENL
     [X_GEN_TAC `y:int^2^2` THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `g:int^2^2` (X_CHOOSE_THEN `g':int^2^2`
         STRIP_ASSUME_TAC))) THEN
      MAP_EVERY EXISTS_TAC [`group_inv modular_group g'`; `g:int^2^2`] THEN
      ASM_SIMP_TAC[IN_SUBGROUP_INV] THEN
      SUBGOAL_THEN `g' IN group_carrier modular_group` ASSUME_TAC THENL
       [ASM SET_TAC[]; ASM_SIMP_TAC[MODULAR_GROUP_MATRIX_MUL_CANCEL]];
      X_GEN_TAC `g:int^2^2` THEN DISCH_TAC THEN
      USE_THEN "rep" (MP_TAC o SPEC
       `ring_matrix_mul integer_ring (h:int^2^2) (g:int^2^2)`) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
      DISCH_THEN(MP_TAC o CONJUNCT1) THEN
      DISCH_THEN(X_CHOOSE_THEN `y:int^2^2` (CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `g':int^2^2` STRIP_ASSUME_TAC))) THEN
      MAP_EVERY EXISTS_TAC [`y:int^2^2`; `g':int^2^2`] THEN
      ASM_REWRITE_TAC[] THEN
      MAP_EVERY EXISTS_TAC [`g:int^2^2`; `g':int^2^2`] THEN
      ASM_REWRITE_TAC[];
      MAP_EVERY X_GEN_TAC
       [`y:int^2^2`; `y':int^2^2`; `g:int^2^2`; `g':int^2^2`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 (ASSUME_TAC o CONJUNCT1)
       (CONJUNCTS_THEN2 (ASSUME_TAC o CONJUNCT1) STRIP_ASSUME_TAC)) THEN
      USE_THEN "rep" (MP_TAC o SPEC
       `ring_matrix_mul integer_ring (g:int^2^2) (y:int^2^2)`) THEN
      ANTS_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_SMT_TAC[]])
  and CUSP_TAC =
    let solve =
      FIRST_ASSUM ACCEPT_TAC ORELSE
      (FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC) in
    (DISJ1_TAC THEN solve) ORELSE (DISJ2_TAC THEN solve) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "pos") (CONJUNCTS_THEN2 (LABEL_TAC "cl")
    (CONJUNCTS_THEN2 (LABEL_TAC "adj") (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "sD") (CONJUNCTS_THEN2 (LABEL_TAC "rep")
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "sD'")
       (CONJUNCTS_THEN2 (LABEL_TAC "rep'") (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))))))))))))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  ABBREV_TAC
   `R = \(x:int^2^2) (y:int^2^2).
          ?g g'. g IN G /\ g' IN G /\
                 ring_matrix_mul integer_ring x g =
                 ring_matrix_mul integer_ring g' y` THEN
  MP_TAC(SPECL [`G:int^2^2->bool`; `R:int^2^2->int^2^2->bool`] lemma3) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXPAND_TAC "R" THEN REWRITE_TAC[];
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "Rrefl") (CONJUNCTS_THEN2
     (LABEL_TAC "Rsym") (CONJUNCTS_THEN2 (LABEL_TAC "Rtrans")
       (LABEL_TAC "Radj"))))] THEN
  ABBREV_TAC
   `aj = \x:int^2^2. ring_mat2 (x$2$2) (--(x$1$2)) (--(x$2$1)) (x$1$1)` THEN
  SUBGOAL_THEN
   `(!x:int^2^2. aj(aj x:int^2^2) = x) /\
    (!x. x IN D ==> (aj:int^2^2->int^2^2) x IN D') /\
    (!x. x IN D' ==> (aj:int^2^2->int^2^2) x IN D) /\
    (!x y. R x y ==> R ((aj:int^2^2->int^2^2) x) (aj y:int^2^2)) /\
    (!x. ring_matrix_det integer_ring ((aj:int^2^2->int^2^2) x) =
         ring_matrix_det integer_ring x)`
  (CONJUNCTS_THEN2 (LABEL_TAC "ajaj") (CONJUNCTS_THEN2 (LABEL_TAC "b1")
    (CONJUNCTS_THEN2 (LABEL_TAC "b2") (CONJUNCTS_THEN2 (LABEL_TAC "ajR")
      (LABEL_TAC "ajdet"))))) THENL
   [EXPAND_TAC "aj" THEN REWRITE_TAC[FORALL_RING_MAT2] THEN
    ASM_SIMP_TAC[RING_MAT2_COMPONENT; INT_NEG_NEG] THEN
    REWRITE_TAC[INTEGER_MATRIX_DET_MAT2] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(x:int^2^2) (g:int^2^2).
          g IN G
          ==> (aj:int^2^2->int^2^2)(ring_matrix_mul integer_ring x g) =
              ring_matrix_mul integer_ring (group_inv modular_group g)
                                           (aj x) /\
              aj(ring_matrix_mul integer_ring g x) =
              ring_matrix_mul integer_ring (aj x)
                                           (group_inv modular_group g)`
  (LABEL_TAC "ajmul") THENL
   [EXPAND_TAC "aj" THEN REWRITE_TAC[FORALL_RING_MAT2] THEN
    MAP_EVERY X_GEN_TAC
     [`a:int`; `b:int`; `c:int`; `d:int`;
      `p:int`; `q:int`; `r:int`; `s:int`] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `p * s - q * r:int = &1` ASSUME_TAC THENL
     [REWRITE_TAC[GSYM IN_MODULAR_GROUP_MAT2] THEN
      UNDISCH_TAC `(G:(int^2^2)->bool) SUBSET group_carrier modular_group` THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    ASM_SIMP_TAC[MODULAR_GROUP; INTEGER_MATRIX_MUL_MAT2;
                 RING_MAT2_COMPONENT; RING_MAT2_EQ] THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x:int^2^2. x IN D' ==> &0 < ring_matrix_det integer_ring x) /\
    (!(x:int^2^2) (g:int^2^2).
           x IN D' /\ g IN G
           ==> ring_matrix_mul integer_ring g x IN D' /\
               ring_matrix_mul integer_ring x g IN D')`
  (CONJUNCTS_THEN2 (LABEL_TAC "pos'") (LABEL_TAC "cl'")) THENL
   [CONJ_TAC THENL
     [X_GEN_TAC `x:int^2^2` THEN DISCH_TAC THEN
      USE_THEN "ajdet" (fun th -> ONCE_REWRITE_TAC[GSYM th]) THEN
      USE_THEN "pos" MATCH_MP_TAC THEN USE_THEN "b2" MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`x:int^2^2`; `g:int^2^2`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(aj:int^2^2->int^2^2) x IN D /\ group_inv modular_group g IN G`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [USE_THEN "b2" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        MATCH_MP_TAC IN_SUBGROUP_INV THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    USE_THEN "ajmul" (fun th ->
      MP_TAC(MATCH_MP (SPECL [`x:int^2^2`; `g:int^2^2`] th)
                      (ASSUME `(g:int^2^2) IN G`))) THEN
    USE_THEN "cl" (fun th ->
      MP_TAC(MATCH_MP
       (SPECL [`(aj:int^2^2->int^2^2) x`;
               `group_inv modular_group (g:int^2^2)`] th)
       (CONJ (ASSUME `(aj:int^2^2->int^2^2) x IN D`)
             (ASSUME `group_inv modular_group (g:int^2^2) IN G`)))) THEN
    USE_THEN "b1" (fun th ->
      MP_TAC(SPEC `(aj:int^2^2->int^2^2)
                    (ring_matrix_mul integer_ring (g:int^2^2) (x:int^2^2))`
                  th) THEN
      MP_TAC(SPEC `(aj:int^2^2->int^2^2)
                    (ring_matrix_mul integer_ring (x:int^2^2) (g:int^2^2))`
                  th)) THEN
    USE_THEN "ajaj" (fun th -> REWRITE_TAC[th]) THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y (g:int^2^2).
            g IN G /\ x = ring_matrix_mul integer_ring g y
            ==> (R:int^2^2->int^2^2->bool) x y`
  (LABEL_TAC "RG") THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "R" THEN REWRITE_TAC[] THEN
    MAP_EVERY EXISTS_TAC [`group_id modular_group`; `g:int^2^2`] THEN
    ASM_SIMP_TAC[IN_SUBGROUP_ID] THEN
    REWRITE_TAC[MODULAR_GROUP_ID; INTEGER_MATRIX_MUL_RID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN s
        ==> (\z. vsum {y | y IN s /\ R x y}
                      (\y. modular_slash k y f1 z)) IN modular_forms k G /\
            (f1 IN cusp_forms k G
             ==> (\z. vsum {y | y IN s /\ R x y}
                           (\y. modular_slash k y f1 z)) IN cusp_forms k G) /\
            (\z. vsum {y | y IN s' /\ R ((aj:int^2^2->int^2^2) x) y}
                      (\y. modular_slash k y f2 z)) IN modular_forms k G /\
            (f2 IN cusp_forms k G
             ==> (\z. vsum {y | y IN s' /\ R ((aj:int^2^2->int^2^2) x) y}
                           (\y. modular_slash k y f2 z)) IN cusp_forms k G) /\
            petersson_product_on G k
              (\z. vsum {y | y IN s /\ R x y}
                        (\y. modular_slash k y f1 z)) f2 =
            petersson_product_on G k
              f1 (\z. vsum {y | y IN s' /\ R ((aj:int^2^2->int^2^2) x) y}
                           (\y. modular_slash k y f2 z))`
  (LABEL_TAC "A") THENL
   [EXPAND_TAC "aj" THEN REWRITE_TAC[FORALL_RING_MAT2] THEN
    REWRITE_TAC[RING_MAT2_COMPONENT] THEN
    MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `ring_mat2 a b c d IN (D:int^2^2->bool)` ASSUME_TAC THENL
     [USE_THEN "sD" (MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_mat2 d (--b) (--c) a IN (D':int^2^2->bool)`
    ASSUME_TAC THENL
     [USE_THEN "adj" (fun th -> REWRITE_TAC[th]) THEN
      ASM_REWRITE_TAC[INT_NEG_NEG];
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 < a * d - b * c /\ &0 < d * a - --b * --c:int`
    STRIP_ASSUME_TAC THENL
     [USE_THEN "pos" (MP_TAC o C MATCH_MP
       (ASSUME `ring_mat2 a b c d IN (D:int^2^2->bool)`)) THEN
      REWRITE_TAC[INTEGER_MATRIX_DET_MAT2] THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(SPECL
     [`G:int^2^2->bool`; `D:int^2^2->bool`; `s:int^2^2->bool`;
      `R:int^2^2->int^2^2->bool`; `ring_mat2 a b c d:int^2^2`] lemma4) THEN
    MP_TAC(SPECL
     [`G:int^2^2->bool`; `D':int^2^2->bool`; `s':int^2^2->bool`;
      `R:int^2^2->int^2^2->bool`; `ring_mat2 d (--b) (--c) a:int^2^2`]
     lemma4) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN EXPAND_TAC "R" THEN REWRITE_TAC[];
      STRIP_TAC] THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN EXPAND_TAC "R" THEN REWRITE_TAC[];
      STRIP_TAC] THEN
    SUBGOAL_THEN
     `FINITE {y | y IN s /\
                  (R:int^2^2->int^2^2->bool) (ring_mat2 a b c d) y} /\
      FINITE {y | y IN s' /\
                  (R:int^2^2->int^2^2->bool) (ring_mat2 d (--b) (--c) a) y}`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC FINITE_RESTRICT THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC MODULAR_FORMS_DOUBLE_COSET THEN
      EXISTS_TAC `ring_mat2 a b c d:int^2^2` THEN
      ASM_REWRITE_TAC[INTEGER_MATRIX_DET_MAT2];
      DISCH_TAC THEN MATCH_MP_TAC CUSP_FORMS_DOUBLE_COSET THEN
      EXISTS_TAC `ring_mat2 a b c d:int^2^2` THEN
      ASM_REWRITE_TAC[INTEGER_MATRIX_DET_MAT2];
      MATCH_MP_TAC MODULAR_FORMS_DOUBLE_COSET THEN
      EXISTS_TAC `ring_mat2 d (--b) (--c) a:int^2^2` THEN
      ASM_REWRITE_TAC[INTEGER_MATRIX_DET_MAT2];
      DISCH_TAC THEN MATCH_MP_TAC CUSP_FORMS_DOUBLE_COSET THEN
      EXISTS_TAC `ring_mat2 d (--b) (--c) a:int^2^2` THEN
      ASM_REWRITE_TAC[INTEGER_MATRIX_DET_MAT2];
      MATCH_MP_TAC PETERSSON_PRODUCT_ON_DOUBLE_COSET_ADJOINT THEN
      MAP_EVERY EXISTS_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC
   `w = \x:int^2^2. inv(&(CARD {y:int^2^2 | y IN s /\ R x y}))` THEN
  SUBGOAL_THEN
   `(!y. y IN s
         ==> sum {x:int^2^2 | x IN s /\ R x y} w = &1) /\
    (!y. y IN s'
         ==> sum {x:int^2^2 | x IN s /\ R ((aj:int^2^2->int^2^2) x) y} w =
             &1)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "w" THEN CONJ_TAC THEN X_GEN_TAC `y:int^2^2` THEN
    DISCH_TAC THEN MATCH_MP_TAC lemma2 THEN
    ASM_SIMP_TAC[FINITE_RESTRICT] THEN
    REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THENL
     [CONJ_TAC THENL
       [EXISTS_TAC `y:int^2^2` THEN
        USE_THEN "Rrefl" (fun th -> ASM_REWRITE_TAC[th]);
        ALL_TAC] THEN
      X_GEN_TAC `x:int^2^2` THEN STRIP_TAC THEN
      REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `z:int^2^2` THEN
      ASM_CASES_TAC `(z:int^2^2) IN s` THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `(R:int^2^2->int^2^2->bool) x y` THEN
      USE_THEN "Rsym" MP_TAC THEN USE_THEN "Rtrans" MP_TAC THEN
      MESON_TAC[];
      CONJ_TAC THENL
       [USE_THEN "rep" (MP_TAC o SPEC `(aj:int^2^2->int^2^2) y`) THEN
        ANTS_TAC THENL
         [USE_THEN "b2" MATCH_MP_TAC THEN
          USE_THEN "sD'" (MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
          FIRST_ASSUM ACCEPT_TAC;
          ALL_TAC] THEN
        REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
        DISCH_THEN(MP_TAC o CONJUNCT1) THEN
        MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `x:int^2^2` THEN
        DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
        ASM_REWRITE_TAC[] THEN
        USE_THEN "RG" MP_TAC THEN USE_THEN "ajR" MP_TAC THEN
        USE_THEN "ajaj" MP_TAC THEN USE_THEN "Rsym" MP_TAC THEN
        MESON_TAC[];
        ALL_TAC] THEN
      X_GEN_TAC `x:int^2^2` THEN STRIP_TAC THEN
      REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `z:int^2^2` THEN
      ASM_CASES_TAC `(z:int^2^2) IN s` THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC
       `(R:int^2^2->int^2^2->bool) ((aj:int^2^2->int^2^2) x) y` THEN
      USE_THEN "ajR" MP_TAC THEN USE_THEN "ajaj" MP_TAC THEN
      USE_THEN "Rsym" MP_TAC THEN USE_THEN "Rtrans" MP_TAC THEN
      MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\z. vsum s (\y. modular_slash k y f1 z)) =
    (\z. vsum s (\x. Cx(w x) *
                     vsum {y | y IN s /\ R x y}
                          (\y. modular_slash k y f1 z))) /\
    (\z. vsum s' (\y. modular_slash k y f2 z)) =
    (\z. vsum s (\x. Cx(w x) *
                     vsum {y | y IN s' /\ R ((aj:int^2^2->int^2^2) x) y}
                          (\y. modular_slash k y f2 z)))`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [REWRITE_TAC[FUN_EQ_THM; GSYM COMPLEX_CMUL] THEN
    CONJ_TAC THEN X_GEN_TAC `z:complex` THEN CONV_TAC SYM_CONV THENL
     [MP_TAC(ISPECL
       [`s:int^2^2->bool`; `s:int^2^2->bool`;
        `R:int^2^2->int^2^2->bool`; `w:int^2^2->real`;
        `\y. modular_slash k y f1 z`] lemma1);
      MP_TAC(ISPECL
       [`s:int^2^2->bool`; `s':int^2^2->bool`;
        `\x y. (R:int^2^2->int^2^2->bool) ((aj:int^2^2->int^2^2) x) y`;
        `w:int^2^2->real`; `\y. modular_slash k y f2 z`] lemma1)] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x. x IN s
         ==> (\z. Cx(w x) *
                  vsum {y | y IN s /\ R x y}
                       (\y. modular_slash k y f1 z)) IN modular_forms k G) /\
    (f1 IN cusp_forms k G
     ==> !x. x IN s
             ==> (\z. Cx(w x) *
                      vsum {y | y IN s /\ R x y}
                           (\y. modular_slash k y f1 z)) IN cusp_forms k G) /\
    (!x. x IN s
         ==> (\z. Cx(w x) *
                  vsum {y | y IN s' /\ R ((aj:int^2^2->int^2^2) x) y}
                       (\y. modular_slash k y f2 z)) IN modular_forms k G) /\
    (f2 IN cusp_forms k G
     ==> !x. x IN s
             ==> (\z. Cx(w x) *
                      vsum {y | y IN s' /\ R ((aj:int^2^2->int^2^2) x) y}
                           (\y. modular_slash k y f2 z)) IN cusp_forms k G)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN TRY DISCH_TAC THEN
    X_GEN_TAC `x:int^2^2` THEN DISCH_TAC THEN
    USE_THEN "A" (MP_TAC o C MATCH_MP (ASSUME `(x:int^2^2) IN s`)) THEN
    STRIP_TAC THEN
    (MATCH_MP_TAC MODULAR_FORMS_CMUL ORELSE MATCH_MP_TAC CUSP_FORMS_CMUL) THEN
    (FIRST_ASSUM ACCEPT_TAC ORELSE
     (FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC));
    ALL_TAC] THEN
  FIRST_X_ASSUM(DISJ_CASES_TAC o check (is_disj o concl)) THEN
  (MP_TAC(ISPECL
    [`G:int^2^2->bool`; `k:int`;
     `\x z. Cx(w x) *
            vsum {y | y IN s /\ (R:int^2^2->int^2^2->bool) x y}
                 (\y. modular_slash k y f1 z)`;
     `f2:complex->complex`; `s:int^2^2->bool`]
    PETERSSON_PRODUCT_ON_LVSUM) THEN
   REWRITE_TAC[] THEN
   ANTS_TAC THENL
    [ASM_REWRITE_TAC[] THEN CUSP_TAC; DISCH_THEN SUBST1_TAC] THEN
   MP_TAC(ISPECL
    [`G:int^2^2->bool`; `k:int`; `f1:complex->complex`;
     `\x z. Cx(w x) *
            vsum {y | y IN s' /\
                      (R:int^2^2->int^2^2->bool) ((aj:int^2^2->int^2^2) x) y}
                 (\y. modular_slash k y f2 z)`;
     `s:int^2^2->bool`]
    PETERSSON_PRODUCT_ON_RVSUM) THEN
   REWRITE_TAC[] THEN
   ANTS_TAC THENL
    [ASM_REWRITE_TAC[] THEN CUSP_TAC; DISCH_THEN SUBST1_TAC] THEN
   MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `x:int^2^2` THEN DISCH_TAC THEN
   REWRITE_TAC[] THEN
   USE_THEN "A" (MP_TAC o C MATCH_MP (ASSUME `(x:int^2^2) IN s`)) THEN
   STRIP_TAC THEN
   W(MP_TAC o PART_MATCH (lhand o rand) PETERSSON_PRODUCT_ON_LMUL o
     lhand o snd) THEN
   ANTS_TAC THENL
    [ASM_REWRITE_TAC[] THEN CUSP_TAC; DISCH_THEN SUBST1_TAC] THEN
   W(MP_TAC o PART_MATCH (lhand o rand) PETERSSON_PRODUCT_ON_RMUL o
     rand o snd) THEN
   ANTS_TAC THENL
    [ASM_REWRITE_TAC[] THEN CUSP_TAC; DISCH_THEN SUBST1_TAC] THEN
   ASM_REWRITE_TAC[CNJ_CX]));;

(* ------------------------------------------------------------------------- *)
(* The Petersson product with a cusp form is a linear functional on the      *)
(* module of the cusp forms for G.                                           *)
(* ------------------------------------------------------------------------- *)

let MODULE_HOMOMORPHISM_PETERSSON_PRODUCT_ON = prove
 (`!G k g.
        G subgroup_of modular_group /\
        FINITE(group_cosets modular_group G) /\
        g IN cusp_forms k G
        ==> module_homomorphism complex_ring
             (cusp_forms_module k G,ring_module complex_ring)
             (\f. petersson_product_on G k f g)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CUSP_FORMS_IMP_MODULAR_FORMS) THEN
  REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; GROUP_HOMOMORPHISM; CUSP_FORMS_MODULE;
              RING_MODULE_FST_SND; RING_ADDITIVE_GROUP; COMPLEX_RING_CLAUSES;
              SUBSET_UNIV; IN_UNIV] THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_GSPEC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `f1:complex->complex` THEN DISCH_TAC THEN
    X_GEN_TAC `f2:complex->complex` THEN DISCH_TAC THEN
    TRANS_TAC EQ_TRANS
     `petersson_product_on G k (\z. (f1:complex->complex) z + f2 z) g` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC PETERSSON_PRODUCT_ON_EQ THEN ASM_SIMP_TAC[RESTRICTION];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `petersson_product_on G k f1 g + petersson_product_on G k f2 g` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC PETERSSON_PRODUCT_ON_LADD THEN
      ASM_SIMP_TAC[CUSP_FORMS_IMP_MODULAR_FORMS];
      BINOP_TAC THEN MATCH_MP_TAC PETERSSON_PRODUCT_ON_EQ THEN
      ASM_SIMP_TAC[RESTRICTION]];
    X_GEN_TAC `c:complex` THEN X_GEN_TAC `f:complex->complex` THEN
    DISCH_TAC THEN
    TRANS_TAC EQ_TRANS
     `petersson_product_on G k (\z. c * (f:complex->complex) z) g` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC PETERSSON_PRODUCT_ON_EQ THEN ASM_SIMP_TAC[RESTRICTION];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS `c * petersson_product_on G k f g` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC PETERSSON_PRODUCT_ON_LMUL THEN
      ASM_SIMP_TAC[CUSP_FORMS_IMP_MODULAR_FORMS];
      AP_TERM_TAC THEN MATCH_MP_TAC PETERSSON_PRODUCT_ON_EQ THEN
      ASM_SIMP_TAC[RESTRICTION]]]);;
