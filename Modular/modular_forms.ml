(* ========================================================================= *)
(* Modular forms of integer weight for subgroups of the modular group.       *)
(*                                                                           *)
(* The slash operator of weight k, for an integer k and an integer matrix    *)
(* g:int^2^2, is                                                             *)
(*                                                                           *)
(*   modular_slash k g f =                                                   *)
(*     \z. f(fractional_linear g z) / complex_zpow (automorphy_factor g z) k *)
(*                                                                           *)
(* (no determinant factor; MODULAR_SLASH_MUL: slash by g h is slash by g     *)
(* followed by slash by h). For a set G of matrices, in practice a subgroup  *)
(* of the modular group,                                                     *)
(*                                                                           *)
(*   modular_forms k G   is the set of the f:complex->complex that are       *)
(*                       holomorphic on the upper half-plane, satisfy        *)
(*                       modular_slash k g f z = f z for g in G and z in the *)
(*                       upper half-plane, and for which modular_slash k g f *)
(*                       is bounded at +i oo for every g in the modular      *)
(*                       group ("holomorphic at the cusps");                 *)
(*   cusp_forms k G      is the same with "tends to 0 at +i oo".             *)
(*                                                                           *)
(* Level one is G = group_carrier modular_group. Only the values of f on     *)
(* the upper half-plane matter (MODULAR_FORMS_EQ, CUSP_FORMS_EQ), and        *)
(* "bounded at +i oo" is ?B. eventually (\z. norm(f z) <= B)                 *)
(* at_im_posinfinity, with the net of Multivariate/periodic_holomorphic.ml.  *)
(*                                                                           *)
(* Contents:                                                                 *)
(*   - the slash operator: products of matrices, linearity, products and     *)
(*     powers of functions, the generators S and T (MODULAR_SLASH_S,         *)
(*     MODULAR_SLASH_T), and MODULAR_SLASH_INVARIANT_GENERATORS: invariance  *)
(*     under S and T gives invariance under the modular group;               *)
(*   - the spaces are closed under sums, constant multiples and finite sums  *)
(*     (MODULAR_FORMS_ADD, _CMUL, _NEG, _SUB, _VSUM, also for cusp forms),   *)
(*     decrease in G (MODULAR_FORMS_MONO), contain the constants in weight 0 *)
(*     (MODULAR_FORMS_CONST), and weights add in products                    *)
(*     (MODULAR_FORMS_MUL, CUSP_FORMS_MUL, MODULAR_FORMS_POW);               *)
(*   - level one: MODULAR_FORMS_LEVEL_ONE_GENERATORS: f is a modular form    *)
(*     of weight k iff it is holomorphic on the upper half-plane, bounded at *)
(*     +i oo, and satisfies f(z + 1) = f(z) and f(-1/z) = z^k f(z);          *)
(*   - MODULAR_FORMS_ODD_WEIGHT: forms of odd weight vanish if -I is in G;   *)
(*   - q-expansions when T is in G: MODULAR_FORMS_QSERIES: f(z) is the sum   *)
(*     of qcoefficient (&1) f n * nome (&1) z pow n on the whole upper       *)
(*     half-plane; f tends to the coefficient of index 0 at +i oo            *)
(*     (MODULAR_FORMS_LIMIT), cusp forms are the forms in which it is 0      *)
(*     (CUSP_FORMS_LEVEL_ONE_QCOEFFICIENT), the coefficients determine f     *)
(*     (MODULAR_FORMS_EQ_QCOEFFICIENT), a form that is not identically zero  *)
(*     has a first coefficient that is not zero                              *)
(*     (MODULAR_FORMS_FIRST_QCOEFFICIENT), coefficients of sums and products *)
(*     (QCOEFFICIENT_MODULAR_FORMS_ADD, _SUB, _CMUL, _MUL), and              *)
(*     MODULAR_FORMS_LEVEL_ONE_QSERIES, CUSP_FORMS_LEVEL_ONE_QSERIES: a      *)
(*     function with a q-series on the upper half-plane and the              *)
(*     transformation law under S is a form of level one;                    *)
(*   - MODULAR_INVARIANT_BOUNDED_CONSTANT: a holomorphic function on the     *)
(*     upper half-plane that is invariant under the modular group and        *)
(*     bounded at +i oo is constant;                                         *)
(*   - MODULAR_FORMS_FRACTIONAL_LINEAR: the transformation law in the form   *)
(*     f(g z) = (c z + d)^k f(z); for forms f1 and f2 of weight k the        *)
(*     function f1 cnj(f2) y^k, with y = Im z, is invariant under G          *)
(*     (MODULAR_FORMS_MUL_CNJ_INVARIANT, MODULAR_FORMS_NORM_INVARIANT, from  *)
(*     MODULAR_SLASH_MUL_CNJ for the slash operator, of which                *)
(*     MODULAR_SLASH_NORM_POW_2 is the case u = v);                          *)
(*   - bounds in level one: a cusp form is O(exp(-2 pi y)) at +i oo          *)
(*     (CUSP_FORMS_EXPONENTIAL_DECAY), and |f| |g| y^k is bounded on the     *)
(*     upper half-plane if f is a cusp form and g a modular form of weight k *)
(*     (CUSP_FORMS_MUL_BOUNDED, CUSP_FORMS_NORM_POW_2_BOUNDED); for a        *)
(*     natural number k, a modular form of weight k satisfies                *)
(*     |f(z)| <= C max(1, y^-k) (MODULAR_FORMS_GROWTH) and                   *)
(*     |a(n)| <= C n^k for n >= 1 (MODULAR_FORMS_QCOEFFICIENT_BOUND), and a  *)
(*     cusp form |a(n)|^2 <= C n^k (CUSP_FORMS_QCOEFFICIENT_BOUND, Hecke);   *)
(*   - more on q-expansions when T is in G: the coefficients of a finite sum *)
(*     of forms (QCOEFFICIENT_MODULAR_FORMS_VSUM), a combination with        *)
(*     integer coefficients of forms that have integer coefficients has      *)
(*     integer coefficients (INTEGER_QCOEFFICIENT_MODULAR_FORMS_VSUM), and a *)
(*     form whose coefficients of positive index vanish is constant          *)
(*     (MODULAR_FORMS_QCOEFFICIENT_CONSTANT);                                *)
(*   - more on the slash operator: finite products of functions              *)
(*     (MODULAR_SLASH_CPRODUCT); a function vanishes on the upper half-plane *)
(*     if its slash by a matrix of the modular group does                    *)
(*     (MODULAR_SLASH_EQ_0); for a function that is invariant under G the    *)
(*     slash by y depends only on the coset G y (MODULAR_SLASH_RIGHT_COSET,  *)
(*     MODULAR_SLASH_MUL_MUL_INVARIANT); the slash by an upper triangular    *)
(*     integer matrix of positive determinant keeps boundedness and limits   *)
(*     at +i oo (EVENTUALLY_BOUNDED_MODULAR_SLASH_UPPER_TRIANGULAR_GEN,      *)
(*     LIM_MODULAR_SLASH_UPPER_TRIANGULAR_GEN);                              *)
(*   - further facts on the slash operator: |u| |v| y^k transforms under the *)
(*     slash by an element of the modular group like a function of weight 0  *)
(*     (MODULAR_SLASH_NORM_MODULAR); the slash by a scalar multiple c g of a *)
(*     matrix is the slash by g divided by c^k (MODULAR_SLASH_SCALAR_MUL);   *)
(*     for a function that is invariant under G, the slash by h m with h in  *)
(*     G and m an integer matrix of positive determinant is the slash by m   *)
(*     (MODULAR_SLASH_MUL_INVARIANT_GEN); the slash by an integer matrix of  *)
(*     positive determinant depends only on the values of the function on    *)
(*     the upper half-plane (MODULAR_SLASH_EQ_GEN);                          *)
(*     invariance under a set of matrices of the modular group gives         *)
(*     invariance under the subgroup that they generate                      *)
(*     (MODULAR_SLASH_INVARIANT_SUBGROUP_GENERATED);                         *)
(*   - the maps f(z) |-> f(d z), d > 0: this is the slash by                 *)
(*     ring_mat2 (&d) (&0) (&0) (&1) in any weight (MODULAR_SLASH_DILATION,  *)
(*     with DILATION_IN_UPPER_HALFPLANE); the map is injective on functions  *)
(*     on the upper half-plane (MODULAR_DILATION_EQ, MODULAR_DILATION_EQ_0), *)
(*     and for a form f on a set G containing T the coefficient of index m   *)
(*     of f(d z) is that of f of index m DIV d if d divides m, and 0         *)
(*     otherwise (QCOEFFICIENT_MODULAR_FORMS_DILATION);                      *)
(*   - QCOEFFICIENT_MODULAR_FORMS_POW_LOW: if the expansion of a form f      *)
(*     starts at the index s, that of its m-th power starts at m s;          *)
(*   - the form with the conjugate coefficients, \z. cnj(f(--cnj z)): it is  *)
(*     holomorphic on the upper half-plane if f is                           *)
(*     (HOLOMORPHIC_ON_CNJ_UPPER_HALFPLANE), its slash by the matrix with    *)
(*     the rows (a,b), (c,d) is the function of this kind for the slash of f *)
(*     by the matrix with the rows (a,-b), (-c,d) (MODULAR_SLASH_CNJ), it is *)
(*     a form or a cusp form on G if f is one and G is closed under this     *)
(*     change of signs (MODULAR_FORMS_CNJ, CUSP_FORMS_CNJ), and its          *)
(*     q-coefficients are the conjugates of those of f                       *)
(*     (QCOEFFICIENT_MODULAR_FORMS_CNJ);                                     *)
(*   - PERIODIC_UPPER_HALFPLANE_INTEGER: a function on the upper half-plane  *)
(*     with the period 1 is invariant under all translations by integers.    *)
(* ========================================================================= *)

needs "Modular/modular_group.ml";;
needs "Multivariate/periodic_holomorphic.ml";;
needs "Multivariate/complex_algebra_lemmas.ml";;

prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* The slash operator of integer weight k (no determinant factor).           *)
(* ------------------------------------------------------------------------- *)

let modular_slash = new_definition
 `modular_slash (k:int) (g:int^2^2) (f:complex->complex) =
        \z. f(fractional_linear g z) /
            complex_zpow (automorphy_factor g z) k`;;

let MODULAR_SLASH = prove
 (`!k g f z.
        modular_slash k g f z =
        f(fractional_linear g z) /
        complex_zpow (automorphy_factor g z) k`,
  REWRITE_TAC[modular_slash]);;

let MODULAR_SLASH_MUL = prove
 (`!k g h f z.
        &0 < ring_matrix_det integer_ring g /\
        &0 < ring_matrix_det integer_ring h /\ z IN upper_halfplane
        ==> modular_slash k (ring_matrix_mul integer_ring g h) f z =
            modular_slash k h (modular_slash k g f) z`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[modular_slash] THEN
  SUBGOAL_THEN `~(ring_matrix_det integer_ring (g:int^2^2) = &0)`
  ASSUME_TAC THENL [ASM_INT_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[FRACTIONAL_LINEAR_MUL_POS; AUTOMORPHY_FACTOR_MUL_POS] THEN
  REWRITE_TAC[COMPLEX_ZPOW_MUL; complex_div; COMPLEX_INV_MUL] THEN
  REWRITE_TAC[COMPLEX_MUL_AC]);;

let MODULAR_SLASH_MUL_MODULAR = prove
 (`!k g h f z.
        g IN group_carrier modular_group /\
        h IN group_carrier modular_group /\ z IN upper_halfplane
        ==> modular_slash k (group_mul modular_group g h) f z =
            modular_slash k h (modular_slash k g f) z`,
  REWRITE_TAC[IN_MODULAR_GROUP; MODULAR_GROUP_MUL] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC MODULAR_SLASH_MUL THEN ASM_REWRITE_TAC[INT_LT_01]);;

let MODULAR_SLASH_ID = prove
 (`!k f. modular_slash k (ring_matrix_1 integer_ring) f = f`,
  REWRITE_TAC[FUN_EQ_THM; modular_slash; AUTOMORPHY_FACTOR_ID;
              FRACTIONAL_LINEAR_ID] THEN
  REWRITE_TAC[COMPLEX_ZPOW_ONE; COMPLEX_DIV_1]);;

let MODULAR_SLASH_NEG = prove
 (`!k a b c d f z.
        modular_slash k (ring_mat2 (--a) (--b) (--c) (--d)) f z =
        complex_zpow (--Cx(&1)) k * modular_slash k (ring_mat2 a b c d) f z`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[modular_slash; AUTOMORPHY_FACTOR_NEG; FRACTIONAL_LINEAR_NEG] THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o LAND_CONV)
   [COMPLEX_RING `--z = --Cx(&1) * z`] THEN
  REWRITE_TAC[COMPLEX_ZPOW_MUL; complex_div; COMPLEX_INV_MUL] THEN
  SUBGOAL_THEN
   `inv(complex_zpow (--Cx(&1)) k) = complex_zpow (--Cx(&1)) k`
  SUBST1_TAC THENL
   [REWRITE_TAC[COMPLEX_INV_ZPOW] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    CONV_TAC COMPLEX_FIELD;
    REWRITE_TAC[COMPLEX_MUL_AC]]);;

let MODULAR_SLASH_ADD = prove
 (`!k g f1 f2.
        modular_slash k g (\z. f1 z + f2 z) =
        \z. modular_slash k g f1 z + modular_slash k g f2 z`,
  REWRITE_TAC[modular_slash; FUN_EQ_THM; complex_div] THEN
  CONV_TAC COMPLEX_RING);;

let MODULAR_SLASH_SUB = prove
 (`!k g f1 f2.
        modular_slash k g (\z. f1 z - f2 z) =
        \z. modular_slash k g f1 z - modular_slash k g f2 z`,
  REWRITE_TAC[modular_slash; FUN_EQ_THM; complex_div] THEN
  CONV_TAC COMPLEX_RING);;

let MODULAR_SLASH_CMUL = prove
 (`!k g c f.
        modular_slash k g (\z. c * f z) = \z. c * modular_slash k g f z`,
  REWRITE_TAC[modular_slash; FUN_EQ_THM; complex_div] THEN
  CONV_TAC COMPLEX_RING);;

let MODULAR_SLASH_NEGATION = prove
 (`!k g f. modular_slash k g (\z. --(f z)) = \z. --(modular_slash k g f z)`,
  REWRITE_TAC[modular_slash; FUN_EQ_THM; complex_div] THEN
  CONV_TAC COMPLEX_RING);;

let MODULAR_SLASH_0 = prove
 (`!k g. modular_slash k g (\z. Cx(&0)) = \z. Cx(&0)`,
  REWRITE_TAC[modular_slash; FUN_EQ_THM; complex_div; COMPLEX_MUL_LZERO]);;

let MODULAR_SLASH_VSUM = prove
 (`!k g (f:A->complex->complex) s.
        FINITE s
        ==> modular_slash k g (\z. vsum s (\i. f i z)) =
            \z. vsum s (\i. modular_slash k g (f i) z)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[modular_slash; FUN_EQ_THM] THEN
  GEN_TAC THEN REWRITE_TAC[complex_div] THEN
  ASM_SIMP_TAC[GSYM VSUM_COMPLEX_RMUL]);;

let MODULAR_SLASH_PRODUCT = prove
 (`!k l g f1 f2 z.
        ~(automorphy_factor g z = Cx(&0))
        ==> modular_slash (k + l) g (\z. f1 z * f2 z) z =
            modular_slash k g f1 z * modular_slash l g f2 z`,
  SIMP_TAC[modular_slash; COMPLEX_ZPOW_ADD; complex_div; COMPLEX_INV_MUL] THEN
  REWRITE_TAC[COMPLEX_MUL_AC]);;

let MODULAR_SLASH_POW = prove
 (`!k n g f z.
        modular_slash (&n * k) g (\z. f z pow n) z =
        modular_slash k g f z pow n`,
  REWRITE_TAC[modular_slash; COMPLEX_POW_DIV] THEN REPEAT GEN_TAC THEN
  AP_TERM_TAC THEN
  REWRITE_TAC[GSYM COMPLEX_ZPOW_NUM; COMPLEX_ZPOW_ZPOW] THEN
  AP_TERM_TAC THEN REWRITE_TAC[INT_MUL_SYM]);;

let MODULAR_SLASH_TRANSLATION = prove
 (`!k n f z.
        modular_slash k (ring_mat2 (&1) n (&0) (&1)) f z =
        f(z + Cx(real_of_int n))`,
  REWRITE_TAC[modular_slash; AUTOMORPHY_FACTOR_TRANSLATION;
              FRACTIONAL_LINEAR_TRANSLATION] THEN
  REWRITE_TAC[COMPLEX_ZPOW_ONE; COMPLEX_DIV_1]);;

let MODULAR_SLASH_T = prove
 (`!k f z. modular_slash k sl2_t f z = f(z + Cx(&1))`,
  REWRITE_TAC[sl2_t; MODULAR_SLASH_TRANSLATION; int_of_num_th]);;

let MODULAR_SLASH_S = prove
 (`!k f z. modular_slash k sl2_s f z = f(--inv z) / complex_zpow z k`,
  REWRITE_TAC[modular_slash; AUTOMORPHY_FACTOR_S; FRACTIONAL_LINEAR_S]);;

let HOLOMORPHIC_ON_MODULAR_SLASH = prove
 (`!k g f.
        &0 < ring_matrix_det integer_ring g /\
        f holomorphic_on upper_halfplane
        ==> modular_slash k g f holomorphic_on upper_halfplane`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[modular_slash] THEN
  SUBGOAL_THEN `~(ring_matrix_det integer_ring (g:int^2^2) = &0)`
  ASSUME_TAC THENL [ASM_INT_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC HOLOMORPHIC_ON_DIV THEN REPEAT CONJ_TAC THENL
   [SUBGOAL_THEN
     `(\z. (f:complex->complex)(fractional_linear g z)) =
      f o fractional_linear g`
    SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_COMPOSE_GEN THEN
    EXISTS_TAC `upper_halfplane` THEN
    ASM_SIMP_TAC[HOLOMORPHIC_ON_FRACTIONAL_LINEAR;
                 FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE];
    MATCH_MP_TAC HOLOMORPHIC_ON_COMPLEX_ZPOW THEN
    REWRITE_TAC[HOLOMORPHIC_ON_AUTOMORPHY_FACTOR; ETA_AX] THEN
    ASM_MESON_TAC[AUTOMORPHY_FACTOR_NONZERO; IN_UPPER_HALFPLANE];
    REWRITE_TAC[COMPLEX_ZPOW_EQ_0] THEN
    ASM_MESON_TAC[AUTOMORPHY_FACTOR_NONZERO; IN_UPPER_HALFPLANE]]);;

let MODULAR_SLASH_INV = prove
 (`!k g f z.
        g IN group_carrier modular_group /\ z IN upper_halfplane
        ==> modular_slash k (group_inv modular_group g)
                            (modular_slash k g f) z = f z`,
  REPEAT STRIP_TAC THEN
  W(MP_TAC o PART_MATCH (rand o rand) MODULAR_SLASH_MUL_MODULAR o
    lhand o snd) THEN
  ASM_SIMP_TAC[GROUP_INV] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[GROUP_MUL_RINV; MODULAR_GROUP_ID; MODULAR_SLASH_ID]);;

let MODULAR_SLASH_INVARIANT_GENERATORS = prove
 (`!k f. (!z. z IN upper_halfplane ==> modular_slash k sl2_s f z = f z) /\
         (!z. z IN upper_halfplane ==> modular_slash k sl2_t f z = f z)
         ==> !g z. g IN group_carrier modular_group /\ z IN upper_halfplane
                   ==> modular_slash k g f z = f z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  MATCH_MP_TAC MODULAR_GROUP_INDUCT THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `g:int^2^2` THEN STRIP_TAC THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `fractional_linear (group_inv modular_group g) z IN upper_halfplane`
    ASSUME_TAC THENL
     [MATCH_MP_TAC FRACTIONAL_LINEAR_MODULAR_IN_UPPER_HALFPLANE THEN
      ASM_SIMP_TAC[GROUP_INV];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `modular_slash k (group_inv modular_group g) f z =
      modular_slash k (group_inv modular_group g) (modular_slash k g f) z`
    SUBST1_TAC THENL
     [GEN_REWRITE_TAC BINOP_CONV [MODULAR_SLASH] THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN
      CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[MODULAR_SLASH_INV]];
    MAP_EVERY X_GEN_TAC [`g:int^2^2`; `h:int^2^2`] THEN STRIP_TAC THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[MODULAR_SLASH_MUL_MODULAR] THEN
    SUBGOAL_THEN `fractional_linear h z IN upper_halfplane` ASSUME_TAC THENL
     [ASM_SIMP_TAC[FRACTIONAL_LINEAR_MODULAR_IN_UPPER_HALFPLANE];
      ALL_TAC] THEN
    GEN_REWRITE_TAC LAND_CONV [MODULAR_SLASH] THEN ASM_SIMP_TAC[] THEN
    REWRITE_TAC[GSYM MODULAR_SLASH] THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Modular forms and cusp forms of integer weight k for a set G of matrices  *)
(* (in practice a subgroup of finite index in the modular group): the        *)
(* spaces M_k(G) and S_k(G) as sets of functions complex->complex. Only the  *)
(* values on the upper half-plane matter.                                    *)
(* ------------------------------------------------------------------------- *)

let modular_forms = new_definition
 `modular_forms (k:int) (G:int^2^2->bool) =
        {f | f holomorphic_on upper_halfplane /\
             (!g z. g IN G /\ z IN upper_halfplane
                    ==> modular_slash k g f z = f z) /\
             (!g. g IN group_carrier modular_group
                  ==> ?B. eventually (\z. norm(modular_slash k g f z) <= B)
                                     at_im_posinfinity)}`;;

let cusp_forms = new_definition
 `cusp_forms (k:int) (G:int^2^2->bool) =
        {f | f holomorphic_on upper_halfplane /\
             (!g z. g IN G /\ z IN upper_halfplane
                    ==> modular_slash k g f z = f z) /\
             (!g. g IN group_carrier modular_group
                  ==> (modular_slash k g f --> Cx(&0)) at_im_posinfinity)}`;;

let IN_MODULAR_FORMS = prove
 (`!k G f.
        f IN modular_forms k G <=>
        f holomorphic_on upper_halfplane /\
        (!g z. g IN G /\ z IN upper_halfplane
               ==> modular_slash k g f z = f z) /\
        (!g. g IN group_carrier modular_group
             ==> ?B. eventually (\z. norm(modular_slash k g f z) <= B)
                                at_im_posinfinity)`,
  REWRITE_TAC[modular_forms; IN_ELIM_THM]);;

let IN_CUSP_FORMS = prove
 (`!k G f.
        f IN cusp_forms k G <=>
        f holomorphic_on upper_halfplane /\
        (!g z. g IN G /\ z IN upper_halfplane
               ==> modular_slash k g f z = f z) /\
        (!g. g IN group_carrier modular_group
             ==> (modular_slash k g f --> Cx(&0)) at_im_posinfinity)`,
  REWRITE_TAC[cusp_forms; IN_ELIM_THM]);;

(* ------------------------------------------------------------------------- *)
(* Elementary properties of the spaces of modular forms and cusp forms.      *)
(* ------------------------------------------------------------------------- *)

let EVENTUALLY_AT_IM_POSINFINITY_UPPER_HALFPLANE = prove
 (`eventually (\z. z IN upper_halfplane) at_im_posinfinity`,
  REWRITE_TAC[EVENTUALLY_AT_IM_POSINFINITY; IN_UPPER_HALFPLANE] THEN
  EXISTS_TAC `&1` THEN REAL_ARITH_TAC);;

let CUSP_FORMS_SUBSET_MODULAR_FORMS = prove
 (`!k G. cusp_forms k G SUBSET modular_forms k G`,
  REWRITE_TAC[SUBSET; IN_CUSP_FORMS; IN_MODULAR_FORMS] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC LIM_IMP_EVENTUALLY_BOUNDED THEN
  EXISTS_TAC `Cx(&0)` THEN ASM_SIMP_TAC[ETA_AX]);;

let CUSP_FORMS_IMP_MODULAR_FORMS = prove
 (`!k G f. f IN cusp_forms k G ==> f IN modular_forms k G`,
  MESON_TAC[CUSP_FORMS_SUBSET_MODULAR_FORMS; SUBSET]);;

let MODULAR_FORMS_MONO = prove
 (`!k G H. H SUBSET G ==> modular_forms k G SUBSET modular_forms k H`,
  REWRITE_TAC[SUBSET; IN_MODULAR_FORMS] THEN MESON_TAC[]);;

let CUSP_FORMS_MONO = prove
 (`!k G H. H SUBSET G ==> cusp_forms k G SUBSET cusp_forms k H`,
  REWRITE_TAC[SUBSET; IN_CUSP_FORMS] THEN MESON_TAC[]);;

let MODULAR_SLASH_EQ = prove
 (`!k g f f' z.
        g IN group_carrier modular_group /\ z IN upper_halfplane /\
        (!w. w IN upper_halfplane ==> f' w = f w)
        ==> modular_slash k g f' z = modular_slash k g f z`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[modular_slash] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_SIMP_TAC[FRACTIONAL_LINEAR_MODULAR_IN_UPPER_HALFPLANE]);;

let MODULAR_FORMS_EQ = prove
 (`!k G f f'.
        G SUBSET group_carrier modular_group /\
        f IN modular_forms k G /\
        (!z. z IN upper_halfplane ==> f' z = f z)
        ==> f' IN modular_forms k G`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_MODULAR_FORMS; SUBSET] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!g z. g IN group_carrier modular_group /\ z IN upper_halfplane
          ==> modular_slash k g f' z = modular_slash k g f z`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC MODULAR_SLASH_EQ THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC HOLOMORPHIC_TRANSFORM THEN
    EXISTS_TAC `f:complex->complex` THEN ASM_SIMP_TAC[];
    ASM_MESON_TAC[];
    X_GEN_TAC `g:int^2^2` THEN DISCH_TAC THEN
    UNDISCH_TAC
     `!g. g IN group_carrier modular_group
          ==> ?B. eventually (\z. norm(modular_slash k g f z) <= B)
                             at_im_posinfinity` THEN
    DISCH_THEN(MP_TAC o SPEC `g:int^2^2`) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `B:real` THEN
    MP_TAC EVENTUALLY_AT_IM_POSINFINITY_UPPER_HALFPLANE THEN
    REWRITE_TAC[IMP_IMP; GSYM EVENTUALLY_AND] THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
    ASM_SIMP_TAC[]]);;

let CUSP_FORMS_EQ = prove
 (`!k G f f'.
        G SUBSET group_carrier modular_group /\
        f IN cusp_forms k G /\
        (!z. z IN upper_halfplane ==> f' z = f z)
        ==> f' IN cusp_forms k G`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_CUSP_FORMS; SUBSET] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!g z. g IN group_carrier modular_group /\ z IN upper_halfplane
          ==> modular_slash k g f' z = modular_slash k g f z`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC MODULAR_SLASH_EQ THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC HOLOMORPHIC_TRANSFORM THEN
    EXISTS_TAC `f:complex->complex` THEN ASM_SIMP_TAC[];
    ASM_MESON_TAC[];
    X_GEN_TAC `g:int^2^2` THEN DISCH_TAC THEN
    MATCH_MP_TAC LIM_TRANSFORM_EVENTUALLY THEN
    EXISTS_TAC `modular_slash k g f` THEN ASM_SIMP_TAC[] THEN
    MP_TAC EVENTUALLY_AT_IM_POSINFINITY_UPPER_HALFPLANE THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
    ASM_SIMP_TAC[]]);;

let MODULAR_FORMS_0 = prove
 (`!k G. (\z. Cx(&0)) IN modular_forms k G`,
  REWRITE_TAC[IN_MODULAR_FORMS; MODULAR_SLASH_0; HOLOMORPHIC_ON_CONST;
              COMPLEX_NORM_0] THEN
  REPEAT STRIP_TAC THEN EXISTS_TAC `&0` THEN
  REWRITE_TAC[REAL_LE_REFL; EVENTUALLY_TRUE]);;

let CUSP_FORMS_0 = prove
 (`!k G. (\z. Cx(&0)) IN cusp_forms k G`,
  REWRITE_TAC[IN_CUSP_FORMS; MODULAR_SLASH_0; HOLOMORPHIC_ON_CONST;
              LIM_CONST]);;

let MODULAR_FORMS_ADD = prove
 (`!k G f1 f2.
        f1 IN modular_forms k G /\ f2 IN modular_forms k G
        ==> (\z. f1 z + f2 z) IN modular_forms k G`,
  REWRITE_TAC[IN_MODULAR_FORMS; MODULAR_SLASH_ADD] THEN
  REPEAT STRIP_TAC THENL
   [ASM_SIMP_TAC[HOLOMORPHIC_ON_ADD];
    ASM_SIMP_TAC[];
    MATCH_MP_TAC EVENTUALLY_BOUNDED_ADD THEN ASM_SIMP_TAC[]]);;

let CUSP_FORMS_ADD = prove
 (`!k G f1 f2.
        f1 IN cusp_forms k G /\ f2 IN cusp_forms k G
        ==> (\z. f1 z + f2 z) IN cusp_forms k G`,
  REWRITE_TAC[IN_CUSP_FORMS; MODULAR_SLASH_ADD] THEN
  REPEAT STRIP_TAC THENL
   [ASM_SIMP_TAC[HOLOMORPHIC_ON_ADD];
    ASM_SIMP_TAC[];
    GEN_REWRITE_TAC LAND_CONV [GSYM COMPLEX_ADD_LID] THEN
    MATCH_MP_TAC LIM_ADD THEN ASM_SIMP_TAC[ETA_AX]]);;

let MODULAR_FORMS_CMUL = prove
 (`!k G c f.
        f IN modular_forms k G ==> (\z. c * f z) IN modular_forms k G`,
  REWRITE_TAC[IN_MODULAR_FORMS; MODULAR_SLASH_CMUL] THEN
  REPEAT STRIP_TAC THENL
   [ASM_SIMP_TAC[HOLOMORPHIC_ON_MUL; HOLOMORPHIC_ON_CONST];
    ASM_SIMP_TAC[];
    MATCH_MP_TAC EVENTUALLY_BOUNDED_COMPLEX_MUL THEN
    ASM_SIMP_TAC[EVENTUALLY_BOUNDED_CONST]]);;

let CUSP_FORMS_CMUL = prove
 (`!k G c f.
        f IN cusp_forms k G ==> (\z. c * f z) IN cusp_forms k G`,
  REWRITE_TAC[IN_CUSP_FORMS; MODULAR_SLASH_CMUL] THEN
  REPEAT STRIP_TAC THENL
   [ASM_SIMP_TAC[HOLOMORPHIC_ON_MUL; HOLOMORPHIC_ON_CONST];
    ASM_SIMP_TAC[];
    MATCH_MP_TAC LIM_NULL_COMPLEX_LMUL THEN ASM_SIMP_TAC[ETA_AX]]);;

let MODULAR_FORMS_NEG = prove
 (`!k G f. f IN modular_forms k G ==> (\z. --(f z)) IN modular_forms k G`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\z. --((f:complex->complex) z)) = (\z. --Cx(&1) * f z)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN CONV_TAC COMPLEX_RING;
    ASM_SIMP_TAC[MODULAR_FORMS_CMUL]]);;

let CUSP_FORMS_NEG = prove
 (`!k G f. f IN cusp_forms k G ==> (\z. --(f z)) IN cusp_forms k G`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\z. --((f:complex->complex) z)) = (\z. --Cx(&1) * f z)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN CONV_TAC COMPLEX_RING;
    ASM_SIMP_TAC[CUSP_FORMS_CMUL]]);;

let MODULAR_FORMS_SUB = prove
 (`!k G f1 f2.
        f1 IN modular_forms k G /\ f2 IN modular_forms k G
        ==> (\z. f1 z - f2 z) IN modular_forms k G`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[complex_sub] THEN
  MP_TAC(ISPECL [`k:int`; `G:int^2^2->bool`; `f1:complex->complex`;
                 `\z. --((f2:complex->complex) z)`] MODULAR_FORMS_ADD) THEN
  ASM_SIMP_TAC[MODULAR_FORMS_NEG]);;

let CUSP_FORMS_SUB = prove
 (`!k G f1 f2.
        f1 IN cusp_forms k G /\ f2 IN cusp_forms k G
        ==> (\z. f1 z - f2 z) IN cusp_forms k G`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[complex_sub] THEN
  MP_TAC(ISPECL [`k:int`; `G:int^2^2->bool`; `f1:complex->complex`;
                 `\z. --((f2:complex->complex) z)`] CUSP_FORMS_ADD) THEN
  ASM_SIMP_TAC[CUSP_FORMS_NEG]);;

let MODULAR_FORMS_VSUM = prove
 (`!k G (f:A->complex->complex) s.
        FINITE s /\ (!i. i IN s ==> f i IN modular_forms k G)
        ==> (\z. vsum s (\i. f i z)) IN modular_forms k G`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[IMP_CONJ] THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  REWRITE_TAC[VSUM_CLAUSES; COMPLEX_VEC_0; MODULAR_FORMS_0] THEN
  SIMP_TAC[VSUM_CLAUSES; FORALL_IN_INSERT] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:int`; `G:int^2^2->bool`; `(f:A->complex->complex) x`;
    `\z. vsum s (\i. (f:A->complex->complex) i z)`] MODULAR_FORMS_ADD) THEN
  ASM_SIMP_TAC[]);;

let CUSP_FORMS_VSUM = prove
 (`!k G (f:A->complex->complex) s.
        FINITE s /\ (!i. i IN s ==> f i IN cusp_forms k G)
        ==> (\z. vsum s (\i. f i z)) IN cusp_forms k G`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[IMP_CONJ] THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  REWRITE_TAC[VSUM_CLAUSES; COMPLEX_VEC_0; CUSP_FORMS_0] THEN
  SIMP_TAC[VSUM_CLAUSES; FORALL_IN_INSERT] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:int`; `G:int^2^2->bool`; `(f:A->complex->complex) x`;
    `\z. vsum s (\i. (f:A->complex->complex) i z)`] CUSP_FORMS_ADD) THEN
  ASM_SIMP_TAC[]);;

let MODULAR_FORMS_CONST = prove
 (`!G c. (\z. c) IN modular_forms (&0) G`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[IN_MODULAR_FORMS; modular_slash; COMPLEX_ZPOW_0;
              COMPLEX_DIV_1; HOLOMORPHIC_ON_CONST;
              EVENTUALLY_BOUNDED_CONST]);;

let MODULAR_FORMS_MUL = prove
 (`!k l G f1 f2.
        G SUBSET group_carrier modular_group /\
        f1 IN modular_forms k G /\ f2 IN modular_forms l G
        ==> (\z. f1 z * f2 z) IN modular_forms (k + l) G`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_MODULAR_FORMS; SUBSET] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!g z. g IN group_carrier modular_group /\ z IN upper_halfplane
          ==> modular_slash (k + l) g (\z. f1 z * f2 z) z =
              modular_slash k g f1 z * modular_slash l g f2 z`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC MODULAR_SLASH_PRODUCT THEN
    ASM_SIMP_TAC[AUTOMORPHY_FACTOR_NONZERO_MODULAR];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[HOLOMORPHIC_ON_MUL];
    ASM_SIMP_TAC[];
    X_GEN_TAC `g:int^2^2` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`at_im_posinfinity`; `modular_slash k g f1`; `modular_slash l g f2`]
     EVENTUALLY_BOUNDED_COMPLEX_MUL) THEN
    ASM_SIMP_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
    X_GEN_TAC `B:real` THEN
    MP_TAC EVENTUALLY_AT_IM_POSINFINITY_UPPER_HALFPLANE THEN
    REWRITE_TAC[IMP_IMP; GSYM EVENTUALLY_AND] THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
    ASM_SIMP_TAC[]]);;

let CUSP_FORMS_MUL = prove
 (`!k l G f1 f2.
        G SUBSET group_carrier modular_group /\
        f1 IN modular_forms k G /\ f2 IN cusp_forms l G
        ==> (\z. f1 z * f2 z) IN cusp_forms (k + l) G`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[IN_MODULAR_FORMS; IN_CUSP_FORMS; SUBSET] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!g z. g IN group_carrier modular_group /\ z IN upper_halfplane
          ==> modular_slash (k + l) g (\z. f1 z * f2 z) z =
              modular_slash k g f1 z * modular_slash l g f2 z`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC MODULAR_SLASH_PRODUCT THEN
    ASM_SIMP_TAC[AUTOMORPHY_FACTOR_NONZERO_MODULAR];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[HOLOMORPHIC_ON_MUL];
    ASM_SIMP_TAC[];
    X_GEN_TAC `g:int^2^2` THEN DISCH_TAC THEN
    MATCH_MP_TAC LIM_TRANSFORM_EVENTUALLY THEN
    EXISTS_TAC `\z. modular_slash k g f1 z * modular_slash l g f2 z` THEN
    CONJ_TAC THENL
     [MP_TAC EVENTUALLY_AT_IM_POSINFINITY_UPPER_HALFPLANE THEN
      MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
      ASM_SIMP_TAC[];
      MATCH_MP_TAC LIM_NULL_COMPLEX_LMUL_EVENTUALLY_BOUNDED THEN
      ASM_SIMP_TAC[ETA_AX]]]);;

let MODULAR_FORMS_POW = prove
 (`!k G f n.
        G SUBSET group_carrier modular_group /\ f IN modular_forms k G
        ==> (\z. f z pow n) IN modular_forms (&n * k) G`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN STRIP_TAC THEN
  INDUCT_TAC THENL
   [REWRITE_TAC[complex_pow; INT_MUL_LZERO; MODULAR_FORMS_CONST];
    REWRITE_TAC[complex_pow; GSYM INT_OF_NUM_SUC] THEN
    SUBGOAL_THEN `(&n + &1) * k:int = k + &n * k` SUBST1_TAC THENL
     [INT_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k:int`; `&n * k:int`; `G:int^2^2->bool`; `f:complex->complex`;
      `\z. (f:complex->complex) z pow n`] MODULAR_FORMS_MUL) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Level one: invariance under S and T, and behaviour of f itself at         *)
(* infinity.                                                                 *)
(* ------------------------------------------------------------------------- *)

let MODULAR_FORMS_LEVEL_ONE = prove
 (`!k f. f IN modular_forms k (group_carrier modular_group) <=>
         f holomorphic_on upper_halfplane /\
         (!g z. g IN group_carrier modular_group /\ z IN upper_halfplane
                ==> modular_slash k g f z = f z) /\
         (?B. eventually (\z. norm(f z) <= B) at_im_posinfinity)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_MODULAR_FORMS] THEN
  EQ_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `ring_matrix_1 integer_ring:int^2^2`) THEN
    REWRITE_TAC[MODULAR_SLASH_ID; GSYM MODULAR_GROUP_ID; GROUP_ID];
    X_GEN_TAC `g:int^2^2` THEN DISCH_TAC THEN EXISTS_TAC `B:real` THEN
    MP_TAC EVENTUALLY_AT_IM_POSINFINITY_UPPER_HALFPLANE THEN
    UNDISCH_TAC `eventually (\z. norm((f:complex->complex) z) <= B)
                            at_im_posinfinity` THEN
    REWRITE_TAC[IMP_IMP; GSYM EVENTUALLY_AND] THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
    ASM_SIMP_TAC[]]);;

let CUSP_FORMS_LEVEL_ONE = prove
 (`!k f. f IN cusp_forms k (group_carrier modular_group) <=>
         f holomorphic_on upper_halfplane /\
         (!g z. g IN group_carrier modular_group /\ z IN upper_halfplane
                ==> modular_slash k g f z = f z) /\
         (f --> Cx(&0)) at_im_posinfinity`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_CUSP_FORMS] THEN
  EQ_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `ring_matrix_1 integer_ring:int^2^2`) THEN
    REWRITE_TAC[MODULAR_SLASH_ID; GSYM MODULAR_GROUP_ID; GROUP_ID];
    X_GEN_TAC `g:int^2^2` THEN DISCH_TAC THEN
    MATCH_MP_TAC LIM_TRANSFORM_EVENTUALLY THEN
    EXISTS_TAC `f:complex->complex` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC EVENTUALLY_AT_IM_POSINFINITY_UPPER_HALFPLANE THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
    ASM_SIMP_TAC[]]);;

let MODULAR_FORMS_LEVEL_ONE_GENERATORS = prove
 (`!k f. f IN modular_forms k (group_carrier modular_group) <=>
         f holomorphic_on upper_halfplane /\
         (!z. z IN upper_halfplane ==> f(z + Cx(&1)) = f z) /\
         (!z. z IN upper_halfplane
              ==> f(--inv z) = complex_zpow z k * f z) /\
         (?B. eventually (\z. norm(f z) <= B) at_im_posinfinity)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[MODULAR_FORMS_LEVEL_ONE] THEN
  MATCH_MP_TAC(TAUT
   `(q <=> q1 /\ q2) ==> (p /\ q /\ r <=> p /\ q1 /\ q2 /\ r)`) THEN
  EQ_TAC THENL
   [DISCH_TAC THEN CONJ_TAC THEN X_GEN_TAC `z:complex` THEN DISCH_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPECL [`sl2_t`; `z:complex`]) THEN
      ASM_REWRITE_TAC[MODULAR_GROUP_GENERATORS; MODULAR_SLASH_T];
      FIRST_X_ASSUM(MP_TAC o SPECL [`sl2_s`; `z:complex`]) THEN
      ASM_REWRITE_TAC[MODULAR_GROUP_GENERATORS; MODULAR_SLASH_S] THEN
      SUBGOAL_THEN `~(complex_zpow z k = Cx(&0))` MP_TAC THENL
       [ASM_SIMP_TAC[COMPLEX_ZPOW_EQ_0; UPPER_HALFPLANE_NONZERO];
        CONV_TAC COMPLEX_FIELD]];
    STRIP_TAC THEN MATCH_MP_TAC MODULAR_SLASH_INVARIANT_GENERATORS THEN
    ASM_SIMP_TAC[MODULAR_SLASH_T; MODULAR_SLASH_S] THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN `~(complex_zpow z k = Cx(&0))` MP_TAC THENL
     [ASM_SIMP_TAC[COMPLEX_ZPOW_EQ_0; UPPER_HALFPLANE_NONZERO];
      CONV_TAC COMPLEX_FIELD]]);;

(* ------------------------------------------------------------------------- *)
(* Consequences of -I and T in G: no forms of odd weight; period 1.          *)
(* ------------------------------------------------------------------------- *)

let MODULAR_FORMS_ODD_WEIGHT = prove
 (`!k G f z.
        ring_mat2 (-- &1) (&0) (&0) (-- &1) IN G /\
        f IN modular_forms k G /\ ~(&2 divides k) /\ z IN upper_halfplane
        ==> f z = Cx(&0)`,
  REWRITE_TAC[IN_MODULAR_FORMS] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`ring_mat2 (-- &1) (&0) (&0) (-- &1):int^2^2`; `z:complex`]) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:int`; `&1:int`; `&0:int`; `&0:int`; `&1:int`;
                 `f:complex->complex`; `z:complex`] MODULAR_SLASH_NEG) THEN
  REWRITE_TAC[INT_NEG_0] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[GSYM INTEGER_MATRIX_1_MAT2; MODULAR_SLASH_ID] THEN
  ASM_REWRITE_TAC[COMPLEX_ZPOW_MINUS_ONE] THEN CONV_TAC COMPLEX_RING);;

let MODULAR_FORMS_PERIODIC = prove
 (`!k G f z.
        sl2_t IN G /\ f IN modular_forms k G /\ z IN upper_halfplane
        ==> f(z + Cx(&1)) = f z`,
  REWRITE_TAC[IN_MODULAR_FORMS] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`sl2_t`; `z:complex`]) THEN
  ASM_REWRITE_TAC[MODULAR_SLASH_T]);;

(* ------------------------------------------------------------------------- *)
(* q-expansions: a form for a set G that contains T has period 1 and is      *)
(* bounded at infinity, so it is a power series in q = nome (&1) z on the    *)
(* whole upper half-plane, with the coefficients qcoefficient (&1) f.        *)
(* ------------------------------------------------------------------------- *)

let MODULAR_FORMS_BOUNDED = prove
 (`!k G f.
        f IN modular_forms k G
        ==> ?B. eventually (\z. norm(f z) <= B) at_im_posinfinity`,
  REWRITE_TAC[IN_MODULAR_FORMS] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `ring_matrix_1 integer_ring:int^2^2`) THEN
  REWRITE_TAC[MODULAR_SLASH_ID; GSYM MODULAR_GROUP_ID; GROUP_ID]);;

let CUSP_FORMS_LIM_NULL = prove
 (`!k G f. f IN cusp_forms k G ==> (f --> Cx(&0)) at_im_posinfinity`,
  REWRITE_TAC[IN_CUSP_FORMS] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `ring_matrix_1 integer_ring:int^2^2`) THEN
  REWRITE_TAC[MODULAR_SLASH_ID; GSYM MODULAR_GROUP_ID; GROUP_ID]);;

let MODULAR_FORMS_QSERIES = prove
 (`!k G f.
        sl2_t IN G /\ f IN modular_forms k G
        ==> !z. z IN upper_halfplane
                ==> ((\n. qcoefficient (&1) f n * nome (&1) z pow n) sums f z)
                    (from 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[IN_UPPER_HALFPLANE] THEN
  MATCH_MP_TAC HOLOMORPHIC_PERIODIC_QCOEFFICIENT THEN
  REWRITE_TAC[REAL_LT_01; GSYM upper_halfplane] THEN
  REWRITE_TAC[GSYM IN_UPPER_HALFPLANE] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[IN_MODULAR_FORMS];
    ASM_MESON_TAC[MODULAR_FORMS_PERIODIC];
    ASM_MESON_TAC[MODULAR_FORMS_BOUNDED]]);;

let MODULAR_FORMS_LIMIT = prove
 (`!k G f.
        sl2_t IN G /\ f IN modular_forms k G
        ==> (f --> qcoefficient (&1) f 0) at_im_posinfinity`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC QSERIES_LIMIT THEN
  MAP_EVERY EXISTS_TAC [`&1`; `&0`] THEN
  REWRITE_TAC[REAL_LT_01; GSYM IN_UPPER_HALFPLANE] THEN
  ASM_MESON_TAC[MODULAR_FORMS_QSERIES]);;

let MODULAR_FORMS_EQ_0 = prove
 (`!k G f.
        sl2_t IN G /\ f IN modular_forms k G
        ==> ((!z. z IN upper_halfplane ==> f z = Cx(&0)) <=>
             (!n. qcoefficient (&1) f n = Cx(&0)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[IN_UPPER_HALFPLANE] THEN
  MATCH_MP_TAC QSERIES_EQ_0 THEN EXISTS_TAC `&1` THEN
  REWRITE_TAC[REAL_LT_01; GSYM IN_UPPER_HALFPLANE] THEN
  ASM_MESON_TAC[MODULAR_FORMS_QSERIES]);;

let CUSP_FORMS_QCOEFFICIENT_0 = prove
 (`!k G f.
        sl2_t IN G /\ f IN cusp_forms k G ==> qcoefficient (&1) f 0 = Cx(&0)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(ISPEC `at_im_posinfinity` LIM_UNIQUE) THEN
  EXISTS_TAC `f:complex->complex` THEN
  REWRITE_TAC[TRIVIAL_LIMIT_AT_IM_POSINFINITY] THEN
  ASM_MESON_TAC[MODULAR_FORMS_LIMIT; CUSP_FORMS_LIM_NULL;
                CUSP_FORMS_IMP_MODULAR_FORMS]);;

let CUSP_FORMS_LEVEL_ONE_QCOEFFICIENT = prove
 (`!k f. f IN cusp_forms k (group_carrier modular_group) <=>
         f IN modular_forms k (group_carrier modular_group) /\
         qcoefficient (&1) f 0 = Cx(&0)`,
  REPEAT GEN_TAC THEN EQ_TAC THENL
   [MESON_TAC[CUSP_FORMS_IMP_MODULAR_FORMS; CUSP_FORMS_QCOEFFICIENT_0;
              MODULAR_GROUP_GENERATORS];
    STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:int`; `group_carrier modular_group`; `f:complex->complex`]
     MODULAR_FORMS_LIMIT) THEN
    ASM_REWRITE_TAC[MODULAR_GROUP_GENERATORS] THEN
    UNDISCH_TAC `f IN modular_forms k (group_carrier modular_group)` THEN
    REWRITE_TAC[MODULAR_FORMS_LEVEL_ONE; CUSP_FORMS_LEVEL_ONE] THEN
    SIMP_TAC[]]);;

let MODULAR_FORMS_LEVEL_ONE_QSERIES = prove
 (`!k f a.
        (!z. z IN upper_halfplane
             ==> ((\n. a n * nome (&1) z pow n) sums f z) (from 0)) /\
        (!z. z IN upper_halfplane ==> f(--inv z) = complex_zpow z k * f z)
        ==> f IN modular_forms k (group_carrier modular_group)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_UPPER_HALFPLANE] THEN STRIP_TAC THEN
  REWRITE_TAC[MODULAR_FORMS_LEVEL_ONE_GENERATORS] THEN
  ASM_REWRITE_TAC[IN_UPPER_HALFPLANE; upper_halfplane] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC QSERIES_IMP_HOLOMORPHIC THEN
    MAP_EVERY EXISTS_TAC [`&1`; `a:num->complex`] THEN
    ASM_REWRITE_TAC[REAL_LT_01];
    MP_TAC(ISPECL [`&1`; `f:complex->complex`; `a:num->complex`; `&0`]
      QSERIES_IMP_PERIODIC) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN SIMP_TAC[];
    MATCH_MP_TAC QSERIES_IMP_BOUNDED THEN
    MAP_EVERY EXISTS_TAC [`&1`; `a:num->complex`; `&0`] THEN
    ASM_REWRITE_TAC[REAL_LT_01]]);;

let CUSP_FORMS_LEVEL_ONE_QSERIES = prove
 (`!k f a.
        (!z. z IN upper_halfplane
             ==> ((\n. a n * nome (&1) z pow n) sums f z) (from 0)) /\
        a 0 = Cx(&0) /\
        (!z. z IN upper_halfplane ==> f(--inv z) = complex_zpow z k * f z)
        ==> f IN cusp_forms k (group_carrier modular_group)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[CUSP_FORMS_LEVEL_ONE_QCOEFFICIENT] THEN CONJ_TAC THENL
   [MATCH_MP_TAC MODULAR_FORMS_LEVEL_ONE_QSERIES THEN
    EXISTS_TAC `a:num->complex` THEN ASM_REWRITE_TAC[];
    SUBGOAL_THEN `qcoefficient (&1) f = a` (fun th -> ASM_REWRITE_TAC[th]) THEN
    MATCH_MP_TAC QCOEFFICIENT_UNIQUE THEN EXISTS_TAC `&0` THEN
    ASM_REWRITE_TAC[REAL_LT_01; GSYM IN_UPPER_HALFPLANE]]);;

let QCOEFFICIENT_MODULAR_FORMS_ADD = prove
 (`!k G f1 f2 n.
        sl2_t IN G /\ f1 IN modular_forms k G /\ f2 IN modular_forms k G
        ==> qcoefficient (&1) (\z. f1 z + f2 z) n =
            qcoefficient (&1) f1 n + qcoefficient (&1) f2 n`,
  REPEAT STRIP_TAC THEN SPEC_TAC(`n:num`,`n:num`) THEN
  MATCH_MP_TAC QCOEFFICIENT_ADD THEN
  MAP_EVERY EXISTS_TAC
   [`qcoefficient (&1) f1`; `qcoefficient (&1) f2`; `&0`; `&0`] THEN
  REWRITE_TAC[REAL_LT_01; GSYM IN_UPPER_HALFPLANE] THEN
  ASM_MESON_TAC[MODULAR_FORMS_QSERIES]);;

let QCOEFFICIENT_MODULAR_FORMS_SUB = prove
 (`!k G f1 f2 n.
        sl2_t IN G /\ f1 IN modular_forms k G /\ f2 IN modular_forms k G
        ==> qcoefficient (&1) (\z. f1 z - f2 z) n =
            qcoefficient (&1) f1 n - qcoefficient (&1) f2 n`,
  REPEAT STRIP_TAC THEN SPEC_TAC(`n:num`,`n:num`) THEN
  MATCH_MP_TAC QCOEFFICIENT_SUB THEN
  MAP_EVERY EXISTS_TAC
   [`qcoefficient (&1) f1`; `qcoefficient (&1) f2`; `&0`; `&0`] THEN
  REWRITE_TAC[REAL_LT_01; GSYM IN_UPPER_HALFPLANE] THEN
  ASM_MESON_TAC[MODULAR_FORMS_QSERIES]);;

let QCOEFFICIENT_MODULAR_FORMS_CMUL = prove
 (`!k G c f n.
        sl2_t IN G /\ f IN modular_forms k G
        ==> qcoefficient (&1) (\z. c * f z) n = c * qcoefficient (&1) f n`,
  REPEAT STRIP_TAC THEN SPEC_TAC(`n:num`,`n:num`) THEN
  MATCH_MP_TAC QCOEFFICIENT_CMUL THEN
  MAP_EVERY EXISTS_TAC [`qcoefficient (&1) f`; `&0`] THEN
  REWRITE_TAC[REAL_LT_01; GSYM IN_UPPER_HALFPLANE] THEN
  ASM_MESON_TAC[MODULAR_FORMS_QSERIES]);;

let QCOEFFICIENT_MODULAR_FORMS_MUL = prove
 (`!k l G f1 f2 n.
        sl2_t IN G /\ f1 IN modular_forms k G /\ f2 IN modular_forms l G
        ==> qcoefficient (&1) (\z. f1 z * f2 z) n =
            vsum(0..n) (\i. qcoefficient (&1) f1 i *
                            qcoefficient (&1) f2 (n - i))`,
  REPEAT STRIP_TAC THEN SPEC_TAC(`n:num`,`n:num`) THEN
  MATCH_MP_TAC QCOEFFICIENT_MUL THEN
  MAP_EVERY EXISTS_TAC
   [`qcoefficient (&1) f1`; `qcoefficient (&1) f2`; `&0`; `&0`] THEN
  REWRITE_TAC[REAL_LT_01; GSYM IN_UPPER_HALFPLANE] THEN
  ASM_MESON_TAC[MODULAR_FORMS_QSERIES]);;

let MODULAR_FORMS_EQ_QCOEFFICIENT = prove
 (`!k G f1 f2.
        sl2_t IN G /\ f1 IN modular_forms k G /\ f2 IN modular_forms k G /\
        (!n. qcoefficient (&1) f1 n = qcoefficient (&1) f2 n)
        ==> !z. z IN upper_halfplane ==> f1 z = f2 z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:int`; `G:int^2^2->bool`; `\z. (f1:complex->complex) z - f2 z`]
   MODULAR_FORMS_EQ_0) THEN
  ASM_SIMP_TAC[MODULAR_FORMS_SUB; COMPLEX_SUB_0] THEN
  DISCH_THEN SUBST1_TAC THEN X_GEN_TAC `n:num` THEN
  MP_TAC(ISPECL
   [`k:int`; `G:int^2^2->bool`; `f1:complex->complex`;
    `f2:complex->complex`; `n:num`] QCOEFFICIENT_MODULAR_FORMS_SUB) THEN
  ASM_REWRITE_TAC[COMPLEX_SUB_REFL]);;

(* ------------------------------------------------------------------------- *)
(* The slash by an upper triangular matrix and its behaviour at +i oo, first *)
(* for positive diagonal entries and then (the theorems named _GEN) for      *)
(* every integer matrix h of positive determinant with h$2$1 = &0; for a     *)
(* function that is invariant under the modular group, the slash by h m with *)
(* h in the modular group is the slash by m.                                 *)
(* ------------------------------------------------------------------------- *)

let MODULAR_SLASH_UPPER_TRIANGULAR = prove
 (`!k a b d f z.
        modular_slash k (ring_mat2 a b (&0) d) f z =
        f((Cx(real_of_int a) * z + Cx(real_of_int b)) / Cx(real_of_int d)) /
        complex_zpow (Cx(real_of_int d)) k`,
  REWRITE_TAC[modular_slash; AUTOMORPHY_FACTOR_MAT2; FRACTIONAL_LINEAR_MAT2;
              int_of_num_th] THEN
  REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_ADD_LID]);;

let LIM_MODULAR_SLASH_UPPER_TRIANGULAR = prove
 (`!k a b d f l.
        &0 < a /\ &0 < d /\ (f --> l) at_im_posinfinity
        ==> (modular_slash k (ring_mat2 a b (&0) d) f -->
             l / complex_zpow (Cx(real_of_int d)) k) at_im_posinfinity`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `modular_slash k (ring_mat2 a b (&0) d) f =
    \z. f(Cx(real_of_int a / real_of_int d) * z +
          Cx(real_of_int b / real_of_int d)) *
        inv(complex_zpow (Cx(real_of_int d)) k)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; MODULAR_SLASH_UPPER_TRIANGULAR; complex_div;
                CX_DIV] THEN
    GEN_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    CONV_TAC COMPLEX_RING;
    REWRITE_TAC[complex_div] THEN MATCH_MP_TAC LIM_COMPLEX_RMUL THEN
    MP_TAC(ISPECL
     [`f:complex->complex`; `l:complex`;
      `real_of_int a / real_of_int d`;
      `Cx(real_of_int b / real_of_int d)`]
     LIM_AT_IM_POSINFINITY_AFFINE) THEN
    ASM_SIMP_TAC[REAL_LT_DIV; REAL_OF_INT_CLAUSES]]);;

let LIM_MODULAR_SLASH_UPPER_TRIANGULAR_GEN = prove
 (`!k h f l.
        &0 < ring_matrix_det integer_ring h /\ h$2$1 = &0 /\
        (f --> l) at_im_posinfinity
        ==> (modular_slash k h f -->
             l / complex_zpow (Cx(real_of_int(h$2$2))) k) at_im_posinfinity`,
  GEN_TAC THEN
  REWRITE_TAC[FORALL_RING_MAT2; RING_MAT2_COMPONENT;
              INTEGER_MATRIX_DET_MAT2] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN
  REPEAT GEN_TAC THEN ASM_CASES_TAC `c:int = &0` THEN
  ASM_REWRITE_TAC[INT_MUL_RZERO; INT_SUB_RZERO; INT_MUL_POS_LT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC ASSUME_TAC) THENL
   [MATCH_MP_TAC LIM_MODULAR_SLASH_UPPER_TRIANGULAR THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`k:int`; `--a:int`; `--b:int`; `&0:int`; `--d:int`;
                   `f:complex->complex`] MODULAR_SLASH_NEG) THEN
    REWRITE_TAC[INT_NEG_NEG; INT_NEG_0; GSYM FUN_EQ_THM; ETA_AX] THEN
    DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN
     `l / complex_zpow (Cx(real_of_int d)) k =
      complex_zpow (--Cx(&1)) k *
      l / complex_zpow (Cx(real_of_int(--d))) k`
    SUBST1_TAC THENL
     [REWRITE_TAC[int_neg_th; CX_NEG] THEN
      GEN_REWRITE_TAC (RAND_CONV o RAND_CONV o RAND_CONV)
       [COMPLEX_ZPOW_NEG_ARG] THEN
      SUBGOAL_THEN `~(complex_zpow (--Cx(&1)) k = Cx(&0))` MP_TAC THENL
       [REWRITE_TAC[COMPLEX_ZPOW_EQ_0] THEN CONV_TAC COMPLEX_RING;
        REWRITE_TAC[complex_div; COMPLEX_INV_MUL] THEN
        CONV_TAC COMPLEX_FIELD];
      MATCH_MP_TAC LIM_COMPLEX_LMUL THEN REWRITE_TAC[ETA_AX] THEN
      MATCH_MP_TAC LIM_MODULAR_SLASH_UPPER_TRIANGULAR THEN
      ASM_REWRITE_TAC[] THEN ASM_INT_ARITH_TAC]]);;

let EVENTUALLY_BOUNDED_MODULAR_SLASH_UPPER_TRIANGULAR = prove
 (`!k a b d f.
        &0 < a /\ &0 < d /\
        (?B. eventually (\z. norm(f z) <= B) at_im_posinfinity)
        ==> ?B. eventually
                 (\z. norm(modular_slash k (ring_mat2 a b (&0) d) f z) <= B)
                 at_im_posinfinity`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_TAC `B:real`))) THEN
  EXISTS_TAC `B * norm(inv(complex_zpow (Cx(real_of_int d)) k))` THEN
  MP_TAC(ISPECL
   [`\w. norm((f:complex->complex) w) <= B`;
    `real_of_int a / real_of_int d`;
    `Cx(real_of_int b / real_of_int d)`]
   EVENTUALLY_AT_IM_POSINFINITY_AFFINE) THEN
  ASM_SIMP_TAC[REAL_LT_DIV; REAL_OF_INT_CLAUSES] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
  X_GEN_TAC `z:complex` THEN REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[MODULAR_SLASH_UPPER_TRIANGULAR; complex_div;
              COMPLEX_NORM_MUL] THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[NORM_POS_LE] THEN
  POP_ASSUM MP_TAC THEN MATCH_MP_TAC EQ_IMP THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[CX_DIV; complex_div] THEN CONV_TAC COMPLEX_RING);;

let EVENTUALLY_BOUNDED_MODULAR_SLASH_UPPER_TRIANGULAR_GEN = prove
 (`!k h f.
        &0 < ring_matrix_det integer_ring h /\ h$2$1 = &0 /\
        (?B. eventually (\z. norm(f z) <= B) at_im_posinfinity)
        ==> ?B. eventually (\z. norm(modular_slash k h f z) <= B)
                           at_im_posinfinity`,
  GEN_TAC THEN
  REWRITE_TAC[FORALL_RING_MAT2; RING_MAT2_COMPONENT;
              INTEGER_MATRIX_DET_MAT2] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN GEN_TAC THEN
  ASM_CASES_TAC `c:int = &0` THEN
  ASM_REWRITE_TAC[INT_MUL_RZERO; INT_SUB_RZERO; INT_MUL_POS_LT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC ASSUME_TAC) THENL
   [MATCH_MP_TAC EVENTUALLY_BOUNDED_MODULAR_SLASH_UPPER_TRIANGULAR THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`k:int`; `--a:int`; `--b:int`; `&0:int`; `--d:int`;
                   `f:complex->complex`] MODULAR_SLASH_NEG) THEN
    REWRITE_TAC[INT_NEG_NEG; INT_NEG_0] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    MATCH_MP_TAC EVENTUALLY_BOUNDED_COMPLEX_MUL THEN
    REWRITE_TAC[EVENTUALLY_BOUNDED_CONST] THEN
    MATCH_MP_TAC EVENTUALLY_BOUNDED_MODULAR_SLASH_UPPER_TRIANGULAR THEN
    ASM_REWRITE_TAC[] THEN ASM_INT_ARITH_TAC]);;

let MODULAR_SLASH_MUL_INVARIANT = prove
 (`!k f h m z.
        (!g w. g IN group_carrier modular_group /\ w IN upper_halfplane
               ==> modular_slash k g f w = f w) /\
        h IN group_carrier modular_group /\
        &0 < ring_matrix_det integer_ring m /\ z IN upper_halfplane
        ==> modular_slash k (ring_matrix_mul integer_ring h m) f z =
            modular_slash k m f z`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL
   [`k:int`; `h:int^2^2`; `m:int^2^2`; `f:complex->complex`; `z:complex`]
   MODULAR_SLASH_MUL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `h IN group_carrier modular_group` THEN
    SIMP_TAC[IN_MODULAR_GROUP; INT_LT_01];
    DISCH_THEN SUBST1_TAC] THEN
  GEN_REWRITE_TAC BINOP_CONV [MODULAR_SLASH] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_SIMP_TAC[FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE]);;

(* ------------------------------------------------------------------------- *)
(* Two remarks on the coefficients of forms: they depend only on the values  *)
(* on the upper half-plane (so they are those of the restriction to it), and *)
(* the coefficient of index 0 is the limit at +i oo.                         *)
(* ------------------------------------------------------------------------- *)

let QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE = prove
 (`!h f g. (!z. z IN upper_halfplane ==> f z = g z)
           ==> qcoefficient h f = qcoefficient h g`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC QCOEFFICIENT_EVENTUALLY THEN
  MP_TAC EVENTUALLY_AT_IM_POSINFINITY_UPPER_HALFPLANE THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
  ASM_SIMP_TAC[]);;

let QCOEFFICIENT_RESTRICTION_UPPER_HALFPLANE = prove
 (`!h f. qcoefficient h (RESTRICTION upper_halfplane f) = qcoefficient h f`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN
  SIMP_TAC[RESTRICTION]);;

let MODULAR_FORMS_QCOEFFICIENT_0 = prove
 (`!k G f l.
        sl2_t IN G /\ f IN modular_forms k G /\ (f --> l) at_im_posinfinity
        ==> qcoefficient (&1) f 0 = l`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(ISPEC `at_im_posinfinity` LIM_UNIQUE) THEN
  EXISTS_TAC `f:complex->complex` THEN
  ASM_REWRITE_TAC[TRIVIAL_LIMIT_AT_IM_POSINFINITY] THEN
  MATCH_MP_TAC MODULAR_FORMS_LIMIT THEN ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A holomorphic function on the upper half-plane that is invariant under    *)
(* the modular group and bounded at +i oo is constant: it is a holomorphic   *)
(* function of the nome on the unit disc, and since every orbit meets the    *)
(* fundamental domain, where the nome has norm at most exp(-pi), its modulus *)
(* has a maximum in the disc.                                                *)
(* ------------------------------------------------------------------------- *)

let MODULAR_INVARIANT_BOUNDED_CONSTANT = prove
 (`!f. f holomorphic_on upper_halfplane /\
       (!g z. g IN group_carrier modular_group /\ z IN upper_halfplane
              ==> f(fractional_linear g z) = f z) /\
       (?B. eventually (\z. norm(f z) <= B) at_im_posinfinity)
       ==> ?c. !z. z IN upper_halfplane ==> f z = c`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`&1`; `f:complex->complex`; `&0`]
    HOLOMORPHIC_PERIODIC_FACTORIZATION_BOUNDED) THEN
  REWRITE_TAC[REAL_LT_01; GSYM upper_halfplane; real_div; REAL_MUL_LZERO;
              REAL_MUL_RZERO; REAL_NEG_0; REAL_EXP_0] THEN
  REWRITE_TAC[GSYM IN_UPPER_HALFPLANE] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`sl2_t`; `z:complex`]) THEN
      ASM_REWRITE_TAC[MODULAR_GROUP_GENERATORS; FRACTIONAL_LINEAR_T];
      ASM_MESON_TAC[]];
    DISCH_THEN(X_CHOOSE_THEN `p:complex->complex` STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN `&0 < exp(--pi) /\ exp(--pi) < &1` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[REAL_EXP_POS_LT] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_EXP_0] THEN
    REWRITE_TAC[REAL_EXP_MONO_LT] THEN MP_TAC PI_POS THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\w. norm((p:complex->complex) w)`;
                 `cball(Cx(&0),exp(--pi))`] CONTINUOUS_ATTAINS_SUP) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[COMPACT_CBALL; CBALL_EQ_EMPTY; o_DEF; REAL_NOT_LT;
                 REAL_LT_IMP_LE] THEN
    MATCH_MP_TAC CONTINUOUS_ON_LIFT_NORM_COMPOSE THEN
    MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `ball(Cx(&0),&1)` THEN
    ASM_SIMP_TAC[HOLOMORPHIC_ON_IMP_CONTINUOUS_ON] THEN
    REWRITE_TAC[SUBSET; IN_CBALL; IN_BALL] THEN ASM_REAL_ARITH_TAC;
    REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `q0:complex` STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN
   `!w. w IN ball(Cx(&0),&1)
        ==> norm((p:complex->complex) w) <= norm(p(q0:complex))`
  ASSUME_TAC THENL
   [X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
    ASM_CASES_TAC `w = Cx(&0)` THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_SIMP_TAC[CENTRE_IN_CBALL; REAL_LT_IMP_LE];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`&1`; `&0`; `w:complex`] NOME_SURJ_BALL) THEN
    ASM_REWRITE_TAC[REAL_LT_01; real_div; REAL_MUL_LZERO; REAL_MUL_RZERO;
                    REAL_NEG_0; REAL_EXP_0; GSYM IN_UPPER_HALFPLANE] THEN
    DISCH_THEN(X_CHOOSE_THEN `z:complex` STRIP_ASSUME_TAC) THEN
    FIRST_ASSUM(X_CHOOSE_THEN `g:int^2^2` STRIP_ASSUME_TAC o
      MATCH_MP MODULAR_FUNDAMENTAL_DOMAIN_EXISTS) THEN
    SUBGOAL_THEN
     `(p:complex->complex) w = p(nome (&1) (fractional_linear g z))`
    SUBST1_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
      ASM_SMT_TAC[MODULAR_FUNDAMENTAL_DOMAIN_SUBSET_UPPER_HALFPLANE;
                    SUBSET];
      ALL_TAC] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC[GSYM COMPLEX_VEC_0; IN_CBALL_0; NORM_NOME] THEN
    REWRITE_TAC[REAL_EXP_MONO_LE; REAL_LE_NEG2; REAL_DIV_1] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP MODULAR_FUNDAMENTAL_DOMAIN_IM_HALF) THEN
    DISCH_TAC THEN
    MATCH_MP_TAC(REAL_ARITH
     `pi * &1 <= pi * (&2 * y) ==> pi <= &2 * pi * y`) THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN MP_TAC PI_POS THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`p:complex->complex`; `ball(Cx(&0),&1)`; `ball(Cx(&0),&1)`;
                 `q0:complex`] MAXIMUM_MODULUS_PRINCIPLE) THEN
  ASM_REWRITE_TAC[OPEN_BALL; CONNECTED_BALL; SUBSET_REFL] THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `q0 IN cball(Cx(&0),exp(--pi))` THEN
    REWRITE_TAC[IN_BALL; IN_CBALL] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `c:complex` THEN DISCH_TAC THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  REWRITE_TAC[GSYM COMPLEX_VEC_0; IN_BALL_0] THEN
  ASM_SIMP_TAC[NORM_NOME_LT_1; REAL_LT_01; GSYM IN_UPPER_HALFPLANE]);;

(* ------------------------------------------------------------------------- *)
(* The transformation law of a form in terms of fractional_linear.           *)
(* ------------------------------------------------------------------------- *)

let MODULAR_FORMS_FRACTIONAL_LINEAR = prove
 (`!k G f g z.
        G SUBSET group_carrier modular_group /\
        f IN modular_forms k G /\ g IN G /\ z IN upper_halfplane
        ==> f(fractional_linear g z) =
            complex_zpow (automorphy_factor g z) k * f z`,
  REWRITE_TAC[IN_MODULAR_FORMS; SUBSET] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `modular_slash k g f z = f z` MP_TAC THENL
   [ASM_SIMP_TAC[]; REWRITE_TAC[MODULAR_SLASH]] THEN
  MATCH_MP_TAC(COMPLEX_FIELD
   `~(c = Cx(&0)) ==> a / c = b ==> a = c * b`) THEN
  REWRITE_TAC[COMPLEX_ZPOW_EQ_0] THEN
  ASM_MESON_TAC[AUTOMORPHY_FACTOR_NONZERO_MODULAR]);;

(* ------------------------------------------------------------------------- *)
(* The function u cnj(v) y^k and the slash operator of weight k.             *)
(* ------------------------------------------------------------------------- *)

let MODULAR_SLASH_MUL_CNJ = prove
 (`!k g u v z.
        ~(ring_matrix_det integer_ring g = &0)
        ==> modular_slash k g u z * cnj(modular_slash k g v z) *
            Cx(Im z zpow k) =
            u(fractional_linear g z) * cnj(v(fractional_linear g z)) *
            Cx(Im(fractional_linear g z) zpow k) /
            Cx(real_of_int(ring_matrix_det integer_ring g) zpow k)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `Cx(Im(fractional_linear g z)) /
    Cx(real_of_int(ring_matrix_det integer_ring g)) =
    Cx(Im z) / (automorphy_factor g z * cnj(automorphy_factor g z))`
  ASSUME_TAC THENL
   [REWRITE_TAC[IM_FRACTIONAL_LINEAR; COMPLEX_MUL_CNJ; CX_MUL; CX_DIV;
                CX_POW] THEN
    SUBGOAL_THEN
     `~(Cx(real_of_int(ring_matrix_det integer_ring (g:int^2^2))) = Cx(&0))`
    MP_TAC THENL
     [ASM_REWRITE_TAC[CX_INJ; REAL_OF_INT_CLAUSES];
      CONV_TAC COMPLEX_FIELD];
    ALL_TAC] THEN
  REWRITE_TAC[modular_slash; CNJ_DIV; CNJ_ZPOW; CX_ZPOW;
              GSYM COMPLEX_ZPOW_DIV] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[COMPLEX_ZPOW_DIV; COMPLEX_ZPOW_MUL; complex_div;
              COMPLEX_INV_MUL] THEN
  CONV_TAC COMPLEX_RING);;

let MODULAR_SLASH_NORM_POW_2 = prove
 (`!k g u z.
        ~(ring_matrix_det integer_ring g = &0)
        ==> norm(modular_slash k g u z) pow 2 * Im z zpow k =
            norm(u(fractional_linear g z)) pow 2 *
            Im(fractional_linear g z) zpow k /
            real_of_int(ring_matrix_det integer_ring g) zpow k`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL
   [`k:int`; `g:int^2^2`; `u:complex->complex`; `u:complex->complex`;
    `z:complex`] MODULAR_SLASH_MUL_CNJ) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[COMPLEX_MUL_ASSOC; COMPLEX_MUL_CNJ] THEN
  REWRITE_TAC[GSYM CX_POW; GSYM CX_DIV; GSYM CX_MUL; CX_INJ]);;

let MODULAR_SLASH_MUL_CNJ_MODULAR = prove
 (`!k g u v z.
        g IN group_carrier modular_group
        ==> modular_slash k g u z * cnj(modular_slash k g v z) *
            Cx(Im z zpow k) =
            u(fractional_linear g z) * cnj(v(fractional_linear g z)) *
            Cx(Im(fractional_linear g z) zpow k)`,
  REWRITE_TAC[IN_MODULAR_GROUP] THEN REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`k:int`; `g:int^2^2`; `u:complex->complex`;
                `v:complex->complex`; `z:complex`] MODULAR_SLASH_MUL_CNJ) THEN
  ASM_REWRITE_TAC[INT_OF_NUM_EQ; ARITH_EQ] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[int_of_num_th; REAL_ZPOW_ONE; COMPLEX_DIV_1]);;

(* ------------------------------------------------------------------------- *)
(* Invariance of f1 cnj(f2) y^k for forms f1 and f2 of weight k.             *)
(* ------------------------------------------------------------------------- *)

let MODULAR_FORMS_MUL_CNJ_INVARIANT = prove
 (`!k G f1 f2 g z.
        G SUBSET group_carrier modular_group /\
        f1 IN modular_forms k G /\ f2 IN modular_forms k G /\
        g IN G /\ z IN upper_halfplane
        ==> f1(fractional_linear g z) * cnj(f2(fractional_linear g z)) *
            Cx(Im(fractional_linear g z) zpow k) =
            f1 z * cnj(f2 z) * Cx(Im z zpow k)`,
  REWRITE_TAC[IN_MODULAR_FORMS; SUBSET] THEN REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`k:int`; `g:int^2^2`; `f1:complex->complex`;
                `f2:complex->complex`; `z:complex`]
    MODULAR_SLASH_MUL_CNJ_MODULAR) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN REFL_TAC);;

let MODULAR_FORMS_NORM_INVARIANT = prove
 (`!k G f1 f2 g z.
        G SUBSET group_carrier modular_group /\
        f1 IN modular_forms k G /\ f2 IN modular_forms k G /\
        g IN G /\ z IN upper_halfplane
        ==> norm(f1(fractional_linear g z)) *
            norm(f2(fractional_linear g z)) *
            Im(fractional_linear g z) zpow k =
            norm(f1 z) * norm(f2 z) * Im z zpow k`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`k:int`; `G:int^2^2->bool`; `f1:complex->complex`;
                `f2:complex->complex`; `g:int^2^2`; `z:complex`]
    MODULAR_FORMS_MUL_CNJ_INVARIANT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o AP_TERM `norm:complex->real`) THEN
  REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CNJ; COMPLEX_NORM_CX;
              REAL_ABS_ZPOW] THEN
  SUBGOAL_THEN `&0 < Im z /\ &0 < Im(fractional_linear g z)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM IN_UPPER_HALFPLANE] THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC FRACTIONAL_LINEAR_MODULAR_IN_UPPER_HALFPLANE THEN
    ASM SET_TAC[];
    ASM_SIMP_TAC[REAL_ARITH `&0 < y ==> abs y = y`]]);;

(* ------------------------------------------------------------------------- *)
(* Cusp forms decay exponentially at +i oo, and |f| |g| y^k is bounded on    *)
(* the upper half-plane if f is a cusp form and g a modular form of weight   *)
(* k and level one.                                                          *)
(* ------------------------------------------------------------------------- *)

let CUSP_FORMS_EXPONENTIAL_DECAY = prove
 (`!k G f.
        sl2_t IN G /\ f IN cusp_forms k G
        ==> ?B. eventually (\z. norm(f z) <= B * exp(--(&2 * pi * Im z)))
                           at_im_posinfinity`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CUSP_FORMS_IMP_MODULAR_FORMS) THEN
  MP_TAC(ISPECL
   [`&1`; `\z. (f:complex->complex) z / nome (&1) z`;
    `\n. qcoefficient (&1) f (n + 1)`; `&0`] QSERIES_IMP_BOUNDED) THEN
  REWRITE_TAC[REAL_LT_01] THEN ANTS_TAC THENL
   [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:int`; `G:int^2^2->bool`; `f:complex->complex`]
      MODULAR_FORMS_QSERIES) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `z:complex`) THEN
    ASM_REWRITE_TAC[IN_UPPER_HALFPLANE] THEN
    DISCH_THEN(MP_TAC o SPEC `1` o MATCH_MP
     (ONCE_REWRITE_RULE[IMP_CONJ] SUMS_OFFSET)) THEN
    REWRITE_TAC[ARITH; VSUM_SING_NUMSEG; complex_pow; COMPLEX_MUL_RID] THEN
    MP_TAC(ISPECL [`k:int`; `G:int^2^2->bool`; `f:complex->complex`]
      CUSP_FORMS_QCOEFFICIENT_0) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[COMPLEX_SUB_RZERO] THEN
    MP_TAC(ISPECL
     [`1`; `\n. qcoefficient (&1) f n * nome (&1) z pow n`;
      `(f:complex->complex) z`; `0`] SUMS_REINDEX) THEN
    REWRITE_TAC[ADD_CLAUSES] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    DISCH_THEN(MP_TAC o SPEC `inv(nome (&1) z)` o
      MATCH_MP SERIES_COMPLEX_RMUL) THEN
    REWRITE_TAC[complex_div] THEN
    MATCH_MP_TAC(MESON[]
     `(f:num->complex) = g ==> (f sums l) s ==> (g sums l) s`) THEN
    REWRITE_TAC[FUN_EQ_THM; COMPLEX_POW_ADD; COMPLEX_POW_1] THEN
    X_GEN_TAC `n:num` THEN MP_TAC(SPECL [`&1`; `z:complex`] NOME_NZ) THEN
    CONV_TAC COMPLEX_FIELD;
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `B:real` THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
    X_GEN_TAC `z:complex` THEN
    REWRITE_TAC[COMPLEX_NORM_DIV; NORM_NOME; REAL_DIV_1] THEN
    SIMP_TAC[REAL_LE_LDIV_EQ; REAL_EXP_POS_LT]]);;

let CUSP_FORMS_MUL_BOUNDED = prove
 (`!k f g.
        f IN cusp_forms k (group_carrier modular_group) /\
        g IN modular_forms k (group_carrier modular_group)
        ==> ?B. !z. z IN upper_halfplane
                    ==> norm(f z) * norm(g z) * Im z zpow k <= B`,
  let lemma1 = prove
   (`!n x. &0 <= x ==> x pow n <= &n pow n * exp x`,
    REPEAT STRIP_TAC THEN ASM_CASES_TAC `n = 0` THENL
     [ASM_REWRITE_TAC[real_pow; REAL_MUL_LID] THEN
      MP_TAC(SPEC `x:real` REAL_EXP_LE_X) THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 < (&n:real)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[REAL_OF_NUM_LT; LT_NZ]; ALL_TAC] THEN
    SUBGOAL_THEN `exp x = exp(x / &n) pow n` SUBST1_TAC THENL
     [REWRITE_TAC[GSYM REAL_EXP_N] THEN AP_TERM_TAC THEN
      UNDISCH_TAC `&0 < (&n:real)` THEN CONV_TAC REAL_FIELD;
      ALL_TAC] THEN
    REWRITE_TAC[GSYM REAL_POW_MUL] THEN MATCH_MP_TAC REAL_POW_LE2 THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `x = &n * x / &n`
     (fun th -> GEN_REWRITE_TAC LAND_CONV [th])
    THENL
     [UNDISCH_TAC `&0 < (&n:real)` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LE_LMUL_EQ] THEN
    MP_TAC(SPEC `x / &n` REAL_EXP_LE_X) THEN REAL_ARITH_TAC)
  and lemma2 = prove
   (`!y k. &1 / &2 <= y ==> y zpow k <= (&4 * y) pow (num_of_int(abs k))`,
    GEN_TAC THEN
    REWRITE_TAC[FORALL_INT_CASES; REAL_ZPOW_POW; INT_ABS_NEG; INT_ABS_NUM;
                NUM_OF_INT_OF_NUM] THEN
    CONJ_TAC THEN X_GEN_TAC `n:num` THEN DISCH_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC;
      REWRITE_TAC[GSYM REAL_POW_INV] THEN MATCH_MP_TAC REAL_POW_LE2 THEN
      REWRITE_TAC[REAL_LE_INV_EQ] THEN
      MP_TAC(SPECL [`&1 / &2`; `y:real`] REAL_LE_INV2) THEN
      CONV_TAC REAL_RAT_REDUCE_CONV THEN ASM_REAL_ARITH_TAC])
  and lemma3 = prove
   (`!k G f t.
          f IN modular_forms k G
          ==> ?D. !z. z IN modular_fundamental_domain /\ Im z <= t
                      ==> norm(f z) <= D`,
    REWRITE_TAC[IN_MODULAR_FORMS] THEN REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`f:complex->complex`;
      `{z | z IN modular_fundamental_domain /\ Im z <= t}`]
     COMPACT_CONTINUOUS_IMAGE) THEN
    REWRITE_TAC[COMPACT_MODULAR_FUNDAMENTAL_DOMAIN_IM_LE] THEN ANTS_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `upper_halfplane` THEN
      ASM_SIMP_TAC[HOLOMORPHIC_ON_IMP_CONTINUOUS_ON] THEN
      MP_TAC MODULAR_FUNDAMENTAL_DOMAIN_SUBSET_UPPER_HALFPLANE THEN
      SET_TAC[];
      DISCH_THEN(MP_TAC o MATCH_MP COMPACT_IMP_BOUNDED) THEN
      REWRITE_TAC[bounded; FORALL_IN_IMAGE; IN_ELIM_THM]]) in
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CUSP_FORMS_IMP_MODULAR_FORMS) THEN
  MP_TAC(ISPECL [`k:int`; `group_carrier modular_group`; `f:complex->complex`]
    CUSP_FORMS_EXPONENTIAL_DECAY) THEN
  ASM_REWRITE_TAC[MODULAR_GROUP_GENERATORS; EVENTUALLY_AT_IM_POSINFINITY] THEN
  DISCH_THEN(X_CHOOSE_THEN `B1:real` (X_CHOOSE_TAC `b1:real`)) THEN
  MP_TAC(ISPECL [`k:int`; `group_carrier modular_group`; `g:complex->complex`]
    MODULAR_FORMS_BOUNDED) THEN
  ASM_REWRITE_TAC[EVENTUALLY_AT_IM_POSINFINITY] THEN
  DISCH_THEN(X_CHOOSE_THEN `B2:real` (X_CHOOSE_TAC `b2:real`)) THEN
  ABBREV_TAC `c = max b1 b2` THEN
  ABBREV_TAC `n = num_of_int(abs(k:int))` THEN
  MP_TAC(ISPECL [`k:int`; `group_carrier modular_group`; `f:complex->complex`;
                 `c:real`] lemma3) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `D1:real`) THEN
  MP_TAC(ISPECL [`k:int`; `group_carrier modular_group`; `g:complex->complex`;
                 `c:real`] lemma3) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `D2:real`) THEN
  SUBGOAL_THEN
   `!w. w IN modular_fundamental_domain
        ==> norm((f:complex->complex) w) * norm((g:complex->complex) w) *
            Im w zpow k <=
            max (abs B1 * abs B2 * &n pow n)
                (abs D1 * abs D2 * (&4 * abs c) pow n)`
  ASSUME_TAC THENL
   [X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULAR_FUNDAMENTAL_DOMAIN_IM_HALF) THEN
    MP_TAC(SPECL [`Im w`; `k:int`] lemma2) THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `&0 <= Im w zpow k` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_ZPOW_LE THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_CASES_TAC `c <= Im w` THENL
     [MATCH_MP_TAC(REAL_ARITH `x <= a ==> x <= max a b`) THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC
       `(abs B1 * exp(--(&2 * pi * Im w))) *
        abs B2 * (&4 * Im w) pow n` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC[NORM_POS_LE] THEN
        REPEAT CONJ_TAC THENL
         [MATCH_MP_TAC REAL_LE_TRANS THEN
          EXISTS_TAC `B1 * exp(--(&2 * pi * Im w))` THEN CONJ_TAC THENL
           [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
            MATCH_MP_TAC REAL_LE_RMUL THEN
            REWRITE_TAC[REAL_EXP_POS_LE] THEN REAL_ARITH_TAC];
          MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[NORM_POS_LE];
          MATCH_MP_TAC REAL_LE_MUL2 THEN
          ASM_REWRITE_TAC[NORM_POS_LE] THEN
          MATCH_MP_TAC(REAL_ARITH `x <= b ==> x <= abs b`) THEN
          FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC];
        GEN_REWRITE_TAC LAND_CONV
         [REAL_RING `(a * e:real) * b * p = (a * b) * e * p`] THEN
        GEN_REWRITE_TAC RAND_CONV [REAL_MUL_ASSOC] THEN
        MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
         [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_ABS_POS];
          ALL_TAC] THEN
        MATCH_MP_TAC REAL_LE_TRANS THEN
        EXISTS_TAC
         `exp(--(&2 * pi * Im w)) * &n pow n * exp(&4 * Im w)` THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN
          MATCH_MP_TAC lemma1 THEN ASM_REAL_ARITH_TAC;
          GEN_REWRITE_TAC LAND_CONV
           [REAL_RING `(e1:real) * p * e2 = p * e1 * e2`] THEN
          REWRITE_TAC[GSYM REAL_EXP_ADD] THEN
          GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
          MATCH_MP_TAC REAL_LE_LMUL THEN
          SIMP_TAC[REAL_POW_LE; REAL_POS] THEN
          GEN_REWRITE_TAC RAND_CONV [GSYM REAL_EXP_0] THEN
          REWRITE_TAC[REAL_EXP_MONO_LE] THEN
          MP_TAC(SPECL [`&2`; `pi`; `Im w`] REAL_LE_RMUL) THEN
          MP_TAC PI_APPROX_32 THEN ASM_REAL_ARITH_TAC]];
      MATCH_MP_TAC(REAL_ARITH `x <= b ==> x <= max a b`) THEN
      SUBGOAL_THEN
       `norm((f:complex->complex) w) <= D1 /\
        norm((g:complex->complex) w) <= D2`
      STRIP_ASSUME_TAC THENL
       [CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
        ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC[NORM_POS_LE] THEN
      REPEAT CONJ_TAC THENL
       [ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[NORM_POS_LE];
        MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[NORM_POS_LE] THEN
        CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
        MATCH_MP_TAC REAL_LE_TRANS THEN
        EXISTS_TAC `(&4 * Im w) pow n` THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC]];
    ALL_TAC] THEN
  EXISTS_TAC
   `max (abs B1 * abs B2 * &n pow n)
        (abs D1 * abs D2 * (&4 * abs c) pow n)` THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  MP_TAC(SPEC `z:complex` MODULAR_FUNDAMENTAL_DOMAIN_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `h:int^2^2` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`k:int`; `group_carrier modular_group`; `f:complex->complex`;
    `g:complex->complex`; `h:int^2^2`; `z:complex`]
   MODULAR_FORMS_NORM_INVARIANT) THEN
  ASM_REWRITE_TAC[SUBSET_REFL] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let CUSP_FORMS_NORM_POW_2_BOUNDED = prove
 (`!k f. f IN cusp_forms k (group_carrier modular_group)
         ==> ?B. !z. z IN upper_halfplane
                     ==> norm(f z) pow 2 * Im z zpow k <= B`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`k:int`; `f:complex->complex`; `f:complex->complex`]
    CUSP_FORMS_MUL_BOUNDED) THEN
  ASM_SIMP_TAC[CUSP_FORMS_IMP_MODULAR_FORMS] THEN
  REWRITE_TAC[REAL_POW_2; GSYM REAL_MUL_ASSOC]);;

(* ------------------------------------------------------------------------- *)
(* Growth of forms of level one on the upper half-plane, and of their        *)
(* q-coefficients. On the fundamental domain a form is bounded, since its    *)
(* q-series gives f(z) - a(0) = O(|q|) uniformly for Im z >= 1/2             *)
(* (QSERIES_TAIL_BOUND), and every point of the upper half-plane is          *)
(* equivalent to one of the fundamental domain                               *)
(* (MODULAR_FUNDAMENTAL_DOMAIN_EXISTS), with an automorphy factor of norm at *)
(* least min(1, Im z) (NORM_AUTOMORPHY_FACTOR_LOWER_BOUND); this gives the   *)
(* growth bound. Cauchy's inequality on the line Im z = 1 / n                *)
(* (QSERIES_COEFFICIENT_BOUND) then gives the bounds for the coefficients,   *)
(* for cusp forms from the bound for |f|^2 y^k above.                        *)
(* ------------------------------------------------------------------------- *)

let MODULAR_FORMS_GROWTH = prove
 (`!k f. f IN modular_forms (&k) (group_carrier modular_group)
         ==> ?C. !z. z IN upper_halfplane
                     ==> norm(f z) <= C * max (&1) (inv(Im z) pow k)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`&1`; `f:complex->complex`; `qcoefficient (&1) f`; `&0`; `&1 / &2`]
   QSERIES_TAIL_BOUND) THEN
  ANTS_TAC THENL
   [CONV_TAC REAL_RAT_REDUCE_CONV THEN
    REWRITE_TAC[GSYM IN_UPPER_HALFPLANE] THEN
    MATCH_MP_TAC MODULAR_FORMS_QSERIES THEN
    MAP_EVERY EXISTS_TAC [`&k:int`; `group_carrier modular_group`] THEN
    ASM_REWRITE_TAC[MODULAR_GROUP_GENERATORS];
    DISCH_THEN(X_CHOOSE_TAC `C:real`)] THEN
  EXISTS_TAC `norm(qcoefficient (&1) f 0) + abs C` THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  MP_TAC(SPEC `z:complex` MODULAR_FUNDAMENTAL_DOMAIN_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:int^2^2` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`&k:int`; `group_carrier modular_group`; `f:complex->complex`;
    `g:int^2^2`; `z:complex`] MODULAR_FORMS_FRACTIONAL_LINEAR) THEN
  ASM_REWRITE_TAC[SUBSET_REFL; COMPLEX_ZPOW_NUM] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `norm(f(fractional_linear g z):complex) <=
    norm(qcoefficient (&1) f 0) + abs C`
  MP_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `fractional_linear g z`) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULAR_FUNDAMENTAL_DOMAIN_IM_HALF) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`&1`; `fractional_linear g z`] NORM_NOME_LT_1) THEN
    REWRITE_TAC[REAL_LT_01] THEN
    SUBGOAL_THEN `&0 < Im(fractional_linear g z)`
     (fun th -> REWRITE_TAC[th]) THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    DISCH_TAC THEN
    MATCH_MP_TAC(NORM_ARITH
     `x <= c ==> norm(w - a) <= x ==> norm w <= norm a + c`) THEN
    MATCH_MP_TAC(REAL_ARITH `abs x <= c * &1 ==> x <= c`) THEN
    REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_NORM] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_POW] THEN
  MP_TAC(SPECL [`g:int^2^2`; `z:complex`]
    NORM_AUTOMORPHY_FACTOR_LOWER_BOUND) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[IN_UPPER_HALFPLANE]) THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY ABBREV_TAC
   [`j = norm(automorphy_factor g z)`;
    `M = norm(qcoefficient (&1) f 0) + abs C`;
    `y = Im z`; `w = norm((f:complex->complex) z)`] THEN
  SUBGOAL_THEN `&0 <= w` ASSUME_TAC THENL
   [EXPAND_TAC "w" THEN REWRITE_TAC[NORM_POS_LE]; ALL_TAC] THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `&0 < j` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < j pow k` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_POW_LT]; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(M:real) * inv(j pow k)` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[GSYM real_div; REAL_LE_RDIV_EQ] THEN
    ASM_MESON_TAC[REAL_MUL_SYM];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(j:real) pow k * w` THEN
    ASM_SIMP_TAC[REAL_LE_MUL; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_INV_POW] THEN
  DISJ_CASES_TAC(REAL_ARITH `&1 <= j \/ j < &1`) THENL
   [MATCH_MP_TAC(REAL_ARITH `x <= &1 ==> x <= max (&1) y`) THEN
    MATCH_MP_TAC REAL_POW_1_LE THEN
    ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LT_IMP_LE; REAL_INV_LE_1];
    MATCH_MP_TAC(REAL_ARITH `x <= y ==> x <= max (&1) y`) THEN
    MATCH_MP_TAC REAL_POW_LE2 THEN
    ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LT_IMP_LE] THEN
    MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REAL_ARITH_TAC]);;

let MODULAR_FORMS_QCOEFFICIENT_BOUND = prove
 (`!k f. f IN modular_forms (&k) (group_carrier modular_group)
         ==> ?C. !n. 1 <= n ==> norm(qcoefficient (&1) f n) <= C * &n pow k`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_TAC `C:real` o MATCH_MP MODULAR_FORMS_GROWTH) THEN
  EXISTS_TAC `abs C * exp(&2 * pi)` THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < &n /\ &1 <= &n` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_OF_NUM_LT; REAL_OF_NUM_LE; LE_1]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`&1`; `f:complex->complex`; `qcoefficient (&1) f`; `&0`;
    `abs C * &n pow k`; `inv(&n)`; `n:num`] QSERIES_COEFFICIENT_BOUND) THEN
  ASM_SIMP_TAC[REAL_LT_01; REAL_LT_INV_EQ; REAL_DIV_1; REAL_MUL_RINV;
               REAL_LT_IMP_NZ; REAL_MUL_RID] THEN
  ANTS_TAC THENL [ALL_TAC; REAL_ARITH_TAC] THEN CONJ_TAC THENL
   [REWRITE_TAC[GSYM IN_UPPER_HALFPLANE] THEN
    MATCH_MP_TAC MODULAR_FORMS_QSERIES THEN
    MAP_EVERY EXISTS_TAC [`&k:int`; `group_carrier modular_group`] THEN
    ASM_REWRITE_TAC[MODULAR_GROUP_GENERATORS];
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `z:complex`) THEN
    ASM_REWRITE_TAC[IN_UPPER_HALFPLANE; REAL_LT_INV_EQ; REAL_INV_INV] THEN
    MATCH_MP_TAC(REAL_ARITH `y <= b ==> x <= y ==> x <= b`) THEN
    SUBGOAL_THEN `max (&1) (&n pow k) = &n pow k` SUBST1_TAC THENL
     [MATCH_MP_TAC(REAL_ARITH `&1 <= p ==> max (&1) p = p`) THEN
      ASM_SIMP_TAC[REAL_POW_LE_1];
      MATCH_MP_TAC REAL_LE_RMUL THEN
      ASM_SIMP_TAC[REAL_POW_LE; REAL_LT_IMP_LE] THEN REAL_ARITH_TAC]]);;

let CUSP_FORMS_QCOEFFICIENT_BOUND = prove
 (`!k f. f IN cusp_forms (&k) (group_carrier modular_group)
         ==> ?C. !n. 1 <= n
                     ==> norm(qcoefficient (&1) f n) pow 2 <= C * &n pow k`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_TAC `C:real` o REWRITE_RULE[REAL_ZPOW_NUM] o
    MATCH_MP CUSP_FORMS_NORM_POW_2_BOUNDED) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CUSP_FORMS_IMP_MODULAR_FORMS) THEN
  EXISTS_TAC `C * exp(&2 * pi) pow 2` THEN X_GEN_TAC `n:num` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `&0 < &n` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_OF_NUM_LT; LE_1]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. Im z = inv(&n)
        ==> norm((f:complex->complex) z) pow 2 <= C * &n pow k`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `z:complex`) THEN
    ASM_REWRITE_TAC[IN_UPPER_HALFPLANE; REAL_LT_INV_EQ; REAL_POW_INV] THEN
    ASM_SIMP_TAC[GSYM real_div; REAL_LE_LDIV_EQ; REAL_POW_LT];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= C * &n pow k` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `ii * Cx(inv(&n))`) THEN
    REWRITE_TAC[IM_MUL_II; RE_CX] THEN
    MATCH_MP_TAC(REAL_ARITH `&0 <= x ==> x <= y ==> &0 <= y`) THEN
    REWRITE_TAC[REAL_LE_POW_2];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`&1`; `f:complex->complex`; `qcoefficient (&1) f`; `&0`;
    `sqrt(C * &n pow k)`; `inv(&n)`; `n:num`] QSERIES_COEFFICIENT_BOUND) THEN
  ASM_SIMP_TAC[REAL_LT_01; REAL_LT_INV_EQ; REAL_DIV_1; REAL_MUL_RINV;
               REAL_LT_IMP_NZ; REAL_MUL_RID] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[GSYM IN_UPPER_HALFPLANE] THEN
      MATCH_MP_TAC MODULAR_FORMS_QSERIES THEN
      MAP_EVERY EXISTS_TAC [`&k:int`; `group_carrier modular_group`] THEN
      ASM_REWRITE_TAC[MODULAR_GROUP_GENERATORS];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_RSQRT THEN ASM_SIMP_TAC[]];
    DISCH_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `(sqrt(C * &n pow k) * exp(&2 * pi)) pow 2` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[NORM_POS_LE];
      ASM_SIMP_TAC[REAL_POW_MUL; SQRT_POW_2] THEN REAL_ARITH_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* If T is in G, a form that does not vanish identically on the upper        *)
(* half-plane has a first q-coefficient that is not zero.                    *)
(* ------------------------------------------------------------------------- *)

let MODULAR_FORMS_FIRST_QCOEFFICIENT = prove
 (`!k G f. sl2_t IN G /\ f IN modular_forms k G /\
           ~(!z. z IN upper_halfplane ==> f z = Cx(&0))
           ==> ?m. (!n. n < m ==> qcoefficient (&1) f n = Cx(&0)) /\
                   ~(qcoefficient (&1) f m = Cx(&0))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`k:int`; `G:int^2^2->bool`; `f:complex->complex`]
    MODULAR_FORMS_EQ_0) THEN
  ASM_REWRITE_TAC[NOT_FORALL_THM] THEN
  GEN_REWRITE_TAC LAND_CONV [num_WOP] THEN
  MATCH_MP_TAC MONO_EXISTS THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The coefficients of a finite sum of forms, and combinations with integer  *)
(* coefficients of forms that have integer coefficients, for the forms of    *)
(* any weight for a set G of matrices that contains sl2_t.                   *)
(* ------------------------------------------------------------------------- *)

let QCOEFFICIENT_MODULAR_FORMS_VSUM = prove
 (`!k G (f:A->complex->complex) s n.
        sl2_t IN G /\ FINITE s /\ (!i. i IN s ==> f i IN modular_forms k G)
        ==> qcoefficient (&1) (\z. vsum s (\i. f i z)) n =
            vsum s (\i. qcoefficient (&1) (f i) n)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN DISCH_TAC THEN
  SPEC_TAC(`s:A->bool`,`s:A->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[VSUM_CLAUSES; FORALL_IN_INSERT] THEN CONJ_TAC THENL
   [SIMP_TAC[COMPLEX_VEC_0; QCOEFFICIENT_CONST; REAL_LT_01; COND_ID];
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:int`; `G:int^2^2->bool`; `(f:A->complex->complex) x`;
      `\z. vsum s (\i. (f:A->complex->complex) i z)`; `n:num`]
     QCOEFFICIENT_MODULAR_FORMS_ADD) THEN
    ASM_SIMP_TAC[MODULAR_FORMS_VSUM]]);;

let INTEGER_QCOEFFICIENT_MODULAR_FORMS_VSUM = prove
 (`!k G (f:A->complex->complex) c s.
        sl2_t IN G /\ FINITE s /\
        (!i. i IN s
             ==> integer(c i) /\ f i IN modular_forms k G /\
                 !n. ?x. integer x /\ qcoefficient (&1) (f i) n = Cx x)
        ==> !n. ?x. integer x /\
                    qcoefficient (&1) (\z. vsum s (\i. Cx(c i) * f i z)) n =
                    Cx x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:int`; `G:int^2^2->bool`;
    `\i z. Cx(c i) * (f:A->complex->complex) i z`; `s:A->bool`; `n:num`]
   QCOEFFICIENT_MODULAR_FORMS_VSUM) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC MODULAR_FORMS_CMUL THEN ASM_SIMP_TAC[ETA_AX];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC INTEGER_VSUM_CX THEN X_GEN_TAC `i:A` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`k:int`; `G:int^2^2->bool`; `Cx(c(i:A))`; `(f:A->complex->complex) i`;
    `n:num`] QCOEFFICIENT_MODULAR_FORMS_CMUL) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `i:A`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (MP_TAC o SPEC `n:num` o CONJUNCT2)) THEN
  DISCH_THEN(X_CHOOSE_THEN `x:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `(c:A->real) i * x` THEN
  ASM_SIMP_TAC[CX_MUL; INTEGER_MUL]);;

(* ------------------------------------------------------------------------- *)
(* If T is in G, a form whose coefficients of positive index vanish is       *)
(* constant on the upper half-plane.                                         *)
(* ------------------------------------------------------------------------- *)

let MODULAR_FORMS_QCOEFFICIENT_CONSTANT = prove
 (`!k G f.
        sl2_t IN G /\ f IN modular_forms k G /\
        (!n. ~(n = 0) ==> qcoefficient (&1) f n = Cx(&0))
        ==> !z. z IN upper_halfplane ==> f z = qcoefficient (&1) f 0`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SERIES_UNIQUE THEN
  EXISTS_TAC `\n. qcoefficient (&1) f n * nome (&1) z pow n` THEN
  EXISTS_TAC `from 0` THEN CONJ_TAC THENL
   [ASM_MESON_TAC[MODULAR_FORMS_QSERIES]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(\n. qcoefficient (&1) f n * nome (&1) z pow n) =
    (\n. (if n = 0 then qcoefficient (&1) f 0 else Cx(&0)) *
         nome (&1) z pow n)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `n:num` THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[];
    REWRITE_TAC[QSERIES_CONST]]);;

(* ------------------------------------------------------------------------- *)
(* More on the slash operator: finite products of functions, functions       *)
(* vanishing after a slash, and, for a function that is invariant under a    *)
(* set G of matrices of the modular group, the slash by two matrices of the  *)
(* same coset G x and the slash by a product g x h with g in G.              *)
(* ------------------------------------------------------------------------- *)

let MODULAR_SLASH_CPRODUCT = prove
 (`!k g (f:A->complex->complex) s z.
        FINITE s /\ ~(automorphy_factor g z = Cx(&0))
        ==> modular_slash (k * &(CARD s)) g (\z. cproduct s (\i. f i z)) z =
            cproduct s (\i. modular_slash k g (f i) z)`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[CPRODUCT_CLAUSES; CARD_CLAUSES] THEN CONJ_TAC THENL
   [REWRITE_TAC[INT_MUL_RZERO; modular_slash; COMPLEX_ZPOW_0; COMPLEX_DIV_1];
    REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM INT_OF_NUM_SUC] THEN
    SUBGOAL_THEN `k * (&(CARD(s:A->bool)) + &1):int = k + k * &(CARD s)`
    SUBST1_TAC THENL [INT_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k:int`; `k * &(CARD(s:A->bool)):int`; `g:int^2^2`;
      `(f:A->complex->complex) x`;
      `\z. cproduct s (\i:A. (f:A->complex->complex) i z)`; `z:complex`]
     MODULAR_SLASH_PRODUCT) THEN
    ASM_SIMP_TAC[ETA_AX]]);;

let MODULAR_SLASH_EQ_0 = prove
 (`!k g f.
        g IN group_carrier modular_group /\
        (!z. z IN upper_halfplane ==> modular_slash k g f z = Cx(&0))
        ==> !z. z IN upper_halfplane ==> f z = Cx(&0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`k:int`; `g:int^2^2`; `f:complex->complex`; `z:complex`]
    MODULAR_SLASH_INV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  GEN_REWRITE_TAC LAND_CONV [MODULAR_SLASH] THEN
  REWRITE_TAC[complex_div; COMPLEX_ENTIRE] THEN DISJ1_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_SIMP_TAC[FRACTIONAL_LINEAR_MODULAR_IN_UPPER_HALFPLANE; GROUP_INV]);;

let MODULAR_SLASH_RIGHT_COSET = prove
 (`!k G f x y z.
        G SUBSET group_carrier modular_group /\
        (!g w. g IN G /\ w IN upper_halfplane
               ==> modular_slash k g f w = f w) /\
        x IN group_carrier modular_group /\
        y IN right_coset modular_group G x /\ z IN upper_halfplane
        ==> modular_slash k y f z = modular_slash k x f z`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[right_coset; group_setmul; IN_ELIM_THM; IN_SING; SUBSET] THEN
  REWRITE_TAC[LEFT_AND_EXISTS_THM; RIGHT_AND_EXISTS_THM;
              LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`g:int^2^2`; `x':int^2^2`] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[MODULAR_SLASH_MUL_MODULAR] THEN
  MATCH_MP_TAC MODULAR_SLASH_EQ THEN ASM_SIMP_TAC[]);;

let MODULAR_SLASH_MUL_MUL_INVARIANT = prove
 (`!k G f g x h z.
        G SUBSET group_carrier modular_group /\
        (!g w. g IN G /\ w IN upper_halfplane
               ==> modular_slash k g f w = f w) /\
        g IN G /\ x IN group_carrier modular_group /\
        h IN group_carrier modular_group /\ z IN upper_halfplane
        ==> modular_slash k
              (group_mul modular_group g (group_mul modular_group x h)) f z =
            modular_slash k h (modular_slash k x f) z`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SUBSET] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[MODULAR_SLASH_MUL_MODULAR; GROUP_MUL] THEN
  MATCH_MP_TAC MODULAR_SLASH_EQ THEN ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC MODULAR_SLASH_EQ THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Further facts on the slash operator: the function |u| |v| y^k transforms  *)
(* under the slash by an element of the modular group like a function of     *)
(* weight 0; the slash by a scalar multiple of a matrix; the slash by h m    *)
(* for a function that is invariant under a set G of matrices of the modular *)
(* group and h in G; the slash by an integer matrix of positive determinant  *)
(* respects equality on the upper half-plane; and invariance under a set of  *)
(* matrices of the modular group gives invariance under the subgroup that    *)
(* they generate.                                                            *)
(* ------------------------------------------------------------------------- *)

let MODULAR_SLASH_NORM_MODULAR = prove
 (`!k g u v z.
        g IN group_carrier modular_group /\ z IN upper_halfplane
        ==> norm(modular_slash k g u z) * norm(modular_slash k g v z) *
            Im z zpow k =
            norm(u(fractional_linear g z)) * norm(v(fractional_linear g z)) *
            Im(fractional_linear g z) zpow k`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`k:int`; `g:int^2^2`; `u:complex->complex`;
                `v:complex->complex`; `z:complex`]
    MODULAR_SLASH_MUL_CNJ_MODULAR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o AP_TERM `norm:complex->real`) THEN
  REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CNJ; COMPLEX_NORM_CX;
              REAL_ABS_ZPOW] THEN
  SUBGOAL_THEN `&0 < Im z /\ &0 < Im(fractional_linear g z)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM IN_UPPER_HALFPLANE] THEN
    ASM_SIMP_TAC[FRACTIONAL_LINEAR_MODULAR_IN_UPPER_HALFPLANE];
    ASM_SIMP_TAC[REAL_ARITH `&0 < y ==> abs y = y`]]);;

let MODULAR_SLASH_SCALAR_MUL = prove
 (`!k c g f z.
        ~(c = &0)
        ==> modular_slash k
              (ring_matrix_mul integer_ring
                (ring_matrix_scalar integer_ring c) g) f z =
            modular_slash k g f z / complex_zpow (Cx(real_of_int c)) k`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[modular_slash; FRACTIONAL_LINEAR_SCALAR_MUL;
               AUTOMORPHY_FACTOR_SCALAR_MUL] THEN
  REWRITE_TAC[COMPLEX_ZPOW_MUL; complex_div; COMPLEX_INV_MUL] THEN
  REWRITE_TAC[COMPLEX_MUL_AC]);;

let MODULAR_SLASH_MUL_INVARIANT_GEN = prove
 (`!k G f h m z.
        G SUBSET group_carrier modular_group /\
        (!g w. g IN G /\ w IN upper_halfplane
               ==> modular_slash k g f w = f w) /\
        h IN G /\ &0 < ring_matrix_det integer_ring m /\
        z IN upper_halfplane
        ==> modular_slash k (ring_matrix_mul integer_ring h m) f z =
            modular_slash k m f z`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SUBSET; IN_MODULAR_GROUP] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL
   [`k:int`; `h:int^2^2`; `m:int^2^2`; `f:complex->complex`; `z:complex`]
   MODULAR_SLASH_MUL) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[INT_LT_01]; DISCH_THEN SUBST1_TAC] THEN
  GEN_REWRITE_TAC BINOP_CONV [MODULAR_SLASH] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_SIMP_TAC[FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE]);;

let MODULAR_SLASH_EQ_GEN = prove
 (`!k g f f' z.
        &0 < ring_matrix_det integer_ring g /\ z IN upper_halfplane /\
        (!w. w IN upper_halfplane ==> f' w = f w)
        ==> modular_slash k g f' z = modular_slash k g f z`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[modular_slash] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_SIMP_TAC[FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE]);;

let MODULAR_SLASH_INVARIANT_SUBGROUP_GENERATED = prove
 (`!k f s.
        (!g z. g IN group_carrier modular_group /\ g IN s /\
               z IN upper_halfplane
               ==> modular_slash k g f z = f z)
        ==> !g z. g IN group_carrier(subgroup_generated modular_group s) /\
                  z IN upper_halfplane
                  ==> modular_slash k g f z = f z`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  MATCH_MP_TAC SUBGROUP_GENERATED_INDUCT_STRONG THEN
  REWRITE_TAC[MODULAR_GROUP_ID; MODULAR_SLASH_ID] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[]; POP_ASSUM(K ALL_TAC)] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `g:int^2^2` THEN STRIP_TAC THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `fractional_linear (group_inv modular_group g) z IN upper_halfplane`
    ASSUME_TAC THENL
     [MATCH_MP_TAC FRACTIONAL_LINEAR_MODULAR_IN_UPPER_HALFPLANE THEN
      ASM_SIMP_TAC[GROUP_INV];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `modular_slash k (group_inv modular_group g) f z =
      modular_slash k (group_inv modular_group g) (modular_slash k g f) z`
    SUBST1_TAC THENL
     [GEN_REWRITE_TAC BINOP_CONV [MODULAR_SLASH] THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN
      CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[MODULAR_SLASH_INV]];
    MAP_EVERY X_GEN_TAC [`g:int^2^2`; `h:int^2^2`] THEN STRIP_TAC THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[MODULAR_SLASH_MUL_MODULAR] THEN
    SUBGOAL_THEN `fractional_linear h z IN upper_halfplane` ASSUME_TAC THENL
     [ASM_SIMP_TAC[FRACTIONAL_LINEAR_MODULAR_IN_UPPER_HALFPLANE];
      ALL_TAC] THEN
    GEN_REWRITE_TAC LAND_CONV [MODULAR_SLASH] THEN ASM_SIMP_TAC[] THEN
    REWRITE_TAC[GSYM MODULAR_SLASH] THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The maps f(z) |-> f(d z), d > 0: the slash by                             *)
(* ring_mat2 (&d) (&0) (&0) (&1) in any weight. The map is injective on      *)
(* functions on the upper half-plane, and for a form f on a set G containing *)
(* T the coefficient of index m of f(d z) is that of f of index m DIV d if d *)
(* divides m, and 0 otherwise.                                               *)
(* ------------------------------------------------------------------------- *)

let MODULAR_SLASH_DILATION = prove
 (`!k d f. modular_slash k (ring_mat2 (&d) (&0) (&0) (&1)) f =
           \z. f(Cx(&d) * z)`,
  REWRITE_TAC[FUN_EQ_THM; MODULAR_SLASH_UPPER_TRIANGULAR; int_of_num_th] THEN
  REWRITE_TAC[COMPLEX_ADD_RID; COMPLEX_DIV_1; COMPLEX_ZPOW_ONE]);;

let DILATION_IN_UPPER_HALFPLANE = prove
 (`!d z. ~(d = 0)
         ==> (Cx(&d) * z IN upper_halfplane <=> z IN upper_halfplane)`,
  SIMP_TAC[IN_UPPER_HALFPLANE; IM_MUL_CX; REAL_LT_MUL_EQ; REAL_OF_NUM_LT;
           LT_NZ]);;

let QCOEFFICIENT_MODULAR_FORMS_DILATION = prove
 (`!k G d f m.
        sl2_t IN G /\ f IN modular_forms k G /\ ~(d = 0)
        ==> qcoefficient (&1) (\z. f(Cx(&d) * z)) m =
            if d divides m then qcoefficient (&1) f (m DIV d) else Cx(&0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`&1`; `f:complex->complex`; `qcoefficient (&1) f`; `&0`; `d:num`]
   QCOEFFICIENT_NUM_DILATION) THEN
  ASM_REWRITE_TAC[REAL_LT_01; GSYM IN_UPPER_HALFPLANE] THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC MODULAR_FORMS_QSERIES THEN
    MAP_EVERY EXISTS_TAC [`k:int`; `G:int^2^2->bool`] THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(fun th -> REWRITE_TAC[th])]);;

let MODULAR_DILATION_EQ = prove
 (`!d (f:complex->A) g.
        ~(d = 0)
        ==> ((!z. z IN upper_halfplane ==> f(Cx(&d) * z) = g(Cx(&d) * z)) <=>
             (!z. z IN upper_halfplane ==> f z = g z))`,
  REPEAT STRIP_TAC THEN EQ_TAC THEN DISCH_TAC THEN X_GEN_TAC `z:complex` THEN
  DISCH_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `z / Cx(&d)`) THEN
    ASM_SIMP_TAC[COMPLEX_DIV_LMUL; CX_INJ; REAL_OF_NUM_EQ] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    MP_TAC(SPECL [`d:num`; `z / Cx(&d)`] DILATION_IN_UPPER_HALFPLANE) THEN
    ASM_SIMP_TAC[COMPLEX_DIV_LMUL; CX_INJ; REAL_OF_NUM_EQ];
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[DILATION_IN_UPPER_HALFPLANE]]);;

let MODULAR_DILATION_EQ_0 = prove
 (`!d f. ~(d = 0)
         ==> ((!z. z IN upper_halfplane ==> f(Cx(&d) * z) = Cx(&0)) <=>
              (!z. z IN upper_halfplane ==> f z = Cx(&0)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`d:num`; `f:complex->complex`; `\z:complex. Cx(&0)`]
    MODULAR_DILATION_EQ) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* If the expansion of a form f starts at the index s, that of its power     *)
(* with the exponent m starts at m s.                                        *)
(* ------------------------------------------------------------------------- *)

let QCOEFFICIENT_MODULAR_FORMS_POW_LOW = prove
 (`!k G f s m.
        G SUBSET group_carrier modular_group /\ sl2_t IN G /\
        f IN modular_forms k G /\
        (!j. j < s ==> qcoefficient (&1) f j = Cx(&0))
        ==> !j. j < m * s ==> qcoefficient (&1) (\z. f z pow m) j = Cx(&0)`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN STRIP_TAC THEN
  INDUCT_TAC THEN REWRITE_TAC[MULT_CLAUSES; LT] THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN REWRITE_TAC[complex_pow] THEN
  MP_TAC(ISPECL
   [`k:int`; `&m * k:int`; `G:int^2^2->bool`; `f:complex->complex`;
    `\z. (f:complex->complex) z pow m`; `j:num`]
   QCOEFFICIENT_MODULAR_FORMS_MUL) THEN
  ASM_SIMP_TAC[MODULAR_FORMS_POW] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN MATCH_MP_TAC VSUM_EQ_0 THEN
  X_GEN_TAC `i:num` THEN REWRITE_TAC[IN_NUMSEG; COMPLEX_VEC_0] THEN
  STRIP_TAC THEN
  ASM_CASES_TAC `i:num < s` THEN ASM_SIMP_TAC[COMPLEX_MUL_LZERO] THEN
  SUBGOAL_THEN
   `qcoefficient (&1) (\z. (f:complex->complex) z pow m) (j - i) = Cx(&0)`
   (fun th -> REWRITE_TAC[th; COMPLEX_MUL_RZERO]) THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  UNDISCH_TAC `j:num < m * s + s` THEN UNDISCH_TAC `~(i:num < s)` THEN
  UNDISCH_TAC `i:num <= j` THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The form with the conjugate coefficients: \z. cnj(f(--cnj z)). It is      *)
(* holomorphic on the upper half-plane if f is, its slash by the matrix with *)
(* the rows (a,b), (c,d) is the function of this kind for the slash of f by  *)
(* the matrix with the rows (a,-b), (-c,d), and its q-coefficients are the   *)
(* conjugates of those of f. So it is a form on G if f is one and G is       *)
(* closed under this change of signs.                                        *)
(* ------------------------------------------------------------------------- *)

let HOLOMORPHIC_ON_CNJ_UPPER_HALFPLANE = prove
 (`!f. f holomorphic_on upper_halfplane
       ==> (\z. cnj(f(--cnj z))) holomorphic_on upper_halfplane`,
  GEN_TAC THEN SIMP_TAC[HOLOMORPHIC_ON_OPEN; OPEN_UPPER_HALFPLANE] THEN
  DISCH_TAC THEN X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `--cnj z`) THEN ANTS_TAC THENL
   [UNDISCH_TAC `z IN upper_halfplane` THEN
    REWRITE_TAC[IN_UPPER_HALFPLANE; IM_NEG; IM_CNJ; REAL_NEG_NEG];
    MESON_TAC[HAS_COMPLEX_DERIVATIVE_CNJ_NEG_CNJ]]);;

let MODULAR_SLASH_CNJ = prove
 (`!k a b c d f.
        modular_slash k (ring_mat2 a b c d) (\z. cnj(f(--cnj z))) =
        \z. cnj(modular_slash k (ring_mat2 a (--b) (--c) d) f (--cnj z))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `z:complex` THEN
  REWRITE_TAC[modular_slash; FRACTIONAL_LINEAR_MAT2;
              AUTOMORPHY_FACTOR_MAT2] THEN
  REWRITE_TAC[CNJ_DIV; CNJ_ZPOW; CNJ_ADD; CNJ_MUL; CNJ_NEG; CNJ_CX; CNJ_CNJ;
              int_neg_th; CX_NEG; COMPLEX_NEG_MUL2] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[complex_div] THEN CONV_TAC COMPLEX_RING);;

let MODULAR_FORMS_CNJ = prove
 (`!k G f.
        (!a b c d. ring_mat2 a b c d IN G
                   ==> ring_mat2 a (--b) (--c) d IN G) /\
        f IN modular_forms k G
        ==> (\z. cnj(f(--cnj z))) IN modular_forms k G`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_MODULAR_FORMS] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[HOLOMORPHIC_ON_CNJ_UPPER_HALFPLANE] THEN
  REWRITE_TAC[FORALL_RING_MAT2; MODULAR_SLASH_CNJ] THEN CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`; `z:complex`] THEN
    STRIP_TAC THEN AP_TERM_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[] THEN UNDISCH_TAC `z IN upper_halfplane` THEN
    REWRITE_TAC[IN_UPPER_HALFPLANE; IM_NEG; IM_CNJ; REAL_NEG_NEG];
    MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN
    DISCH_TAC THEN
    MATCH_MP_TAC EVENTUALLY_BOUNDED_CNJ_AT_IM_POSINFINITY THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    UNDISCH_TAC `ring_mat2 a b c d IN group_carrier modular_group` THEN
    REWRITE_TAC[IN_MODULAR_GROUP_MAT2; INT_NEG_MUL2]]);;

let CUSP_FORMS_CNJ = prove
 (`!k G f.
        (!a b c d. ring_mat2 a b c d IN G
                   ==> ring_mat2 a (--b) (--c) d IN G) /\
        f IN cusp_forms k G
        ==> (\z. cnj(f(--cnj z))) IN cusp_forms k G`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_CUSP_FORMS] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[HOLOMORPHIC_ON_CNJ_UPPER_HALFPLANE] THEN
  REWRITE_TAC[FORALL_RING_MAT2; MODULAR_SLASH_CNJ] THEN CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`; `z:complex`] THEN
    STRIP_TAC THEN AP_TERM_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[] THEN UNDISCH_TAC `z IN upper_halfplane` THEN
    REWRITE_TAC[IN_UPPER_HALFPLANE; IM_NEG; IM_CNJ; REAL_NEG_NEG];
    MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN
    DISCH_TAC THEN
    MATCH_MP_TAC(REWRITE_RULE[CNJ_CX]
     (ISPECL [`modular_slash k (ring_mat2 a (--b) (--c) d) f`; `Cx(&0)`]
       LIM_CNJ_AT_IM_POSINFINITY)) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    UNDISCH_TAC `ring_mat2 a b c d IN group_carrier modular_group` THEN
    REWRITE_TAC[IN_MODULAR_GROUP_MAT2; INT_NEG_MUL2]]);;

let QCOEFFICIENT_MODULAR_FORMS_CNJ = prove
 (`!k G f m.
        sl2_t IN G /\ f IN modular_forms k G
        ==> qcoefficient (&1) (\z. cnj(f(--cnj z))) m =
            cnj(qcoefficient (&1) f m)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`&1`; `f:complex->complex`; `qcoefficient (&1) f`; `&0`]
   QCOEFFICIENT_CNJ) THEN
  REWRITE_TAC[REAL_LT_01; GSYM IN_UPPER_HALFPLANE] THEN ANTS_TAC THENL
   [MATCH_MP_TAC MODULAR_FORMS_QSERIES THEN
    MAP_EVERY EXISTS_TAC [`k:int`; `G:int^2^2->bool`] THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(fun th -> REWRITE_TAC[th])]);;

(* ------------------------------------------------------------------------- *)
(* A function on the upper half-plane with the period 1 is invariant under   *)
(* all translations by integers.                                             *)
(* ------------------------------------------------------------------------- *)

let PERIODIC_UPPER_HALFPLANE_INTEGER = prove
 (`!f:complex->A.
        (!z. z IN upper_halfplane ==> f(z + Cx(&1)) = f z)
        ==> !z j. z IN upper_halfplane ==> f(z + Cx(real_of_int j)) = f z`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:complex->A`; `&1`; `&0`]
    PERIODIC_INTEGER_MULTIPLE_HALFPLANE) THEN
  ASM_REWRITE_TAC[GSYM IN_UPPER_HALFPLANE] THEN
  DISCH_THEN(MP_TAC o SPECL [`real_of_int j`; `z:complex`]) THEN
  ASM_REWRITE_TAC[INTEGER_REAL_OF_INT; REAL_MUL_RID]);;
