(* ========================================================================= *)
(* Maass forms: functions of weight k on the upper half-plane in Maass's     *)
(* normalization, the action of weight k of the modular group on them, the   *)
(* invariance of the hyperbolic Laplacian of weight k under it, and Maass    *)
(* forms and Maass cusp forms.                                               *)
(*                                                                           *)
(* For an integer k, an integer matrix g:int^2^2 and f:complex->complex,     *)
(*                                                                           *)
(*   maass_slash k g f =                                                     *)
(*     \z. complex_zpow (automorphy_factor g z /                             *)
(*                       Cx(norm(automorphy_factor g z))) (--k) *            *)
(*         f(fractional_linear g z)                                          *)
(*                                                                           *)
(* is the translate of weight k of f by g, (j / |j|)^(-k) f(g z) with        *)
(* j = automorphy_factor g z = c z + d. It is the slash of weight k of       *)
(* Modular/modular_forms.ml conjugated by the multiplication with y^(k/2),   *)
(* y = Im z (MAASS_SLASH_RPOW_MUL, MAASS_SLASH_MODULAR_SLASH): a holomorphic *)
(* f that is invariant under modular_slash k g corresponds to the function   *)
(* y^(k/2) f, which is invariant under maass_slash k g. For a set G of       *)
(* matrices, in practice a subgroup of finite index of the modular group,    *)
(* and a complex number lam,                                                 *)
(*                                                                           *)
(*   maass_forms k G lam   is the set of the f:complex->complex that are     *)
(*                         twice continuously differentiable on the upper    *)
(*                         half-plane (continuously_differentiable 2         *)
(*                         upper_halfplane f), satisfy maass_slash k g f z   *)
(*                         = f z for g in G and z in the upper half-plane    *)
(*                         and hyperbolic_laplacian (real_of_int k) f z =    *)
(*                         lam * f z there, and are of moderate growth at    *)
(*                         every cusp: for every g in the modular group      *)
(*                         there are a and B with                            *)
(*                         norm(maass_slash k g f z) <= B * Im z rpow a      *)
(*                         eventually at_im_posinfinity;                     *)
(*   maass_cusp_forms k G lam   is the set of the f in maass_forms k G lam   *)
(*                         whose constant terms vanish at every cusp: for    *)
(*                         every g in the modular group, every period p > 0  *)
(*                         of maass_slash k g f and every y > 0,             *)
(*                         horocycle_coefficient                             *)
(*                           (\z. maass_slash k g f (Cx p * z)) (&0) y = 0,  *)
(*                         the mean of the translate over a period on the    *)
(*                         horocycle Im z = p y.                             *)
(*                                                                           *)
(* The Laplacian of weight k is that of Modular/horocycle_coefficients.ml,   *)
(* -y^2 (f_xx + f_yy) + i k y f_x, with a real weight. Twice continuously    *)
(* differentiable is what the equation needs; such eigenfunctions are real   *)
(* analytic (the operator is elliptic), which is not proved here and not     *)
(* used. The definition of the cusp forms is that of the literature (Bump,   *)
(* 1.9; Iwaniec); the constant term does not depend on the period            *)
(* (HOROCYCLE_COEFFICIENT_PERIOD_UNIQUE), so one period at each cusp is      *)
(* enough (MAASS_CUSP_FORMS_PERIOD). That the translates of a cusp form      *)
(* tend to 0 at +i oo, the condition in cusp_forms, is a theorem here, for   *)
(* G of finite index (MAASS_CUSP_FORMS_LIM).                                 *)
(*                                                                           *)
(* The action (g, h matrices of the modular group, z in the upper            *)
(* half-plane; the theorems named _GEN are for integer matrices of positive  *)
(* determinant):                                                             *)
(*   MAASS_SLASH_MUL_MODULAR, MAASS_SLASH_MUL: maass_slash k (g h) f =       *)
(*     maass_slash k h (maass_slash k g f) at z; MAASS_SLASH_ID, _INV,       *)
(*     _NEG (the matrix -I acts by (-1)^k), _EQ (only the values of f on     *)
(*     the upper half-plane matter), _ADD, _SUB, _CMUL, _NEGATION, _0,       *)
(*     _VSUM, _NORM (|maass_slash k g f z| = |f(g z)|),                      *)
(*     _FRACTIONAL_LINEAR (f(g z) = (j / |j|)^k maass_slash k g f z),        *)
(*     _TRANSLATION, _T, _S, _MUL_TRANSLATION (the translate by g T^m at z   *)
(*     is the translate by g at z + m), _INVARIANT_GENERATORS (invariance    *)
(*     under S and T gives invariance under the modular group).              *)
(*   MAASS_SLASH_RPOW_MUL, _GEN: maass_slash k g (y^(k/2) f) =               *)
(*     y^(k/2) modular_slash k g f, with the factor det(g)^(k/2) in general. *)
(*   MAASS_SLASH_NEG_CNJ, MAASS_SLASH_CNJ: the translate of weight k of      *)
(*     \w. f(--cnj w) by g at z is the translate of weight --k of f at       *)
(*     --cnj z by the matrix with the entries g11, -g12, -g21, g22, and the  *)
(*     conjugate of maass_slash k g f is maass_slash (--k) g of the          *)
(*     conjugate of f.                                                       *)
(*   CONTINUOUSLY_DIFFERENTIABLE_MAASS_SLASH: maass_slash k g f is n times   *)
(*     continuously differentiable on the upper half-plane if f is.          *)
(*   HYPERBOLIC_LAPLACIAN_MAASS_SLASH, _GEN: for f twice continuously        *)
(*     differentiable on the upper half-plane,                               *)
(*       hyperbolic_laplacian (real_of_int k) (maass_slash k g f) z =        *)
(*       maass_slash k g (hyperbolic_laplacian (real_of_int k) f) z,         *)
(*     the invariance of the Laplacian of weight k; so the translates of an  *)
(*     eigenfunction are eigenfunctions with the same eigenvalue             *)
(*     (HYPERBOLIC_LAPLACIAN_EIGENFUNCTION_MAASS_SLASH).                     *)
(*   MAASS_SLASH_PERIODIC, MAASS_SLASH_PERIODIC_CUSP_WIDTH: for f invariant  *)
(*     under G the translate by g has the period n if g T^n g^-1 is in G,    *)
(*     so the period modular_cusp_width G g for G of finite index.           *)
(*                                                                           *)
(* Functions with a character: "f has the weight k and the character c at    *)
(* the level n" is the law                                                   *)
(*     !g z. g IN congruence_subgroup_0 n /\ z IN upper_halfplane            *)
(*           ==> maass_slash k g f z = c(num_of_int(g$2$2 rem &d)) * f z     *)
(* for a Dirichlet character c modulo a divisor d of n.                      *)
(*   MAASS_SLASH_CHARACTER_FRACTIONAL_LINEAR: the law says                   *)
(*     f(g z) = (j / |j|)^k c(g22) f(z) for g in Gamma_0(n).                 *)
(*   MAASS_SLASH_CHARACTER_T, _NORM, _PERIODIC, _CONGRUENCE_SUBGROUP_1,      *)
(*     _INDUCED: f has the period 1, |f| is invariant under Gamma_0(n),      *)
(*     every translate has the period n, f is invariant under Gamma_1(n),    *)
(*     and c may be replaced by a character modulo n.                        *)
(*   MAASS_SLASH_SQUARE_INTEGRABLE_STRIP: if |maass_slash k g f|^2 / y^2 is  *)
(*     integrable over the strip 0 <= Re z <= 1, b <= Im z for every g, it   *)
(*     is so over the strips of every width n.                               *)
(*   MAASS_SLASH_CHARACTER_NEG_CNJ,                                          *)
(*     HYPERBOLIC_LAPLACIAN_MAASS_SLASH_NEG_CNJ,                             *)
(*     MAASS_SLASH_NEG_CNJ_SQUARE_INTEGRABLE_STRIP: the reflected function   *)
(*     \w. f(--cnj w) has the weight --k and the same character, and its     *)
(*     translates are eigenfunctions and square integrable if those of f     *)
(*     are.                                                                  *)
(*   MAASS_SLASH_CHARACTER_RPOW_MUL, MAASS_SLASH_RPOW_MUL_NORM,              *)
(*     MAASS_SLASH_RPOW_MUL_SQUARE_INTEGRABLE: for p = y^(k/2) f the law     *)
(*     for p is the law modular_slash k g f z = c(g22) f z, and              *)
(*     |maass_slash k g p|^2 = |modular_slash k g f|^2 y^k. The case k = 1   *)
(*     with sqrt(y), in the forms in which Modular/harmonic_weight_one.ml    *)
(*     takes it: MAASS_SLASH_SQRT_MUL_CHARACTER, _NORM, _SQUARE_INTEGRABLE.  *)
(*                                                                           *)
(* Maass forms (G a subgroup of finite index of the modular group, written   *)
(* G subgroup_of modular_group /\ FINITE(group_cosets modular_group G),      *)
(* where a statement needs it):                                              *)
(*   IN_MAASS_FORMS, IN_MAASS_CUSP_FORMS, MAASS_FORMS_0, _ADD, _CMUL, _NEG,  *)
(*     _SUB, _VSUM, _EQ, _MONO, _CNJ, _NEG_CNJ and the same for cusp forms:  *)
(*     sums and complex multiples of forms are forms, and only the values    *)
(*     on the upper half-plane matter; the conjugate of a form of weight k   *)
(*     and eigenvalue lam is one of weight --k and eigenvalue cnj lam, the   *)
(*     reflected function one of weight --k for a set G that is closed       *)
(*     under the change of the signs of the off-diagonal entries. Sums of    *)
(*     cusp forms are cusp forms for G of finite index.                      *)
(*     MAASS_FORMS_ODD_WEIGHT, MAASS_FORMS_PERIODIC: forms of odd weight     *)
(*     vanish if -I is in G, and a form has the period 1 if T is in G.       *)
(*   MAASS_CUSP_FORMS_CUSP_WIDTH: for G of finite index, a form is a cusp    *)
(*     form iff for every g its constant term over the width of the cusp     *)
(*     vanishes.                                                             *)
(*   MAASS_SLASH_MAASS_FORMS_CONJUGATE,                                      *)
(*     MAASS_SLASH_MAASS_CUSP_FORMS_CONJUGATE: for g in the modular group,   *)
(*     maass_slash k g maps the forms and the cusp forms for G to those for  *)
(*     the conjugate subgroup g^-1 G g.                                      *)
(*   MAASS_CUSP_FORMS_SQUARE_INTEGRABLE, _QUARTER, _QUARTER_UNIT_STRIP: let  *)
(*     f be twice continuously differentiable, invariant under G of finite   *)
(*     index and an eigenfunction with the eigenvalue lam, such that for     *)
(*     every g in the modular group |maass_slash k g f|^2 / y^2 is           *)
(*     integrable over a strip 0 <= Re z <= p, 1/2 <= Im z of a period p of  *)
(*     the translate, and the constant term of the translate vanishes.       *)
(*     Then f is bounded on the upper half-plane and a Maass cusp form. For  *)
(*     lam = 1/4 the hypothesis on the constant terms is not needed, and     *)
(*     the strips of width 1 are enough.                                     *)
(*   HYPERBOLIC_LAPLACIAN_EIGENFUNCTION_DECAY_GEN, _DECAY, _DECAY_PERIOD: a  *)
(*     twice continuously differentiable eigenfunction f of period 1 with    *)
(*     |f(z)| <= B y^b for y >= y0 satisfies |f(z) - c_0(y)| <=              *)
(*     C exp(-y / 2) on every half-plane Im z >= y1 > 0, c_0 the constant    *)
(*     term; for a period p > 0 the rate is exp(-y / (2 p)).                 *)
(*   MAASS_CUSP_FORMS_EXPONENTIAL_DECAY, MAASS_CUSP_FORMS_LIM,               *)
(*     MAASS_CUSP_FORMS_BOUNDED: for G of finite index and a Maass cusp      *)
(*     form f, every translate satisfies |maass_slash k g f z| <=            *)
(*     B exp(-Im z / (2 w)) on Im z >= b > 0, w the width of the cusp; so    *)
(*     it tends to 0 at +i oo, and f is bounded on the upper half-plane.     *)
(*   MODULAR_FORMS_MAASS_FORMS, CUSP_FORMS_MAASS_CUSP_FORMS: for f in        *)
(*     modular_forms k G, G a set of matrices of the modular group, the      *)
(*     function y^(k/2) f is in maass_forms k G ((k/2) (1 - k/2)), and it    *)
(*     is a Maass cusp form if f is a cusp form.                             *)
(*                                                                           *)
(* General lemmas, in the first section: the integer powers of z / |z|;      *)
(* integrals over strips of the complex plane and under the reflection       *)
(* z |-> --cnj z; the reflection of matrices; the Laplacian of the           *)
(* conjugate function (HYPERBOLIC_LAPLACIAN_CNJ);                            *)
(* MODULAR_SUBGROUP_NORM_INVARIANT_BOUNDED (a function whose absolute value  *)
(* is invariant under a subgroup of finite index and which is bounded near   *)
(* every cusp is bounded); SHADOW_OPERATOR_SHADOW_OPERATOR (below);          *)
(* INTEGRAL_PERIODIC_MEAN_UNIQUE (the mean of a continuous periodic          *)
(* function over a period does not depend on the period);                    *)
(* REAL_RPOW_LE_EXP_SMALL and REAL_SECOND_DERIVATIVE_EXPONENTIAL_DECAY_GEN   *)
(* (a function with f'' >= mu^2 f on [a,oo) that is o(exp(mu x)) satisfies   *)
(* f x <= f a exp(-mu (x - a))).                                             *)
(*                                                                           *)
(* Method. The invariance of the Laplacian is reduced to the shadow operator *)
(* xi_k f = 2 i y^k cnj(dbar f) of Modular/harmonic_weight_one.ml. For twice *)
(* continuously differentiable f,                                            *)
(*   xi_(2-k) (xi_k f) = k y f_y - Delta_k f                                 *)
(* (SHADOW_OPERATOR_SHADOW_OPERATOR), and xi_k (f |_k g) =                   *)
(* det(g)^(1-k) (xi_k f) |_(2-k) g for the slash of weight k, so that        *)
(* xi_(2-k) xi_k commutes with the slash of weight k                         *)
(* (SHADOW_OPERATOR_SHADOW_OPERATOR_MODULAR_SLASH). With                     *)
(* Delta_k (y^a h) = y^a (Delta_k h - 2 a y h_y) + a (1 - a) y^a h           *)
(* (HYPERBOLIC_LAPLACIAN_RPOW_MUL) for a = k/2 this gives                    *)
(*   Delta_k (y^(k/2) h) = y^(k/2) ((k/2) (1 - k/2) h - xi_(2-k) (xi_k h)),  *)
(* and the action of weight k is the slash of weight k conjugated by         *)
(* y^(k/2). For the decay of cusp forms the proofs of                        *)
(* Modular/horocycle_decay.ml are repeated with moderate growth in place of  *)
(* square integrability: v = |c_m|^2 satisfies v'' >= m^2 v where            *)
(* |m| y >= c, and v is O(y^(2 b)), so v(y) <= v(a) exp(-|m| (y - a)); on    *)
(* the horocycle Im z = a all |c_m| are at most the bound of |f| there, and  *)
(* the sum over m of exp(-|m| (y - a) / 2) is geometric. The Fourier series  *)
(* on the horocycle represents f by the expansion theorem of                 *)
(* Modular/horocycle_coefficients.ml.                                        *)
(*                                                                           *)
(* References: H. Maass, Lectures on Modular Functions of One Complex        *)
(* Variable, Tata Institute, 1964 (the operators of weight k); D. Bump,      *)
(* Automorphic Forms and Representations, sections 1.9 and 2.1;              *)
(* H. Iwaniec, Spectral Methods of Automorphic Forms.                        *)
(* ========================================================================= *)

needs "Modular/harmonic_weight_one.ml";;
needs "Modular/horocycle_decay.ml";;

prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ========================================================================= *)
(* General lemmas.                                                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The integer powers of z / |z| for a complex number z: they have the       *)
(* absolute value 1 if z is not 0, conjugation of z inverts them, and they   *)
(* are multiplicative in z.                                                  *)
(* ------------------------------------------------------------------------- *)

let COMPLEX_NORM_ZPOW_DIV_NORM = prove
 (`!z k. ~(z = Cx(&0)) ==> norm(complex_zpow (z / Cx(norm z)) k) = &1`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[COMPLEX_NORM_ZPOW; COMPLEX_NORM_DIV; COMPLEX_NORM_CX;
              REAL_ABS_NORM] THEN
  ASM_SIMP_TAC[REAL_DIV_REFL; COMPLEX_NORM_ZERO; REAL_ZPOW_ONE]);;

let COMPLEX_ZPOW_CNJ_DIV_NORM = prove
 (`!z k. complex_zpow (cnj z / Cx(norm z)) k =
         complex_zpow (z / Cx(norm z)) (--k)`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `z = Cx(&0)` THENL
   [ASM_REWRITE_TAC[CNJ_CX; complex_div; COMPLEX_MUL_LZERO;
                    COMPLEX_ZPOW_ZERO; INT_NEG_EQ_0];
    ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_ZPOW_NEG; GSYM COMPLEX_ZPOW_INV] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  MP_TAC(SPEC `z:complex` COMPLEX_MUL_CNJ) THEN
  SUBGOAL_THEN `~(Cx(norm(z:complex)) = Cx(&0))` MP_TAC THENL
   [ASM_REWRITE_TAC[CX_INJ; COMPLEX_NORM_ZERO]; ALL_TAC] THEN
  UNDISCH_TAC `~(z = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD);;

let COMPLEX_ZPOW_DIV_NORM_MUL = prove
 (`!w z k. complex_zpow ((w * z) / Cx(norm(w * z))) k =
           complex_zpow (w / Cx(norm w)) k * complex_zpow (z / Cx(norm z)) k`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM COMPLEX_ZPOW_MUL] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[COMPLEX_NORM_MUL; CX_MUL; complex_div; COMPLEX_INV_MUL] THEN
  REWRITE_TAC[COMPLEX_MUL_AC]);;

let COMPLEX_ZPOW_DIV_NORM_NEG_MUL = prove
 (`!z k. ~(z = Cx(&0))
         ==> complex_zpow (z / Cx(norm z)) (--k) *
             complex_zpow (z / Cx(norm z)) k = Cx(&1)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[COMPLEX_ZPOW_NEG] THEN
  MATCH_MP_TAC COMPLEX_MUL_LINV THEN
  ASM_REWRITE_TAC[COMPLEX_ZPOW_EQ_0; COMPLEX_DIV_EQ_0; CX_INJ;
                  COMPLEX_NORM_ZERO]);;

(* ------------------------------------------------------------------------- *)
(* Integrals over subsets of the complex plane. A function on                *)
(* real^(1,1)finite_sum of the form p |-> f(x + i y), x and y the two        *)
(* components of p, is absolutely integrable over a product s PCROSS t iff f *)
(* is so over the set of the x + i y with x in s and y in t; a real function *)
(* is absolutely integrable as a complex valued function iff it is so as a   *)
(* function into real^1; strips of integer width are unions of translates of *)
(* the strip of width 1; a strip contains the strips above it; and the       *)
(* reflection z |-> --cnj z preserves absolute integrability.                *)
(* ------------------------------------------------------------------------- *)

let ABSOLUTELY_INTEGRABLE_PCROSS_COMPLEX = prove
 (`!f:complex->real^N s t.
        (\p:real^(1,1)finite_sum.
            f(complex(drop(fstcart p),drop(sndcart p))))
        absolutely_integrable_on (s PCROSS t) <=>
        f absolutely_integrable_on
        {z | lift(Re z) IN s /\ lift(Im z) IN t}`,
  let lemma = prove
   (`!p:real^(1,1)finite_sum.
        (lambda i. p$i):complex = complex(drop(fstcart p),drop(sndcart p))`,
    GEN_TAC THEN
    SIMP_TAC[CART_EQ; LAMBDA_BETA; DIMINDEX_2; FORALL_2; complex;
             VECTOR_2; ARITH] THEN
    SIMP_TAC[drop; fstcart; sndcart; LAMBDA_BETA; DIMINDEX_1; ARITH;
             DIMINDEX_FINITE_SUM]) in
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL
   [`f:complex->real^N`; `(s:real^1->bool) PCROSS (t:real^1->bool)`;
    `\n:num. n`] ABSOLUTELY_INTEGRABLE_TWIZZLE_EQ) THEN
  REWRITE_TAC[PERMUTES_ID; DIMINDEX_FINITE_SUM; DIMINDEX_1; DIMINDEX_2] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[lemma] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN AP_TERM_TAC THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; FORALL_IN_PCROSS; IN_ELIM_THM;
              FSTCART_PASTECART; SNDCART_PASTECART; RE; IM; LIFT_DROP] THEN
  SIMP_TAC[] THEN X_GEN_TAC `z:complex` THEN STRIP_TAC THEN
  REWRITE_TAC[IN_IMAGE] THEN
  EXISTS_TAC `pastecart (lift(Re z)) (lift(Im z))` THEN
  ASM_REWRITE_TAC[PASTECART_IN_PCROSS; FSTCART_PASTECART;
                  SNDCART_PASTECART; LIFT_DROP; COMPLEX]);;

let ABSOLUTELY_INTEGRABLE_CX_LIFT = prove
 (`!f:real^N->real s.
        (\x. Cx(f x)) absolutely_integrable_on s <=>
        (\x. lift(f x)) absolutely_integrable_on s`,
  REPEAT GEN_TAC THEN
  GEN_REWRITE_TAC LAND_CONV [ABSOLUTELY_INTEGRABLE_COMPONENTWISE] THEN
  REWRITE_TAC[DIMINDEX_2; FORALL_2; GSYM RE_DEF; GSYM IM_DEF; RE_CX; IM_CX;
              LIFT_NUM; ABSOLUTELY_INTEGRABLE_0]);;

let ABSOLUTELY_INTEGRABLE_STRIP_TRANSLATES = prove
 (`!f:complex->real^N b n.
        (!j. j < n
             ==> (\z. f(z + Cx(&j))) absolutely_integrable_on
                 {z | &0 <= Re z /\ Re z <= &1 /\ b <= Im z})
        ==> f absolutely_integrable_on
            {z | &0 <= Re z /\ Re z <= &n /\ b <= Im z}`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THENL
   [DISCH_TAC THEN MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_ON_NEGLIGIBLE THEN
    MATCH_MP_TAC NEGLIGIBLE_SUBSET THEN
    EXISTS_TAC `{z:complex | z$1 = &0}` THEN CONJ_TAC THENL
     [REWRITE_TAC[NEGLIGIBLE_STANDARD_HYPERPLANE];
      REWRITE_TAC[SUBSET; IN_ELIM_THM; GSYM RE_DEF] THEN REAL_ARITH_TAC];
    DISCH_TAC THEN
    SUBGOAL_THEN
     `{z | &0 <= Re z /\ Re z <= &(SUC n) /\ b <= Im z} =
      {z | &0 <= Re z /\ Re z <= &n /\ b <= Im z} UNION
      IMAGE (\z. Cx(&n) + z) {z | &0 <= Re z /\ Re z <= &1 /\ b <= Im z}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_UNION; IN_IMAGE; IN_ELIM_THM;
                  GSYM REAL_OF_NUM_SUC] THEN
      X_GEN_TAC `z:complex` THEN EQ_TAC THENL
       [STRIP_TAC THEN ASM_CASES_TAC `Re z <= &n` THENL
         [DISJ1_TAC THEN ASM_REWRITE_TAC[];
          DISJ2_TAC THEN EXISTS_TAC `z - Cx(&n)` THEN
          REWRITE_TAC[RE_SUB; IM_SUB; RE_CX; IM_CX] THEN CONJ_TAC THENL
           [CONV_TAC COMPLEX_RING; ASM_REAL_ARITH_TAC]];
        STRIP_TAC THEN ASM_REWRITE_TAC[RE_ADD; IM_ADD; RE_CX; IM_CX] THEN
        ASM_REAL_ARITH_TAC];
      MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_UNION THEN CONJ_TAC THENL
       [FIRST_X_ASSUM MATCH_MP_TAC THEN REPEAT STRIP_TAC THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
        REWRITE_TAC[GSYM ABSOLUTELY_INTEGRABLE_TRANSLATION] THEN
        ONCE_REWRITE_TAC[COMPLEX_ADD_SYM] THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC]]]);;

let ABSOLUTELY_INTEGRABLE_STRIP_SUBSET = prove
 (`!f:complex->real^N a b c c'.
        c <= c' /\
        f absolutely_integrable_on
        {z | a <= Re z /\ Re z <= b /\ c <= Im z}
        ==> f absolutely_integrable_on
            {z | a <= Re z /\ Re z <= b /\ c' <= Im z}`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_ON_LEBESGUE_MEASURABLE_SUBSET THEN
  EXISTS_TAC `{z | a <= Re z /\ Re z <= b /\ c <= Im z}` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC LEBESGUE_MEASURABLE_CLOSED THEN
    SUBGOAL_THEN
     `{z | a <= Re z /\ Re z <= b /\ c' <= Im z} =
      {z | Re z >= a} INTER {z | Re z <= b} INTER {z | Im z >= c'}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM] THEN REAL_ARITH_TAC;
      SIMP_TAC[CLOSED_INTER; CLOSED_HALFSPACE_RE_GE; CLOSED_HALFSPACE_RE_LE;
               CLOSED_HALFSPACE_IM_GE]]]);;

let ABSOLUTELY_INTEGRABLE_NEG_CNJ = prove
 (`!f:complex->real^N s.
        f absolutely_integrable_on IMAGE (\z. --cnj z) s <=>
        (\z. f(--cnj z)) absolutely_integrable_on s`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL
   [`f:complex->real^N`; `\z:complex. --cnj z`; `s:complex->bool`]
   ABSOLUTELY_INTEGRABLE_ON_LINEAR_IMAGE) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC LINEAR_COMPOSE_NEG THEN REWRITE_TAC[LINEAR_CNJ];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[o_DEF] THEN
  SUBGOAL_THEN `det(matrix(\z:complex. --cnj z)) = -- &1` SUBST1_TAC THENL
   [SIMP_TAC[matrix; DET_2; LAMBDA_BETA; DIMINDEX_2; ARITH;
             COMPLEX_BASIS] THEN
    REWRITE_TAC[GSYM RE_DEF; GSYM IM_DEF; RE_NEG; IM_NEG; RE_CNJ; IM_CNJ;
                RE_CX; IM_CX; RE_II; IM_II] THEN
    REAL_ARITH_TAC;
    CONV_TAC REAL_RAT_REDUCE_CONV THEN REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Continuously differentiable functions on the upper half-plane: twice      *)
(* continuously differentiable functions on an open set, written out; the    *)
(* reflection z |-> --cnj z and the dilations z |-> p z, p > 0, map the      *)
(* upper half-plane to itself and preserve continuous differentiability and  *)
(* continuity; f and y^a f are as often continuously differentiable as each  *)
(* other; the Laplacian of weight k of the conjugate function (that of the   *)
(* reflected function is HYPERBOLIC_LAPLACIAN_NEG_CNJ of                     *)
(* Modular/harmonic_weight_one.ml); an eigenfunction of the Laplacian stays  *)
(* one when it is changed outside an open set; and the square root of y.     *)
(* ------------------------------------------------------------------------- *)

let CONTINUOUSLY_DIFFERENTIABLE_2_OPEN = prove
 (`!f:real^M->real^N s.
        open s
        ==> (continuously_differentiable 2 s f <=>
             f differentiable_on s /\
             (!h. (\x. frechet_derivative f (at x) h) differentiable_on s) /\
             (!h h'. (\x. frechet_derivative
                            (\y. frechet_derivative f (at y) h) (at x) h')
                     continuous_on s))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[CONTINUOUSLY_DIFFERENTIABLE_2] THEN
  ASM_SIMP_TAC[DIFFERENTIABLE_ON_EQ_DIFFERENTIABLE_AT] THEN MESON_TAC[]);;

let LINEAR_NEG_CNJ = prove
 (`linear(\z:complex. --cnj z)`,
  MATCH_MP_TAC LINEAR_COMPOSE_NEG THEN REWRITE_TAC[LINEAR_CNJ]);;

let NEG_CNJ_IN_UPPER_HALFPLANE = prove
 (`!z. --cnj z IN upper_halfplane <=> z IN upper_halfplane`,
  REWRITE_TAC[IN_UPPER_HALFPLANE; IM_NEG; IM_CNJ; REAL_NEG_NEG]);;

let CONTINUOUSLY_DIFFERENTIABLE_NEG_CNJ = prove
 (`!n f:complex->real^N.
        continuously_differentiable n upper_halfplane f
        ==> continuously_differentiable n upper_halfplane (\z. f(--cnj z))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`n:num`; `f:complex->real^N`; `\z:complex. --cnj z`; `Cx(&0)`;
    `upper_halfplane`; `upper_halfplane`]
   CONTINUOUSLY_DIFFERENTIABLE_COMPOSE_AFFINE) THEN
  ASM_REWRITE_TAC[OPEN_UPPER_HALFPLANE; COMPLEX_ADD_RID;
                  LINEAR_NEG_CNJ] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[IN_UPPER_HALFPLANE; IM_NEG; IM_CNJ; REAL_NEG_NEG]);;

let CONTINUOUS_ON_UPPER_HALFPLANE_DILATION = prove
 (`!f:complex->real^N p.
        f continuous_on upper_halfplane /\ &0 < p
        ==> (\z. f(Cx p * z)) continuous_on upper_halfplane`,
  REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM o_DEF] THEN
  MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_LMUL THEN
    REWRITE_TAC[CONTINUOUS_ON_ID];
    MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `upper_halfplane` THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_UPPER_HALFPLANE;
                    IM_MUL_CX] THEN
    ASM_SIMP_TAC[REAL_LT_MUL]]);;

let CONTINUOUSLY_DIFFERENTIABLE_CX_IM_RPOW_MUL_EQ = prove
 (`!n a p f.
        (!z. z IN upper_halfplane ==> p z = Cx(Im z rpow a) * f z)
        ==> (continuously_differentiable n upper_halfplane p <=>
             continuously_differentiable n upper_halfplane f)`,
  REPEAT STRIP_TAC THEN EQ_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_EQ THENL
   [EXISTS_TAC `\z. Cx(Im z rpow (--a)) * (p:complex->complex) z`;
    EXISTS_TAC `\z. Cx(Im z rpow a) * (f:complex->complex) z`] THEN
  REWRITE_TAC[OPEN_UPPER_HALFPLANE] THEN
  (CONJ_TAC THENL
    [ALL_TAC;
     MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_COMPLEX_MUL THEN
     ASM_REWRITE_TAC[OPEN_UPPER_HALFPLANE;
                     CONTINUOUSLY_DIFFERENTIABLE_CX_IM_RPOW]]) THEN
  ASM_SIMP_TAC[] THEN
  REWRITE_TAC[IN_UPPER_HALFPLANE; COMPLEX_MUL_ASSOC; GSYM CX_MUL] THEN
  SIMP_TAC[GSYM RPOW_ADD; REAL_ADD_LINV; RPOW_0; COMPLEX_MUL_LID]);;

let HYPERBOLIC_LAPLACIAN_CNJ = prove
 (`!k f s z.
        open s /\ continuously_differentiable 2 s f /\ z IN s
        ==> hyperbolic_laplacian k (\w. cnj(f w)) z =
            cnj(hyperbolic_laplacian (--k) f z)`,
  REWRITE_TAC[CONTINUOUSLY_DIFFERENTIABLE_2] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!w. w IN s
        ==> frechet_derivative (\w. cnj(f w)) (at w) =
            \h. cnj(frechet_derivative (f:complex->complex) (at w) h)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`f:complex->complex`; `cnj`; `w:complex`]
      FRECHET_DERIVATIVE_LINEAR_COMPOSE) THEN
    ASM_SIMP_TAC[LINEAR_CNJ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!v. frechet_derivative
          (\w. frechet_derivative (\w. cnj(f w)) (at w) v) (at z) =
        \h. cnj(frechet_derivative
                 (\w. frechet_derivative (f:complex->complex) (at w) v)
                 (at z) h)`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    TRANS_TAC EQ_TRANS
     `frechet_derivative
       (\w. cnj((\w. frechet_derivative (f:complex->complex) (at w) v) w))
       (at z)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC FRECHET_DERIVATIVE_TRANSFORM_WITHIN_OPEN THEN
      EXISTS_TAC `s:complex->bool` THEN ASM_SIMP_TAC[];
      MP_TAC(ISPECL
       [`\w. frechet_derivative (f:complex->complex) (at w) v`; `cnj`;
        `z:complex`] FRECHET_DERIVATIVE_LINEAR_COMPOSE) THEN
      ASM_SIMP_TAC[LINEAR_CNJ]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[hyperbolic_laplacian] THEN
  REWRITE_TAC[CNJ_ADD; CNJ_MUL; CNJ_NEG; CNJ_CX; CNJ_II; CX_MUL; CX_NEG] THEN
  CONV_TAC COMPLEX_RING);;

let HYPERBOLIC_LAPLACIAN_EIGENFUNCTION_EQ = prove
 (`!k lam f g s.
        open s /\ (!w. w IN s ==> f w = g w) /\
        (!z. z IN s ==> hyperbolic_laplacian k f z = lam * f z)
        ==> !z. z IN s ==> hyperbolic_laplacian k g z = lam * g z`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:real`; `f:complex->complex`; `g:complex->complex`;
    `s:complex->bool`; `z:complex`] HYPERBOLIC_LAPLACIAN_EQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[]);;

let CX_INV_SQRT = prove
 (`!y. &0 < y ==> Cx(inv(sqrt y)) = Cx(sqrt y) * inv(Cx y)`,
  GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[GSYM CX_INV; GSYM CX_MUL; CX_INJ] THEN
  SUBGOAL_THEN `&0 < sqrt y /\ sqrt y pow 2 = y` MP_TAC THENL
   [ASM_SIMP_TAC[SQRT_POS_LT; SQRT_POW_2; REAL_LT_IMP_LE]; ALL_TAC] THEN
  SPEC_TAC(`sqrt y`,`s:real`) THEN GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN UNDISCH_TAC `&0 < s` THEN
  CONV_TAC REAL_FIELD);;

(* ------------------------------------------------------------------------- *)
(* Integer matrices acting on the plane: the product with a translation      *)
(* matrix on the right, and the reflection: --cnj(g z) = g' (--cnj z) and    *)
(* j(g',--cnj z) = cnj(j(g,z)) for the matrix g' with the entries g11, -g12, *)
(* -g21, g22, which lies in the modular group, or in Gamma_0(n), iff g does  *)
(* (for the three families of congruence subgroups and matrices written      *)
(* ring_mat2 a b c d this is CONGRUENCE_SUBGROUPS_NEG_OFFDIAGONAL of         *)
(* Modular/congruence.ml). A slash law with a character modulo a divisor d   *)
(* of the level n is a slash law with every character modulo n that agrees   *)
(* with it on the numbers coprime to n.                                      *)
(* ------------------------------------------------------------------------- *)

let AUTOMORPHY_FACTOR_MUL_TRANSLATION = prove
 (`!g:int^2^2 m z.
        automorphy_factor
          (ring_matrix_mul integer_ring g (ring_mat2 (&1) m (&0) (&1))) z =
        automorphy_factor g (z + Cx(real_of_int m))`,
  REWRITE_TAC[FORALL_RING_MAT2; INTEGER_MATRIX_MUL_MAT2;
              AUTOMORPHY_FACTOR_MAT2] THEN
  REWRITE_TAC[int_add_th; int_mul_th; int_of_num_th; CX_ADD; CX_MUL] THEN
  REPEAT GEN_TAC THEN CONV_TAC COMPLEX_RING);;

let FRACTIONAL_LINEAR_MUL_TRANSLATION = prove
 (`!g:int^2^2 m z.
        fractional_linear
          (ring_matrix_mul integer_ring g (ring_mat2 (&1) m (&0) (&1))) z =
        fractional_linear g (z + Cx(real_of_int m))`,
  REWRITE_TAC[FORALL_RING_MAT2; INTEGER_MATRIX_MUL_MAT2;
              FRACTIONAL_LINEAR_MAT2] THEN
  REWRITE_TAC[int_add_th; int_mul_th; int_of_num_th; CX_ADD; CX_MUL] THEN
  REPEAT GEN_TAC THEN BINOP_TAC THEN CONV_TAC COMPLEX_RING);;

let FRACTIONAL_LINEAR_NEG_CNJ = prove
 (`!g:int^2^2 z.
        --cnj(fractional_linear g z) =
        fractional_linear
          (ring_mat2 (g$1$1) (--(g$1$2)) (--(g$2$1)) (g$2$2)) (--cnj z)`,
  REWRITE_TAC[FORALL_RING_MAT2; RING_MAT2_COMPONENT] THEN
  REWRITE_TAC[FRACTIONAL_LINEAR_MAT2; CNJ_DIV; CNJ_ADD; CNJ_MUL; CNJ_CX;
              int_neg_th; CX_NEG] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[complex_div; GSYM COMPLEX_MUL_LNEG] THEN
  BINOP_TAC THENL [ALL_TAC; AP_TERM_TAC] THEN CONV_TAC COMPLEX_RING);;

let AUTOMORPHY_FACTOR_NEG_CNJ = prove
 (`!g:int^2^2 z.
        automorphy_factor
          (ring_mat2 (g$1$1) (--(g$1$2)) (--(g$2$1)) (g$2$2)) (--cnj z) =
        cnj(automorphy_factor g z)`,
  REWRITE_TAC[FORALL_RING_MAT2; RING_MAT2_COMPONENT] THEN
  REWRITE_TAC[AUTOMORPHY_FACTOR_MAT2; CNJ_ADD; CNJ_MUL; CNJ_CX;
              int_neg_th; CX_NEG] THEN
  CONV_TAC COMPLEX_RING);;

let MODULAR_GROUP_NEG_OFFDIAGONAL = prove
 (`!n g:int^2^2.
        (ring_mat2 (g$1$1) (--(g$1$2)) (--(g$2$1)) (g$2$2) IN
         group_carrier modular_group <=>
         g IN group_carrier modular_group) /\
        (ring_mat2 (g$1$1) (--(g$1$2)) (--(g$2$1)) (g$2$2) IN
         congruence_subgroup_0 n <=>
         g IN congruence_subgroup_0 n)`,
  GEN_TAC THEN
  REWRITE_TAC[FORALL_RING_MAT2; RING_MAT2_COMPONENT; IN_MODULAR_GROUP_MAT2;
              IN_CONGRUENCE_SUBGROUP_0_MAT2] THEN
  REWRITE_TAC[INT_MUL_LNEG; INT_MUL_RNEG; INT_NEG_NEG; INT_DIVIDES_RNEG]);;

let MODULAR_SLASH_CHARACTER_INDUCED = prove
 (`!k n d c c' f.
        ~(n = 0) /\ d divides n /\ dirichlet_character d c /\
        (!j. coprime(j,n) ==> c' j = c j) /\
        (!g z. g IN congruence_subgroup_0 n /\ z IN upper_halfplane
               ==> modular_slash k g f z =
                   c(num_of_int(g$2$2 rem &d)) * f z)
        ==> !g z. g IN congruence_subgroup_0 n /\ z IN upper_halfplane
                  ==> modular_slash k g f z =
                      c'(num_of_int(g$2$2 rem &n)) * f z`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC DIRICHLET_CHARACTER_INDUCED_NUM_OF_INT_REM THEN
  ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[CONGRUENCE_SUBGROUP_0_COPRIME]);;

(* ------------------------------------------------------------------------- *)
(* A function on the upper half-plane whose absolute value is invariant      *)
(* under a subgroup of finite index of the modular group and which is        *)
(* bounded near every cusp is bounded: every point is g z with z in the      *)
(* fundamental domain, where Im z >= 3/4, and there are finitely many        *)
(* cosets G g.                                                               *)
(* ------------------------------------------------------------------------- *)

let MODULAR_SUBGROUP_NORM_INVARIANT_BOUNDED = prove
 (`!(f:complex->real^N) G.
        G subgroup_of modular_group /\
        FINITE(group_cosets modular_group G) /\
        (!g z. g IN G /\ z IN upper_halfplane
               ==> norm(f(fractional_linear g z)) = norm(f z)) /\
        (!g. g IN group_carrier modular_group
             ==> ?B. !z. &3 / &4 <= Im z
                         ==> norm(f(fractional_linear g z)) <= B)
        ==> ?B. !z. z IN upper_halfplane ==> norm(f z) <= B`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "bd")))) THEN
  MP_TAC(ISPECL [`modular_group`; `G:int^2^2->bool`]
    RIGHT_COSET_REPRESENTATIVES_EXIST) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:int^2^2->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "rep"))) THEN
  SUBGOAL_THEN `FINITE(r:int^2^2->bool)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`modular_group`; `G:int^2^2->bool`; `r:int^2^2->bool`]
      RIGHT_COSET_REPRESENTATIVES_CARD) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  USE_THEN "bd" (MP_TAC o
    GEN_REWRITE_RULE BINDER_CONV [RIGHT_IMP_EXISTS_THM]) THEN
  REWRITE_TAC[SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:int^2^2->real` (LABEL_TAC "b")) THEN
  EXISTS_TAC `sum r (\x:int^2^2. abs(b x))` THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  MP_TAC(SPEC `z:complex` MODULAR_FUNDAMENTAL_DOMAIN_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g0:int^2^2` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `w = fractional_linear g0 z` THEN
  SUBGOAL_THEN `&3 / &4 <= Im w /\ w IN upper_halfplane`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP MODULAR_FUNDAMENTAL_DOMAIN_IM_POW2) THEN
    FIRST_ASSUM(MP_TAC o
      GEN_REWRITE_RULE I [IN_MODULAR_FUNDAMENTAL_DOMAIN]) THEN
    REWRITE_TAC[IN_UPPER_HALFPLANE] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN REWRITE_TAC[GSYM REAL_NOT_LT] THEN DISCH_TAC THEN
    MP_TAC(SPECL [`Im w`; `&3 / &4`; `Im w`; `&3 / &4`] REAL_LT_MUL2) THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN REWRITE_TAC[GSYM REAL_POW_2] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `h = group_inv modular_group g0` THEN
  SUBGOAL_THEN
   `h IN group_carrier modular_group /\ fractional_linear h w = z`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "h" THEN EXPAND_TAC "w" THEN
    ASM_SIMP_TAC[GROUP_INV; FRACTIONAL_LINEAR_MODULAR_INV];
    ALL_TAC] THEN
  USE_THEN "rep" (MP_TAC o SPEC `h:int^2^2`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:int^2^2` STRIP_ASSUME_TAC o CONJUNCT1) THEN
  UNDISCH_TAC `(h:int^2^2) IN right_coset modular_group G x` THEN
  REWRITE_TAC[RIGHT_COSET_AS_IMAGE; IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:int^2^2` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `x IN group_carrier modular_group /\ g IN group_carrier modular_group`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBSET; subgroup_of]; ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `(b:int^2^2->real) x` THEN CONJ_TAC THENL
   [SUBGOAL_THEN
     `z = fractional_linear g (fractional_linear x w)`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL
       [`modular_group`; `upper_halfplane`; `fractional_linear`;
        `g:int^2^2`; `x:int^2^2`; `w:complex`] GROUP_ACTION_MUL) THEN
      ASM_REWRITE_TAC[GROUP_ACTION_FRACTIONAL_LINEAR] THEN
      DISCH_THEN SUBST1_TAC THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[FRACTIONAL_LINEAR_MODULAR_IN_UPPER_HALFPLANE];
    TRANS_TAC REAL_LE_TRANS `sum {x:int^2^2} (\x. abs(b x))` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[SUM_SING] THEN REAL_ARITH_TAC;
      MATCH_MP_TAC SUM_SUBSET_SIMPLE THEN
      ASM_REWRITE_TAC[SING_SUBSET; REAL_ABS_POS]]]);;

(* ------------------------------------------------------------------------- *)
(* The shadow operator twice. The Wirtinger derivative of y^b; the shadow    *)
(* xi_k f of an n + 1 times continuously differentiable function is n times  *)
(* so; and for twice continuously differentiable f                           *)
(*   xi_(2-k) (xi_k f) = k y f_y - Delta_k f,                                *)
(* that is, -xi_(2-k) xi_k is the Laplacian of weight k in the holomorphic   *)
(* normalization, -y^2 (f_xx + f_yy) + i k y (f_x + i f_y). It commutes with *)
(* the slash of weight k by integer matrices of positive determinant, since  *)
(*   xi_k (f |_k g) = det(g)^(1-k) (xi_k f) |_(2-k) g                        *)
(* (SHADOW_OPERATOR_MODULAR_SLASH_GEN).                                      *)
(* ------------------------------------------------------------------------- *)

let WIRTINGER_DBAR_CX_IM_RPOW = prove
 (`!b z. &0 < Im z
         ==> wirtinger_dbar (\w. Cx(Im w rpow b)) z =
             Cx(b * Im z rpow (b - &1)) * ii / Cx(&2)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\w. Cx(Im w rpow b)`;
    `\h. Cx(b * Im z rpow (b - &1)) * Cx(Im h)`;
    `--(Cx(b * Im z rpow (b - &1)) * ii / Cx(&2))`;
    `Cx(b * Im z rpow (b - &1)) * ii / Cx(&2)`; `z:complex`]
   WIRTINGER_UNIQUE) THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  ASM_SIMP_TAC[HAS_DERIVATIVE_CX_IM_RPOW] THEN
  X_GEN_TAC `h:complex` THEN REWRITE_TAC[CX_IM_CNJ] THEN
  CONV_TAC COMPLEX_FIELD);;

let CONTINUOUSLY_DIFFERENTIABLE_SHADOW_OPERATOR = prove
 (`!n k f.
        continuously_differentiable (SUC n) upper_halfplane f
        ==> continuously_differentiable n upper_halfplane
              (shadow_operator k f)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `shadow_operator k f =
    \z. (Cx(&2) * ii) *
        Cx(Im z rpow (real_of_int k)) *
        cnj(inv(Cx(&2)) *
            (frechet_derivative f (at z) (Cx(&1)) +
             ii * frechet_derivative f (at z) ii))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; shadow_operator; WIRTINGER_DBAR_FRECHET;
                RPOW_ZPOW] THEN
    GEN_TAC THEN REWRITE_TAC[complex_div; COMPLEX_MUL_AC];
    ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_COMPLEX_LMUL THEN
  REWRITE_TAC[OPEN_UPPER_HALFPLANE] THEN
  MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_COMPLEX_MUL THEN
  REWRITE_TAC[OPEN_UPPER_HALFPLANE;
              CONTINUOUSLY_DIFFERENTIABLE_CX_IM_RPOW] THEN
  MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_CNJ THEN
  REWRITE_TAC[OPEN_UPPER_HALFPLANE] THEN
  MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_COMPLEX_LMUL THEN
  REWRITE_TAC[OPEN_UPPER_HALFPLANE] THEN
  MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_ADD THEN
  REWRITE_TAC[OPEN_UPPER_HALFPLANE] THEN CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_COMPLEX_LMUL THEN
    REWRITE_TAC[OPEN_UPPER_HALFPLANE]] THEN
  MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_FRECHET_DERIVATIVE THEN
  ASM_REWRITE_TAC[]);;

let SHADOW_OPERATOR_SHADOW_OPERATOR = prove
 (`!k f z.
        continuously_differentiable 2 upper_halfplane f /\
        z IN upper_halfplane
        ==> shadow_operator (&2 - k) (shadow_operator k f) z =
            Cx(real_of_int k * Im z) * frechet_derivative f (at z) ii -
            hyperbolic_laplacian (real_of_int k) f z`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < Im z` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM IN_UPPER_HALFPLANE]; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:complex->complex`; `upper_halfplane`; `z:complex`]
    WIRTINGER_DBAR_SHADOW_OPERATOR) THEN
  ASM_REWRITE_TAC[OPEN_UPPER_HALFPLANE] THEN STRIP_TAC THEN
  ABBREV_TAC `b = real_of_int k - &1` THEN
  SUBGOAL_THEN `(\w. Cx(Im w rpow b)) differentiable (at z)` ASSUME_TAC THENL
   [REWRITE_TAC[differentiable] THEN
    ASM_MESON_TAC[HAS_DERIVATIVE_CX_IM_RPOW];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `wirtinger_dbar (shadow_operator k f) z =
    wirtinger_dbar (\w. Cx(Im w rpow b) * shadow_operator (&1) f w) z`
  ASSUME_TAC THENL
   [MATCH_MP_TAC WIRTINGER_DBAR_TRANSFORM_WITHIN_OPEN THEN
    EXISTS_TAC `upper_halfplane` THEN
    ASM_REWRITE_TAC[OPEN_UPPER_HALFPLANE] THEN
    X_GEN_TAC `w:complex` THEN REWRITE_TAC[IN_UPPER_HALFPLANE] THEN
    DISCH_TAC THEN REWRITE_TAC[shadow_operator; REAL_ZPOW_1] THEN
    SUBGOAL_THEN `Im w zpow k = Im w rpow b * Im w` SUBST1_TAC THENL
     [EXPAND_TAC "b" THEN REWRITE_TAC[GSYM RPOW_ZPOW] THEN
      ASM_SIMP_TAC[RPOW_SUB; RPOW_POW; REAL_POW_1] THEN
      UNDISCH_TAC `&0 < Im w` THEN CONV_TAC REAL_FIELD;
      REWRITE_TAC[CX_MUL] THEN CONV_TAC COMPLEX_RING];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\w. Cx(Im w rpow b)`; `shadow_operator (&1) f`; `z:complex`]
   WIRTINGER_DBAR_MUL) THEN
  ASM_REWRITE_TAC[ETA_AX] THEN DISCH_TAC THEN
  REWRITE_TAC[shadow_operator] THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[WIRTINGER_DBAR_CX_IM_RPOW] THEN
  REWRITE_TAC[shadow_operator; REAL_ZPOW_1; hyperbolic_laplacian;
              WIRTINGER_DBAR_FRECHET] THEN
  REWRITE_TAC[CNJ_MUL; CNJ_ADD; CNJ_SUB; CNJ_DIV; CNJ_CX; CNJ_II;
              CNJ_CNJ] THEN
  SUBGOAL_THEN
   `Cx(Im z zpow (&2 - k)) * Cx(Im z rpow (b - &1)) = Cx(&1) /\
    Cx(Im z zpow (&2 - k)) * Cx(Im z rpow b) = Cx(Im z) /\
    Cx b = Cx(real_of_int k) - Cx(&1)`
  MP_TAC THENL
   [REWRITE_TAC[GSYM CX_MUL; GSYM CX_SUB; CX_INJ; GSYM RPOW_ZPOW] THEN
    ASM_SIMP_TAC[GSYM RPOW_ADD] THEN EXPAND_TAC "b" THEN
    REWRITE_TAC[int_sub_th; int_of_num_th] THEN
    REWRITE_TAC[REAL_ARITH `(&2 - k) + (k - &1 - &1) = &0:real`;
                REAL_ARITH `(&2 - k) + (k - &1) = &1:real`] THEN
    REWRITE_TAC[RPOW_POW; real_pow; REAL_POW_1];
    ALL_TAC] THEN
  REWRITE_TAC[CX_MUL; CX_POW] THEN
  MP_TAC COMPLEX_POW_II_2 THEN CONV_TAC COMPLEX_FIELD);;

let SHADOW_OPERATOR_SHADOW_OPERATOR_MODULAR_SLASH = prove
 (`!k g f z.
        &0 < ring_matrix_det integer_ring g /\
        continuously_differentiable 2 upper_halfplane f /\
        z IN upper_halfplane
        ==> shadow_operator (&2 - k)
              (shadow_operator k (modular_slash k g f)) z =
            modular_slash k g
              (shadow_operator (&2 - k) (shadow_operator k f)) z`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!w. w IN upper_halfplane ==> (f:complex->complex) differentiable (at w)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_IMP_DIFFERENTIABLE_AT THEN
    MAP_EVERY EXISTS_TAC [`2`; `upper_halfplane`] THEN
    ASM_REWRITE_TAC[ARITH_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `continuously_differentiable 1 upper_halfplane (shadow_operator k f)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_SHADOW_OPERATOR THEN
    ASM_REWRITE_TAC[GSYM TWO];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. w IN upper_halfplane ==> fractional_linear g w IN upper_halfplane`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. w IN upper_halfplane
        ==> (shadow_operator k f) differentiable (at w)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_IMP_DIFFERENTIABLE_AT THEN
    MAP_EVERY EXISTS_TAC [`1`; `upper_halfplane`] THEN
    ASM_REWRITE_TAC[ARITH_EQ];
    ALL_TAC] THEN
  ABBREV_TAC `D = real_of_int(ring_matrix_det integer_ring (g:int^2^2))` THEN
  SUBGOAL_THEN `~(D = &0)` ASSUME_TAC THENL
   [EXPAND_TAC "D" THEN REWRITE_TAC[REAL_OF_INT_CLAUSES] THEN
    ASM_INT_ARITH_TAC;
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `shadow_operator (&2 - k)
      (\w. Cx(D zpow (&1 - k)) *
           modular_slash (&2 - k) g (shadow_operator k f) w) z` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SHADOW_OPERATOR_EQ THEN EXISTS_TAC `upper_halfplane` THEN
    ASM_REWRITE_TAC[OPEN_UPPER_HALFPLANE] THEN
    X_GEN_TAC `w:complex` THEN DISCH_TAC THEN EXPAND_TAC "D" THEN
    MATCH_MP_TAC SHADOW_OPERATOR_MODULAR_SLASH_GEN THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`&2 - k:int`; `modular_slash (&2 - k) g (shadow_operator k f)`;
    `Cx(D zpow (&1 - k))`; `z:complex`] SHADOW_OPERATOR_LMUL) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_IMP_DIFFERENTIABLE_AT THEN
    MAP_EVERY EXISTS_TAC [`1`; `upper_halfplane`] THEN
    ASM_REWRITE_TAC[ARITH_EQ] THEN
    MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_MODULAR_SLASH THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL
   [`&2 - k:int`; `g:int^2^2`; `shadow_operator k f`; `z:complex`]
   SHADOW_OPERATOR_MODULAR_SLASH_GEN) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[INT_ARITH `&2 - (&2 - k):int = k`; CNJ_CX] THEN
  REWRITE_TAC[COMPLEX_MUL_ASSOC; GSYM CX_MUL] THEN
  ASM_SIMP_TAC[GSYM REAL_ZPOW_ADD] THEN
  REWRITE_TAC[INT_ARITH `(&1 - k) + &1 - (&2 - k):int = &0`] THEN
  REWRITE_TAC[REAL_ZPOW_0; COMPLEX_MUL_LID]);;

(* ------------------------------------------------------------------------- *)
(* The mean of a continuous periodic function over a period does not         *)
(* depend on the period (by Fubini's theorem on the rectangle of the two     *)
(* periods). So the constant term of a function of period p on a horocycle,  *)
(* the coefficient of index 0 of z |-> f(p z) at the height y / p, which is  *)
(* the mean of f over a period on the line Im z = y, does not depend on p.   *)
(* A continuous function of period 1 is bounded on the bands                 *)
(* a <= Im z <= b, a > 0; and the constant term of a holomorphic function    *)
(* of period 1 that tends to 0 at +i oo vanishes.                            *)
(* ------------------------------------------------------------------------- *)

let INTEGRAL_PERIODIC_MEAN_UNIQUE = prove
 (`!f:real^1->real^N p q.
        f continuous_on (:real^1) /\ &0 < p /\ &0 < q /\
        (!x. f(x + lift p) = f x) /\ (!x. f(x + lift q) = f x)
        ==> inv p % integral (interval[vec 0,lift p]) f =
            inv q % integral (interval[vec 0,lift q]) f`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!a b. (f:real^1->real^N) integrable_on interval[a,b]`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_MP_TAC INTEGRABLE_CONTINUOUS THEN
    ASM_MESON_TAC[CONTINUOUS_ON_SUBSET; SUBSET_UNIV];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\(x:real^1) (t:real^1). (f:real^1->real^N)(x + t)`;
    `vec 0:real^1`; `lift p`; `vec 0:real^1`; `lift q`]
   INTEGRAL_SWAP_CONTINUOUS) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [GSYM o_DEF] THEN
    MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_ON_ADD THEN
      CONJ_TAC THEN MATCH_MP_TAC LINEAR_CONTINUOUS_ON THEN
      REWRITE_TAC[LINEAR_FSTCART; LINEAR_SNDCART];
      ASM_MESON_TAC[CONTINUOUS_ON_SUBSET; SUBSET_UNIV]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x:real^1. integral (interval[vec 0,lift q])
                  (\t. (f:real^1->real^N)(x + t)) =
                integral (interval[vec 0,lift q]) f) /\
    (!t:real^1. integral (interval[vec 0,lift p])
                  (\x. (f:real^1->real^N)(x + t)) =
                integral (interval[vec 0,lift p]) f)`
   (fun th -> REWRITE_TAC[th])
  THENL
   [CONJ_TAC THEN GEN_TAC THENL
     [GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o ABS_CONV o RAND_CONV)
       [VECTOR_ADD_SYM];
      ALL_TAC] THEN
    MATCH_MP_TAC INTEGRAL_PERIODIC_OFFSET THEN
    ASM_REWRITE_TAC[VECTOR_SUB_RZERO];
    ALL_TAC] THEN
  REWRITE_TAC[INTEGRAL_CONST] THEN
  ASM_SIMP_TAC[CONTENT_1; DROP_VEC; LIFT_DROP; REAL_LT_IMP_LE;
               REAL_SUB_RZERO] THEN
  DISCH_THEN(MP_TAC o AP_TERM `\v:real^N. (inv p * inv q) % v`) THEN
  REWRITE_TAC[VECTOR_MUL_ASSOC] THEN
  SUBGOAL_THEN
   `(inv p * inv q) * p = inv(q:real) /\
    (inv p * inv q) * q = inv(p:real)`
   (fun th -> REWRITE_TAC[th])
  THENL
   [CONJ_TAC THENL
     [ONCE_REWRITE_TAC[REAL_ARITH `(a * b) * p = (a * p) * b:real`] THEN
      ASM_SIMP_TAC[REAL_MUL_LINV; REAL_LT_IMP_NZ; REAL_MUL_LID];
      REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN
      ASM_SIMP_TAC[REAL_MUL_LINV; REAL_LT_IMP_NZ; REAL_MUL_RID]];
    DISCH_THEN(ACCEPT_TAC o SYM)]);;

let HOROCYCLE_COEFFICIENT_DILATION_MEAN = prove
 (`!f p y.
        f continuous_on upper_halfplane /\ &0 < p /\ &0 < y
        ==> horocycle_coefficient (\z. f(Cx p * z)) (&0) (y / p) =
            inv p % integral (interval[vec 0,lift p])
                             (\x. f(Cx(drop x) + ii * Cx y))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[horocycle_coefficient] THEN
  REWRITE_TAC[int_of_num_th; COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO;
              COMPLEX_NEG_0; CEXP_0; COMPLEX_MUL_RID] THEN
  MATCH_MP_TAC INTEGRAL_UNIQUE THEN
  MP_TAC(ISPECL
   [`\x. (f:complex->complex)(Cx(drop x) + ii * Cx y)`;
    `integral (interval[vec 0,lift p])
              (\x. (f:complex->complex)(Cx(drop x) + ii * Cx y))`;
    `interval[vec 0:real^1,lift p]`; `p:real`; `vec 0:real^1`]
   HAS_INTEGRAL_AFFINITY) THEN
  ASM_SIMP_TAC[REAL_LT_IMP_NZ; DIMINDEX_1; REAL_POW_1;
               REAL_ARITH `&0 < p ==> abs p = p`] THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC INTEGRABLE_INTEGRAL THEN
    MATCH_MP_TAC INTEGRABLE_CONTINUOUS THEN
    MATCH_MP_TAC CONTINUOUS_ON_HOROCYCLE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[IMAGE_AFFINITY_INTERVAL; INTERVAL_EQ_EMPTY_1; DROP_VEC;
              LIFT_DROP] THEN
  ASM_SIMP_TAC[REAL_ARITH `&0 < p ==> ~(p < &0)`; REAL_LE_INV_EQ;
               REAL_LT_IMP_LE] THEN
  REWRITE_TAC[VECTOR_MUL_RZERO; VECTOR_NEG_0; VECTOR_ADD_RID;
              GSYM LIFT_CMUL] THEN
  ASM_SIMP_TAC[REAL_MUL_LINV; REAL_LT_IMP_NZ; LIFT_NUM] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] HAS_INTEGRAL_EQ) THEN
  X_GEN_TAC `x:real^1` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  AP_TERM_TAC THEN
  REWRITE_TAC[DROP_CMUL; CX_MUL; CX_DIV; COMPLEX_ADD_LDISTRIB] THEN
  SUBGOAL_THEN `~(Cx p = Cx(&0))` MP_TAC THENL
   [REWRITE_TAC[CX_INJ] THEN ASM_REAL_ARITH_TAC;
    CONV_TAC COMPLEX_FIELD]);;

let HOROCYCLE_COEFFICIENT_PERIOD_UNIQUE = prove
 (`!f p q y.
        f continuous_on upper_halfplane /\ &0 < p /\ &0 < q /\
        (!z. z IN upper_halfplane ==> f(z + Cx p) = f z) /\
        (!z. z IN upper_halfplane ==> f(z + Cx q) = f z) /\
        &0 < y
        ==> horocycle_coefficient (\z. f(Cx p * z)) (&0) (y / p) =
            horocycle_coefficient (\z. f(Cx q * z)) (&0) (y / q)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[HOROCYCLE_COEFFICIENT_DILATION_MEAN] THEN
  MATCH_MP_TAC INTEGRAL_PERIODIC_MEAN_UNIQUE THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_ON_HOROCYCLE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THEN X_GEN_TAC `x:real^1` THEN
  REWRITE_TAC[DROP_ADD; LIFT_DROP; CX_ADD] THEN
  REWRITE_TAC[COMPLEX_RING
   `(x + p) + ii * y:complex = (x + ii * y) + p`] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  REWRITE_TAC[IN_UPPER_HALFPLANE; IM_ADD; IM_CX; IM_MUL_II; RE_CX] THEN
  ASM_REAL_ARITH_TAC);;

let HOROCYCLE_COEFFICIENT_PERIOD_EQ_0 = prove
 (`!f p q.
        f continuous_on upper_halfplane /\ &0 < p /\ &0 < q /\
        (!z. z IN upper_halfplane ==> f(z + Cx p) = f z) /\
        (!z. z IN upper_halfplane ==> f(z + Cx q) = f z) /\
        (!y. &0 < y
             ==> horocycle_coefficient (\z. f(Cx p * z)) (&0) y = Cx(&0))
        ==> !y. &0 < y
                ==> horocycle_coefficient (\z. f(Cx q * z)) (&0) y = Cx(&0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`f:complex->complex`; `p:real`; `q:real`; `q * y:real`]
   HOROCYCLE_COEFFICIENT_PERIOD_UNIQUE) THEN
  ASM_SIMP_TAC[REAL_LT_MUL] THEN
  SUBGOAL_THEN `(q * y) / q = y:real` SUBST1_TAC THENL
   [UNDISCH_TAC `&0 < q` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_SIMP_TAC[REAL_LT_DIV; REAL_LT_MUL]);;

let BOUNDED_ON_HOROCYCLE_BAND = prove
 (`!f:complex->complex a b.
        f continuous_on upper_halfplane /\
        (!z. z IN upper_halfplane ==> f(z + Cx(&1)) = f z) /\ &0 < a
        ==> ?B. !z. a <= Im z /\ Im z <= b ==> norm(f z) <= B`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:complex->complex`; `a:real`; `b:real`]
    BOUNDED_ON_HOROCYCLE_STRIP) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `B:real` THEN DISCH_TAC THEN
  X_GEN_TAC `z:complex` THEN STRIP_TAC THEN
  SUBGOAL_THEN `z IN upper_halfplane` ASSUME_TAC THENL
   [REWRITE_TAC[IN_UPPER_HALFPLANE] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPEC `f:complex->complex` PERIODIC_UPPER_HALFPLANE_INTEGER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`z:complex`; `--(int_of_real(floor(Re z)))`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  SIMP_TAC[int_neg_th; REAL_OF_INT_OF_REAL; FLOOR] THEN
  SUBGOAL_THEN
   `z + Cx(--(floor(Re z))) = Cx(Re z - floor(Re z)) + ii * Cx(Im z)`
  SUBST1_TAC THENL
   [REWRITE_TAC[COMPLEX_EQ; RE_ADD; IM_ADD; RE_CX; IM_CX; RE_MUL_II;
                IM_MUL_II] THEN
    REAL_ARITH_TAC;
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPEC `Re z` FLOOR) THEN REAL_ARITH_TAC]);;

let HOROCYCLE_COEFFICIENT_HOLOMORPHIC_LIM_NULL = prove
 (`!f y.
        f holomorphic_on upper_halfplane /\
        (!z. z IN upper_halfplane ==> f(z + Cx(&1)) = f z) /\
        (f --> Cx(&0)) at_im_posinfinity /\ &0 < y
        ==> horocycle_coefficient f (&0) y = Cx(&0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`f:complex->complex`; `&0:int`]
    HOROCYCLE_COEFFICIENT_HOLOMORPHIC) THEN
  ASM_REWRITE_TAC[int_of_num_th; REAL_MUL_LZERO; REAL_MUL_RZERO;
                  REAL_NEG_0; REAL_EXP_0; COMPLEX_MUL_RID] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:complex` (LABEL_TAC "a")) THEN
  ASM_SIMP_TAC[] THEN
  ASM_CASES_TAC `a = Cx(&0)` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `&0 < norm(a:complex) / &2` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_HALF; COMPLEX_NORM_NZ]; ALL_TAC] THEN
  UNDISCH_TAC `(f --> Cx(&0)) at_im_posinfinity` THEN
  REWRITE_TAC[LIM_AT_IM_POSINFINITY; dist; COMPLEX_SUB_RZERO] THEN
  DISCH_THEN(MP_TAC o SPEC `norm(a:complex) / &2`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `b:real`) THEN
  SUBGOAL_THEN `&0 < max (&1) b` ASSUME_TAC THENL
   [REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`f:complex->complex`; `&0:int`; `max (&1) b`; `norm(a:complex) / &2`]
   HOROCYCLE_COEFFICIENT_BOUND) THEN
  ASM_SIMP_TAC[HOLOMORPHIC_ON_IMP_CONTINUOUS_ON; NOT_IMP] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `x:real` THEN STRIP_TAC THEN
    MATCH_MP_TAC REAL_LT_IMP_LE THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC[IM_ADD; IM_CX; IM_MUL_II; RE_CX] THEN REAL_ARITH_TAC;
    UNDISCH_TAC `&0 < norm(a:complex) / &2` THEN REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Real functions of one variable: a real power of y is small against        *)
(* exp(mu y) on [a,oo), a > 0, and a function with f'' >= mu^2 f on [a,oo)   *)
(* that is o(exp(mu x)) there decays like exp(-mu x). The theorem            *)
(* REAL_SECOND_DERIVATIVE_EXPONENTIAL_DECAY of Modular/horocycle_decay.ml is *)
(* the case of a function bounded above; it is applied to                    *)
(* f - e exp(mu x).                                                          *)
(* ------------------------------------------------------------------------- *)

let REAL_RPOW_LE_EXP_SMALL = prove
 (`!K c mu e a.
        &0 < a /\ &0 < mu /\ &0 < e
        ==> ?C. !y. a <= y ==> K * y rpow c <= C + e * exp(mu * y)`,
  let lemma = prove
   (`!K c mu e.
        &0 < mu /\ &0 < e
        ==> ?C. !y. &1 <= y ==> K * y rpow c <= C + e * exp(mu * y)`,
    REPEAT STRIP_TAC THEN
    ABBREV_TAC
     `K1 = abs K * (&2 / mu) rpow (abs c) * abs c rpow (abs c)` THEN
    SUBGOAL_THEN `&0 <= K1` ASSUME_TAC THENL
     [EXPAND_TAC "K1" THEN
      REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
      REWRITE_TAC[REAL_ABS_POS] THEN MATCH_MP_TAC RPOW_POS_LE THEN
      ASM_SIMP_TAC[REAL_LE_DIV; REAL_POS; REAL_LT_IMP_LE; REAL_ABS_POS];
      ALL_TAC] THEN
    EXISTS_TAC `K1 pow 2 / (&4 * e)` THEN X_GEN_TAC `y:real` THEN
    DISCH_TAC THEN
    ABBREV_TAC `t = exp(mu * y / &2)` THEN
    SUBGOAL_THEN `exp(mu * y) = t pow 2` SUBST1_TAC THENL
     [EXPAND_TAC "t" THEN REWRITE_TAC[GSYM REAL_EXP_N] THEN
      AP_TERM_TAC THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    TRANS_TAC REAL_LE_TRANS `K1 * t:real` THEN CONJ_TAC THENL
     [TRANS_TAC REAL_LE_TRANS `abs K * y rpow (abs c)` THEN CONJ_TAC THENL
       [TRANS_TAC REAL_LE_TRANS `abs K * y rpow c` THEN CONJ_TAC THENL
         [MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL
           [REAL_ARITH_TAC;
            MATCH_MP_TAC RPOW_POS_LE THEN ASM_REAL_ARITH_TAC];
          MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
          MATCH_MP_TAC RPOW_MONO_LE THEN ASM_REWRITE_TAC[] THEN
          REAL_ARITH_TAC];
        EXPAND_TAC "K1" THEN REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN
        MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
        SUBGOAL_THEN `y = &2 / mu * (mu * y / &2)`
         (fun th -> GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [th])
        THENL
         [UNDISCH_TAC `&0 < mu` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
        GEN_REWRITE_TAC LAND_CONV [RPOW_MUL] THEN
        MATCH_MP_TAC REAL_LE_LMUL THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC RPOW_POS_LE THEN
          ASM_SIMP_TAC[REAL_LE_DIV; REAL_POS; REAL_LT_IMP_LE];
          EXPAND_TAC "t" THEN MATCH_MP_TAC RPOW_LE_EXP THEN
          REWRITE_TAC[REAL_ABS_POS] THEN MATCH_MP_TAC REAL_LE_MUL THEN
          CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC]]];
      SUBGOAL_THEN
       `K1 pow 2 / (&4 * e) + e * t pow 2 - K1 * t =
        (&2 * e * t - K1) pow 2 / (&4 * e)`
      MP_TAC THENL
       [UNDISCH_TAC `&0 < e` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
      SUBGOAL_THEN `&0 <= (&2 * e * t - K1) pow 2 / (&4 * e)` MP_TAC THENL
       [MATCH_MP_TAC REAL_LE_DIV THEN REWRITE_TAC[REAL_LE_POW_2] THEN
        ASM_REAL_ARITH_TAC;
        REAL_ARITH_TAC]]) in
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`K * a rpow c`; `c:real`; `mu * a:real`; `e:real`] lemma) THEN
  ASM_SIMP_TAC[REAL_LT_MUL] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `C:real` THEN DISCH_TAC THEN X_GEN_TAC `y:real` THEN
  DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `y / a:real`) THEN
  ASM_SIMP_TAC[REAL_LE_RDIV_EQ; REAL_MUL_LID] THEN
  REWRITE_TAC[GSYM REAL_MUL_ASSOC; GSYM RPOW_MUL] THEN
  SUBGOAL_THEN `a * y / a = y:real` (fun th -> REWRITE_TAC[th]) THEN
  UNDISCH_TAC `&0 < a` THEN CONV_TAC REAL_FIELD);;

let REAL_SECOND_DERIVATIVE_EXPONENTIAL_DECAY_GEN = prove
 (`!f f' f'' a mu.
        &0 < mu /\
        (!x. a <= x ==> (f has_real_derivative f' x) (atreal x)) /\
        (!x. a <= x ==> (f' has_real_derivative f'' x) (atreal x)) /\
        (!x. a <= x ==> mu pow 2 * f x <= f'' x) /\
        (!e. &0 < e ==> ?C. !x. a <= x ==> f x <= C + e * exp(mu * x))
        ==> !x. a <= x ==> f x <= f a * exp(--(mu * (x - a)))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `w = exp(mu * x)` THEN
  SUBGOAL_THEN `&0 < w` ASSUME_TAC THENL
   [EXPAND_TAC "w" THEN REWRITE_TAC[REAL_EXP_POS_LT]; ALL_TAC] THEN
  REWRITE_TAC[GSYM REAL_NOT_LT] THEN DISCH_TAC THEN
  ABBREV_TAC
   `e = ((f:real->real) x - f a * exp(--(mu * (x - a)))) / (&2 * w)` THEN
  SUBGOAL_THEN
   `&0 < e /\
    e * w = ((f:real->real) x - f a * exp(--(mu * (x - a)))) / &2`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "e" THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC;
      UNDISCH_TAC `&0 < w` THEN CONV_TAC REAL_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(f:real->real) x <= f a * exp(--(mu * (x - a))) + e * w`
  MP_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
  EXPAND_TAC "w" THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `e:real`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `C:real`) THEN
  MP_TAC(ISPECL
   [`\x. (f:real->real) x - e * exp(mu * x)`;
    `\x. (f':real->real) x - e * mu * exp(mu * x)`;
    `\x. (f'':real->real) x - e * mu * mu * exp(mu * x)`;
    `a:real`; `mu:real`; `C:real`]
   REAL_SECOND_DERIVATIVE_EXPONENTIAL_DECAY) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN X_GEN_TAC `t:real` THEN DISCH_TAC THENL
     [MATCH_MP_TAC HAS_REAL_DERIVATIVE_SUB THEN ASM_SIMP_TAC[] THEN
      REAL_DIFF_TAC THEN REAL_ARITH_TAC;
      MATCH_MP_TAC HAS_REAL_DERIVATIVE_SUB THEN ASM_SIMP_TAC[] THEN
      REAL_DIFF_TAC THEN REAL_ARITH_TAC;
      FIRST_X_ASSUM(MP_TAC o SPEC `t:real` o check
       (fun th -> is_forall(concl th) &&
                  can (find_term (fun u -> u = `(pow):real->num->real`))
                      (concl th))) THEN
      ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
      FIRST_X_ASSUM(MP_TAC o SPEC `t:real`) THEN ASM_REWRITE_TAC[] THEN
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `x:real`) THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `&0 <= e * exp(mu * a) * exp(--(mu * (x - a)))` MP_TAC THENL
   [REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
    REWRITE_TAC[REAL_EXP_POS_LE] THEN ASM_REAL_ARITH_TAC;
    REAL_ARITH_TAC]);;

(* ========================================================================= *)
(* The action of weight k in Maass's normalization: the translate of f       *)
(* by an integer matrix g is z |-> (j(g,z) / |j(g,z)|)^(-k) f(g z).          *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The definition and the rules: the translate depends only on the values    *)
(* of f on the upper half-plane, the translate by g h is the translate by g  *)
(* followed by the translate by h, the unit matrix acts trivially and -I by  *)
(* (-1)^k, the action is linear, the absolute value of the translate at z is *)
(* that of f at g z, the translate by g T^m at z is the translate by g at    *)
(* z + m, the translate by g^-1 undoes the translate by g, and invariance    *)
(* under S and T gives invariance under the modular group.                   *)
(* ------------------------------------------------------------------------- *)

let maass_slash = new_definition
 `maass_slash (k:int) (g:int^2^2) (f:complex->complex) =
        \z. complex_zpow (automorphy_factor g z /
                          Cx(norm(automorphy_factor g z))) (--k) *
            f(fractional_linear g z)`;;

let MAASS_SLASH = prove
 (`!k g f z.
        maass_slash k g f z =
        complex_zpow (automorphy_factor g z /
                      Cx(norm(automorphy_factor g z))) (--k) *
        f(fractional_linear g z)`,
  REWRITE_TAC[maass_slash]);;

let MAASS_SLASH_EQ_GEN = prove
 (`!k g f f' z.
        &0 < ring_matrix_det integer_ring g /\ z IN upper_halfplane /\
        (!w. w IN upper_halfplane ==> f' w = f w)
        ==> maass_slash k g f' z = maass_slash k g f z`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[maass_slash] THEN
  AP_TERM_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_SIMP_TAC[FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE]);;

let MAASS_SLASH_EQ = prove
 (`!k g f f' z.
        g IN group_carrier modular_group /\ z IN upper_halfplane /\
        (!w. w IN upper_halfplane ==> f' w = f w)
        ==> maass_slash k g f' z = maass_slash k g f z`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[maass_slash] THEN
  AP_TERM_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_SIMP_TAC[FRACTIONAL_LINEAR_MODULAR_IN_UPPER_HALFPLANE]);;

let MAASS_SLASH_MUL = prove
 (`!k g h f z.
        &0 < ring_matrix_det integer_ring g /\
        &0 < ring_matrix_det integer_ring h /\ z IN upper_halfplane
        ==> maass_slash k (ring_matrix_mul integer_ring g h) f z =
            maass_slash k h (maass_slash k g f) z`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[maass_slash] THEN
  SUBGOAL_THEN `~(ring_matrix_det integer_ring (g:int^2^2) = &0)`
  ASSUME_TAC THENL [ASM_INT_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[FRACTIONAL_LINEAR_MUL_POS; AUTOMORPHY_FACTOR_MUL_POS] THEN
  REWRITE_TAC[COMPLEX_ZPOW_DIV_NORM_MUL] THEN
  REWRITE_TAC[COMPLEX_MUL_AC]);;

let MAASS_SLASH_MUL_MODULAR = prove
 (`!k g h f z.
        g IN group_carrier modular_group /\
        h IN group_carrier modular_group /\ z IN upper_halfplane
        ==> maass_slash k (group_mul modular_group g h) f z =
            maass_slash k h (maass_slash k g f) z`,
  REWRITE_TAC[IN_MODULAR_GROUP; MODULAR_GROUP_MUL] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC MAASS_SLASH_MUL THEN ASM_REWRITE_TAC[INT_LT_01]);;

let MAASS_SLASH_ID = prove
 (`!k f. maass_slash k (ring_matrix_1 integer_ring) f = f`,
  REWRITE_TAC[FUN_EQ_THM; maass_slash; AUTOMORPHY_FACTOR_ID;
              FRACTIONAL_LINEAR_ID] THEN
  REWRITE_TAC[COMPLEX_NORM_CX; REAL_ABS_NUM; COMPLEX_DIV_1;
              COMPLEX_ZPOW_ONE; COMPLEX_MUL_LID]);;

let MAASS_SLASH_NEG = prove
 (`!k a b c d f z.
        maass_slash k (ring_mat2 (--a) (--b) (--c) (--d)) f z =
        complex_zpow (--Cx(&1)) k * maass_slash k (ring_mat2 a b c d) f z`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[maass_slash; AUTOMORPHY_FACTOR_NEG; FRACTIONAL_LINEAR_NEG;
              NORM_NEG] THEN
  REWRITE_TAC[COMPLEX_FIELD `--z / w = --Cx(&1) * z / w`] THEN
  REWRITE_TAC[COMPLEX_ZPOW_MUL; GSYM COMPLEX_MUL_ASSOC] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[COMPLEX_ZPOW_NEG; COMPLEX_INV_ZPOW] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC COMPLEX_FIELD);;

let MAASS_SLASH_ADD = prove
 (`!k g f1 f2.
        maass_slash k g (\z. f1 z + f2 z) =
        \z. maass_slash k g f1 z + maass_slash k g f2 z`,
  REWRITE_TAC[maass_slash; FUN_EQ_THM] THEN CONV_TAC COMPLEX_RING);;

let MAASS_SLASH_SUB = prove
 (`!k g f1 f2.
        maass_slash k g (\z. f1 z - f2 z) =
        \z. maass_slash k g f1 z - maass_slash k g f2 z`,
  REWRITE_TAC[maass_slash; FUN_EQ_THM] THEN CONV_TAC COMPLEX_RING);;

let MAASS_SLASH_CMUL = prove
 (`!k g c f.
        maass_slash k g (\z. c * f z) = \z. c * maass_slash k g f z`,
  REWRITE_TAC[maass_slash; FUN_EQ_THM] THEN CONV_TAC COMPLEX_RING);;

let MAASS_SLASH_NEGATION = prove
 (`!k g f. maass_slash k g (\z. --(f z)) = \z. --(maass_slash k g f z)`,
  REWRITE_TAC[maass_slash; FUN_EQ_THM] THEN CONV_TAC COMPLEX_RING);;

let MAASS_SLASH_0 = prove
 (`!k g. maass_slash k g (\z. Cx(&0)) = \z. Cx(&0)`,
  REWRITE_TAC[maass_slash; FUN_EQ_THM; COMPLEX_MUL_RZERO]);;

let MAASS_SLASH_VSUM = prove
 (`!k g (f:A->complex->complex) s.
        FINITE s
        ==> maass_slash k g (\z. vsum s (\i. f i z)) =
            \z. vsum s (\i. maass_slash k g (f i) z)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[maass_slash; FUN_EQ_THM] THEN
  ASM_SIMP_TAC[VSUM_COMPLEX_LMUL]);;

let MAASS_SLASH_NORM_GEN = prove
 (`!k g f z.
        &0 < ring_matrix_det integer_ring g /\ z IN upper_halfplane
        ==> norm(maass_slash k g f z) = norm(f(fractional_linear g z))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[maass_slash; COMPLEX_NORM_MUL] THEN
  SUBGOAL_THEN `~(automorphy_factor g z = Cx(&0))` ASSUME_TAC THENL
   [MATCH_MP_TAC AUTOMORPHY_FACTOR_NONZERO THEN
    RULE_ASSUM_TAC(REWRITE_RULE[IN_UPPER_HALFPLANE]) THEN
    ASM_REWRITE_TAC[] THEN ASM_INT_ARITH_TAC;
    ASM_SIMP_TAC[COMPLEX_NORM_ZPOW_DIV_NORM; REAL_MUL_LID]]);;

let MAASS_SLASH_NORM = prove
 (`!k g f z.
        g IN group_carrier modular_group /\ z IN upper_halfplane
        ==> norm(maass_slash k g f z) = norm(f(fractional_linear g z))`,
  REWRITE_TAC[IN_MODULAR_GROUP] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC MAASS_SLASH_NORM_GEN THEN ASM_REWRITE_TAC[INT_LT_01]);;

let MAASS_SLASH_FRACTIONAL_LINEAR_GEN = prove
 (`!k g f z.
        &0 < ring_matrix_det integer_ring g /\ z IN upper_halfplane
        ==> f(fractional_linear g z) =
            complex_zpow (automorphy_factor g z /
                          Cx(norm(automorphy_factor g z))) k *
            maass_slash k g f z`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[maass_slash] THEN
  SUBGOAL_THEN `~(automorphy_factor g z = Cx(&0))` ASSUME_TAC THENL
   [MATCH_MP_TAC AUTOMORPHY_FACTOR_NONZERO THEN
    RULE_ASSUM_TAC(REWRITE_RULE[IN_UPPER_HALFPLANE]) THEN
    ASM_REWRITE_TAC[] THEN ASM_INT_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC `k:int` o
    MATCH_MP COMPLEX_ZPOW_DIV_NORM_NEG_MUL) THEN
  CONV_TAC COMPLEX_RING);;

let MAASS_SLASH_FRACTIONAL_LINEAR = prove
 (`!k g f z.
        g IN group_carrier modular_group /\ z IN upper_halfplane
        ==> f(fractional_linear g z) =
            complex_zpow (automorphy_factor g z /
                          Cx(norm(automorphy_factor g z))) k *
            maass_slash k g f z`,
  REWRITE_TAC[IN_MODULAR_GROUP] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC MAASS_SLASH_FRACTIONAL_LINEAR_GEN THEN
  ASM_REWRITE_TAC[INT_LT_01]);;

let MAASS_SLASH_EQ_FRACTIONAL_LINEAR = prove
 (`!k g f z w.
        g IN group_carrier modular_group /\ z IN upper_halfplane
        ==> (maass_slash k g f z = w <=>
             f(fractional_linear g z) =
             complex_zpow (automorphy_factor g z /
                           Cx(norm(automorphy_factor g z))) k * w)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[MAASS_SLASH_FRACTIONAL_LINEAR] THEN
  REWRITE_TAC[COMPLEX_EQ_MUL_LCANCEL; COMPLEX_ZPOW_EQ_0;
              COMPLEX_DIV_EQ_0; CX_INJ; COMPLEX_NORM_ZERO] THEN
  ASM_SIMP_TAC[AUTOMORPHY_FACTOR_NONZERO_MODULAR]);;

let MAASS_SLASH_TRANSLATION = prove
 (`!k n f z.
        maass_slash k (ring_mat2 (&1) n (&0) (&1)) f z =
        f(z + Cx(real_of_int n))`,
  REWRITE_TAC[maass_slash; AUTOMORPHY_FACTOR_TRANSLATION;
              FRACTIONAL_LINEAR_TRANSLATION] THEN
  REWRITE_TAC[COMPLEX_NORM_CX; REAL_ABS_NUM; COMPLEX_DIV_1;
              COMPLEX_ZPOW_ONE; COMPLEX_MUL_LID]);;

let MAASS_SLASH_T = prove
 (`!k f z. maass_slash k sl2_t f z = f(z + Cx(&1))`,
  REWRITE_TAC[sl2_t; MAASS_SLASH_TRANSLATION; int_of_num_th]);;

let MAASS_SLASH_S = prove
 (`!k f z. maass_slash k sl2_s f z =
           complex_zpow (z / Cx(norm z)) (--k) * f(--inv z)`,
  REWRITE_TAC[maass_slash; AUTOMORPHY_FACTOR_S; FRACTIONAL_LINEAR_S]);;

let MAASS_SLASH_MUL_TRANSLATION = prove
 (`!k g m f z.
        maass_slash k
          (ring_matrix_mul integer_ring g (ring_mat2 (&1) m (&0) (&1))) f z =
        maass_slash k g f (z + Cx(real_of_int m))`,
  REWRITE_TAC[maass_slash; AUTOMORPHY_FACTOR_MUL_TRANSLATION;
              FRACTIONAL_LINEAR_MUL_TRANSLATION]);;

let MAASS_SLASH_INV = prove
 (`!k g f z.
        g IN group_carrier modular_group /\ z IN upper_halfplane
        ==> maass_slash k (group_inv modular_group g)
                          (maass_slash k g f) z = f z`,
  REPEAT STRIP_TAC THEN
  W(MP_TAC o PART_MATCH (rand o rand) MAASS_SLASH_MUL_MODULAR o
    lhand o snd) THEN
  ASM_SIMP_TAC[GROUP_INV] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[GROUP_MUL_RINV; MODULAR_GROUP_ID; MAASS_SLASH_ID]);;

let MAASS_SLASH_INVARIANT_GENERATORS = prove
 (`!k f. (!z. z IN upper_halfplane ==> maass_slash k sl2_s f z = f z) /\
         (!z. z IN upper_halfplane ==> maass_slash k sl2_t f z = f z)
         ==> !g z. g IN group_carrier modular_group /\ z IN upper_halfplane
                   ==> maass_slash k g f z = f z`,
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
     `maass_slash k (group_inv modular_group g) f z =
      maass_slash k (group_inv modular_group g) (maass_slash k g f) z`
    SUBST1_TAC THENL
     [GEN_REWRITE_TAC BINOP_CONV [MAASS_SLASH] THEN AP_TERM_TAC THEN
      CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[MAASS_SLASH_INV]];
    MAP_EVERY X_GEN_TAC [`g:int^2^2`; `h:int^2^2`] THEN STRIP_TAC THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[MAASS_SLASH_MUL_MODULAR] THEN
    SUBGOAL_THEN `fractional_linear h z IN upper_halfplane` ASSUME_TAC THENL
     [ASM_SIMP_TAC[FRACTIONAL_LINEAR_MODULAR_IN_UPPER_HALFPLANE];
      ALL_TAC] THEN
    GEN_REWRITE_TAC LAND_CONV [MAASS_SLASH] THEN ASM_SIMP_TAC[] THEN
    REWRITE_TAC[GSYM MAASS_SLASH] THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Reflection and conjugation: both change the weight k to --k.              *)
(* ------------------------------------------------------------------------- *)

let MAASS_SLASH_NEG_CNJ = prove
 (`!k g f z.
        maass_slash k g (\w. f(--cnj w)) z =
        maass_slash (--k)
          (ring_mat2 (g$1$1) (--(g$1$2)) (--(g$2$1)) (g$2$2)) f (--cnj z)`,
  REWRITE_TAC[maass_slash; GSYM FRACTIONAL_LINEAR_NEG_CNJ;
              AUTOMORPHY_FACTOR_NEG_CNJ; COMPLEX_NORM_CNJ;
              COMPLEX_ZPOW_CNJ_DIV_NORM; INT_NEG_NEG]);;

let MAASS_SLASH_CNJ = prove
 (`!k g f z.
        cnj(maass_slash k g f z) = maass_slash (--k) g (\w. cnj(f w)) z`,
  REWRITE_TAC[maass_slash; CNJ_MUL; CNJ_ZPOW; CNJ_DIV; CNJ_CX;
              COMPLEX_ZPOW_CNJ_DIV_NORM]);;

let MAASS_SLASH_CNJ_NEG_CNJ = prove
 (`!k g f z.
        maass_slash k g (\w. cnj(f(--cnj w))) z =
        cnj(maass_slash k
              (ring_mat2 (g$1$1) (--(g$1$2)) (--(g$2$1)) (g$2$2)) f
              (--cnj z))`,
  REWRITE_TAC[MAASS_SLASH_CNJ; GSYM MAASS_SLASH_NEG_CNJ; INT_NEG_NEG]);;

(* ------------------------------------------------------------------------- *)
(* The holomorphic normalization: the action of weight k on y^(k/2) f is     *)
(* y^(k/2) times the slash of weight k of f, with the factor det(g)^(k/2)    *)
(* for an integer matrix g of positive determinant. So the action of weight  *)
(* k is the slash of weight k conjugated by the multiplication with          *)
(* y^(k/2), and it keeps continuous differentiability.                       *)
(* ------------------------------------------------------------------------- *)

let MAASS_SLASH_RPOW_MUL_GEN = prove
 (`!k g f z.
        &0 < ring_matrix_det integer_ring g /\ z IN upper_halfplane
        ==> maass_slash k g (\w. Cx(Im w rpow (real_of_int k / &2)) * f w) z =
            Cx(real_of_int(ring_matrix_det integer_ring g) rpow
               (real_of_int k / &2)) *
            Cx(Im z rpow (real_of_int k / &2)) * modular_slash k g f z`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[maass_slash; modular_slash; IM_FRACTIONAL_LINEAR] THEN
  SUBGOAL_THEN `~(automorphy_factor g z = Cx(&0))` MP_TAC THENL
   [MATCH_MP_TAC AUTOMORPHY_FACTOR_NONZERO THEN
    RULE_ASSUM_TAC(REWRITE_RULE[IN_UPPER_HALFPLANE]) THEN
    ASM_REWRITE_TAC[] THEN ASM_INT_ARITH_TAC;
    ALL_TAC] THEN
  SPEC_TAC(`automorphy_factor g z`,`j:complex`) THEN GEN_TAC THEN
  DISCH_TAC THEN
  REWRITE_TAC[RPOW_MUL; RPOW_DIV; CX_MUL; CX_DIV] THEN
  SUBGOAL_THEN
   `(norm(j:complex) pow 2) rpow (real_of_int k / &2) = norm j zpow k`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM RPOW_POW] THEN
    SIMP_TAC[RPOW_RPOW; NORM_POS_LE] THEN
    REWRITE_TAC[REAL_ARITH `&2 * x / &2 = x:real`; RPOW_ZPOW];
    ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_ZPOW_NEG; COMPLEX_ZPOW_DIV; CX_ZPOW] THEN
  SUBGOAL_THEN
   `~(complex_zpow j k = Cx(&0)) /\
    ~(complex_zpow (Cx(norm(j:complex))) k = Cx(&0))`
  MP_TAC THENL
   [ASM_REWRITE_TAC[COMPLEX_ZPOW_EQ_0; CX_INJ; COMPLEX_NORM_ZERO];
    CONV_TAC COMPLEX_FIELD]);;

let MAASS_SLASH_RPOW_MUL = prove
 (`!k g f z.
        g IN group_carrier modular_group /\ z IN upper_halfplane
        ==> maass_slash k g (\w. Cx(Im w rpow (real_of_int k / &2)) * f w) z =
            Cx(Im z rpow (real_of_int k / &2)) * modular_slash k g f z`,
  REWRITE_TAC[IN_MODULAR_GROUP] THEN REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`k:int`; `g:int^2^2`; `f:complex->complex`; `z:complex`]
    MAASS_SLASH_RPOW_MUL_GEN) THEN
  ASM_REWRITE_TAC[INT_LT_01; int_of_num_th; RPOW_ONE; COMPLEX_MUL_LID]);;

let MAASS_SLASH_MODULAR_SLASH_GEN = prove
 (`!k g f z.
        &0 < ring_matrix_det integer_ring g /\ z IN upper_halfplane
        ==> maass_slash k g f z =
            Cx(real_of_int(ring_matrix_det integer_ring g) rpow
               (real_of_int k / &2)) *
            Cx(Im z rpow (real_of_int k / &2)) *
            modular_slash k g
              (\w. Cx(Im w rpow (--(real_of_int k / &2))) * f w) z`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL
   [`k:int`; `g:int^2^2`;
    `\w. Cx(Im w rpow (--(real_of_int k / &2))) * (f:complex->complex) w`;
    `z:complex`] MAASS_SLASH_RPOW_MUL_GEN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC MAASS_SLASH_EQ_GEN THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `w:complex` THEN REWRITE_TAC[IN_UPPER_HALFPLANE] THEN
  DISCH_TAC THEN REWRITE_TAC[COMPLEX_MUL_ASSOC; GSYM CX_MUL] THEN
  ASM_SIMP_TAC[GSYM RPOW_ADD; REAL_ADD_RINV; RPOW_0; COMPLEX_MUL_LID]);;

let MAASS_SLASH_MODULAR_SLASH = prove
 (`!k g f z.
        g IN group_carrier modular_group /\ z IN upper_halfplane
        ==> maass_slash k g f z =
            Cx(Im z rpow (real_of_int k / &2)) *
            modular_slash k g
              (\w. Cx(Im w rpow (--(real_of_int k / &2))) * f w) z`,
  REWRITE_TAC[IN_MODULAR_GROUP] THEN REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`k:int`; `g:int^2^2`; `f:complex->complex`; `z:complex`]
    MAASS_SLASH_MODULAR_SLASH_GEN) THEN
  ASM_REWRITE_TAC[INT_LT_01; int_of_num_th; RPOW_ONE; COMPLEX_MUL_LID]);;

let CONTINUOUSLY_DIFFERENTIABLE_MAASS_SLASH = prove
 (`!n k g f.
        &0 < ring_matrix_det integer_ring g /\
        continuously_differentiable n upper_halfplane f
        ==> continuously_differentiable n upper_halfplane
              (maass_slash k g f)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_EQ THEN
  EXISTS_TAC
   `\z. Cx(real_of_int(ring_matrix_det integer_ring (g:int^2^2)) rpow
           (real_of_int k / &2)) *
        Cx(Im z rpow (real_of_int k / &2)) *
        modular_slash k g
          (\w. Cx(Im w rpow (--(real_of_int k / &2))) * f w) z` THEN
  REWRITE_TAC[OPEN_UPPER_HALFPLANE] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[GSYM MAASS_SLASH_MODULAR_SLASH_GEN]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_COMPLEX_LMUL THEN
  REWRITE_TAC[OPEN_UPPER_HALFPLANE] THEN
  MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_COMPLEX_MUL THEN
  REWRITE_TAC[OPEN_UPPER_HALFPLANE; CONTINUOUSLY_DIFFERENTIABLE_CX_IM_RPOW;
              ETA_AX] THEN
  MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_MODULAR_SLASH THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_COMPLEX_MUL THEN
  ASM_REWRITE_TAC[OPEN_UPPER_HALFPLANE;
                  CONTINUOUSLY_DIFFERENTIABLE_CX_IM_RPOW]);;

let CONTINUOUS_ON_MAASS_SLASH = prove
 (`!k g f.
        g IN group_carrier modular_group /\
        f continuous_on upper_halfplane
        ==> maass_slash k g f continuous_on upper_halfplane`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`0`; `k:int`; `g:int^2^2`; `f:complex->complex`]
    CONTINUOUSLY_DIFFERENTIABLE_MAASS_SLASH) THEN
  ASM_REWRITE_TAC[continuously_differentiable] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  UNDISCH_TAC `g IN group_carrier modular_group` THEN
  SIMP_TAC[IN_MODULAR_GROUP; INT_LT_01]);;

(* ------------------------------------------------------------------------- *)
(* The invariance of the Laplacian of weight k under the action of weight    *)
(* k; an eigenfunction stays one with the same eigenvalue.                   *)
(* ------------------------------------------------------------------------- *)

let HYPERBOLIC_LAPLACIAN_MAASS_SLASH_GEN = prove
 (`!k g f z.
        &0 < ring_matrix_det integer_ring g /\
        continuously_differentiable 2 upper_halfplane f /\
        z IN upper_halfplane
        ==> hyperbolic_laplacian (real_of_int k) (maass_slash k g f) z =
            maass_slash k g (hyperbolic_laplacian (real_of_int k) f) z`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `a = real_of_int k / &2` THEN
  ABBREV_TAC `q = \w. Cx(Im w rpow (--a)) * (f:complex->complex) w` THEN
  ABBREV_TAC
   `dk = Cx(real_of_int(ring_matrix_det integer_ring (g:int^2^2)) rpow a)` THEN
  SUBGOAL_THEN
   `continuously_differentiable 2 upper_halfplane (q:complex->complex)`
  ASSUME_TAC THENL
   [EXPAND_TAC "q" THEN
    MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_COMPLEX_MUL THEN
    ASM_REWRITE_TAC[OPEN_UPPER_HALFPLANE;
                    CONTINUOUSLY_DIFFERENTIABLE_CX_IM_RPOW];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `continuously_differentiable 2 upper_halfplane (modular_slash k g q)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_MODULAR_SLASH THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!h w. continuously_differentiable 2 upper_halfplane h /\
          w IN upper_halfplane
          ==> hyperbolic_laplacian (real_of_int k)
                (\v. Cx(Im v rpow a) * h v) w =
              Cx(Im w rpow a) *
              (Cx(a * (&1 - a)) * h w -
               shadow_operator (&2 - k) (shadow_operator k h) w)`
   (LABEL_TAC "lap")
  THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`real_of_int k`; `a:real`; `h:complex->complex`; `upper_halfplane`;
      `w:complex`] HYPERBOLIC_LAPLACIAN_RPOW_MUL) THEN
    ASM_REWRITE_TAC[OPEN_UPPER_HALFPLANE; SUBSET_REFL] THEN
    DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[SHADOW_OPERATOR_SHADOW_OPERATOR] THEN
    EXPAND_TAC "a" THEN
    REWRITE_TAC[REAL_ARITH `&2 * k / &2 * y = k * y:real`] THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. w IN upper_halfplane
        ==> Cx(Im w rpow a) * q w = (f:complex->complex) w /\
            Cx(Im w rpow (--a)) * Cx(Im w rpow a) = Cx(&1)`
   (LABEL_TAC "fphi")
  THENL
   [EXPAND_TAC "q" THEN
    REWRITE_TAC[IN_UPPER_HALFPLANE; COMPLEX_MUL_ASSOC; GSYM CX_MUL] THEN
    SIMP_TAC[GSYM RPOW_ADD; REAL_ADD_RINV; REAL_ADD_LINV; RPOW_0;
             COMPLEX_MUL_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `hyperbolic_laplacian (real_of_int k) (maass_slash k g f) z =
    dk * Cx(Im z rpow a) *
    (Cx(a * (&1 - a)) * modular_slash k g q z -
     modular_slash k g
       (shadow_operator (&2 - k) (shadow_operator k q)) z)`
  SUBST1_TAC THENL
   [TRANS_TAC EQ_TRANS
     `hyperbolic_laplacian (real_of_int k)
        (\w. dk * (\v. Cx(Im v rpow a) * modular_slash k g q v) w) z` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC HYPERBOLIC_LAPLACIAN_EQ THEN
      EXISTS_TAC `upper_halfplane` THEN
      ASM_REWRITE_TAC[OPEN_UPPER_HALFPLANE] THEN
      X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
      MP_TAC(SPECL [`k:int`; `g:int^2^2`; `f:complex->complex`; `w:complex`]
        MAASS_SLASH_MODULAR_SLASH_GEN) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`real_of_int k`; `\v. Cx(Im v rpow a) * modular_slash k g q v`;
      `dk:complex`; `upper_halfplane`; `z:complex`]
     HYPERBOLIC_LAPLACIAN_LMUL) THEN
    ASM_REWRITE_TAC[OPEN_UPPER_HALFPLANE] THEN ANTS_TAC THENL
     [MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_COMPLEX_MUL THEN
      ASM_REWRITE_TAC[OPEN_UPPER_HALFPLANE;
                      CONTINUOUSLY_DIFFERENTIABLE_CX_IM_RPOW; ETA_AX];
      DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "lap" (MP_TAC o SPECL [`modular_slash k g q`; `z:complex`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[SHADOW_OPERATOR_SHADOW_OPERATOR_MODULAR_SLASH];
    ALL_TAC] THEN
  MP_TAC(SPECL
   [`k:int`; `g:int^2^2`; `hyperbolic_laplacian (real_of_int k) f`;
    `z:complex`] MAASS_SLASH_MODULAR_SLASH_GEN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN
  TRANS_TAC EQ_TRANS
   `modular_slash k g
      (\w. Cx(a * (&1 - a)) * q w -
           shadow_operator (&2 - k) (shadow_operator k q) w) z` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[modular_slash; complex_div] THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  MATCH_MP_TAC MODULAR_SLASH_EQ_GEN THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`real_of_int k`; `f:complex->complex`;
    `\v. Cx(Im v rpow a) * (q:complex->complex) v`;
    `upper_halfplane`; `w:complex`] HYPERBOLIC_LAPLACIAN_EQ) THEN
  ASM_SIMP_TAC[OPEN_UPPER_HALFPLANE] THEN DISCH_THEN SUBST1_TAC THEN
  USE_THEN "lap" (MP_TAC o SPECL [`q:complex->complex`; `w:complex`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[COMPLEX_MUL_ASSOC] THEN
  ASM_SIMP_TAC[COMPLEX_MUL_LID]);;

let HYPERBOLIC_LAPLACIAN_MAASS_SLASH = prove
 (`!k g f z.
        g IN group_carrier modular_group /\
        continuously_differentiable 2 upper_halfplane f /\
        z IN upper_halfplane
        ==> hyperbolic_laplacian (real_of_int k) (maass_slash k g f) z =
            maass_slash k g (hyperbolic_laplacian (real_of_int k) f) z`,
  REWRITE_TAC[IN_MODULAR_GROUP] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC HYPERBOLIC_LAPLACIAN_MAASS_SLASH_GEN THEN
  ASM_REWRITE_TAC[INT_LT_01]);;

let HYPERBOLIC_LAPLACIAN_EIGENFUNCTION_MAASS_SLASH_GEN = prove
 (`!k lam g f.
        &0 < ring_matrix_det integer_ring g /\
        continuously_differentiable 2 upper_halfplane f /\
        (!z. z IN upper_halfplane
             ==> hyperbolic_laplacian (real_of_int k) f z = lam * f z)
        ==> !z. z IN upper_halfplane
                ==> hyperbolic_laplacian (real_of_int k)
                      (maass_slash k g f) z =
                    lam * maass_slash k g f z`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[HYPERBOLIC_LAPLACIAN_MAASS_SLASH_GEN] THEN
  TRANS_TAC EQ_TRANS `maass_slash k g (\w. lam * f w) z` THEN CONJ_TAC THENL
   [MATCH_MP_TAC MAASS_SLASH_EQ_GEN THEN ASM_SIMP_TAC[];
    REWRITE_TAC[MAASS_SLASH_CMUL]]);;

let HYPERBOLIC_LAPLACIAN_EIGENFUNCTION_MAASS_SLASH = prove
 (`!k lam g f.
        g IN group_carrier modular_group /\
        continuously_differentiable 2 upper_halfplane f /\
        (!z. z IN upper_halfplane
             ==> hyperbolic_laplacian (real_of_int k) f z = lam * f z)
        ==> !z. z IN upper_halfplane
                ==> hyperbolic_laplacian (real_of_int k)
                      (maass_slash k g f) z =
                    lam * maass_slash k g f z`,
  REWRITE_TAC[IN_MODULAR_GROUP] THEN REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`k:int`; `lam:complex`; `g:int^2^2`; `f:complex->complex`]
    HYPERBOLIC_LAPLACIAN_EIGENFUNCTION_MAASS_SLASH_GEN) THEN
  ASM_SIMP_TAC[INT_LT_01]);;

(* ------------------------------------------------------------------------- *)
(* Periods of the translates of a function that is invariant under a set     *)
(* G of matrices of the modular group: maass_slash k y f depends only on the *)
(* coset G y, and maass_slash k g f has the period n if g T^n g^-1 is in G;  *)
(* so it has the period modular_cusp_width G g for a subgroup G of finite    *)
(* index.                                                                    *)
(* ------------------------------------------------------------------------- *)

let MAASS_SLASH_RIGHT_COSET = prove
 (`!k G f x y z.
        G SUBSET group_carrier modular_group /\
        (!g w. g IN G /\ w IN upper_halfplane
               ==> maass_slash k g f w = f w) /\
        x IN group_carrier modular_group /\
        y IN right_coset modular_group G x /\ z IN upper_halfplane
        ==> maass_slash k y f z = maass_slash k x f z`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[right_coset; group_setmul; IN_ELIM_THM; IN_SING; SUBSET] THEN
  REWRITE_TAC[LEFT_AND_EXISTS_THM; RIGHT_AND_EXISTS_THM;
              LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`g:int^2^2`; `x':int^2^2`] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[MAASS_SLASH_MUL_MODULAR] THEN
  MATCH_MP_TAC MAASS_SLASH_EQ THEN ASM_SIMP_TAC[]);;

let MAASS_SLASH_PERIODIC = prove
 (`!k G f g n z.
        G SUBSET group_carrier modular_group /\
        (!g' w. g' IN G /\ w IN upper_halfplane
                ==> maass_slash k g' f w = f w) /\
        g IN group_carrier modular_group /\
        group_conjugation modular_group g (ring_mat2 (&1) n (&0) (&1)) IN G /\
        z IN upper_halfplane
        ==> maass_slash k g f (z + Cx(real_of_int n)) =
            maass_slash k g f z`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM MAASS_SLASH_TRANSLATION] THEN
  ASM_SIMP_TAC[GSYM MAASS_SLASH_MUL_MODULAR; MODULAR_GROUP_TRANSLATION] THEN
  MATCH_MP_TAC MAASS_SLASH_RIGHT_COSET THEN
  EXISTS_TAC `G:int^2^2->bool` THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[IN_RIGHT_COSET; GROUP_MUL; MODULAR_GROUP_TRANSLATION] THEN
  UNDISCH_TAC
   `group_conjugation modular_group g (ring_mat2 (&1) n (&0) (&1)) IN G` THEN
  ASM_SIMP_TAC[group_conjugation; GROUP_MUL_ASSOC; GROUP_INV;
               MODULAR_GROUP_TRANSLATION]);;

let MAASS_SLASH_PERIODIC_CUSP_WIDTH = prove
 (`!k G f g z.
        G subgroup_of modular_group /\
        FINITE(group_cosets modular_group G) /\
        (!g' w. g' IN G /\ w IN upper_halfplane
                ==> maass_slash k g' f w = f w) /\
        g IN group_carrier modular_group /\ z IN upper_halfplane
        ==> maass_slash k g f (z + Cx(&(modular_cusp_width G g))) =
            maass_slash k g f z`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:int`; `G:int^2^2->bool`; `f:complex->complex`; `g:int^2^2`;
    `&(modular_cusp_width G g):int`; `z:complex`] MAASS_SLASH_PERIODIC) THEN
  REWRITE_TAC[int_of_num_th] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET; MODULAR_CUSP_WIDTH]);;

(* ========================================================================= *)
(* Functions of weight k with a character at the level n: the law            *)
(*   maass_slash k g f z = c(g22) f z   for g in Gamma_0(n),                 *)
(* c a Dirichlet character modulo a divisor d of n and c(g22) written        *)
(* c(num_of_int(g$2$2 rem &d)).                                              *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The law says f(g z) = (j / |j|)^k c(g22) f(z). Such a function is         *)
(* invariant under Gamma_1(n) and has the period 1, |f| is invariant under   *)
(* Gamma_0(n), every translate maass_slash k g f, g in the modular group,    *)
(* has the period n, and c may be replaced by any character modulo n that    *)
(* agrees with it on the numbers coprime to n. If the translates are square  *)
(* integrable for dx dy / y^2 over the strip of width 1, they are so over    *)
(* the strips of every width.                                                *)
(* ------------------------------------------------------------------------- *)

let MAASS_SLASH_CHARACTER_FRACTIONAL_LINEAR = prove
 (`!k n d c f.
        (!g z. g IN congruence_subgroup_0 n /\ z IN upper_halfplane
               ==> maass_slash k g f z =
                   c(num_of_int(g$2$2 rem &d)) * f z) <=>
        (!g z. g IN congruence_subgroup_0 n /\ z IN upper_halfplane
               ==> f(fractional_linear g z) =
                   complex_zpow (automorphy_factor g z /
                                 Cx(norm(automorphy_factor g z))) k *
                   c(num_of_int(g$2$2 rem &d)) * f z)`,
  REPEAT GEN_TAC THEN
  AP_TERM_TAC THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
  X_GEN_TAC `g:int^2^2` THEN REWRITE_TAC[] THEN
  AP_TERM_TAC THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
  X_GEN_TAC `z:complex` THEN REWRITE_TAC[] THEN
  ASM_CASES_TAC `(g:int^2^2) IN congruence_subgroup_0 n` THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `z IN upper_halfplane` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MAASS_SLASH_EQ_FRACTIONAL_LINEAR THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[IN_CONGRUENCE_SUBGROUP_0]);;

let MAASS_SLASH_CHARACTER_CONGRUENCE_SUBGROUP_1 = prove
 (`!k n d c f.
        ~(d = 0) /\ dirichlet_character d c /\ d divides n /\
        (!g z. g IN congruence_subgroup_0 n /\ z IN upper_halfplane
               ==> maass_slash k g f z = c(num_of_int(g$2$2 rem &d)) * f z)
        ==> !g z. g IN congruence_subgroup_1 n /\ z IN upper_halfplane
                  ==> maass_slash k g f z = f z`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(g:int^2^2) IN congruence_subgroup_0 n` ASSUME_TAC THENL
   [ASM_MESON_TAC[CONGRUENCE_SUBGROUPS_SUBSET; SUBSET]; ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN
   `(c:num->complex)(num_of_int((g:int^2^2)$2$2 rem &d)) = Cx(&1)`
   (fun th -> REWRITE_TAC[th; COMPLEX_MUL_LID]) THEN
  MP_TAC(SPECL [`d:num`; `c:num->complex`; `(g:int^2^2)$2$2`; `1`]
    DIRICHLET_CHARACTER_NUM_OF_INT_REM) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [UNDISCH_TAC `(g:int^2^2) IN congruence_subgroup_1 n` THEN
    REWRITE_TAC[IN_CONGRUENCE_SUBGROUP_1] THEN STRIP_TAC THEN
    MAP_EVERY UNDISCH_TAC
     [`((g:int^2^2)$2$2 == &1) (mod &n)`; `(d:num) divides n`] THEN
    REWRITE_TAC[num_divides] THEN CONV_TAC INTEGER_RULE;
    DISCH_THEN SUBST1_TAC THEN ASM_MESON_TAC[DIRICHLET_CHARACTER_EQ_1]]);;

let MAASS_SLASH_CHARACTER_PERIODIC = prove
 (`!k n d c f g z.
        ~(d = 0) /\ dirichlet_character d c /\ d divides n /\
        (!h z. h IN congruence_subgroup_0 n /\ z IN upper_halfplane
               ==> maass_slash k h f z = c(num_of_int(h$2$2 rem &d)) * f z) /\
        g IN group_carrier modular_group /\ z IN upper_halfplane
        ==> maass_slash k g f (z + Cx(&n)) = maass_slash k g f z`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:int`; `congruence_subgroup_1 n`; `f:complex->complex`; `g:int^2^2`;
    `&n:int`; `z:complex`] MAASS_SLASH_PERIODIC) THEN
  REWRITE_TAC[int_of_num_th] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET; SUBGROUP_OF_CONGRUENCE_SUBGROUP_1;
               CONGRUENCE_SUBGROUP_1_CONJUGATION_TRANSLATION] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC MAASS_SLASH_CHARACTER_CONGRUENCE_SUBGROUP_1 THEN
    MAP_EVERY EXISTS_TAC [`d:num`; `c:num->complex`] THEN
    ASM_REWRITE_TAC[];
    CONV_TAC INTEGER_RULE]);;

let MAASS_SLASH_CHARACTER_T = prove
 (`!k n d c f.
        ~(d = 0) /\ dirichlet_character d c /\
        (!g z. g IN congruence_subgroup_0 n /\ z IN upper_halfplane
               ==> maass_slash k g f z = c(num_of_int(g$2$2 rem &d)) * f z)
        ==> !z. z IN upper_halfplane ==> f(z + Cx(&1)) = f z`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`sl2_t`; `z:complex`]) THEN
  ASM_REWRITE_TAC[SL2_T_IN_CONGRUENCE_SUBGROUP_0; MAASS_SLASH_T] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPECL [`d:num`; `c:num->complex`; `(sl2_t:int^2^2)$2$2`; `1`]
    DIRICHLET_CHARACTER_NUM_OF_INT_REM) THEN
  ASM_REWRITE_TAC[sl2_t; RING_MAT2_COMPONENT; INT_CONG_REFL] THEN
  DISCH_THEN SUBST1_TAC THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP DIRICHLET_CHARACTER_EQ_1) THEN
  REWRITE_TAC[COMPLEX_MUL_LID]);;

let MAASS_SLASH_CHARACTER_NORM = prove
 (`!k n d c f g z.
        ~(d = 0) /\ dirichlet_character d c /\ d divides n /\
        (!g z. g IN congruence_subgroup_0 n /\ z IN upper_halfplane
               ==> maass_slash k g f z = c(num_of_int(g$2$2 rem &d)) * f z) /\
        g IN congruence_subgroup_0 n /\ z IN upper_halfplane
        ==> norm(f(fractional_linear g z)) = norm(f z)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(g:int^2^2) IN group_carrier modular_group` ASSUME_TAC THENL
   [ASM_MESON_TAC[IN_CONGRUENCE_SUBGROUP_0]; ALL_TAC] THEN
  MP_TAC(SPECL [`k:int`; `g:int^2^2`; `f:complex->complex`; `z:complex`]
    MAASS_SLASH_NORM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[COMPLEX_NORM_MUL] THEN
  SUBGOAL_THEN `coprime((g:int^2^2)$2$2,&d)` ASSUME_TAC THENL
   [MP_TAC(SPECL [`n:num`; `g:int^2^2`] CONGRUENCE_SUBGROUP_0_COPRIME) THEN
    ASM_REWRITE_TAC[] THEN UNDISCH_TAC `(d:num) divides n` THEN
    REWRITE_TAC[num_divides] THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  MP_TAC(SPECL [`d:num`; `c:num->complex`; `(g:int^2^2)$2$2`]
    DIRICHLET_CHARACTER_NUM_OF_INT_REM_CNJ) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o AP_TERM `norm:complex->real`) THEN
  REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CNJ; COMPLEX_NORM_CX;
              REAL_ABS_NUM] THEN
  MP_TAC(ISPEC `(c:num->complex)(num_of_int((g:int^2^2)$2$2 rem &d))`
    NORM_POS_LE) THEN
  SPEC_TAC(`norm((c:num->complex)(num_of_int((g:int^2^2)$2$2 rem &d)))`,
           `r:real`) THEN
  GEN_TAC THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `r = &1` (fun th -> REWRITE_TAC[th; REAL_MUL_LID]) THEN
  MP_TAC(SPEC `r:real` (REAL_RING
   `!r. r * r = &1 ==> r = &1 \/ r = -- &1`)) THEN
  ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC);;

let MAASS_SLASH_CHARACTER_INDUCED = prove
 (`!k n d c c' f.
        ~(n = 0) /\ d divides n /\ dirichlet_character d c /\
        (!j. coprime(j,n) ==> c' j = c j) /\
        (!g z. g IN congruence_subgroup_0 n /\ z IN upper_halfplane
               ==> maass_slash k g f z =
                   c(num_of_int(g$2$2 rem &d)) * f z)
        ==> !g z. g IN congruence_subgroup_0 n /\ z IN upper_halfplane
                  ==> maass_slash k g f z =
                      c'(num_of_int(g$2$2 rem &n)) * f z`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC DIRICHLET_CHARACTER_INDUCED_NUM_OF_INT_REM THEN
  ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[CONGRUENCE_SUBGROUP_0_COPRIME]);;

let MAASS_SLASH_SQUARE_INTEGRABLE_STRIP = prove
 (`!k f b.
        (!g. g IN group_carrier modular_group
             ==> (\z. lift(norm(maass_slash k g f z) pow 2 / Im z pow 2))
                 absolutely_integrable_on
                 {z | &0 <= Re z /\ Re z <= &1 /\ b <= Im z})
        ==> !g n. g IN group_carrier modular_group
                  ==> (\z. lift(norm(maass_slash k g f z) pow 2 /
                                Im z pow 2))
                      absolutely_integrable_on
                      {z | &0 <= Re z /\ Re z <= &n /\ b <= Im z}`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_STRIP_TRANSLATES THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  REWRITE_TAC[IM_ADD; IM_CX; REAL_ADD_RID] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
   `ring_matrix_mul integer_ring (g:int^2^2)
      (ring_mat2 (&1) (&j) (&0) (&1))`) THEN
  REWRITE_TAC[MAASS_SLASH_MUL_TRANSLATION; int_of_num_th] THEN
  DISCH_THEN MATCH_MP_TAC THEN REWRITE_TAC[GSYM MODULAR_GROUP_MUL] THEN
  MATCH_MP_TAC GROUP_MUL THEN
  ASM_REWRITE_TAC[MODULAR_GROUP_TRANSLATION]);;

(* ------------------------------------------------------------------------- *)
(* The reflected function z |-> f(--cnj z) has the weight --k and the        *)
(* same character; its translates are the reflections of the translates of   *)
(* f by the reflected matrices (MAASS_SLASH_NEG_CNJ). So they are twice      *)
(* continuously differentiable eigenfunctions of the Laplacian of weight     *)
(* --k, and square integrable over the strips, if those of f are so for the  *)
(* weight k.                                                                 *)
(* ------------------------------------------------------------------------- *)

let MAASS_SLASH_CHARACTER_NEG_CNJ = prove
 (`!k n d c f.
        (!g z. g IN congruence_subgroup_0 n /\ z IN upper_halfplane
               ==> maass_slash k g f z = c(num_of_int(g$2$2 rem &d)) * f z)
        ==> !g z. g IN congruence_subgroup_0 n /\ z IN upper_halfplane
                  ==> maass_slash (--k) g (\w. f(--cnj w)) z =
                      c(num_of_int(g$2$2 rem &d)) * f(--cnj z)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[MAASS_SLASH_NEG_CNJ; INT_NEG_NEG] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`ring_mat2 ((g:int^2^2)$1$1) (--(g$1$2)) (--(g$2$1)) (g$2$2):int^2^2`;
    `--cnj z`]) THEN
  ASM_REWRITE_TAC[MODULAR_GROUP_NEG_OFFDIAGONAL; NEG_CNJ_IN_UPPER_HALFPLANE;
                  RING_MAT2_COMPONENT]);;

let HYPERBOLIC_LAPLACIAN_MAASS_SLASH_NEG_CNJ = prove
 (`!f k lam.
        (!g. g IN group_carrier modular_group
             ==> continuously_differentiable 2 upper_halfplane
                   (maass_slash k g f) /\
                 (!z. z IN upper_halfplane
                      ==> hyperbolic_laplacian (real_of_int k)
                            (maass_slash k g f) z =
                          lam * maass_slash k g f z))
        ==> !g. g IN group_carrier modular_group
                ==> continuously_differentiable 2 upper_halfplane
                      (maass_slash (--k) g (\w. f(--cnj w))) /\
                    (!z. z IN upper_halfplane
                         ==> hyperbolic_laplacian (real_of_int(--k))
                               (maass_slash (--k) g (\w. f(--cnj w))) z =
                             lam * maass_slash (--k) g (\w. f(--cnj w)) z)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN X_GEN_TAC `g:int^2^2` THEN
  DISCH_TAC THEN
  ABBREV_TAC
   `g':int^2^2 =
    ring_mat2 ((g:int^2^2)$1$1) (--(g$1$2)) (--(g$2$1)) (g$2$2)` THEN
  SUBGOAL_THEN `(g':int^2^2) IN group_carrier modular_group` ASSUME_TAC THENL
   [EXPAND_TAC "g'" THEN ASM_REWRITE_TAC[MODULAR_GROUP_NEG_OFFDIAGONAL];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `g':int^2^2`) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `maass_slash (--k) g (\w. f(--cnj w)) =
    \z. maass_slash k g' f (--cnj z)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; MAASS_SLASH_NEG_CNJ; INT_NEG_NEG] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_NEG_CNJ THEN
    ASM_REWRITE_TAC[ETA_AX];
    ALL_TAC] THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`real_of_int(--k)`; `maass_slash k g' f`; `upper_halfplane`;
    `z:complex`] HYPERBOLIC_LAPLACIAN_NEG_CNJ) THEN
  ASM_REWRITE_TAC[OPEN_UPPER_HALFPLANE; NEG_CNJ_IN_UPPER_HALFPLANE] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[int_neg_th; REAL_NEG_NEG] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[NEG_CNJ_IN_UPPER_HALFPLANE]);;

let MAASS_SLASH_NEG_CNJ_SQUARE_INTEGRABLE_STRIP = prove
 (`!f k b n.
        (!g. g IN group_carrier modular_group
             ==> (\z. lift(norm(maass_slash k g f z) pow 2 / Im z pow 2))
                 absolutely_integrable_on
                 {z | &0 <= Re z /\ Re z <= &n /\ b <= Im z})
        ==> !g. g IN group_carrier modular_group
                ==> (\z. lift(norm(maass_slash (--k) g (\w. f(--cnj w)) z)
                              pow 2 / Im z pow 2))
                    absolutely_integrable_on
                    {z | &0 <= Re z /\ Re z <= &n /\ b <= Im z}`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN X_GEN_TAC `g:int^2^2` THEN
  DISCH_TAC THEN
  ABBREV_TAC
   `g':int^2^2 =
    ring_mat2 ((g:int^2^2)$1$1) (--(g$1$2)) (--(g$2$1)) (g$2$2)` THEN
  SUBGOAL_THEN `(g':int^2^2) IN group_carrier modular_group` ASSUME_TAC THENL
   [EXPAND_TAC "g'" THEN ASM_REWRITE_TAC[MODULAR_GROUP_NEG_OFFDIAGONAL];
    ALL_TAC] THEN
  ABBREV_TAC
   `q = \z. lift(norm(maass_slash k g' f z) pow 2 / Im z pow 2)` THEN
  SUBGOAL_THEN
   `(\z. lift(norm(maass_slash (--k) g (\w. f(--cnj w)) z) pow 2 /
              Im z pow 2)) =
    \z. (q:complex->real^1)(--cnj z)`
  SUBST1_TAC THENL
   [EXPAND_TAC "q" THEN
    REWRITE_TAC[FUN_EQ_THM; MAASS_SLASH_NEG_CNJ; INT_NEG_NEG; IM_NEG;
                IM_CNJ; REAL_NEG_NEG] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM ABSOLUTELY_INTEGRABLE_NEG_CNJ] THEN
  SUBGOAL_THEN
   `IMAGE (\z. --cnj z) {z | &0 <= Re z /\ Re z <= &n /\ b <= Im z} =
    IMAGE (\z. --Cx(&n) + z) {z | &0 <= Re z /\ Re z <= &n /\ b <= Im z}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `w:complex` THEN EQ_TAC THEN
    DISCH_THEN(X_CHOOSE_THEN `z:complex` STRIP_ASSUME_TAC) THENL
     [EXISTS_TAC `w + Cx(&n)` THEN
      ASM_REWRITE_TAC[RE_ADD; IM_ADD; RE_NEG; IM_NEG; RE_CNJ; IM_CNJ;
                      RE_CX; IM_CX] THEN
      CONJ_TAC THENL [CONV_TAC COMPLEX_RING; ASM_REAL_ARITH_TAC];
      EXISTS_TAC `--cnj w` THEN
      ASM_REWRITE_TAC[RE_ADD; IM_ADD; RE_NEG; IM_NEG; RE_CNJ; IM_CNJ;
                      RE_CX; IM_CX; CNJ_NEG; CNJ_CNJ; CNJ_ADD; CNJ_CX;
                      COMPLEX_NEG_NEG] THEN
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM ABSOLUTELY_INTEGRABLE_TRANSLATION] THEN
  EXPAND_TAC "q" THEN REWRITE_TAC[IM_ADD; IM_NEG; IM_CX; REAL_NEG_0;
                                  REAL_ADD_LID] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
   `ring_matrix_mul integer_ring (g':int^2^2)
      (ring_mat2 (&1) (-- &n) (&0) (&1))`) THEN
  REWRITE_TAC[MAASS_SLASH_MUL_TRANSLATION; int_of_num_th;
              int_neg_th; CX_NEG;
              COMPLEX_RING `!z w:complex. z + --w = --w + z`] THEN
  DISCH_THEN MATCH_MP_TAC THEN REWRITE_TAC[GSYM MODULAR_GROUP_MUL] THEN
  MATCH_MP_TAC GROUP_MUL THEN
  ASM_REWRITE_TAC[MODULAR_GROUP_TRANSLATION]);;

(* ------------------------------------------------------------------------- *)
(* The holomorphic normalization, for a pair of functions p and f with       *)
(* p(z) = y^(k/2) f(z) on the upper half-plane: the action of weight k on p  *)
(* is the slash of weight k on f, so the law with a character for p is the   *)
(* law modular_slash k g f z = c(g22) f z for f, and |f slash g|^2 y^k is    *)
(* the square of the translate of p, which gives the passage between the     *)
(* two forms of square integrability.                                        *)
(* ------------------------------------------------------------------------- *)

let MAASS_SLASH_RPOW_MUL_ALT = prove
 (`!k g p f z.
        (!z. z IN upper_halfplane
             ==> p z = Cx(Im z rpow (real_of_int k / &2)) * f z) /\
        g IN group_carrier modular_group /\ z IN upper_halfplane
        ==> maass_slash k g p z =
            Cx(Im z rpow (real_of_int k / &2)) * modular_slash k g f z`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[GSYM MAASS_SLASH_RPOW_MUL] THEN
  MATCH_MP_TAC MAASS_SLASH_EQ THEN ASM_SIMP_TAC[]);;

let MAASS_SLASH_RPOW_MUL_EQ = prove
 (`!k g p f z w.
        (!z. z IN upper_halfplane
             ==> p z = Cx(Im z rpow (real_of_int k / &2)) * f z) /\
        g IN group_carrier modular_group /\ z IN upper_halfplane
        ==> (maass_slash k g p z = w * p z <=>
             modular_slash k g f z = w * f z)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL
   [`k:int`; `g:int^2^2`; `p:complex->complex`; `f:complex->complex`;
    `z:complex`] MAASS_SLASH_RPOW_MUL_ALT) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN
  SUBGOAL_THEN `~(Cx(Im z rpow (real_of_int k / &2)) = Cx(&0))` MP_TAC THENL
   [REWRITE_TAC[CX_INJ] THEN MATCH_MP_TAC REAL_LT_IMP_NZ THEN
    MATCH_MP_TAC RPOW_POS_LT THEN
    ASM_REWRITE_TAC[GSYM IN_UPPER_HALFPLANE];
    CONV_TAC COMPLEX_FIELD]);;

let MAASS_SLASH_CHARACTER_RPOW_MUL = prove
 (`!k n d c p f.
        (!z. z IN upper_halfplane
             ==> p z = Cx(Im z rpow (real_of_int k / &2)) * f z)
        ==> ((!g z. g IN congruence_subgroup_0 n /\ z IN upper_halfplane
                    ==> maass_slash k g p z =
                        c(num_of_int(g$2$2 rem &d)) * p z) <=>
             (!g z. g IN congruence_subgroup_0 n /\ z IN upper_halfplane
                    ==> modular_slash k g f z =
                        c(num_of_int(g$2$2 rem &d)) * f z))`,
  REPEAT STRIP_TAC THEN
  AP_TERM_TAC THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
  X_GEN_TAC `g:int^2^2` THEN REWRITE_TAC[] THEN
  AP_TERM_TAC THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
  X_GEN_TAC `z:complex` THEN REWRITE_TAC[] THEN
  ASM_CASES_TAC `(g:int^2^2) IN congruence_subgroup_0 n` THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `z IN upper_halfplane` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MAASS_SLASH_RPOW_MUL_EQ THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[IN_CONGRUENCE_SUBGROUP_0]);;

let MAASS_SLASH_RPOW_MUL_NORM = prove
 (`!k g p f z.
        (!z. z IN upper_halfplane
             ==> p z = Cx(Im z rpow (real_of_int k / &2)) * f z) /\
        g IN group_carrier modular_group /\ z IN upper_halfplane
        ==> norm(maass_slash k g p z) pow 2 =
            norm(modular_slash k g f z) pow 2 * Im z zpow k`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL
   [`k:int`; `g:int^2^2`; `p:complex->complex`; `f:complex->complex`;
    `z:complex`] MAASS_SLASH_RPOW_MUL_ALT) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN
  SUBGOAL_THEN `&0 < Im z` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM IN_UPPER_HALFPLANE]; ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX; REAL_POW_MUL;
              REAL_POW2_ABS] THEN
  REWRITE_TAC[GSYM RPOW_POW] THEN
  ASM_SIMP_TAC[RPOW_RPOW; REAL_LT_IMP_LE] THEN
  REWRITE_TAC[REAL_ARITH `k / &2 * &2 = k:real`; RPOW_ZPOW] THEN
  REWRITE_TAC[RPOW_POW; REAL_MUL_AC]);;

let MAASS_SLASH_RPOW_MUL_SQUARE_INTEGRABLE = prove
 (`!k g p f s.
        (!z. z IN upper_halfplane
             ==> p z = Cx(Im z rpow (real_of_int k / &2)) * f z) /\
        g IN group_carrier modular_group /\ s SUBSET upper_halfplane
        ==> ((\z. lift(norm(modular_slash k g f z) pow 2 * Im z zpow k /
                       Im z pow 2))
             absolutely_integrable_on s <=>
             (\z. lift(norm(maass_slash k g p z) pow 2 / Im z pow 2))
             absolutely_integrable_on s)`,
  REPEAT STRIP_TAC THEN EQ_TAC THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] ABSOLUTELY_INTEGRABLE_EQ) THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN REWRITE_TAC[LIFT_EQ] THEN
  MP_TAC(ISPECL
   [`k:int`; `g:int^2^2`; `p:complex->complex`; `f:complex->complex`;
    `z:complex`] MAASS_SLASH_RPOW_MUL_NORM) THEN
  (ANTS_TAC THENL [ASM SET_TAC[]; DISCH_THEN SUBST1_TAC]) THEN
  REWRITE_TAC[real_div; REAL_MUL_ASSOC]);;

(* ------------------------------------------------------------------------- *)
(* Weight one, with the square root: the same for a pair of functions        *)
(* with p(z) = sqrt(y) f(z) on the upper half-plane, in the forms in which   *)
(* the theorems of Modular/harmonic_weight_one.ml take them: the law of      *)
(* weight one with a character for f, |f slash g|^2 / y, and the equation    *)
(* for y^(1/2) f.                                                            *)
(* ------------------------------------------------------------------------- *)

let CX_SQRT_IM_MUL_RPOW = prove
 (`!p f:complex->complex.
        (!z. z IN upper_halfplane ==> p z = Cx(sqrt(Im z)) * f z)
        ==> (!z. z IN upper_halfplane
                 ==> Cx(Im z rpow (&1 / &2)) * f z = p z) /\
            (!z. z IN upper_halfplane
                 ==> Cx(Im z rpow (--(&1 / &2))) * p z = f z)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[AND_FORALL_THM] THEN X_GEN_TAC `z:complex` THEN
  ASM_CASES_TAC `z IN upper_halfplane` THEN ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN `&0 < Im z` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM IN_UPPER_HALFPLANE]; ALL_TAC] THEN
  ASM_SIMP_TAC[RPOW_NEG; GSYM RPOW_SQRT; REAL_LT_IMP_LE] THEN
  SUBGOAL_THEN `~(Cx(Im z rpow (&1 / &2)) = Cx(&0))` MP_TAC THENL
   [REWRITE_TAC[CX_INJ] THEN MATCH_MP_TAC REAL_LT_IMP_NZ THEN
    ASM_SIMP_TAC[RPOW_POS_LT];
    ALL_TAC] THEN
  REWRITE_TAC[CX_INV] THEN CONV_TAC COMPLEX_FIELD);;

let MAASS_SLASH_SQRT_MUL_CHARACTER = prove
 (`!p f:complex->complex n d c.
        (!z. z IN upper_halfplane ==> p z = Cx(sqrt(Im z)) * f z) /\
        (!g z. g IN congruence_subgroup_0 n /\ z IN upper_halfplane
               ==> maass_slash (&1) g p z =
                   c(num_of_int(g$2$2 rem &d)) * p z)
        ==> !g z. g IN congruence_subgroup_0 n /\ z IN upper_halfplane
                  ==> modular_slash (&1) g f z =
                      c(num_of_int(g$2$2 rem &d)) * f z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL
   [`&1:int`; `n:num`; `d:num`; `c:num->complex`; `p:complex->complex`;
    `f:complex->complex`] MAASS_SLASH_CHARACTER_RPOW_MUL) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[int_of_num_th] THEN ASM_MESON_TAC[CX_SQRT_IM_MUL_RPOW];
    DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[]]);;

let MAASS_SLASH_SQRT_MUL_NORM = prove
 (`!p f:complex->complex g z.
        (!z. z IN upper_halfplane ==> p z = Cx(sqrt(Im z)) * f z) /\
        g IN group_carrier modular_group /\ z IN upper_halfplane
        ==> norm(modular_slash (&1) g f z) pow 2 / Im z =
            norm(maass_slash (&1) g p z) pow 2 / Im z pow 2`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL
   [`&1:int`; `g:int^2^2`; `p:complex->complex`; `f:complex->complex`;
    `z:complex`] MAASS_SLASH_RPOW_MUL_NORM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[int_of_num_th] THEN ASM_MESON_TAC[CX_SQRT_IM_MUL_RPOW];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[REAL_ZPOW_1] THEN
  UNDISCH_TAC `z IN upper_halfplane` THEN REWRITE_TAC[IN_UPPER_HALFPLANE] THEN
  CONV_TAC REAL_FIELD);;

let CONTINUOUSLY_DIFFERENTIABLE_CX_SQRT_IM_MUL = prove
 (`!m p f:complex->complex.
        (!z. z IN upper_halfplane ==> p z = Cx(sqrt(Im z)) * f z) /\
        continuously_differentiable m upper_halfplane p
        ==> continuously_differentiable m upper_halfplane f`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_EQ THEN
  EXISTS_TAC `\z. Cx(Im z rpow (--(&1 / &2))) * (p:complex->complex) z` THEN
  REWRITE_TAC[OPEN_UPPER_HALFPLANE] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[CX_SQRT_IM_MUL_RPOW];
    MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_COMPLEX_MUL THEN
    ASM_REWRITE_TAC[OPEN_UPPER_HALFPLANE;
                    CONTINUOUSLY_DIFFERENTIABLE_CX_IM_RPOW]]);;

let HYPERBOLIC_LAPLACIAN_CX_SQRT_IM_MUL = prove
 (`!p f:complex->complex lam.
        (!z. z IN upper_halfplane ==> p z = Cx(sqrt(Im z)) * f z) /\
        (!z. z IN upper_halfplane
             ==> hyperbolic_laplacian (&1) p z = lam * p z)
        ==> !z. z IN upper_halfplane
                ==> hyperbolic_laplacian (&1)
                     (\w. Cx(Im w rpow (&1 / &2)) * f w) z =
                    lam * Cx(Im z rpow (&1 / &2)) * f z`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CX_SQRT_IM_MUL_RPOW) THEN
  MP_TAC(ISPECL
   [`&1:real`; `\w. Cx(Im w rpow (&1 / &2)) * (f:complex->complex) w`;
    `p:complex->complex`; `upper_halfplane`; `z:complex`]
   HYPERBOLIC_LAPLACIAN_EQ) THEN
  ASM_SIMP_TAC[OPEN_UPPER_HALFPLANE]);;

let MAASS_SLASH_SQRT_MUL_SQUARE_INTEGRABLE = prove
 (`!p f:complex->complex g s.
        (!z. z IN upper_halfplane ==> p z = Cx(sqrt(Im z)) * f z) /\
        g IN group_carrier modular_group /\ s SUBSET upper_halfplane
        ==> ((\z. lift(norm(modular_slash (&1) g f z) pow 2 / Im z))
             absolutely_integrable_on s <=>
             (\z. lift(norm(maass_slash (&1) g p z) pow 2 / Im z pow 2))
             absolutely_integrable_on s)`,
  REPEAT STRIP_TAC THEN EQ_TAC THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] ABSOLUTELY_INTEGRABLE_EQ) THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN REWRITE_TAC[LIFT_EQ] THEN
  MP_TAC(ISPECL
   [`p:complex->complex`; `f:complex->complex`; `g:int^2^2`; `z:complex`]
   MAASS_SLASH_SQRT_MUL_NORM) THEN
  (ANTS_TAC THENL [ASM SET_TAC[]; SIMP_TAC[]]));;

(* ========================================================================= *)
(* Maass forms and Maass cusp forms of weight k and eigenvalue lam for a     *)
(* set G of matrices (in practice a subgroup of finite index of the modular  *)
(* group).                                                                   *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The definitions, membership, and the first properties: cusp forms are     *)
(* forms, the spaces decrease in G, only the values on the upper half-plane  *)
(* matter, and the translates of a form are continuous.                      *)
(* ------------------------------------------------------------------------- *)

let maass_forms = new_definition
 `maass_forms (k:int) (G:int^2^2->bool) (lam:complex) =
        {f | continuously_differentiable 2 upper_halfplane f /\
             (!g z. g IN G /\ z IN upper_halfplane
                    ==> maass_slash k g f z = f z) /\
             (!z. z IN upper_halfplane
                  ==> hyperbolic_laplacian (real_of_int k) f z = lam * f z) /\
             (!g. g IN group_carrier modular_group
                  ==> ?a B. eventually
                              (\z. norm(maass_slash k g f z) <=
                                   B * Im z rpow a)
                              at_im_posinfinity)}`;;

let maass_cusp_forms = new_definition
 `maass_cusp_forms (k:int) (G:int^2^2->bool) (lam:complex) =
        {f | f IN maass_forms k G lam /\
             !g p y. g IN group_carrier modular_group /\ &0 < p /\
                     (!z. z IN upper_halfplane
                          ==> maass_slash k g f (z + Cx p) =
                              maass_slash k g f z) /\
                     &0 < y
                     ==> horocycle_coefficient
                           (\z. maass_slash k g f (Cx p * z)) (&0) y =
                         Cx(&0)}`;;

let IN_MAASS_FORMS = prove
 (`!k G lam f.
        f IN maass_forms k G lam <=>
        continuously_differentiable 2 upper_halfplane f /\
        (!g z. g IN G /\ z IN upper_halfplane
               ==> maass_slash k g f z = f z) /\
        (!z. z IN upper_halfplane
             ==> hyperbolic_laplacian (real_of_int k) f z = lam * f z) /\
        (!g. g IN group_carrier modular_group
             ==> ?a B. eventually
                         (\z. norm(maass_slash k g f z) <= B * Im z rpow a)
                         at_im_posinfinity)`,
  REWRITE_TAC[maass_forms; IN_ELIM_THM]);;

let IN_MAASS_CUSP_FORMS = prove
 (`!k G lam f.
        f IN maass_cusp_forms k G lam <=>
        f IN maass_forms k G lam /\
        !g p y. g IN group_carrier modular_group /\ &0 < p /\
                (!z. z IN upper_halfplane
                     ==> maass_slash k g f (z + Cx p) =
                         maass_slash k g f z) /\
                &0 < y
                ==> horocycle_coefficient
                      (\z. maass_slash k g f (Cx p * z)) (&0) y =
                    Cx(&0)`,
  REWRITE_TAC[maass_cusp_forms; IN_ELIM_THM]);;

let MAASS_CUSP_FORMS_SUBSET_MAASS_FORMS = prove
 (`!k G lam. maass_cusp_forms k G lam SUBSET maass_forms k G lam`,
  SIMP_TAC[SUBSET; IN_MAASS_CUSP_FORMS]);;

let MAASS_CUSP_FORMS_IMP_MAASS_FORMS = prove
 (`!k G lam f. f IN maass_cusp_forms k G lam ==> f IN maass_forms k G lam`,
  SIMP_TAC[IN_MAASS_CUSP_FORMS]);;

let MAASS_FORMS_MONO = prove
 (`!k G H lam.
        H SUBSET G ==> maass_forms k G lam SUBSET maass_forms k H lam`,
  REWRITE_TAC[SUBSET; IN_MAASS_FORMS] THEN SMT_TAC[]);;

let MAASS_CUSP_FORMS_MONO = prove
 (`!k G H lam.
        H SUBSET G
        ==> maass_cusp_forms k G lam SUBSET maass_cusp_forms k H lam`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o SPECL [`k:int`; `lam:complex`] o
    MATCH_MP MAASS_FORMS_MONO) THEN
  REWRITE_TAC[SUBSET; IN_MAASS_CUSP_FORMS] THEN SMT_TAC[]);;

let MAASS_FORMS_CONTINUOUS_ON_MAASS_SLASH = prove
 (`!k G lam f g.
        f IN maass_forms k G lam /\ g IN group_carrier modular_group
        ==> maass_slash k g f continuous_on upper_halfplane`,
  REWRITE_TAC[IN_MAASS_FORMS] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC CONTINUOUS_ON_MAASS_SLASH THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[CONTINUOUSLY_DIFFERENTIABLE_IMP_CONTINUOUS_ON]);;

let MAASS_FORMS_EQ = prove
 (`!k G lam f f'.
        G SUBSET group_carrier modular_group /\
        f IN maass_forms k G lam /\
        (!z. z IN upper_halfplane ==> f' z = f z)
        ==> f' IN maass_forms k G lam`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_MAASS_FORMS; SUBSET] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!g z. g IN group_carrier modular_group /\ z IN upper_halfplane
          ==> maass_slash k g f' z = maass_slash k g f z`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC MAASS_SLASH_EQ THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_EQ THEN
    EXISTS_TAC `f:complex->complex` THEN
    ASM_SIMP_TAC[OPEN_UPPER_HALFPLANE];
    ASM_SIMP_TAC[];
    MATCH_MP_TAC HYPERBOLIC_LAPLACIAN_EIGENFUNCTION_EQ THEN
    EXISTS_TAC `f:complex->complex` THEN
    ASM_SIMP_TAC[OPEN_UPPER_HALFPLANE];
    X_GEN_TAC `g:int^2^2` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `g:int^2^2` o check
     (fun th -> free_in `at_im_posinfinity` (concl th))) THEN
    ASM_REWRITE_TAC[EVENTUALLY_AT_IM_POSINFINITY; LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`a:real`; `B:real`; `b:real`] THEN DISCH_TAC THEN
    MAP_EVERY EXISTS_TAC [`a:real`; `B:real`; `max (&1) b`] THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN `z IN upper_halfplane` ASSUME_TAC THENL
     [REWRITE_TAC[IN_UPPER_HALFPLANE] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REAL_ARITH_TAC]);;

let MAASS_CUSP_FORMS_EQ = prove
 (`!k G lam f f'.
        G SUBSET group_carrier modular_group /\
        f IN maass_cusp_forms k G lam /\
        (!z. z IN upper_halfplane ==> f' z = f z)
        ==> f' IN maass_cusp_forms k G lam`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_MAASS_CUSP_FORMS] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC MAASS_FORMS_EQ THEN EXISTS_TAC `f:complex->complex` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g z. g IN group_carrier modular_group /\ z IN upper_halfplane
          ==> maass_slash k g f' z = maass_slash k g f z`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC MAASS_SLASH_EQ THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`g:int^2^2`; `p:real`; `y:real`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!z. z IN upper_halfplane ==> Cx p * z IN upper_halfplane`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_UPPER_HALFPLANE; IM_MUL_CX] THEN
    ASM_SIMP_TAC[REAL_LT_MUL];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `horocycle_coefficient (\z. maass_slash k g f (Cx p * z)) (&0) y` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC HOROCYCLE_COEFFICIENT_EQ THEN
    X_GEN_TAC `x:real` THEN STRIP_TAC THEN REWRITE_TAC[] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC[IN_UPPER_HALFPLANE; IM_ADD; IM_CX; IM_MUL_II; RE_CX] THEN
    ASM_REAL_ARITH_TAC;
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `z:complex` o check
     (fun th -> free_in `p:real` (concl th) &&
                free_in `f':complex->complex` (concl th))) THEN
    ASM_SIMP_TAC[TRANSLATION_IN_UPPER_HALFPLANE]]);;

(* ------------------------------------------------------------------------- *)
(* Sums, complex multiples and finite sums of Maass forms are Maass          *)
(* forms; forms of odd weight vanish if -I is in G, and a form has the       *)
(* period 1 if T is in G; the conjugate of a Maass form and its reflection   *)
(* are Maass forms of weight --k.                                            *)
(* ------------------------------------------------------------------------- *)

let MAASS_FORMS_0 = prove
 (`!k G lam. (\z. Cx(&0)) IN maass_forms k G lam`,
  REWRITE_TAC[IN_MAASS_FORMS; MAASS_SLASH_0; CONTINUOUSLY_DIFFERENTIABLE_CONST;
              HYPERBOLIC_LAPLACIAN_CONST; COMPLEX_MUL_RZERO;
              COMPLEX_NORM_0] THEN
  REPEAT STRIP_TAC THEN MAP_EVERY EXISTS_TAC [`&0:real`; `&0:real`] THEN
  REWRITE_TAC[REAL_MUL_LZERO; REAL_LE_REFL; EVENTUALLY_TRUE]);;

let MAASS_FORMS_ADD = prove
 (`!k G lam f1 f2.
        f1 IN maass_forms k G lam /\ f2 IN maass_forms k G lam
        ==> (\z. f1 z + f2 z) IN maass_forms k G lam`,
  let lemma = prove
   (`!B a a' y. &1 <= y /\ a <= a' ==> B * y rpow a <= abs B * y rpow a'`,
    REPEAT STRIP_TAC THEN
    TRANS_TAC REAL_LE_TRANS `abs B * y rpow a` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL
       [REAL_ARITH_TAC; MATCH_MP_TAC RPOW_POS_LE THEN ASM_REAL_ARITH_TAC];
      MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
      MATCH_MP_TAC RPOW_MONO_LE THEN ASM_REWRITE_TAC[]]) in
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_MAASS_FORMS] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "g1"))))
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "g2"))))) THEN
  ASM_SIMP_TAC[CONTINUOUSLY_DIFFERENTIABLE_ADD; OPEN_UPPER_HALFPLANE;
               MAASS_SLASH_ADD] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`real_of_int k`; `f1:complex->complex`; `f2:complex->complex`;
      `upper_halfplane`; `z:complex`] HYPERBOLIC_LAPLACIAN_ADD) THEN
    ASM_SIMP_TAC[OPEN_UPPER_HALFPLANE] THEN DISCH_THEN(K ALL_TAC) THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  X_GEN_TAC `g:int^2^2` THEN DISCH_TAC THEN
  REMOVE_THEN "g1" (MP_TAC o SPEC `g:int^2^2`) THEN
  REMOVE_THEN "g2" (MP_TAC o SPEC `g:int^2^2`) THEN
  ASM_REWRITE_TAC[EVENTUALLY_AT_IM_POSINFINITY; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`a2:real`; `B2:real`; `b2:real`] THEN DISCH_TAC THEN
  MAP_EVERY X_GEN_TAC [`a1:real`; `B1:real`; `b1:real`] THEN DISCH_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`max a1 a2:real`; `abs B1 + abs B2`; `max (&1) (max b1 b2)`] THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  REWRITE_TAC[REAL_ADD_RDISTRIB] THEN
  MATCH_MP_TAC(NORM_ARITH
   `norm(x:complex) <= a /\ norm(y:complex) <= b
    ==> norm(x + y) <= a + b`) THEN
  CONJ_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `B1 * Im z rpow a1` THEN CONJ_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC lemma THEN ASM_REAL_ARITH_TAC];
    TRANS_TAC REAL_LE_TRANS `B2 * Im z rpow a2` THEN CONJ_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC lemma THEN ASM_REAL_ARITH_TAC]]);;

let MAASS_FORMS_CMUL = prove
 (`!k G lam c f.
        f IN maass_forms k G lam ==> (\z. c * f z) IN maass_forms k G lam`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_MAASS_FORMS] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[CONTINUOUSLY_DIFFERENTIABLE_COMPLEX_LMUL;
               OPEN_UPPER_HALFPLANE; MAASS_SLASH_CMUL] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`real_of_int k`; `f:complex->complex`; `c:complex`;
      `upper_halfplane`; `z:complex`] HYPERBOLIC_LAPLACIAN_LMUL) THEN
    ASM_SIMP_TAC[OPEN_UPPER_HALFPLANE] THEN DISCH_THEN(K ALL_TAC) THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  X_GEN_TAC `g:int^2^2` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `g:int^2^2`) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`a:real`; `B:real`] THEN DISCH_TAC THEN
  MAP_EVERY EXISTS_TAC [`a:real`; `norm(c:complex) * B`] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ_ALT]
    EVENTUALLY_MONO)) THEN
  X_GEN_TAC `z:complex` THEN REWRITE_TAC[COMPLEX_NORM_MUL] THEN
  DISCH_TAC THEN REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[NORM_POS_LE]);;

let MAASS_FORMS_NEG = prove
 (`!k G lam f.
        f IN maass_forms k G lam ==> (\z. --(f z)) IN maass_forms k G lam`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\z. --((f:complex->complex) z)) = (\z. --Cx(&1) * f z)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN CONV_TAC COMPLEX_RING;
    ASM_SIMP_TAC[MAASS_FORMS_CMUL]]);;

let MAASS_FORMS_SUB = prove
 (`!k G lam f1 f2.
        f1 IN maass_forms k G lam /\ f2 IN maass_forms k G lam
        ==> (\z. f1 z - f2 z) IN maass_forms k G lam`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[complex_sub] THEN
  MP_TAC(ISPECL
   [`k:int`; `G:int^2^2->bool`; `lam:complex`; `f1:complex->complex`;
    `\z. --((f2:complex->complex) z)`] MAASS_FORMS_ADD) THEN
  ASM_SIMP_TAC[MAASS_FORMS_NEG]);;

let MAASS_FORMS_VSUM = prove
 (`!k G lam (f:A->complex->complex) s.
        FINITE s /\ (!i. i IN s ==> f i IN maass_forms k G lam)
        ==> (\z. vsum s (\i. f i z)) IN maass_forms k G lam`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[IMP_CONJ] THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  REWRITE_TAC[VSUM_CLAUSES; COMPLEX_VEC_0; MAASS_FORMS_0] THEN
  SIMP_TAC[VSUM_CLAUSES; FORALL_IN_INSERT] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:int`; `G:int^2^2->bool`; `lam:complex`; `(f:A->complex->complex) x`;
    `\z. vsum s (\i. (f:A->complex->complex) i z)`] MAASS_FORMS_ADD) THEN
  ASM_SIMP_TAC[]);;

let MAASS_FORMS_ODD_WEIGHT = prove
 (`!k G lam f z.
        ring_mat2 (-- &1) (&0) (&0) (-- &1) IN G /\
        f IN maass_forms k G lam /\ ~(&2 divides k) /\ z IN upper_halfplane
        ==> f z = Cx(&0)`,
  REWRITE_TAC[IN_MAASS_FORMS] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`ring_mat2 (-- &1) (&0) (&0) (-- &1):int^2^2`; `z:complex`]) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:int`; `&1:int`; `&0:int`; `&0:int`; `&1:int`;
                 `f:complex->complex`; `z:complex`] MAASS_SLASH_NEG) THEN
  REWRITE_TAC[INT_NEG_0] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[GSYM INTEGER_MATRIX_1_MAT2; MAASS_SLASH_ID] THEN
  ASM_REWRITE_TAC[COMPLEX_ZPOW_MINUS_ONE] THEN CONV_TAC COMPLEX_RING);;

let MAASS_FORMS_PERIODIC = prove
 (`!k G lam f z.
        sl2_t IN G /\ f IN maass_forms k G lam /\ z IN upper_halfplane
        ==> f(z + Cx(&1)) = f z`,
  REWRITE_TAC[IN_MAASS_FORMS] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`sl2_t`; `z:complex`]) THEN
  ASM_REWRITE_TAC[MAASS_SLASH_T]);;

let MAASS_FORMS_CNJ = prove
 (`!k G lam f.
        f IN maass_forms k G lam
        ==> (\z. cnj(f z)) IN maass_forms (--k) G (cnj lam)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_MAASS_FORMS] THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM MAASS_SLASH_CNJ; COMPLEX_NORM_CNJ] THEN
  ASM_SIMP_TAC[CONTINUOUSLY_DIFFERENTIABLE_CNJ; OPEN_UPPER_HALFPLANE] THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`real_of_int(--k)`; `f:complex->complex`; `upper_halfplane`;
    `z:complex`] HYPERBOLIC_LAPLACIAN_CNJ) THEN
  ASM_REWRITE_TAC[OPEN_UPPER_HALFPLANE] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[int_neg_th; REAL_NEG_NEG; CNJ_MUL]);;

let MAASS_FORMS_NEG_CNJ = prove
 (`!k G lam f.
        (!a b c d. ring_mat2 a b c d IN G
                   ==> ring_mat2 a (--b) (--c) d IN G) /\
        f IN maass_forms k G lam
        ==> (\z. f(--cnj z)) IN maass_forms (--k) G lam`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_MAASS_FORMS] THEN STRIP_TAC THEN
  REWRITE_TAC[MAASS_SLASH_NEG_CNJ; INT_NEG_NEG] THEN
  ASM_SIMP_TAC[CONTINUOUSLY_DIFFERENTIABLE_NEG_CNJ] THEN
  REPEAT CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`g:int^2^2`; `z:complex`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[NEG_CNJ_IN_UPPER_HALFPLANE] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    UNDISCH_TAC `(g:int^2^2) IN G` THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    MATCH_ACCEPT_TAC RING_MAT2_EXPAND;
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`real_of_int(--k)`; `f:complex->complex`; `upper_halfplane`;
      `z:complex`] HYPERBOLIC_LAPLACIAN_NEG_CNJ) THEN
    ASM_REWRITE_TAC[OPEN_UPPER_HALFPLANE; NEG_CNJ_IN_UPPER_HALFPLANE] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[int_neg_th; REAL_NEG_NEG] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[NEG_CNJ_IN_UPPER_HALFPLANE];
    X_GEN_TAC `g:int^2^2` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC
     `ring_mat2 ((g:int^2^2)$1$1) (--(g$1$2)) (--(g$2$1)) (g$2$2):int^2^2` o
     check (fun th -> free_in `at_im_posinfinity` (concl th))) THEN
    ASM_REWRITE_TAC[MODULAR_GROUP_NEG_OFFDIAGONAL] THEN
    REWRITE_TAC[EVENTUALLY_AT_IM_POSINFINITY] THEN
    REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN
    DISCH_TAC THEN X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `--cnj z`) THEN
    ASM_REWRITE_TAC[IM_NEG; IM_CNJ; REAL_NEG_NEG]]);;

(* ------------------------------------------------------------------------- *)
(* Maass cusp forms: the constant term of a translate may be taken over      *)
(* any one period, for a subgroup of finite index over the width of the      *)
(* cusp. Sums (for a subgroup of finite index), complex multiples,           *)
(* conjugates and reflections of Maass cusp forms.                           *)
(* ------------------------------------------------------------------------- *)

let MAASS_CUSP_FORMS_PERIOD = prove
 (`!k G lam f.
        f IN maass_forms k G lam /\
        (!g. g IN group_carrier modular_group
             ==> ?p. &0 < p /\
                     (!z. z IN upper_halfplane
                          ==> maass_slash k g f (z + Cx p) =
                              maass_slash k g f z) /\
                     (!y. &0 < y
                          ==> horocycle_coefficient
                                (\z. maass_slash k g f (Cx p * z)) (&0) y =
                              Cx(&0)))
        ==> f IN maass_cusp_forms k G lam`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[IN_MAASS_CUSP_FORMS] THEN
  MAP_EVERY X_GEN_TAC [`g:int^2^2`; `q:real`; `y:real`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `g:int^2^2`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:real` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`maass_slash k g f`; `p:real`; `q:real`]
    HOROCYCLE_COEFFICIENT_PERIOD_EQ_0) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [MATCH_MP_TAC MAASS_FORMS_CONTINUOUS_ON_MAASS_SLASH THEN
    ASM_MESON_TAC[];
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let MAASS_CUSP_FORMS_CUSP_WIDTH = prove
 (`!k G lam f.
        G subgroup_of modular_group /\ FINITE(group_cosets modular_group G)
        ==> (f IN maass_cusp_forms k G lam <=>
             f IN maass_forms k G lam /\
             !g y. g IN group_carrier modular_group /\ &0 < y
                   ==> horocycle_coefficient
                         (\z. maass_slash k g f
                                (Cx(&(modular_cusp_width G g)) * z))
                         (&0) y =
                       Cx(&0))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `f IN maass_forms k G lam
    ==> !g. g IN group_carrier modular_group
            ==> &0 < &(modular_cusp_width G g) /\
                !z. z IN upper_halfplane
                    ==> maass_slash k g f
                          (z + Cx(&(modular_cusp_width G g))) =
                        maass_slash k g f z`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_MAASS_FORMS] THEN REPEAT STRIP_TAC THENL
     [REWRITE_TAC[REAL_OF_NUM_LT] THEN
      MP_TAC(SPECL [`G:int^2^2->bool`; `g:int^2^2`]
        MODULAR_CUSP_WIDTH_POS) THEN
      ASM_REWRITE_TAC[] THEN ARITH_TAC;
      MATCH_MP_TAC MAASS_SLASH_PERIODIC_CUSP_WIDTH THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  EQ_TAC THENL
   [REWRITE_TAC[IN_MAASS_CUSP_FORMS] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    STRIP_TAC THEN MATCH_MP_TAC MAASS_CUSP_FORMS_PERIOD THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `g:int^2^2` THEN DISCH_TAC THEN
    EXISTS_TAC `&(modular_cusp_width G g):real` THEN ASM_SIMP_TAC[]]);;

let MAASS_CUSP_FORMS_0 = prove
 (`!k G lam. (\z. Cx(&0)) IN maass_cusp_forms k G lam`,
  REWRITE_TAC[IN_MAASS_CUSP_FORMS; MAASS_FORMS_0; MAASS_SLASH_0;
              HOROCYCLE_COEFFICIENT_CONST; COND_ID]);;

let MAASS_CUSP_FORMS_ADD = prove
 (`!k G lam f1 f2.
        G subgroup_of modular_group /\ FINITE(group_cosets modular_group G) /\
        f1 IN maass_cusp_forms k G lam /\ f2 IN maass_cusp_forms k G lam
        ==> (\z. f1 z + f2 z) IN maass_cusp_forms k G lam`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    MP_TAC)) THEN
  ASM_SIMP_TAC[MAASS_CUSP_FORMS_CUSP_WIDTH] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[MAASS_FORMS_ADD; MAASS_SLASH_ADD] THEN
  MAP_EVERY X_GEN_TAC [`g:int^2^2`; `y:real`] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`G:int^2^2->bool`; `g:int^2^2`] MODULAR_CUSP_WIDTH_POS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < &(modular_cusp_width G g)` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LT] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\z. maass_slash k g f1 (Cx(&(modular_cusp_width G g)) * z)`;
    `\z. maass_slash k g f2 (Cx(&(modular_cusp_width G g)) * z)`;
    `&0:int`; `y:real`] HOROCYCLE_COEFFICIENT_ADD) THEN
  ASM_SIMP_TAC[COMPLEX_ADD_LID] THEN DISCH_THEN MATCH_MP_TAC THEN
  CONJ_TAC THEN MATCH_MP_TAC CONTINUOUS_ON_UPPER_HALFPLANE_DILATION THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MAASS_FORMS_CONTINUOUS_ON_MAASS_SLASH THEN
  ASM_SMT_TAC[]);;

let MAASS_CUSP_FORMS_CMUL = prove
 (`!k G lam c f.
        f IN maass_cusp_forms k G lam
        ==> (\z. c * f z) IN maass_cusp_forms k G lam`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_MAASS_CUSP_FORMS] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[MAASS_FORMS_CMUL; MAASS_SLASH_CMUL] THEN
  MAP_EVERY X_GEN_TAC [`g:int^2^2`; `p:real`; `y:real`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\z. maass_slash k g f (Cx p * z)`; `c:complex`; `&0:int`; `y:real`]
   HOROCYCLE_COEFFICIENT_LMUL) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_ON_UPPER_HALFPLANE_DILATION THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MAASS_FORMS_CONTINUOUS_ON_MAASS_SLASH THEN
    ASM_MESON_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_CASES_TAC `c = Cx(&0)` THEN ASM_REWRITE_TAC[COMPLEX_MUL_LZERO] THEN
  REWRITE_TAC[COMPLEX_ENTIRE] THEN DISJ2_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `z:complex`) THEN
  ASM_REWRITE_TAC[COMPLEX_EQ_MUL_LCANCEL]);;

let MAASS_CUSP_FORMS_NEG = prove
 (`!k G lam f.
        f IN maass_cusp_forms k G lam
        ==> (\z. --(f z)) IN maass_cusp_forms k G lam`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\z. --((f:complex->complex) z)) = (\z. --Cx(&1) * f z)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN CONV_TAC COMPLEX_RING;
    ASM_SIMP_TAC[MAASS_CUSP_FORMS_CMUL]]);;

let MAASS_CUSP_FORMS_SUB = prove
 (`!k G lam f1 f2.
        G subgroup_of modular_group /\ FINITE(group_cosets modular_group G) /\
        f1 IN maass_cusp_forms k G lam /\ f2 IN maass_cusp_forms k G lam
        ==> (\z. f1 z - f2 z) IN maass_cusp_forms k G lam`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[complex_sub] THEN
  MP_TAC(ISPECL
   [`k:int`; `G:int^2^2->bool`; `lam:complex`; `f1:complex->complex`;
    `\z. --((f2:complex->complex) z)`] MAASS_CUSP_FORMS_ADD) THEN
  ASM_SIMP_TAC[MAASS_CUSP_FORMS_NEG]);;

let MAASS_CUSP_FORMS_VSUM = prove
 (`!k G lam (f:A->complex->complex) s.
        G subgroup_of modular_group /\ FINITE(group_cosets modular_group G) /\
        FINITE s /\ (!i. i IN s ==> f i IN maass_cusp_forms k G lam)
        ==> (\z. vsum s (\i. f i z)) IN maass_cusp_forms k G lam`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN DISCH_TAC THEN
  DISCH_TAC THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  REWRITE_TAC[VSUM_CLAUSES; COMPLEX_VEC_0; MAASS_CUSP_FORMS_0] THEN
  SIMP_TAC[VSUM_CLAUSES; FORALL_IN_INSERT] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:int`; `G:int^2^2->bool`; `lam:complex`; `(f:A->complex->complex) x`;
    `\z. vsum s (\i. (f:A->complex->complex) i z)`] MAASS_CUSP_FORMS_ADD) THEN
  ASM_SIMP_TAC[]);;

let MAASS_CUSP_FORMS_CNJ = prove
 (`!k G lam f.
        f IN maass_cusp_forms k G lam
        ==> (\z. cnj(f z)) IN maass_cusp_forms (--k) G (cnj lam)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_MAASS_CUSP_FORMS] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[MAASS_FORMS_CNJ] THEN
  REWRITE_TAC[GSYM MAASS_SLASH_CNJ; CNJ_INJ] THEN
  MAP_EVERY X_GEN_TAC [`g:int^2^2`; `p:real`; `y:real`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\z. maass_slash k g f (Cx p * z)`; `&0:int`; `y:real`]
   HOROCYCLE_COEFFICIENT_CNJ) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_ON_UPPER_HALFPLANE_DILATION THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MAASS_FORMS_CONTINUOUS_ON_MAASS_SLASH THEN
    ASM_MESON_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[INT_NEG_0; CNJ_EQ_0] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let MAASS_CUSP_FORMS_NEG_CNJ = prove
 (`!k G lam f.
        (!a b c d. ring_mat2 a b c d IN G
                   ==> ring_mat2 a (--b) (--c) d IN G) /\
        f IN maass_cusp_forms k G lam
        ==> (\z. f(--cnj z)) IN maass_cusp_forms (--k) G lam`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_MAASS_CUSP_FORMS] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[MAASS_FORMS_NEG_CNJ] THEN
  REWRITE_TAC[MAASS_SLASH_NEG_CNJ; INT_NEG_NEG] THEN
  MAP_EVERY X_GEN_TAC [`g:int^2^2`; `p:real`; `y:real`] THEN STRIP_TAC THEN
  ABBREV_TAC
   `g':int^2^2 =
    ring_mat2 ((g:int^2^2)$1$1) (--(g$1$2)) (--(g$2$1)) (g$2$2)` THEN
  SUBGOAL_THEN `(g':int^2^2) IN group_carrier modular_group` ASSUME_TAC THENL
   [EXPAND_TAC "g'" THEN ASM_REWRITE_TAC[MODULAR_GROUP_NEG_OFFDIAGONAL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN upper_halfplane
        ==> maass_slash k g' f (z + Cx p) = maass_slash k g' f z`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `--cnj(z + Cx p)` o check
     (fun th -> free_in `p:real` (concl th))) THEN
    ASM_REWRITE_TAC[NEG_CNJ_IN_UPPER_HALFPLANE;
                    TRANSLATION_IN_UPPER_HALFPLANE] THEN
    REWRITE_TAC[CNJ_ADD; CNJ_NEG; CNJ_CNJ; CNJ_CX; COMPLEX_NEG_NEG;
                COMPLEX_RING `--(--(z + p) + p):complex = z`] THEN
    DISCH_THEN(ACCEPT_TAC o SYM);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\z. maass_slash k g' f (--cnj(Cx p * z))) =
    (\z. (\w. maass_slash k g' f (Cx p * w)) (--cnj z))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; CNJ_MUL; CNJ_CX; COMPLEX_MUL_RNEG]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\w. maass_slash k g' f (Cx p * w)`; `&0:int`; `y:real`]
   HOROCYCLE_COEFFICIENT_REFLECTION) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_ON_UPPER_HALFPLANE_DILATION THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC MAASS_FORMS_CONTINUOUS_ON_MAASS_SLASH THEN
      ASM_SMT_TAC[];
      X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      REWRITE_TAC[COMPLEX_ADD_LDISTRIB; COMPLEX_MUL_RID] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      UNDISCH_TAC `z IN upper_halfplane` THEN
      REWRITE_TAC[IN_UPPER_HALFPLANE; IM_MUL_CX] THEN
      ASM_SIMP_TAC[REAL_LT_MUL]];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[INT_NEG_0] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The translates of a Maass form are Maass forms for the conjugate          *)
(* subgroups: for g in the modular group, maass_slash k g maps the forms and *)
(* the cusp forms for G to those for g^-1 G g, written                       *)
(* IMAGE (group_conjugation modular_group (group_inv modular_group g)) G     *)
(* as in Modular/subgroup_forms.ml.                                          *)
(* ------------------------------------------------------------------------- *)

let MAASS_SLASH_MAASS_FORMS_CONJUGATE = prove
 (`!k G lam g f.
        G SUBSET group_carrier modular_group /\
        g IN group_carrier modular_group /\ f IN maass_forms k G lam
        ==> maass_slash k g f IN
            maass_forms k
             (IMAGE (group_conjugation modular_group
                      (group_inv modular_group g)) G) lam`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_MAASS_FORMS] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!h z. h IN group_carrier modular_group /\ z IN upper_halfplane
          ==> maass_slash k h (maass_slash k g f) z =
              maass_slash k (group_mul modular_group g h) f z`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[MAASS_SLASH_MUL_MODULAR]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_MAASS_SLASH THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `g IN group_carrier modular_group` THEN
    SIMP_TAC[IN_MODULAR_GROUP; INT_LT_01];
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `x:int^2^2` THEN DISCH_TAC THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(x:int^2^2) IN group_carrier modular_group` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_CONJUGATION; GROUP_INV] THEN
    REWRITE_TAC[MODULAR_GROUP_MUL] THEN
    ASM_SIMP_TAC[MODULAR_GROUP_MUL_CONJUGATION_INV] THEN
    REWRITE_TAC[GSYM MODULAR_GROUP_MUL] THEN
    ASM_SIMP_TAC[MAASS_SLASH_MUL_MODULAR] THEN
    MATCH_MP_TAC MAASS_SLASH_EQ THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC HYPERBOLIC_LAPLACIAN_EIGENFUNCTION_MAASS_SLASH THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `h:int^2^2` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `group_mul modular_group g h` o check
     (fun th -> free_in `at_im_posinfinity` (concl th))) THEN
    ASM_SIMP_TAC[GROUP_MUL] THEN
    REWRITE_TAC[EVENTUALLY_AT_IM_POSINFINITY; LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`a:real`; `B:real`; `b:real`] THEN DISCH_TAC THEN
    MAP_EVERY EXISTS_TAC [`a:real`; `B:real`; `max (&1) b`] THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN `z IN upper_halfplane` ASSUME_TAC THENL
     [REWRITE_TAC[IN_UPPER_HALFPLANE] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REAL_ARITH_TAC]);;

let MAASS_SLASH_MAASS_CUSP_FORMS_CONJUGATE = prove
 (`!k G lam g f.
        G SUBSET group_carrier modular_group /\
        g IN group_carrier modular_group /\ f IN maass_cusp_forms k G lam
        ==> maass_slash k g f IN
            maass_cusp_forms k
             (IMAGE (group_conjugation modular_group
                      (group_inv modular_group g)) G) lam`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_MAASS_CUSP_FORMS] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[MAASS_SLASH_MAASS_FORMS_CONJUGATE] THEN
  MAP_EVERY X_GEN_TAC [`h:int^2^2`; `p:real`; `y:real`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!z. z IN upper_halfplane
        ==> maass_slash k h (maass_slash k g f) z =
            maass_slash k (group_mul modular_group g h) f z`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[MAASS_SLASH_MUL_MODULAR]; ALL_TAC] THEN
  SUBGOAL_THEN `!z. z IN upper_halfplane ==> Cx p * z IN upper_halfplane`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_UPPER_HALFPLANE; IM_MUL_CX] THEN
    ASM_SIMP_TAC[REAL_LT_MUL];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `horocycle_coefficient
      (\z. maass_slash k (group_mul modular_group g h) f (Cx p * z))
      (&0) y` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC HOROCYCLE_COEFFICIENT_EQ THEN
    X_GEN_TAC `x:real` THEN STRIP_TAC THEN REWRITE_TAC[] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC[IN_UPPER_HALFPLANE; IM_ADD; IM_CX; IM_MUL_II; RE_CX] THEN
    ASM_REAL_ARITH_TAC;
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_MUL] THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `z:complex` o check
     (fun th -> free_in `p:real` (concl th) &&
                free_in `h:int^2^2` (concl th))) THEN
    ASM_SIMP_TAC[TRANSLATION_IN_UPPER_HALFPLANE]]);;

(* ------------------------------------------------------------------------- *)
(* Square integrable eigenfunctions are Maass cusp forms, and bounded:       *)
(* the theorems of Modular/horocycle_decay.ml with the eigen-equations of    *)
(* the translates supplied by the invariance of the Laplacian.               *)
(* ------------------------------------------------------------------------- *)

let MAASS_CUSP_FORMS_SQUARE_INTEGRABLE = prove
 (`!k G lam f.
        G subgroup_of modular_group /\ FINITE(group_cosets modular_group G) /\
        continuously_differentiable 2 upper_halfplane f /\
        (!g z. g IN G /\ z IN upper_halfplane
               ==> maass_slash k g f z = f z) /\
        (!z. z IN upper_halfplane
             ==> hyperbolic_laplacian (real_of_int k) f z = lam * f z) /\
        (!g. g IN group_carrier modular_group
             ==> ?p. &0 < p /\
                     (!z. z IN upper_halfplane
                          ==> maass_slash k g f (z + Cx p) =
                              maass_slash k g f z) /\
                     (\z. lift(norm(maass_slash k g f z) pow 2 /
                               Im z pow 2))
                     integrable_on
                     {z | &0 <= Re z /\ Re z <= p /\ &1 / &2 <= Im z} /\
                     (!y. &0 < y
                          ==> horocycle_coefficient
                                (\z. maass_slash k g f (Cx p * z)) (&0) y =
                              Cx(&0)))
        ==> (?B. !z. z IN upper_halfplane ==> norm(f z) <= B) /\
            f IN maass_cusp_forms k G lam`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(G:int^2^2->bool) SUBSET group_carrier modular_group`
  ASSUME_TAC THENL [ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier modular_group
        ==> continuously_differentiable 2 upper_halfplane
              (maass_slash k g f) /\
            (!z. z IN upper_halfplane
                 ==> hyperbolic_laplacian (real_of_int k)
                       (maass_slash k g f) z =
                     lam * maass_slash k g f z)`
  ASSUME_TAC THENL
   [X_GEN_TAC `g:int^2^2` THEN DISCH_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_MAASS_SLASH THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `g IN group_carrier modular_group` THEN
      SIMP_TAC[IN_MODULAR_GROUP; INT_LT_01];
      MATCH_MP_TAC HYPERBOLIC_LAPLACIAN_EIGENFUNCTION_MAASS_SLASH THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [MATCH_MP_TAC HYPERBOLIC_LAPLACIAN_AUTOMORPHIC_EIGENFUNCTION_BOUNDED THEN
    MAP_EVERY EXISTS_TAC
     [`real_of_int k`; `lam:complex`; `G:int^2^2->bool`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`g:int^2^2`; `z:complex`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `(g:int^2^2) IN group_carrier modular_group`
      ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
      MP_TAC(SPECL [`k:int`; `g:int^2^2`; `f:complex->complex`; `z:complex`]
        MAASS_SLASH_NORM) THEN
      ASM_SIMP_TAC[];
      X_GEN_TAC `g:int^2^2` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `g:int^2^2` o check
       (is_exists o snd o dest_imp o snd o dest_forall o concl)) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `p:real` STRIP_ASSUME_TAC) THEN
      MAP_EVERY EXISTS_TAC [`p:real`; `maass_slash k g f`] THEN
      ASM_SIMP_TAC[MAASS_SLASH_NORM] THEN
      X_GEN_TAC `y:real` THEN DISCH_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      MP_TAC(SPECL [`&0`; `y:real`; `p:real`] REAL_LT_LMUL_EQ) THEN
      ASM_REWRITE_TAC[REAL_MUL_RZERO] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      ASM_REAL_ARITH_TAC];
    DISCH_THEN(X_CHOOSE_TAC `B:real`) THEN
    MATCH_MP_TAC MAASS_CUSP_FORMS_PERIOD THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[IN_MAASS_FORMS] THEN
      X_GEN_TAC `g:int^2^2` THEN DISCH_TAC THEN
      MAP_EVERY EXISTS_TAC [`&0:real`; `B:real`] THEN
      REWRITE_TAC[RPOW_POW; real_pow; REAL_MUL_RID;
                  EVENTUALLY_AT_IM_POSINFINITY] THEN
      EXISTS_TAC `&1:real` THEN X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      SUBGOAL_THEN `z IN upper_halfplane` ASSUME_TAC THENL
       [REWRITE_TAC[IN_UPPER_HALFPLANE] THEN ASM_REAL_ARITH_TAC;
        ALL_TAC] THEN
      ASM_SIMP_TAC[MAASS_SLASH_NORM] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_SIMP_TAC[FRACTIONAL_LINEAR_MODULAR_IN_UPPER_HALFPLANE];
      X_GEN_TAC `g:int^2^2` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `g:int^2^2` o check
       (is_exists o snd o dest_imp o snd o dest_forall o concl)) THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
      SIMP_TAC[]]]);;

let MAASS_CUSP_FORMS_SQUARE_INTEGRABLE_QUARTER = prove
 (`!k G f.
        G subgroup_of modular_group /\ FINITE(group_cosets modular_group G) /\
        continuously_differentiable 2 upper_halfplane f /\
        (!g z. g IN G /\ z IN upper_halfplane
               ==> maass_slash k g f z = f z) /\
        (!z. z IN upper_halfplane
             ==> hyperbolic_laplacian (real_of_int k) f z =
                 Cx(&1 / &4) * f z) /\
        (!g. g IN group_carrier modular_group
             ==> ?p. &0 < p /\
                     (!z. z IN upper_halfplane
                          ==> maass_slash k g f (z + Cx p) =
                              maass_slash k g f z) /\
                     (\z. lift(norm(maass_slash k g f z) pow 2 /
                               Im z pow 2))
                     integrable_on
                     {z | &0 <= Re z /\ Re z <= p /\ &1 / &2 <= Im z})
        ==> (?B. !z. z IN upper_halfplane ==> norm(f z) <= B) /\
            f IN maass_cusp_forms k G (Cx(&1 / &4))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC MAASS_CUSP_FORMS_SQUARE_INTEGRABLE THEN
  ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `g:int^2^2` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `g:int^2^2`) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `p:real` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC HYPERBOLIC_LAPLACIAN_EIGENFUNCTION_CONSTANT_TERM_PERIOD THEN
  MAP_EVERY EXISTS_TAC [`real_of_int k`; `&1 / &2`] THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_MAASS_SLASH THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `g IN group_carrier modular_group` THEN
    SIMP_TAC[IN_MODULAR_GROUP; INT_LT_01];
    MATCH_MP_TAC HYPERBOLIC_LAPLACIAN_EIGENFUNCTION_MAASS_SLASH THEN
    ASM_REWRITE_TAC[]]);;

let MAASS_CUSP_FORMS_SQUARE_INTEGRABLE_QUARTER_UNIT_STRIP = prove
 (`!k G f.
        G subgroup_of modular_group /\ FINITE(group_cosets modular_group G) /\
        continuously_differentiable 2 upper_halfplane f /\
        (!g z. g IN G /\ z IN upper_halfplane
               ==> maass_slash k g f z = f z) /\
        (!z. z IN upper_halfplane
             ==> hyperbolic_laplacian (real_of_int k) f z =
                 Cx(&1 / &4) * f z) /\
        (!g. g IN group_carrier modular_group
             ==> (\z. lift(norm(maass_slash k g f z) pow 2 / Im z pow 2))
                 integrable_on
                 {z | &0 <= Re z /\ Re z <= &1 /\ &1 / &2 <= Im z})
        ==> (?B. !z. z IN upper_halfplane ==> norm(f z) <= B) /\
            f IN maass_cusp_forms k G (Cx(&1 / &4))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC MAASS_CUSP_FORMS_SQUARE_INTEGRABLE_QUARTER THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!g s. (\z. lift(norm(maass_slash k g f z) pow 2 / Im z pow 2))
          absolutely_integrable_on s <=>
          (\z. lift(norm(maass_slash k g f z) pow 2 / Im z pow 2))
          integrable_on s`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN
    MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_EQ_INTEGRABLE_POS THEN
    REWRITE_TAC[LIFT_DROP] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC REAL_LE_DIV THEN REWRITE_TAC[REAL_LE_POW_2];
    ALL_TAC] THEN
  MP_TAC(SPECL [`k:int`; `f:complex->complex`; `&1 / &2`]
    MAASS_SLASH_SQUARE_INTEGRABLE_STRIP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  X_GEN_TAC `g:int^2^2` THEN DISCH_TAC THEN
  EXISTS_TAC `&(modular_cusp_width G g):real` THEN
  ASM_SIMP_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LT] THEN
    MP_TAC(SPECL [`G:int^2^2->bool`; `g:int^2^2`]
      MODULAR_CUSP_WIDTH_POS) THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC;
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC MAASS_SLASH_PERIODIC_CUSP_WIDTH THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Decay at a cusp under moderate growth. Let f be a twice continuously      *)
(* differentiable eigenfunction of the Laplacian of weight k, of period 1,   *)
(* with |f(z)| <= B y^b for y >= y0. Then the coefficients c_m with m other  *)
(* than 0 decay exponentially, and f minus its constant term is              *)
(* O(exp(-y / 2)) on every half-plane Im z >= y1 > 0; for a period p > 0 in  *)
(* place of 1 the rate is exp(-y / (2 p)).                                   *)
(* ------------------------------------------------------------------------- *)

let HOROCYCLE_COEFFICIENT_DECAY_MODERATE_GROWTH = prove
 (`!k lam f m y0 a mu b B.
        continuously_differentiable 2 upper_halfplane f /\
        (!z. z IN upper_halfplane ==> f(z + Cx(&1)) = f z) /\
        (!z. z IN upper_halfplane
             ==> hyperbolic_laplacian k f z = lam * f z) /\
        (!z. y0 <= Im z ==> norm(f z) <= B * Im z rpow b) /\
        y0 <= a /\ &0 < a /\ &0 < mu /\
        (!y. a <= y
             ==> mu pow 2 <=
                 &2 * (&4 * pi pow 2 * real_of_int m pow 2 -
                       &2 * pi * k * real_of_int m / y - Re lam / y pow 2))
        ==> !y. a <= y
                ==> norm(horocycle_coefficient f m y) pow 2 <=
                    norm(horocycle_coefficient f m a) pow 2 *
                    exp(--(mu * (y - a)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(f:complex->complex) continuous_on upper_halfplane`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[CONTINUOUSLY_DIFFERENTIABLE_IMP_CONTINUOUS_ON]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\y. norm(horocycle_coefficient f m y) pow 2`;
    `\y. &2 * (horocycle_coefficient f m y dot
               horocycle_coefficient
                 (\z. frechet_derivative f (at z) ii) m y)`;
    `\y. &2 * norm(horocycle_coefficient
                     (\z. frechet_derivative f (at z) ii) m y) pow 2 +
         &2 * (&4 * pi pow 2 * real_of_int m pow 2 -
               &2 * pi * k * real_of_int m / y - Re lam / y pow 2) *
              norm(horocycle_coefficient f m y) pow 2`;
    `a:real`; `mu:real`]
   REAL_SECOND_DERIVATIVE_EXPONENTIAL_DECAY_GEN) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `y:real` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:real`; `lam:complex`; `f:complex->complex`; `m:int`;
      `y:real`] HAS_REAL_DERIVATIVE_HOROCYCLE_COEFFICIENT_NORM_POW_2) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SIMP_TAC[];
    X_GEN_TAC `y:real` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:real`; `lam:complex`; `f:complex->complex`; `m:int`;
      `y:real`] HAS_REAL_DERIVATIVE_HOROCYCLE_COEFFICIENT_NORM_POW_2) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SIMP_TAC[];
    X_GEN_TAC `y:real` THEN DISCH_TAC THEN
    REWRITE_TAC[REAL_MUL_ASSOC] THEN
    MATCH_MP_TAC(REAL_ARITH
     `&0 <= d /\ &0 <= (q - mu) * v ==> mu * v <= &2 * d + q * v`) THEN
    REWRITE_TAC[REAL_LE_POW_2] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_LE_POW_2] THEN
    REWRITE_TAC[REAL_SUB_LE; GSYM REAL_MUL_ASSOC] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `e:real` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`(B:real) pow 2`; `&2 * b`; `mu:real`; `e:real`; `a:real`]
      REAL_RPOW_LE_EXP_SMALL) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
    X_GEN_TAC `C:real` THEN DISCH_TAC THEN
    X_GEN_TAC `y:real` THEN DISCH_TAC THEN
    SUBGOAL_THEN `&0 < y /\ y0 <= y` STRIP_ASSUME_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `y:real`) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(REAL_ARITH `x <= y ==> y <= z ==> x <= z`) THEN
    SUBGOAL_THEN `B pow 2 * y rpow (&2 * b) = (B * y rpow b) pow 2`
    SUBST1_TAC THENL
     [REWRITE_TAC[REAL_POW_MUL] THEN AP_TERM_TAC THEN
      REWRITE_TAC[GSYM RPOW_POW] THEN
      ASM_SIMP_TAC[RPOW_RPOW; REAL_LT_IMP_LE] THEN
      AP_TERM_TAC THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC REAL_POW_LE2 THEN REWRITE_TAC[NORM_POS_LE] THEN
    MATCH_MP_TAC HOROCYCLE_COEFFICIENT_BOUND THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `x:real` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `Cx x + ii * Cx y`) THEN
    REWRITE_TAC[IM_ADD; IM_CX; IM_MUL_II; RE_CX; REAL_ADD_LID] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let HOROCYCLE_COEFFICIENT_SUM_DECAY = prove
 (`!k lam f y0 b B.
        continuously_differentiable 2 upper_halfplane f /\
        (!z. z IN upper_halfplane ==> f(z + Cx(&1)) = f z) /\
        (!z. z IN upper_halfplane
             ==> hyperbolic_laplacian k f z = lam * f z) /\
        (!z. y0 <= Im z ==> norm(f z) <= B * Im z rpow b)
        ==> ?a C. !y t. a <= y /\ FINITE t /\ ~(&0 IN t)
                        ==> sum t (\m. norm(horocycle_coefficient f m y)) <=
                            C * exp(--(y / &2))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(f:complex->complex) continuous_on upper_halfplane`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[CONTINUOUSLY_DIFFERENTIABLE_IMP_CONTINUOUS_ON]; ALL_TAC] THEN
  X_CHOOSE_THEN `c:real` STRIP_ASSUME_TAC
   (SPECL [`k:real`; `Re lam`] HOROCYCLE_POTENTIAL_LOWER_BOUND) THEN
  ABBREV_TAC `a1 = max c (max y0 (&1))` THEN
  SUBGOAL_THEN `c <= a1 /\ y0 <= a1 /\ &1 <= a1 /\ &0 < a1`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "a1" THEN REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPEC `&1` FAMILY_SUMMABLE_EXP_NEG_ABS_INT) THEN
  REWRITE_TAC[REAL_LT_01; FAMILY_SUMMABLE_BOUNDED; NORM_LIFT; REAL_ABS_EXP;
              SUBSET_UNIV; REAL_MUL_LID] THEN
  DISCH_THEN(X_CHOOSE_THEN `S:real` (LABEL_TAC "S")) THEN
  ABBREV_TAC `M = B * a1 rpow b` THEN
  SUBGOAL_THEN `!m. norm(horocycle_coefficient f m a1) <= M`
   (LABEL_TAC "M")
  THENL
   [GEN_TAC THEN MATCH_MP_TAC HOROCYCLE_COEFFICIENT_BOUND THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:real` THEN STRIP_TAC THEN
    EXPAND_TAC "M" THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `Cx x + ii * Cx a1`) THEN
    REWRITE_TAC[IM_ADD; IM_CX; IM_MUL_II; RE_CX; REAL_ADD_LID] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= M` ASSUME_TAC THENL
   [USE_THEN "M" (MP_TAC o SPEC `&0:int`) THEN
    MATCH_MP_TAC(REAL_ARITH `&0 <= x ==> x <= b ==> &0 <= b`) THEN
    REWRITE_TAC[NORM_POS_LE];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`a1 + &2`; `M * exp((a1 + &2) / &2) * S`] THEN
  MAP_EVERY X_GEN_TAC [`y:real`; `t:int->bool`] THEN STRIP_TAC THEN
  TRANS_TAC REAL_LE_TRANS
   `sum t (\m. (M * exp((a1 + &2) / &2) * exp(--(y / &2))) *
               exp(--(abs(real_of_int m))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_LE THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `m:int` THEN DISCH_TAC THEN
    SUBGOAL_THEN `~(m:int = &0)` ASSUME_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `&1 <= abs(real_of_int m)` ASSUME_TAC THENL
     [MP_TAC(INT_ARITH `~(m:int = &0) ==> &1 <= abs m`) THEN
      ASM_REWRITE_TAC[int_le; int_abs_th; int_of_num_th];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k:real`; `lam:complex`; `f:complex->complex`; `m:int`; `y0:real`;
      `a1:real`; `abs(real_of_int m)`; `b:real`; `B:real`]
     HOROCYCLE_COEFFICIENT_DECAY_MODERATE_GROWTH) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      X_GEN_TAC `u:real` THEN DISCH_TAC THEN REWRITE_TAC[REAL_POW2_ABS] THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`real_of_int m`; `u:real`]) THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
        TRANS_TAC REAL_LE_TRANS `&1 * u` THEN
        CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
        MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC;
        MP_TAC(SPEC `real_of_int m` REAL_LE_POW_2) THEN REAL_ARITH_TAC];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `y:real`) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
    MATCH_MP_TAC REAL_POW_LE2_REV THEN EXISTS_TAC `2` THEN
    REWRITE_TAC[ARITH_EQ] THEN CONJ_TAC THENL
     [REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
      ASM_REWRITE_TAC[REAL_EXP_POS_LE];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REAL_ARITH
     `x <= a ==> a <= b ==> x <= b`)) THEN
    REWRITE_TAC[REAL_POW_MUL; GSYM REAL_EXP_N; GSYM REAL_MUL_ASSOC;
                GSYM REAL_EXP_ADD] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN
    REWRITE_TAC[REAL_LE_POW_2; REAL_EXP_POS_LE; REAL_EXP_MONO_LE] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[NORM_POS_LE];
      ALL_TAC] THEN
    MP_TAC(SPECL [`y - a1 - &2`; `&1`; `abs(real_of_int m)`]
      REAL_LE_LMUL) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
    REWRITE_TAC[SUM_LMUL] THEN
    REWRITE_TAC[REAL_ARITH
     `(M * E * Y) * s <= (M * E * S) * Y <=>
      (M * E * Y) * s <= (M * E * Y) * S`] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
     [REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
      ASM_REWRITE_TAC[REAL_EXP_POS_LE];
      USE_THEN "S" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]]);;

let HYPERBOLIC_LAPLACIAN_EIGENFUNCTION_DECAY_GEN = prove
 (`!k lam f y0 y1 b B.
        continuously_differentiable 2 upper_halfplane f /\
        (!z. z IN upper_halfplane ==> f(z + Cx(&1)) = f z) /\
        (!z. z IN upper_halfplane
             ==> hyperbolic_laplacian k f z = lam * f z) /\
        (!z. y0 <= Im z ==> norm(f z) <= B * Im z rpow b) /\
        &0 < y1
        ==> ?C. !z. y1 <= Im z
                    ==> norm(f z - horocycle_coefficient f (&0) (Im z)) <=
                        C * exp(--(Im z / &2))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(f:complex->complex) continuous_on upper_halfplane`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[CONTINUOUSLY_DIFFERENTIABLE_IMP_CONTINUOUS_ON]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:real`; `lam:complex`; `f:complex->complex`; `y0:real`; `b:real`;
    `B:real`] HOROCYCLE_COEFFICIENT_SUM_DECAY) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`a:real`; `C1:real`] THEN
  DISCH_THEN(LABEL_TAC "C1") THEN
  MP_TAC(ISPECL [`f:complex->complex`; `y1:real`; `a:real`]
    BOUNDED_ON_HOROCYCLE_BAND) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `M:real` (LABEL_TAC "M")) THEN
  EXISTS_TAC `abs C1 + &2 * abs M * exp(abs a / &2)` THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < Im z` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `a <= Im z` THENL
   [TRANS_TAC REAL_LE_TRANS `C1 * exp(--(Im z / &2))` THEN CONJ_TAC THENL
     [ALL_TAC;
      MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN
      MATCH_MP_TAC(REAL_ARITH `&0 <= y ==> x <= abs x + y`) THEN
      REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
      REWRITE_TAC[REAL_EXP_POS_LE; REAL_ABS_POS; REAL_POS]] THEN
    SUBGOAL_THEN
     `!t. FINITE t /\ t SUBSET ((:int) DELETE &0)
          ==> sum t (\m. norm(horocycle_coefficient f m (Im z))) <=
              C1 * exp(--(Im z / &2))`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN USE_THEN "C1" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `family_summable (:int) (\m. horocycle_coefficient f m (Im z))`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL
       [`(:int)`; `\m. horocycle_coefficient f m (Im z)`; `&0:int`]
       FAMILY_SUMMABLE_DELETE) THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      REWRITE_TAC[FAMILY_SUMMABLE_BOUNDED] THEN ASM_MESON_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`f:complex->complex`; `Im z`; `Re z`]
      HOROCYCLE_COEFFICIENT_FAMILY_SUMS) THEN
    ASM_REWRITE_TAC[GSYM COMPLEX_EXPAND] THEN
    DISCH_THEN(MP_TAC o SPEC `&0:int` o MATCH_MP
     (REWRITE_RULE[IMP_CONJ] FAMILY_SUMS_DELETE)) THEN
    REWRITE_TAC[IN_UNIV; int_of_num_th; COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO;
                CEXP_0; COMPLEX_MUL_RID] THEN
    DISCH_THEN(SUBST1_TAC o SYM o MATCH_MP FAMILY_SUM_UNIQUE) THEN
    MATCH_MP_TAC FAMILY_SUM_NORM_LE THEN
    REWRITE_TAC[COMPLEX_NORM_MUL; NORM_CEXP; RE_MUL_CX; RE_MUL_II;
                GSYM CX_MUL; IM_CX; REAL_NEG_0; REAL_MUL_RZERO; REAL_EXP_0;
                REAL_MUL_RID] THEN
    ASM_REWRITE_TAC[];
    TRANS_TAC REAL_LE_TRANS `&2 * abs M` THEN CONJ_TAC THENL
     [MATCH_MP_TAC(NORM_ARITH
       `norm(x:complex) <= m /\ norm(y:complex) <= m
        ==> norm(x - y) <= &2 * abs m`) THEN
      CONJ_TAC THENL
       [USE_THEN "M" MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC HOROCYCLE_COEFFICIENT_BOUND THEN ASM_REWRITE_TAC[] THEN
        X_GEN_TAC `x:real` THEN STRIP_TAC THEN
        USE_THEN "M" MATCH_MP_TAC THEN
        REWRITE_TAC[IM_ADD; IM_CX; IM_MUL_II; RE_CX] THEN
        ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    TRANS_TAC REAL_LE_TRANS
     `(&2 * abs M * exp(abs a / &2)) * exp(--(Im z / &2))` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[GSYM REAL_MUL_ASSOC; GSYM REAL_EXP_ADD] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_POS] THEN
      GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
      GEN_REWRITE_TAC LAND_CONV [GSYM REAL_EXP_0] THEN
      REWRITE_TAC[REAL_EXP_MONO_LE] THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN
      REAL_ARITH_TAC]]);;

let HYPERBOLIC_LAPLACIAN_EIGENFUNCTION_DECAY = prove
 (`!k lam f y0 y1 b B.
        continuously_differentiable 2 upper_halfplane f /\
        (!z. z IN upper_halfplane ==> f(z + Cx(&1)) = f z) /\
        (!z. z IN upper_halfplane
             ==> hyperbolic_laplacian k f z = lam * f z) /\
        (!z. y0 <= Im z ==> norm(f z) <= B * Im z rpow b) /\
        (!y. y1 <= y ==> horocycle_coefficient f (&0) y = Cx(&0)) /\
        &0 < y1
        ==> ?C. !z. y1 <= Im z ==> norm(f z) <= C * exp(--(Im z / &2))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:real`; `lam:complex`; `f:complex->complex`; `y0:real`; `y1:real`;
    `b:real`; `B:real`] HYPERBOLIC_LAPLACIAN_EIGENFUNCTION_DECAY_GEN) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `C:real` THEN MATCH_MP_TAC MONO_FORALL THEN
  X_GEN_TAC `z:complex` THEN
  DISCH_THEN(fun th -> DISCH_TAC THEN MP_TAC th) THEN
  ASM_SIMP_TAC[COMPLEX_SUB_RZERO]);;

let HYPERBOLIC_LAPLACIAN_EIGENFUNCTION_DECAY_PERIOD = prove
 (`!k lam f p y0 y1 b B.
        continuously_differentiable 2 upper_halfplane f /\
        &0 < p /\
        (!z. z IN upper_halfplane ==> f(z + Cx p) = f z) /\
        (!z. z IN upper_halfplane
             ==> hyperbolic_laplacian k f z = lam * f z) /\
        (!z. y0 <= Im z ==> norm(f z) <= B * Im z rpow b) /\
        (!y. y1 <= p * y
             ==> horocycle_coefficient (\z. f(Cx p * z)) (&0) y = Cx(&0)) /\
        &0 < y1
        ==> ?C. !z. y1 <= Im z
                    ==> norm(f z) <= C * exp(--(Im z / (&2 * p)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!w. w IN upper_halfplane ==> Cx p * w IN upper_halfplane`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_UPPER_HALFPLANE; IM_MUL_CX] THEN
    ASM_SIMP_TAC[REAL_LT_MUL];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:real`; `lam:complex`; `\z. (f:complex->complex)(Cx p * z)`;
    `(y0:real) / p`; `(y1:real) / p`; `b:real`; `B * p rpow b`]
   HYPERBOLIC_LAPLACIAN_EIGENFUNCTION_DECAY) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`2`; `f:complex->complex`; `\z. Cx p * z`; `Cx(&0)`;
        `upper_halfplane`; `upper_halfplane`]
       CONTINUOUSLY_DIFFERENTIABLE_COMPOSE_AFFINE) THEN
      ASM_SIMP_TAC[COMPLEX_ADD_RID; OPEN_UPPER_HALFPLANE;
                   LINEAR_COMPLEX_MUL];
      X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      REWRITE_TAC[COMPLEX_ADD_LDISTRIB; COMPLEX_MUL_RID] THEN
      ASM_SIMP_TAC[];
      X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[HYPERBOLIC_LAPLACIAN_DILATION];
      X_GEN_TAC `z:complex` THEN ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
      DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `Cx p * z` o check
       (fun th -> free_in `B:real` (concl th))) THEN
      REWRITE_TAC[IM_MUL_CX; RPOW_MUL; REAL_MUL_ASSOC] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
      X_GEN_TAC `y:real` THEN ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
      DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
      ASM_SIMP_TAC[REAL_LT_DIV]];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `C:real` THEN DISCH_TAC THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `Cx(inv p) * z`) THEN
  REWRITE_TAC[IM_MUL_CX; COMPLEX_MUL_ASSOC; GSYM CX_MUL] THEN
  ASM_SIMP_TAC[REAL_MUL_RINV; REAL_LT_IMP_NZ; COMPLEX_MUL_LID] THEN
  REWRITE_TAC[real_div; REAL_INV_MUL; REAL_MUL_AC] THEN
  DISCH_THEN MATCH_MP_TAC THEN MATCH_MP_TAC REAL_LE_RMUL THEN
  ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LT_IMP_LE]);;

(* ------------------------------------------------------------------------- *)
(* Maass cusp forms for a subgroup of finite index decay exponentially at    *)
(* every cusp, tend to 0 there, and are bounded on the upper half-plane.     *)
(* ------------------------------------------------------------------------- *)

let MAASS_CUSP_FORMS_EXPONENTIAL_DECAY = prove
 (`!k G lam f g b.
        G subgroup_of modular_group /\
        FINITE(group_cosets modular_group G) /\
        f IN maass_cusp_forms k G lam /\
        g IN group_carrier modular_group /\ &0 < b
        ==> ?B. !z. b <= Im z
                    ==> norm(maass_slash k g f z) <=
                        B * exp(--(Im z /
                                   (&2 * &(modular_cusp_width G g))))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[IN_MAASS_CUSP_FORMS; IN_MAASS_FORMS] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < &(modular_cusp_width G g)` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LT] THEN
    MP_TAC(SPECL [`G:int^2^2->bool`; `g:int^2^2`]
      MODULAR_CUSP_WIDTH_POS) THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN upper_halfplane
        ==> maass_slash k g f (z + Cx(&(modular_cusp_width G g))) =
            maass_slash k g f z`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC MAASS_SLASH_PERIODIC_CUSP_WIDTH THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `g:int^2^2` o check
   (fun th -> free_in `at_im_posinfinity` (concl th))) THEN
  ASM_REWRITE_TAC[EVENTUALLY_AT_IM_POSINFINITY; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`a:real`; `B0:real`; `b0:real`] THEN DISCH_TAC THEN
  MATCH_MP_TAC HYPERBOLIC_LAPLACIAN_EIGENFUNCTION_DECAY_PERIOD THEN
  MAP_EVERY EXISTS_TAC
   [`real_of_int k`; `lam:complex`; `b0:real`; `a:real`; `B0:real`] THEN
  ASM_REWRITE_TAC[ETA_AX] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_MAASS_SLASH THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `g IN group_carrier modular_group` THEN
    SIMP_TAC[IN_MODULAR_GROUP; INT_LT_01];
    MATCH_MP_TAC HYPERBOLIC_LAPLACIAN_EIGENFUNCTION_MAASS_SLASH THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `y:real` THEN DISCH_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`&0`; `y:real`; `&(modular_cusp_width G g):real`]
      REAL_LT_LMUL_EQ) THEN
    ASM_REWRITE_TAC[REAL_MUL_RZERO] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_REAL_ARITH_TAC]);;

let MAASS_CUSP_FORMS_LIM = prove
 (`!k G lam f g.
        G subgroup_of modular_group /\
        FINITE(group_cosets modular_group G) /\
        f IN maass_cusp_forms k G lam /\ g IN group_carrier modular_group
        ==> (maass_slash k g f --> Cx(&0)) at_im_posinfinity`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL
   [`k:int`; `G:int^2^2->bool`; `lam:complex`; `f:complex->complex`;
    `g:int^2^2`; `&1`] MAASS_CUSP_FORMS_EXPONENTIAL_DECAY) THEN
  ASM_REWRITE_TAC[REAL_LT_01] THEN
  DISCH_THEN(X_CHOOSE_TAC `B:real`) THEN
  SUBGOAL_THEN `&0 < &(modular_cusp_width G g)` MP_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LT] THEN
    MP_TAC(SPECL [`G:int^2^2->bool`; `g:int^2^2`]
      MODULAR_CUSP_WIDTH_POS) THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `w = &(modular_cusp_width G g):real` THEN DISCH_TAC THEN
  REWRITE_TAC[LIM_AT_IM_POSINFINITY; dist; COMPLEX_SUB_RZERO] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  EXISTS_TAC `max (&1) (&2 * w * (abs B + &1) / e)` THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `z:complex`) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `b < e ==> x <= b ==> x < e`) THEN
  ABBREV_TAC `t = Im z / (&2 * w)` THEN
  SUBGOAL_THEN `(abs B + &1) / e <= t` ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN
    ASM_SIMP_TAC[REAL_LE_RDIV_EQ; REAL_ARITH `&0 < w ==> &0 < &2 * w`] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REAL_ARITH
     `max a b <= y ==> x = b ==> x <= y`)) THEN
    REWRITE_TAC[real_div; REAL_MUL_AC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < t` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REAL_ARITH
     `x <= t ==> &0 < x ==> &0 < t`)) THEN
    MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  TRANS_TAC REAL_LET_TRANS `(abs B + &1) * exp(--t)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  TRANS_TAC REAL_LET_TRANS `(abs B + &1) * inv(&1 + t)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN
    CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[REAL_EXP_NEG] THEN MATCH_MP_TAC REAL_LE_INV2 THEN
    REWRITE_TAC[REAL_EXP_LE_X] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[GSYM real_div] THEN
  ASM_SIMP_TAC[REAL_LT_LDIV_EQ; REAL_ARITH `&0 < t ==> &0 < &1 + t`] THEN
  SUBGOAL_THEN `abs B + &1 <= e * t` MP_TAC THENL
   [ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN
    ASM_SIMP_TAC[GSYM REAL_LE_LDIV_EQ];
    UNDISCH_TAC `&0 < e` THEN REAL_ARITH_TAC]);;

let MAASS_CUSP_FORMS_BOUNDED = prove
 (`!k G lam f.
        G subgroup_of modular_group /\
        FINITE(group_cosets modular_group G) /\
        f IN maass_cusp_forms k G lam
        ==> ?B. !z. z IN upper_halfplane ==> norm(f z) <= B`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(G:int^2^2->bool) SUBSET group_carrier modular_group`
  ASSUME_TAC THENL [ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET]; ALL_TAC] THEN
  MATCH_MP_TAC MODULAR_SUBGROUP_NORM_INVARIANT_BOUNDED THEN
  EXISTS_TAC `G:int^2^2->bool` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`g:int^2^2`; `z:complex`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(g:int^2^2) IN group_carrier modular_group` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    MP_TAC(SPECL [`k:int`; `g:int^2^2`; `f:complex->complex`; `z:complex`]
      MAASS_SLASH_NORM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    AP_TERM_TAC THEN
    UNDISCH_TAC `f IN maass_cusp_forms k G lam` THEN
    REWRITE_TAC[IN_MAASS_CUSP_FORMS; IN_MAASS_FORMS] THEN
    ASM_SMT_TAC[];
    X_GEN_TAC `g:int^2^2` THEN DISCH_TAC THEN
    MP_TAC(SPECL
     [`k:int`; `G:int^2^2->bool`; `lam:complex`; `f:complex->complex`;
      `g:int^2^2`; `&3 / &4`] MAASS_CUSP_FORMS_EXPONENTIAL_DECAY) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
    DISCH_THEN(X_CHOOSE_TAC `B:real`) THEN EXISTS_TAC `abs B` THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN `z IN upper_halfplane` ASSUME_TAC THENL
     [REWRITE_TAC[IN_UPPER_HALFPLANE] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(SPECL [`k:int`; `g:int^2^2`; `f:complex->complex`; `z:complex`]
      MAASS_SLASH_NORM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(REAL_ARITH `b <= c ==> x <= b ==> x <= c`) THEN
    TRANS_TAC REAL_LE_TRANS
     `abs B * exp(--(Im z / (&2 * &(modular_cusp_width G g))))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN
      REAL_ARITH_TAC;
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_EXP_0] THEN
      REWRITE_TAC[REAL_EXP_MONO_LE; REAL_NEG_LE0] THEN
      MATCH_MP_TAC REAL_LE_DIV THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_POS]]]);;

(* ------------------------------------------------------------------------- *)
(* Holomorphic forms: for a modular form f of weight k the function          *)
(* y^(k/2) f is a Maass form of weight k with the eigenvalue                 *)
(* (k/2) (1 - k/2), and a Maass cusp form if f is a cusp form.               *)
(* ------------------------------------------------------------------------- *)

let MODULAR_FORMS_MAASS_FORMS = prove
 (`!k G f.
        G SUBSET group_carrier modular_group /\ f IN modular_forms k G
        ==> (\z. Cx(Im z rpow (real_of_int k / &2)) * f z) IN
            maass_forms k G
              (Cx(real_of_int k / &2 * (&1 - real_of_int k / &2)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_MODULAR_FORMS; IN_MAASS_FORMS] THEN
  STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_COMPLEX_MUL THEN
    REWRITE_TAC[OPEN_UPPER_HALFPLANE;
                CONTINUOUSLY_DIFFERENTIABLE_CX_IM_RPOW] THEN
    MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_HOLOMORPHIC THEN
    ASM_REWRITE_TAC[OPEN_UPPER_HALFPLANE; ETA_AX];
    MAP_EVERY X_GEN_TAC [`g:int^2^2`; `z:complex`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(g:int^2^2) IN group_carrier modular_group` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[MAASS_SLASH_RPOW_MUL];
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`real_of_int k`; `f:complex->complex`; `upper_halfplane`; `z:complex`]
     HYPERBOLIC_LAPLACIAN_RPOW_MUL_HOLOMORPHIC) THEN
    ASM_REWRITE_TAC[OPEN_UPPER_HALFPLANE; SUBSET_REFL];
    X_GEN_TAC `g:int^2^2` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `g:int^2^2`) THEN
    ASM_REWRITE_TAC[EVENTUALLY_AT_IM_POSINFINITY; LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`B:real`; `b:real`] THEN DISCH_TAC THEN
    MAP_EVERY EXISTS_TAC
     [`real_of_int k / &2`; `B:real`; `max (&1) b`] THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN `&0 < Im z` ASSUME_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[MAASS_SLASH_RPOW_MUL; IN_UPPER_HALFPLANE] THEN
    REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX] THEN
    ASM_SIMP_TAC[RPOW_POS_LT; REAL_ARITH `&0 < x ==> abs x = x`] THEN
    GEN_REWRITE_TAC LAND_CONV [REAL_MUL_SYM] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN
    ASM_SIMP_TAC[RPOW_POS_LE; REAL_LT_IMP_LE] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC]);;

let CUSP_FORMS_MAASS_CUSP_FORMS = prove
 (`!k G f.
        G SUBSET group_carrier modular_group /\ f IN cusp_forms k G
        ==> (\z. Cx(Im z rpow (real_of_int k / &2)) * f z) IN
            maass_cusp_forms k G
              (Cx(real_of_int k / &2 * (&1 - real_of_int k / &2)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[IN_MAASS_CUSP_FORMS] THEN
  ASM_SIMP_TAC[MODULAR_FORMS_MAASS_FORMS; CUSP_FORMS_IMP_MODULAR_FORMS] THEN
  MAP_EVERY X_GEN_TAC [`g:int^2^2`; `p:real`; `y:real`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [IN_CUSP_FORMS]) THEN
  SUBGOAL_THEN
   `modular_slash k g f holomorphic_on upper_halfplane /\
    (modular_slash k g f --> Cx(&0)) at_im_posinfinity`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_MODULAR_SLASH THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `g IN group_carrier modular_group` THEN
    SIMP_TAC[IN_MODULAR_GROUP; INT_LT_01];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN upper_halfplane
        ==> maass_slash k g
              (\z. Cx(Im z rpow (real_of_int k / &2)) * f z) z =
            Cx(Im z rpow (real_of_int k / &2)) * modular_slash k g f z`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[MAASS_SLASH_RPOW_MUL]; ALL_TAC] THEN
  ABBREV_TAC `a = real_of_int k / &2` THEN
  ABBREV_TAC `h = modular_slash k g f` THEN
  SUBGOAL_THEN `!z. z IN upper_halfplane ==> Cx p * z IN upper_halfplane`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_UPPER_HALFPLANE; IM_MUL_CX] THEN
    ASM_SIMP_TAC[REAL_LT_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN upper_halfplane ==> (h:complex->complex)(z + Cx p) = h z`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    UNDISCH_TAC
     `!z. z IN upper_halfplane
          ==> maass_slash k g (\z. Cx(Im z rpow a) * f z) (z + Cx p) =
              maass_slash k g (\z. Cx(Im z rpow a) * f z) z` THEN
    DISCH_THEN(MP_TAC o SPEC `z:complex`) THEN
    SUBGOAL_THEN `z + Cx p IN upper_halfplane` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[TRANSLATION_IN_UPPER_HALFPLANE]; ALL_TAC] THEN
    ASM_SIMP_TAC[IM_ADD; IM_CX; REAL_ADD_RID; COMPLEX_EQ_MUL_LCANCEL;
                 CX_INJ] THEN
    MATCH_MP_TAC(TAUT `~p ==> p \/ q ==> q`) THEN
    MATCH_MP_TAC REAL_LT_IMP_NZ THEN MATCH_MP_TAC RPOW_POS_LT THEN
    ASM_REWRITE_TAC[GSYM IN_UPPER_HALFPLANE];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `horocycle_coefficient
      (\z. (\t. Cx((p * t) rpow a)) (Im z) *
           (\z. (h:complex->complex)(Cx p * z)) z) (&0) y` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC HOROCYCLE_COEFFICIENT_EQ THEN
    X_GEN_TAC `x:real` THEN STRIP_TAC THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `Cx x + ii * Cx y IN upper_halfplane` ASSUME_TAC THENL
     [REWRITE_TAC[IN_UPPER_HALFPLANE; IM_ADD; IM_CX; IM_MUL_II; RE_CX] THEN
      ASM_REAL_ARITH_TAC;
      ASM_SIMP_TAC[IM_MUL_CX]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\z. (h:complex->complex)(Cx p * z)`; `\t. Cx((p * t) rpow a)`;
    `&0:int`; `y:real`] HOROCYCLE_COEFFICIENT_IM_LMUL) THEN
  ASM_SIMP_TAC[CONTINUOUS_ON_UPPER_HALFPLANE_DILATION;
               HOLOMORPHIC_ON_IMP_CONTINUOUS_ON] THEN
  DISCH_THEN(K ALL_TAC) THEN
  REWRITE_TAC[COMPLEX_ENTIRE] THEN DISJ2_TAC THEN
  MATCH_MP_TAC HOROCYCLE_COEFFICIENT_HOLOMORPHIC_LIM_NULL THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [GSYM o_DEF] THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_COMPOSE_GEN THEN
    EXISTS_TAC `upper_halfplane` THEN ASM_REWRITE_TAC[] THEN
    SIMP_TAC[HOLOMORPHIC_ON_MUL; HOLOMORPHIC_ON_CONST; HOLOMORPHIC_ON_ID];
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    REWRITE_TAC[COMPLEX_ADD_LDISTRIB; COMPLEX_MUL_RID] THEN
    ASM_SIMP_TAC[];
    MP_TAC(ISPECL
     [`h:complex->complex`; `Cx(&0)`; `p:real`; `Cx(&0)`]
     LIM_AT_IM_POSINFINITY_AFFINE) THEN
    ASM_REWRITE_TAC[COMPLEX_ADD_RID]]);;
