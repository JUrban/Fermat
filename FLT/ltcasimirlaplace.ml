(* ========================================================================= *)
(* The Casimir operator of a form on GL2 of the adeles at a real place is    *)
(* the hyperbolic Laplacian of weight n on the upper half plane              *)
(* (Langlands-Tunnell at 3: the dictionary at the real place).               *)
(*                                                                           *)
(* Setting (FLT/archadelic.ml, cuspgeneral.ml, cuspdescent.ml): k is a       *)
(* ring (a number field in the uses), w a real place of k, f a complex       *)
(* function on GL2 of the adeles of k, G the carrier of that group, and      *)
(*   incl c   = arch_gl_incl_at k w c    the matrix c at w, 1 elsewhere;     *)
(*   b(z)     = [Im z, Re z; 0, 1]       (iwasawa_section_gl z);             *)
(*   X f      = arch_deriv_at k w d f    the derivative along g * incl(d t)  *)
(*              at t = 0, for the curves d of arch_casimir_real:             *)
(*              H: diag(e^t,e^-t),  E: [1 t; 0 1],  F: [1 0; t 1];           *)
(*   v(z)     = f(g * incl(b(z)))        the section function of f at g      *)
(*              (g in G, z in the upper half plane);                         *)
(*   Phi(z)   = Im(z)^(-1/2) v(z)        the normalized section, written     *)
(*              Cx(inv(sqrt(Im z))) * f(..).                                 *)
(* The hypotheses on f are: smooth at w (arch_smooth_at k w f); weight n     *)
(* (has_arch_character_at0 k w (arch_weight_char_real n) f, i.e.             *)
(* f(g * incl(rot t)) = exp(i n t) f(g)); the scalar law                     *)
(* f(g * incl(t I)) = t f(g) for t > 0 and g in G (quantified over t then g, *)
(* with the antecedent &0 < t first); and, where                             *)
(* an eigenvalue occurs, arch_casimir_real k w f g = lam * f g for all g in  *)
(* G.                                                                        *)
(*                                                                           *)
(* The main theorems are stated in the notions of the library of modular     *)
(* forms (Modular/horocycle_coefficients.ml): continuously_differentiable 2  *)
(* upper_halfplane v (v is twice continuously differentiable on the upper    *)
(* half plane, in the real sense) and                                        *)
(*   hyperbolic_laplacian k v z = -y^2 (v_xx + v_yy) + i k y v_x,            *)
(* the Laplacian of weight k (y = Im z).                                     *)
(*  LTCL_ARCH_SMOOTH_SECTION_C2 (T1): for f smooth at w and g in G,          *)
(*    continuously_differentiable 2 upper_halfplane v.                       *)
(*  LTCL_ARCH_SMOOTH_NORMALIZED_SECTION_C2: the same for Phi.                *)
(*  LTCL_ARCH_CASIMIR_REAL_WEIGHT_LAPLACIAN: for f smooth of weight n with   *)
(*    the scalar law, g in G and z in the upper half plane,                  *)
(*      arch_casimir_real k w f (g * incl(b(z))) =                           *)
(*      Cx(sqrt(Im z)) * hyperbolic_laplacian (real_of_int n) Phi z.         *)
(*  LTCL_CASIMIR_EIGENFUNCTION_WEIGHT_LAPLACIAN: if moreover f is an         *)
(*    eigenfunction of the Casimir operator with the eigenvalue lam, Phi is  *)
(*    twice continuously differentiable and                                  *)
(*      hyperbolic_laplacian (real_of_int n) Phi z = lam * Phi z             *)
(*    on the upper half plane: Phi is an eigenfunction of the Laplacian of   *)
(*    weight n.                                                              *)
(*  LTCL_CASIMIR_WEIGHT_ONE_SECTION (T4): for n = 1 and lam = 1/4 the        *)
(*    function F = v / y, written inv(Cx(Im z)) * f(..), is harmonic of      *)
(*    weight one: shadow_operator (&1) F holomorphic_on upper_halfplane      *)
(*    (the shadow xi_1 F = 2 i y cnj(dbar F) of                              *)
(*    Modular/harmonic_weight_one.ml; by HOLOMORPHIC_ON_SHADOW_OPERATOR_     *)
(*    HYPERBOLIC_LAPLACIAN there).                                           *)
(* The lemmas about the adelic objects are stated with Frechet derivatives   *)
(* in the real sense written out: v_x = frechet_derivative v (at z)          *)
(* (Cx(&1)), v_y the same with ii, v_xx = frechet_derivative (\y.            *)
(* frechet_derivative v (at y) (Cx(&1))) (at z) (Cx(&1)), v_yy the same with *)
(* ii.                                                                       *)
(*  LTCL_ARCH_DERIV_E_SUB_F (a): for f smooth of weight n,                   *)
(*    E f g - F f g = i n f g for all g in G.                                *)
(*  LTCL_ARCH_DERIV_E_SECTION (b): E phi (g * incl(b(z))) = y phi_x for any  *)
(*    phi whose section function is differentiable at z.                     *)
(*  LTCL_ARCH_DERIV_H_SECTION (c): H phi (g * incl(b(z))) = 2 y phi_y - phi  *)
(*    for such a phi with the scalar law; LTCL_ARCH_DERIV_H_SCALAR_LAW: then *)
(*    H phi has the scalar law too. (LTCL_ARCH_DERIV_E_SMOOTH_SECTION and    *)
(*    LTCL_ARCH_DERIV_H_SMOOTH_SECTION: the same for phi = f smooth.)        *)
(*  LTCL_ARCH_CASIMIR_REAL_SECTION (d): for f smooth of weight n with the    *)
(*    scalar law, arch_casimir_real k w f (g * incl(b(z))) =                 *)
(*      -y^2 (v_xx + v_yy) + y v_y + i n y v_x - (3/4) v.                    *)
(*  LTCL_CASIMIR_EIGENFUNCTION_SECTION (T2): if moreover f is an             *)
(*    eigenfunction of the Casimir operator with eigenvalue lam, then        *)
(*      -y^2 (v_xx + v_yy) + y v_y + i n y v_x - (3/4) v = lam v.            *)
(*                                                                           *)
(* The computation. Write u(m) = f(g * incl(m)) for a real matrix m of       *)
(* nonzero determinant, a smooth function of the four entries.               *)
(*  (a) The curves [1 t; 0 1], [1 0; t 1] and rot t = [cos t, sin t;         *)
(*      -sin t, cos t] pass through 1 with the velocities E, F and E - F,    *)
(*      so by the chain rule and the linearity of the derivative of u at 1,  *)
(*      E f g - F f g = d/dt f(g * incl(rot t)) at 0, which is i n f g by    *)
(*      the weight.                                                          *)
(*  (b) b(z) [1 t; 0 1] = b(z + y t), so E phi (g * incl(b(z))) is the       *)
(*      derivative of the section function of phi along z + y t.             *)
(*  (c) b(z) diag(e^t,e^-t) = b(x + i y e^2t) (e^-t I), so by the scalar     *)
(*      law H phi (g * incl(b(z))) = d/dt (e^-t phi(g * incl(b(x + i y       *)
(*      e^2t)))) at 0 = 2 y phi_y - phi. The matrix t I is central, so H phi *)
(*      has the scalar law if phi has.                                       *)
(*  (d) By (a), F f = E f - i n f on G, so by (b) the section function of    *)
(*      F f is y v_x - i n v, and by (b) again E (F f) = y (y v_xx - i n     *)
(*      v_x) on the section. By (c) twice, H f = 2 y v_y - v and H (H f) =   *)
(*      2 y (2 y v_yy + v_y) - (2 y v_y - v) = 4 y^2 v_yy + v there. The     *)
(*      Casimir operator is -(H (H f) / 4 - H f / 2 + E (F f)).              *)
(*  (e) The expression of (d) is Delta_n v + y v_y - (3/4) v, which is       *)
(*      y^(1/2) Delta_n (y^(-1/2) v) by the rule for the Laplacian of        *)
(*      y^a v, HYPERBOLIC_LAPLACIAN_RPOW_MUL of                              *)
(*      Modular/harmonic_weight_one.ml, with a = -1/2                        *)
(*      (LTCL_HYPERBOLIC_LAPLACIAN_INV_SQRT_MUL).                            *)
(* All second order calculus is done on the plane; the four real             *)
(* coordinates of GL2(R) are used only for T1 and (a). (Above, phi is any    *)
(* complex function on GL2 of the adeles; in the statements it is again a    *)
(* variable f, since phi is a constant of Library/pocklington.ml.)           *)
(*                                                                           *)
(* No statement needs number_field k; T1 and (a) do not need that w is a     *)
(* real place. The first section has the general lemmas that the library     *)
(* does not have: the expansion of a Frechet derivative in the basis         *)
(* directions (LTCL_FRECHET_DERIVATIVE_BASIS_EXPANSION,                      *)
(* _DIRECTION_CONTINUOUS_ON, _DIRECTION_DIFFERENTIABLE); smooth_on implies   *)
(* continuously_differentiable 2 (LTCL_SMOOTH_ON_IMP_C2); the factor         *)
(* Cx(inv(sqrt(Im z))) (LTCL_CX_INV_SQRT_RPOW, LTCL_C2_INV_SQRT_IM_MUL,      *)
(* LTCL_HYPERBOLIC_LAPLACIAN_INV_SQRT_MUL); curves given by their            *)
(* coordinates, integer powers of cexp z, cexp(i t), and the open set of     *)
(* the real matrices of nonzero determinant. The calculus of twice           *)
(* continuously differentiable functions (sums, products, affine             *)
(* substitutions, the Laplacian of a product with a power of y) is that of   *)
(* Modular/horocycle_coefficients.ml and Modular/harmonic_weight_one.ml.     *)
(*                                                                           *)
(* Loading. FLT/cuspdescent.ml first, then the library file.                 *)
(* type_invention_error is switched off before every needs line (some files  *)
(* leave it on, and library files that invent type variables then fail to    *)
(* load) and put back after the last one. The file sets the numeral          *)
(* priorities num, real, complex (complex on top) after its needs lines and  *)
(* restores the interface at its end. No new definitions.                    *)
(* ========================================================================= *)
(* Pruned for this repository: 39 of the 43 theorems of this file are kept.  *)

let ltcasimirlaplace_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/cuspdescent.ml";;
type_invention_error := false;;
needs "Modular/harmonic_weight_one.ml";;
type_invention_error := ltcasimirlaplace_saved_tie;;

let ltcasimirlaplace_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ========================================================================= *)
(* General lemmas                                                            *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Frechet derivatives on open sets: the derivative in a direction h is the  *)
(* sum of the partial derivatives in the basis directions with the           *)
(* coordinates of h as coefficients, so continuity or differentiability of   *)
(* the partial derivatives passes to all directions.                         *)
(* ------------------------------------------------------------------------- *)

let LTCL_FRECHET_DERIVATIVE_BASIS_EXPANSION = prove
 (`!(f:real^M->real^N) x h.
        f differentiable (at x)
        ==> frechet_derivative f (at x) h =
            vsum (1..dimindex(:M))
                 (\j. h$j % frechet_derivative f (at x) (basis j))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP LINEAR_FRECHET_DERIVATIVE) THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [GSYM BASIS_EXPANSION] THEN
  ASM_SIMP_TAC[LINEAR_VSUM_MUL; FINITE_NUMSEG]);;

let LTCL_FRECHET_DERIVATIVE_DIRECTION_CONTINUOUS_ON = prove
 (`!(f:real^M->real^N) s.
        open s /\ f differentiable_on s /\
        (!j. 1 <= j /\ j <= dimindex(:M)
             ==> (\x. frechet_derivative f (at x) (basis j)) continuous_on s)
        ==> !h. (\x. frechet_derivative f (at x) h) continuous_on s`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTINUOUS_ON_EQ THEN
  EXISTS_TAC
   `\x. vsum (1..dimindex(:M))
             (\j. (h:real^M)$j %
                  frechet_derivative (f:real^M->real^N) (at x) (basis j))` THEN
  CONJ_TAC THENL
   [X_GEN_TAC `x:real^M` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC LTCL_FRECHET_DERIVATIVE_BASIS_EXPANSION THEN
    ASM_MESON_TAC[DIFFERENTIABLE_ON_EQ_DIFFERENTIABLE_AT];
    MATCH_MP_TAC CONTINUOUS_ON_VSUM THEN
    REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC CONTINUOUS_ON_CMUL THEN ASM_SIMP_TAC[]]);;

let LTCL_FRECHET_DERIVATIVE_DIRECTION_DIFFERENTIABLE = prove
 (`!(f:real^M->real^N) s.
        open s /\ f differentiable_on s /\
        (!j. 1 <= j /\ j <= dimindex(:M)
             ==> (\x. frechet_derivative f (at x) (basis j))
                 differentiable_on s)
        ==> (!h. (\x. frechet_derivative f (at x) h) differentiable_on s) /\
            (!h h' x.
                x IN s
                ==> frechet_derivative
                      (\y. frechet_derivative f (at y) h) (at x) h' =
                    vsum (1..dimindex(:M))
                     (\j. h$j %
                          frechet_derivative
                           (\y. frechet_derivative f (at y) (basis j))
                           (at x) h'))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!h x. x IN s
          ==> ((\y. frechet_derivative (f:real^M->real^N) (at y) h)
               has_derivative
               (\h'. vsum (1..dimindex(:M))
                      (\j. h$j %
                           frechet_derivative
                            (\y. frechet_derivative f (at y) (basis j))
                            (at x) h'))) (at x)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC HAS_DERIVATIVE_TRANSFORM_WITHIN_OPEN THEN
    EXISTS_TAC
     `\x. vsum (1..dimindex(:M))
               (\j. (h:real^M)$j %
                    frechet_derivative (f:real^M->real^N) (at x)
                                       (basis j))` THEN
    EXISTS_TAC `s:real^M->bool` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `y:real^M` THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC LTCL_FRECHET_DERIVATIVE_BASIS_EXPANSION THEN
      ASM_MESON_TAC[DIFFERENTIABLE_ON_EQ_DIFFERENTIABLE_AT];
      MATCH_MP_TAC HAS_DERIVATIVE_VSUM_NUMSEG THEN
      X_GEN_TAC `j:num` THEN STRIP_TAC THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC HAS_DERIVATIVE_CMUL THEN
      REWRITE_TAC[ETA_AX; GSYM FRECHET_DERIVATIVE_WORKS] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `j:num`) THEN ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[DIFFERENTIABLE_ON_EQ_DIFFERENTIABLE_AT]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `h:real^M` THEN
    ASM_SIMP_TAC[DIFFERENTIABLE_ON_EQ_DIFFERENTIABLE_AT] THEN
    REWRITE_TAC[differentiable] THEN ASM_MESON_TAC[];
    REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`h:real^M`; `x:real^M`]) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o MATCH_MP HAS_FRECHET_DERIVATIVE_UNIQUE_AT) THEN
    REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* A smooth function (smooth_on, FLT/cinfinity.ml) on an open set is         *)
(* twice continuously differentiable there (continuously_differentiable,     *)
(* Modular/horocycle_coefficients.ml).                                       *)
(* ------------------------------------------------------------------------- *)

let LTCL_SMOOTH_ON_IMP_C2 = prove
 (`!(f:real^M->real^N) s.
        open s /\ smooth_on s f ==> continuously_differentiable 2 s f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[CONTINUOUSLY_DIFFERENTIABLE_2] THEN
  ASM_SIMP_TAC[GSYM DIFFERENTIABLE_ON_EQ_DIFFERENTIABLE_AT] THEN
  SUBGOAL_THEN
   `(f:real^M->real^N) differentiable_on s /\
    (!j. 1 <= j /\ j <= dimindex(:M)
         ==> (\x. frechet_derivative f (at x) (basis j))
             differentiable_on s) /\
    (!i j. 1 <= i /\ i <= dimindex(:M) /\ 1 <= j /\ j <= dimindex(:M)
           ==> (\x. frechet_derivative
                     (\y. frechet_derivative f (at y) (basis j)) (at x)
                     (basis i)) continuous_on s)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `[]:num list` o
        REWRITE_RULE[smooth_on]) THEN
      SIMP_TAC[ALL; higher_partial];
      X_GEN_TAC `j:num` THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `[j:num]` o REWRITE_RULE[smooth_on]) THEN
      ASM_SIMP_TAC[ALL; higher_partial];
      MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `[i:num; j]` o
        REWRITE_RULE[smooth_on]) THEN
      ASM_SIMP_TAC[ALL; higher_partial]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:real^M->real^N`; `s:real^M->bool`]
        LTCL_FRECHET_DERIVATIVE_DIRECTION_DIFFERENTIABLE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "F2")) THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`h:real^M`; `h':real^M`] THEN
  MATCH_MP_TAC CONTINUOUS_ON_EQ THEN
  EXISTS_TAC
   `\x. vsum (1..dimindex(:M))
         (\j. (h:real^M)$j %
              frechet_derivative
               (\y. frechet_derivative (f:real^M->real^N) (at y) (basis j))
               (at x) h')` THEN
  CONJ_TAC THENL
   [X_GEN_TAC `x:real^M` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    CONV_TAC SYM_CONV THEN USE_THEN "F2" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    REMOVE_THEN "F2" (K ALL_TAC)] THEN
  MATCH_MP_TAC CONTINUOUS_ON_VSUM THEN
  REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN
  X_GEN_TAC `j:num` THEN STRIP_TAC THEN
  MATCH_MP_TAC CONTINUOUS_ON_CMUL THEN
  MP_TAC(ISPECL
   [`\y. frechet_derivative (f:real^M->real^N) (at y) (basis j)`;
    `s:real^M->bool`] LTCL_FRECHET_DERIVATIVE_DIRECTION_CONTINUOUS_ON) THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The factor Im(z)^(-1/2), written Cx(inv(sqrt(Im z))): it is Cx(Im z rpow  *)
(* (--(&1 / &2))) on the                                                     *)
(* upper half-plane, so the product with it of an n times continuously       *)
(* differentiable function is such a function, and                           *)
(* HYPERBOLIC_LAPLACIAN_RPOW_MUL for the exponent -1/2 reads                 *)
(*   sqrt(y) Delta_k (y^(-1/2) v) = Delta_k v + y v_y - (3/4) v.             *)
(* ------------------------------------------------------------------------- *)

let LTCL_CX_INV_SQRT_RPOW = prove
 (`!y. &0 < y ==> Cx(inv(sqrt y)) = Cx(y rpow (--(&1 / &2)))`,
  REPEAT STRIP_TAC THEN AP_TERM_TAC THEN
  ASM_SIMP_TAC[RPOW_NEG; RPOW_SQRT; REAL_LT_IMP_LE]);;

let LTCL_C2_INV_SQRT_IM_MUL = prove
 (`!n (v:complex->complex).
        continuously_differentiable n upper_halfplane v
        ==> continuously_differentiable n upper_halfplane
              (\z. Cx(inv(sqrt(Im z))) * v z)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_EQ THEN
  EXISTS_TAC `\z. Cx(Im z rpow (--(&1 / &2))) * (v:complex->complex) z` THEN
  REWRITE_TAC[OPEN_UPPER_HALFPLANE] THEN CONJ_TAC THENL
   [SIMP_TAC[IN_UPPER_HALFPLANE; LTCL_CX_INV_SQRT_RPOW];
    MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_COMPLEX_MUL THEN
    ASM_REWRITE_TAC[OPEN_UPPER_HALFPLANE;
                    CONTINUOUSLY_DIFFERENTIABLE_CX_IM_RPOW; ETA_AX]]);;

let LTCL_HYPERBOLIC_LAPLACIAN_INV_SQRT_MUL = prove
 (`!k (v:complex->complex) z.
        continuously_differentiable 2 upper_halfplane v /\
        z IN upper_halfplane
        ==> Cx(sqrt(Im z)) *
            hyperbolic_laplacian k (\w. Cx(inv(sqrt(Im w))) * v w) z =
            hyperbolic_laplacian k v z +
            Cx(Im z) * frechet_derivative v (at z) ii -
            Cx(&3 / &4) * v z`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:real`; `\w. Cx(Im w rpow (--(&1 / &2))) * (v:complex->complex) w`;
    `\w. Cx(inv(sqrt(Im w))) * (v:complex->complex) w`;
    `upper_halfplane`; `z:complex`] HYPERBOLIC_LAPLACIAN_EQ) THEN
  ASM_REWRITE_TAC[OPEN_UPPER_HALFPLANE] THEN ANTS_TAC THENL
   [SIMP_TAC[IN_UPPER_HALFPLANE; LTCL_CX_INV_SQRT_RPOW];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MP_TAC(ISPECL
   [`k:real`; `--(&1 / &2):real`; `v:complex->complex`; `upper_halfplane`;
    `z:complex`] HYPERBOLIC_LAPLACIAN_RPOW_MUL) THEN
  ASM_REWRITE_TAC[OPEN_UPPER_HALFPLANE; SUBSET_REFL] THEN
  DISCH_THEN SUBST1_TAC THEN
  FIRST_X_ASSUM(ASSUME_TAC o GEN_REWRITE_RULE I [IN_UPPER_HALFPLANE]) THEN
  SUBGOAL_THEN
   `Cx(sqrt(Im z)) * Cx(Im z rpow (--(&1 / &2))) = Cx(&1)`
  MP_TAC THENL
   [REWRITE_TAC[GSYM CX_MUL] THEN AP_TERM_TAC THEN
    ASM_SIMP_TAC[RPOW_NEG; RPOW_SQRT; REAL_LT_IMP_LE] THEN
    MATCH_MP_TAC REAL_MUL_RINV THEN
    ASM_SIMP_TAC[SQRT_EQ_0; REAL_LT_IMP_LE; REAL_LT_IMP_NZ];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_ARITH `&2 * --(&1 / &2) * y = --y:real`;
              REAL_ARITH
               `--(&1 / &2) * (&1 - --(&1 / &2)) = --(&3 / &4):real`;
              CX_NEG] THEN
  CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* Curves in real^4 and in the plane given by their coordinates; complex     *)
(* multiples of a curve; integer powers of cexp z; cexp(i t); the set of     *)
(* real 2 x 2 matrices of nonzero determinant is open in the four            *)
(* entries.                                                                  *)
(* ------------------------------------------------------------------------- *)

let LTCL_HAS_VECTOR_DERIVATIVE_VECTOR_4 = prove
 (`!p1 p2 p3 p4 d1 d2 d3 d4 t.
        (p1 has_real_derivative d1) (atreal t) /\
        (p2 has_real_derivative d2) (atreal t) /\
        (p3 has_real_derivative d3) (atreal t) /\
        (p4 has_real_derivative d4) (atreal t)
        ==> ((\s. vector[p1(drop s); p2(drop s); p3(drop s); p4(drop s)]
                  :real^4)
             has_vector_derivative vector[d1;d2;d3;d4]) (at (lift t))`,
  REPEAT STRIP_TAC THEN
  ONCE_REWRITE_TAC[HAS_VECTOR_DERIVATIVE_COMPONENTWISE_AT] THEN
  REWRITE_TAC[DIMINDEX_4; FORALL_4; VECTOR_4] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[HAS_REAL_VECTOR_DERIVATIVE_AT; o_DEF]) THEN
  ASM_REWRITE_TAC[]);;

let LTCL_HAS_VECTOR_DERIVATIVE_COMPLEX = prove
 (`!p q p' q' t.
        (p has_real_derivative p') (atreal t) /\
        (q has_real_derivative q') (atreal t)
        ==> ((\s. complex(p(drop s),q(drop s))) has_vector_derivative
             complex(p',q')) (at (lift t))`,
  REPEAT STRIP_TAC THEN
  ONCE_REWRITE_TAC[HAS_VECTOR_DERIVATIVE_COMPONENTWISE_AT] THEN
  REWRITE_TAC[DIMINDEX_2; FORALL_2; GSYM RE_DEF; GSYM IM_DEF; RE; IM] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[HAS_REAL_VECTOR_DERIVATIVE_AT; o_DEF]) THEN
  ASM_REWRITE_TAC[]);;

let LTCL_HAS_VECTOR_DERIVATIVE_CX = prove
 (`!p p' t.
        (p has_real_derivative p') (atreal t)
        ==> ((\s. Cx(p(drop s))) has_vector_derivative Cx p') (at (lift t))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[CX_DEF] THEN
  MP_TAC(ISPECL
   [`p:real->real`; `\s:real. (&0:real)`; `p':real`; `&0:real`; `t:real`]
   LTCL_HAS_VECTOR_DERIVATIVE_COMPLEX) THEN
  ASM_REWRITE_TAC[HAS_REAL_DERIVATIVE_CONST]);;

let LTCL_VECTOR_DERIVATIVE_COMPLEX_LMUL = prove
 (`!(f:real^1->complex) c a.
        f differentiable (at a)
        ==> vector_derivative (\t. c * f t) (at a) =
            c * vector_derivative f (at a)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[VECTOR_DERIVATIVE_WORKS] THEN
  DISCH_THEN(MP_TAC o SPEC `c:complex` o
    MATCH_MP HAS_VECTOR_DERIVATIVE_COMPLEX_LMUL) THEN
  REWRITE_TAC[VECTOR_DERIVATIVE_AT]);;

let LTCL_DIFFERENTIABLE_COMPLEX_LMUL_EQ = prove
 (`!(f:real^1->complex) c a.
        ~(c = Cx(&0))
        ==> ((\t. c * f t) differentiable (at a) <=> f differentiable (at a))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[VECTOR_DERIVATIVE_WORKS] THEN
  EQ_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP HAS_VECTOR_DERIVATIVE_COMPLEX_LMUL) THENL
   [DISCH_THEN(MP_TAC o SPEC `inv(c:complex)`) THEN
    ASM_SIMP_TAC[COMPLEX_MUL_ASSOC; COMPLEX_MUL_LINV; COMPLEX_MUL_LID;
                 ETA_AX] THEN
    MESON_TAC[VECTOR_DERIVATIVE_AT];
    DISCH_THEN(MP_TAC o SPEC `c:complex`) THEN
    MESON_TAC[VECTOR_DERIVATIVE_AT]]);;

let LTCL_COMPLEX_ZPOW_CEXP = prove
 (`!z n. complex_zpow (cexp z) n = cexp(Cx(real_of_int n) * z)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[complex_zpow] THEN COND_CASES_TAC THENL
   [SUBGOAL_THEN `real_of_int n = &(num_of_int n)` SUBST1_TAC THENL
     [REWRITE_TAC[GSYM int_of_num_th] THEN AP_TERM_TAC THEN
      ASM_SIMP_TAC[INT_OF_NUM_OF_INT];
      REWRITE_TAC[CEXP_N]];
    SUBGOAL_THEN `real_of_int n = --(&(num_of_int(--n)))` SUBST1_TAC THENL
     [REWRITE_TAC[GSYM int_of_num_th; GSYM int_neg_th] THEN AP_TERM_TAC THEN
      SUBGOAL_THEN `&(num_of_int(--n)):int = --n` SUBST1_TAC THENL
       [MATCH_MP_TAC INT_OF_NUM_OF_INT THEN ASM_INT_ARITH_TAC;
        INT_ARITH_TAC];
      REWRITE_TAC[CX_NEG; COMPLEX_MUL_LNEG; CEXP_NEG; CEXP_N]]]);;

let LTCL_CEXP_II_CX = prove
 (`!t. cexp(ii * Cx t) = complex(cos t,sin t)`,
  GEN_TAC THEN REWRITE_TAC[CEXP_EULER; GSYM CX_COS; GSYM CX_SIN] THEN
  REWRITE_TAC[COMPLEX_EQ; RE; IM; RE_ADD; IM_ADD; RE_MUL_II; IM_MUL_II;
              RE_CX; IM_CX] THEN
  REAL_ARITH_TAC);;

let LTCL_OPEN_REAL_MAT2_DET_NZ = prove
 (`open {x:real^4 | ~(det(ring_mat2 (x$1) (x$2) (x$3) (x$4):real^2^2) = &0)}`,
  REWRITE_TAC[DET_2; RING_MAT2_COMPONENT] THEN
  MP_TAC(ISPECL [`\x:real^4. lift(x$1 * x$4 - x$2 * x$3)`;
                 `(:real^1) DIFF {vec 0}`] CONTINUOUS_OPEN_PREIMAGE_UNIV) THEN
  REWRITE_TAC[IN_DIFF; IN_UNIV; IN_SING; GSYM DROP_EQ; DROP_VEC; LIFT_DROP]
  THEN DISCH_THEN MATCH_MP_TAC THEN
  SIMP_TAC[OPEN_DIFF; OPEN_UNIV; CLOSED_SING] THEN
  GEN_TAC THEN REWRITE_TAC[LIFT_SUB; LIFT_CMUL] THEN
  MATCH_MP_TAC CONTINUOUS_SUB THEN CONJ_TAC THEN
  MATCH_MP_TAC CONTINUOUS_MUL THEN
  SIMP_TAC[o_DEF; CONTINUOUS_AT_LIFT_COMPONENT; DIMINDEX_4; ARITH]);;

(* ========================================================================= *)
(* Real matrices at the place w and the derivatives arch_deriv_at            *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The inclusion of a real 2 x 2 matrix at a real place w: it is a matrix    *)
(* over the adeles, lies in GL2 of the adeles if its determinant is not      *)
(* 0, and so does its product with a g in G; products of two real            *)
(* matrices after a g in G (ARCH_GL_INCL_REAL_MUL with associativity).       *)
(* ------------------------------------------------------------------------- *)

let LTCL_ARCH_GL_INCL_MAT2_MATRIX = prove
 (`!(k:A ring) (w:A->real) a b c d.
        w IN real_infinite_places k
        ==> ring_matrix (adele_ring k)
              (arch_gl_incl_at k w (ring_mat2 (Cx a) (Cx b) (Cx c) (Cx d)))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC ARCH_GL_INCL_REAL_MATRIX THEN
  ASM_SIMP_TAC[REAL_MAT2_ENTRIES; REAL_CX]);;

let LTCL_ARCH_GL_INCL_MAT2_IN_GL = prove
 (`!(k:A ring) (w:A->real) (a:real) b c d.
        w IN real_infinite_places k /\ ~(a * d - b * c = &0)
        ==> arch_gl_incl_at k w (ring_mat2 (Cx a) (Cx b) (Cx c) (Cx d)) IN
            group_carrier(general_linear_group(adele_ring k))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC ARCH_GL_INCL_REAL_GL THEN
  ASM_SIMP_TAC[REAL_MAT2_ENTRIES; REAL_CX] THEN
  SIMP_TAC[RING_MATRIX_DET_MAT2; COMPLEX_RING_CLAUSES; IN_UNIV] THEN
  REWRITE_TAC[ring_sub; COMPLEX_RING_CLAUSES] THEN
  REWRITE_TAC[GSYM CX_MUL; GSYM CX_NEG; GSYM CX_ADD; CX_INJ] THEN
  ASM_REWRITE_TAC[GSYM real_sub]);;

let LTCL_ARCH_GL_MUL_INCL_MAT2_IN_GL = prove
 (`!(k:A ring) (w:A->real) g (a:real) b c d.
        w IN real_infinite_places k /\
        g IN group_carrier(general_linear_group(adele_ring k)) /\
        ~(a * d - b * c = &0)
        ==> ring_matrix_mul (adele_ring k) g
              (arch_gl_incl_at k w (ring_mat2 (Cx a) (Cx b) (Cx c) (Cx d)))
            IN group_carrier(general_linear_group(adele_ring k))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_MATRIX_MUL_GENERAL_LINEAR_GROUP THEN
  ASM_SIMP_TAC[LTCL_ARCH_GL_INCL_MAT2_IN_GL]);;

let LTCL_ARCH_GL_INCL_MAT2_MUL = prove
 (`!(k:A ring) (w:A->real) g (a:real) b c d (a':real) b' c' d'.
        w IN real_infinite_places k /\
        g IN group_carrier(general_linear_group(adele_ring k))
        ==> ring_matrix_mul (adele_ring k)
              (ring_matrix_mul (adele_ring k) g
                (arch_gl_incl_at k w
                  (ring_mat2 (Cx a) (Cx b) (Cx c) (Cx d))))
              (arch_gl_incl_at k w
                (ring_mat2 (Cx a') (Cx b') (Cx c') (Cx d'))) =
            ring_matrix_mul (adele_ring k) g
              (arch_gl_incl_at k w
                (ring_mat2 (Cx(a * a' + b * c')) (Cx(a * b' + b * d'))
                           (Cx(c * a' + d * c')) (Cx(c * b' + d * d'))))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MATRIX_GENERAL_LINEAR_GROUP) THEN
  ASM_SIMP_TAC[GSYM RING_MATRIX_MUL_ASSOC; LTCL_ARCH_GL_INCL_MAT2_MATRIX] THEN
  AP_TERM_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `w:A->real`;
    `ring_mat2 (Cx a) (Cx b) (Cx c) (Cx d):complex^2^2`;
    `ring_mat2 (Cx a') (Cx b') (Cx c') (Cx d'):complex^2^2`]
   ARCH_GL_INCL_REAL_MUL) THEN
  ASM_SIMP_TAC[REAL_MAT2_ENTRIES; REAL_CX] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN AP_TERM_TAC THEN
  SIMP_TAC[RING_MATRIX_MUL_MAT2; COMPLEX_RING_CLAUSES; IN_UNIV] THEN
  REWRITE_TAC[CX_ADD; CX_MUL]);;

(* ------------------------------------------------------------------------- *)
(* arch_deriv_at k w d f g is the vector derivative at 0 of the function     *)
(* t |-> f(g * incl(d t)) when that exists; it commutes with a nonzero       *)
(* constant factor (also when the derivative does not exist).                *)
(* ------------------------------------------------------------------------- *)

let LTCL_ARCH_DERIV_AT_UNIQUE = prove
 (`!(k:A ring) (w:A->real) d f g D.
        ((\t. f(ring_matrix_mul (adele_ring k) g
                  (arch_gl_incl_at k w (d(drop t)))))
         has_vector_derivative D) (at (lift(&0)))
        ==> arch_deriv_at k w d f g = D`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[arch_deriv_at; LET_DEF; LET_END_DEF] THEN
  COND_CASES_TAC THENL
   [ASM_MESON_TAC[VECTOR_DERIVATIVE_AT];
    ASM_MESON_TAC[HAS_VECTOR_DERIVATIVE_IMP_DIFFERENTIABLE]]);;

let LTCL_ARCH_DERIV_AT_SCALAR = prove
 (`!(k:A ring) (w:A->real) d f f' g g' c.
        ~(c = Cx(&0)) /\
        (!t. f(ring_matrix_mul (adele_ring k) g'
                  (arch_gl_incl_at k w (d t))) =
             c * f'(ring_matrix_mul (adele_ring k) g
                      (arch_gl_incl_at k w (d t))))
        ==> arch_deriv_at k w d f g' = c * arch_deriv_at k w d f' g`,
  REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[arch_deriv_at; LET_DEF; LET_END_DEF] THEN
  MP_TAC(ISPECL
   [`\t:real^1. (f':((((A->complex)->complex)#
                ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
               ->complex)
       (ring_matrix_mul (adele_ring k) g
         (arch_gl_incl_at k (w:A->real) (d(drop t))))`;
    `c:complex`; `lift(&0)`] LTCL_DIFFERENTIABLE_COMPLEX_LMUL_EQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  COND_CASES_TAC THEN REWRITE_TAC[COMPLEX_MUL_RZERO] THEN
  FIRST_ASSUM(MP_TAC o SPEC `c:complex` o
    MATCH_MP LTCL_VECTOR_DERIVATIVE_COMPLEX_LMUL) THEN
  REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* If a function f on GL2 of the adeles has the scalar law f(g * incl(t      *)
(* I)) = t f(g) (t > 0, g in G) then so has its derivative along any         *)
(* curve of real matrices of nonzero determinant (t I is central); the       *)
(* case of the curve diag(e^s,e^-s) of H.                                    *)
(* ------------------------------------------------------------------------- *)

let LTCL_ARCH_DERIV_AT_SCALAR_LAW = prove
 (`!(k:A ring) (w:A->real) f p1 p2 p3 p4.
        w IN real_infinite_places k /\
        (!s:real. ~(p1 s * p4 s - p2 s * p3 s = &0)) /\
        (!t g. &0 < t /\
               g IN group_carrier(general_linear_group(adele_ring k))
               ==> f(ring_matrix_mul (adele_ring k) g
                        (arch_gl_incl_at k w
                          (ring_mat2 (Cx t) (Cx(&0)) (Cx(&0)) (Cx t)))) =
                   Cx t * f g)
        ==> !t g. &0 < t /\
                  g IN group_carrier(general_linear_group(adele_ring k))
                  ==> arch_deriv_at k w
                        (\s. ring_mat2 (Cx(p1 s)) (Cx(p2 s))
                                       (Cx(p3 s)) (Cx(p4 s))) f
                        (ring_matrix_mul (adele_ring k) g
                          (arch_gl_incl_at k w
                            (ring_mat2 (Cx t) (Cx(&0)) (Cx(&0)) (Cx t)))) =
                      Cx t *
                      arch_deriv_at k w
                        (\s. ring_mat2 (Cx(p1 s)) (Cx(p2 s))
                                       (Cx(p3 s)) (Cx(p4 s))) f g`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC LTCL_ARCH_DERIV_AT_SCALAR THEN
  ASM_SIMP_TAC[CX_INJ; REAL_LT_IMP_NZ] THEN X_GEN_TAC `s:real` THEN
  ASM_SIMP_TAC[LTCL_ARCH_GL_INCL_MAT2_MUL] THEN
  FIRST_X_ASSUM(fun th ->
    W(MP_TAC o PART_MATCH (rand o rand) th o rand o snd)) THEN
  ASM_SIMP_TAC[LTCL_ARCH_GL_MUL_INCL_MAT2_IN_GL] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[LTCL_ARCH_GL_INCL_MAT2_MUL] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[RING_MAT2_EQ; CX_INJ] THEN REAL_ARITH_TAC);;

let LTCL_ARCH_DERIV_H_SCALAR_LAW = prove
 (`!(k:A ring) (w:A->real) f.
        w IN real_infinite_places k /\
        (!t g. &0 < t /\
               g IN group_carrier(general_linear_group(adele_ring k))
               ==> f(ring_matrix_mul (adele_ring k) g
                        (arch_gl_incl_at k w
                          (ring_mat2 (Cx t) (Cx(&0)) (Cx(&0)) (Cx t)))) =
                   Cx t * f g)
        ==> !t g. &0 < t /\
                  g IN group_carrier(general_linear_group(adele_ring k))
                  ==> arch_deriv_at k w
                        (\s. ring_mat2 (Cx(exp s)) (Cx(&0))
                                       (Cx(&0)) (Cx(exp(--s)))) f
                        (ring_matrix_mul (adele_ring k) g
                          (arch_gl_incl_at k w
                            (ring_mat2 (Cx t) (Cx(&0)) (Cx(&0)) (Cx t)))) =
                      Cx t *
                      arch_deriv_at k w
                        (\s. ring_mat2 (Cx(exp s)) (Cx(&0))
                                       (Cx(&0)) (Cx(exp(--s)))) f g`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `w:A->real`;
    `f:((((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
         ->complex`;
    `exp`; `\s:real. (&0:real)`; `\s:real. (&0:real)`; `\s:real. exp(--s)`]
   LTCL_ARCH_DERIV_AT_SCALAR_LAW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[GSYM REAL_EXP_ADD; REAL_ADD_RINV; REAL_EXP_0] THEN
  REAL_ARITH_TAC);;

(* ========================================================================= *)
(* (a) E f - F f = i n f for a smooth f of weight n                          *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The weight n character on the rotation by t is exp(i n t), so a           *)
(* function of weight n is multiplied by exp(i n t) under right              *)
(* translation by the rotation at w.                                         *)
(* ------------------------------------------------------------------------- *)

let LTCL_ARCH_WEIGHT_CHAR_REAL_ROT = prove
 (`!n t. arch_weight_char_real n
           (ring_mat2 (Cx(cos t)) (Cx(sin t)) (Cx(--(sin t))) (Cx(cos t))) =
         cexp(Cx(real_of_int n) * ii * Cx t)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[arch_weight_char_real; LET_DEF; LET_END_DEF;
              RING_MAT2_COMPONENT; RE_CX] THEN
  REWRITE_TAC[GSYM complex_zpow; GSYM LTCL_CEXP_II_CX;
              LTCL_COMPLEX_ZPOW_CEXP]);;

let LTCL_ARCH_WEIGHT_ROT = prove
 (`!(k:A ring) (w:A->real) f (n:int) g t.
        has_arch_character_at0 k w (arch_weight_char_real n) f /\
        g IN group_carrier(general_linear_group(adele_ring k))
        ==> f(ring_matrix_mul (adele_ring k) g
               (arch_gl_incl_at k w
                 (ring_mat2 (Cx(cos t)) (Cx(sin t))
                            (Cx(--(sin t))) (Cx(cos t))))) =
            cexp(Cx(real_of_int n) * ii * Cx t) * f g`,
  REWRITE_TAC[has_arch_character_at0] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM LTCL_ARCH_WEIGHT_CHAR_REAL_ROT] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  SIMP_TAC[REAL_MAT2_ENTRIES; REAL_CX] THEN CONJ_TAC THENL
   [MP_TAC(SPECL [`cos t`; `--(sin t)`] ROT_ROW_ISOMETRY) THEN
    REWRITE_TAC[CX_NEG; COMPLEX_NEG_NEG] THEN DISCH_THEN MATCH_MP_TAC THEN
    MP_TAC(SPEC `t:real` SIN_CIRCLE) THEN CONV_TAC REAL_RING;
    SIMP_TAC[RING_MATRIX_DET_MAT2; COMPLEX_RING_CLAUSES; IN_UNIV] THEN
    REWRITE_TAC[ring_sub; COMPLEX_RING_CLAUSES] THEN
    REWRITE_TAC[GSYM CX_MUL; GSYM CX_NEG; GSYM CX_ADD; CX_INJ] THEN
    MP_TAC(SPEC `t:real` SIN_CIRCLE) THEN CONV_TAC REAL_RING]);;

(* ------------------------------------------------------------------------- *)
(* For f smooth at w and g in G the function u(x) = f(g * incl(x)) of the    *)
(* four entries of a real matrix x is differentiable where det x is not      *)
(* 0; the derivative of f along a curve of real matrices through 1 is        *)
(* the Frechet derivative of u at 1 applied to the velocity.                 *)
(* ------------------------------------------------------------------------- *)

let LTCL_ARCH_SMOOTH_DIFFERENTIABLE = prove
 (`!(k:A ring) (w:A->real) f g (x:real^4).
        arch_smooth_at k w f /\
        g IN group_carrier(general_linear_group(adele_ring k)) /\
        ~(x$1 * x$4 - x$2 * x$3 = &0)
        ==> (\x:real^4. f(ring_matrix_mul (adele_ring k) g
                           (arch_gl_incl_at k w
                             (ring_mat2 (Cx(x$1)) (Cx(x$2))
                                        (Cx(x$3)) (Cx(x$4))))))
            differentiable (at x)`,
  REWRITE_TAC[arch_smooth_at] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC SMOOTH_ON_IMP_DIFFERENTIABLE_AT THEN
  EXISTS_TAC
   `{x:real^4 | ~(det(ring_mat2 (x$1) (x$2) (x$3) (x$4):real^2^2) = &0)}` THEN
  REWRITE_TAC[LTCL_OPEN_REAL_MAT2_DET_NZ] THEN CONJ_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[IN_ELIM_THM; DET_2; RING_MAT2_COMPONENT]]);;

let LTCL_ARCH_CURVE_DERIVATIVE_AT_ONE = prove
 (`!(k:A ring) (w:A->real)
    (f:((((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)->complex)
    g p1 p2 p3 p4 d1 d2 d3 d4.
        (\x:real^4. f(ring_matrix_mul (adele_ring k) g
                       (arch_gl_incl_at k w
                         (ring_mat2 (Cx(x$1)) (Cx(x$2))
                                    (Cx(x$3)) (Cx(x$4))))))
        differentiable (at (vector[&1;&0;&0;&1])) /\
        (p1 has_real_derivative d1) (atreal(&0)) /\
        (p2 has_real_derivative d2) (atreal(&0)) /\
        (p3 has_real_derivative d3) (atreal(&0)) /\
        (p4 has_real_derivative d4) (atreal(&0)) /\
        p1(&0) = &1 /\ p2(&0) = &0 /\ p3(&0) = &0 /\ p4(&0) = &1
        ==> ((\t. f(ring_matrix_mul (adele_ring k) g
                     (arch_gl_incl_at k w
                       (ring_mat2 (Cx(p1(drop t))) (Cx(p2(drop t)))
                                  (Cx(p3(drop t))) (Cx(p4(drop t)))))))
             has_vector_derivative
             frechet_derivative
              (\x:real^4. f(ring_matrix_mul (adele_ring k) g
                             (arch_gl_incl_at k w
                               (ring_mat2 (Cx(x$1)) (Cx(x$2))
                                          (Cx(x$3)) (Cx(x$4))))))
              (at (vector[&1;&0;&0;&1])) (vector[d1;d2;d3;d4]))
            (at (lift(&0)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\x:real^4.
       (f:((((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
          ->complex)
       (ring_matrix_mul (adele_ring k) g
         (arch_gl_incl_at k (w:A->real)
           (ring_mat2 (Cx(x$1)) (Cx(x$2)) (Cx(x$3)) (Cx(x$4)))))`;
    `frechet_derivative
      (\x:real^4.
       (f:((((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
          ->complex)
       (ring_matrix_mul (adele_ring k) g
         (arch_gl_incl_at k (w:A->real)
           (ring_mat2 (Cx(x$1)) (Cx(x$2)) (Cx(x$3)) (Cx(x$4))))))
      (at (vector[&1;&0;&0;&1]))`;
    `\s:real^1. vector[(p1:real->real)(drop s); p2(drop s);
                       p3(drop s); p4(drop s)]:real^4`;
    `vector[d1;d2;d3;d4]:real^4`; `lift(&0)`]
   HAS_VECTOR_DERIVATIVE_DIFF_CHAIN_AT) THEN
  ASM_REWRITE_TAC[o_DEF; VECTOR_4; LIFT_DROP] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[LTCL_HAS_VECTOR_DERIVATIVE_VECTOR_4;
               GSYM FRECHET_DERIVATIVE_WORKS]);;

(* ------------------------------------------------------------------------- *)
(* Step (a).                                                                 *)
(* ------------------------------------------------------------------------- *)

let LTCL_ARCH_DERIV_E_SUB_F = prove
 (`!(k:A ring) (w:A->real) f (n:int) g.
        arch_smooth_at k w f /\
        has_arch_character_at0 k w (arch_weight_char_real n) f /\
        g IN group_carrier(general_linear_group(adele_ring k))
        ==> arch_deriv_at k w
              (\t. ring_mat2 (Cx(&1)) (Cx t) (Cx(&0)) (Cx(&1))) f g -
            arch_deriv_at k w
              (\t. ring_mat2 (Cx(&1)) (Cx(&0)) (Cx t) (Cx(&1))) f g =
            ii * Cx(real_of_int n) * f g`,
  let lemma = prove
   (`((\s:real. &1) has_real_derivative &0) (atreal(&0)) /\
     ((\s:real. &0) has_real_derivative &0) (atreal(&0)) /\
     ((\s:real. s) has_real_derivative &1) (atreal(&0)) /\
     (cos has_real_derivative &0) (atreal(&0)) /\
     (sin has_real_derivative &1) (atreal(&0)) /\
     ((\s. --(sin s)) has_real_derivative --(&1)) (atreal(&0))`,
    REWRITE_TAC[HAS_REAL_DERIVATIVE_CONST; HAS_REAL_DERIVATIVE_ID] THEN
    MP_TAC(SPEC `&0:real` HAS_REAL_DERIVATIVE_COS) THEN
    MP_TAC(SPEC `&0:real` HAS_REAL_DERIVATIVE_SIN) THEN
    REWRITE_TAC[SIN_0; COS_0; REAL_NEG_0] THEN
    REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    REAL_DIFF_TAC THEN REWRITE_TAC[COS_0] THEN REAL_ARITH_TAC) in
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `w:A->real`;
    `f:((((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
       ->complex`;
    `g:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`;
    `vector[&1;&0;&0;&1]:real^4`] LTCL_ARCH_SMOOTH_DIFFERENTIABLE) THEN
  ASM_REWRITE_TAC[VECTOR_4] THEN
  ANTS_TAC THENL [REAL_ARITH_TAC; DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `w:A->real`;
    `f:((((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
       ->complex`;
    `g:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`]
   LTCL_ARCH_CURVE_DERIVATIVE_AT_ONE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th ->
    MP_TAC(ISPECL
     [`\s:real. (&1:real)`; `\s:real. s`; `\s:real. (&0:real)`;
      `\s:real. (&1:real)`; `&0:real`; `&1:real`; `&0:real`; `&0:real`]
     th) THEN
    MP_TAC(ISPECL
     [`\s:real. (&1:real)`; `\s:real. (&0:real)`; `\s:real. s`;
      `\s:real. (&1:real)`; `&0:real`; `&0:real`; `&1:real`; `&0:real`]
     th) THEN
    MP_TAC(ISPECL [`cos`; `sin`; `\s:real. --(sin s)`; `cos`;
                   `&0:real`; `&1:real`; `--(&1):real`; `&0:real`] th)) THEN
  REWRITE_TAC[lemma; SIN_0; COS_0; REAL_NEG_0] THEN
  FIRST_ASSUM(fun th1 -> FIRST_ASSUM(fun th2 ->
    REWRITE_TAC[MATCH_MP LTCL_ARCH_WEIGHT_ROT (CONJ th1 th2)])) THEN
  DISCH_TAC THEN
  DISCH_THEN(fun th ->
    REWRITE_TAC[MATCH_MP LTCL_ARCH_DERIV_AT_UNIQUE th]) THEN
  DISCH_THEN(fun th ->
    REWRITE_TAC[MATCH_MP LTCL_ARCH_DERIV_AT_UNIQUE th]) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP LINEAR_FRECHET_DERIVATIVE) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[GSYM(MATCH_MP LINEAR_SUB th)]) THEN
  SUBGOAL_THEN
   `vector[&0;&1;&0;&0] - vector[&0;&0;&1;&0]:real^4 =
    vector[&0;&1;--(&1);&0]`
  SUBST1_TAC THENL
   [REWRITE_TAC[CART_EQ; DIMINDEX_4; FORALL_4; VECTOR_SUB_COMPONENT;
                VECTOR_4] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC VECTOR_DERIVATIVE_UNIQUE_AT THEN
  FIRST_X_ASSUM(fun th ->
    EXISTS_TAC(lhand(rator(concl th))) THEN EXISTS_TAC `lift(&0)` THEN
    REWRITE_TAC[th]) THEN
  MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_REAL_COMPLEX THEN
  COMPLEX_DIFF_TAC THEN
  REWRITE_TAC[LIFT_DROP; COMPLEX_MUL_RZERO; CEXP_0] THEN
  CONV_TAC COMPLEX_RING);;

(* ========================================================================= *)
(* The section b(z) = [Im z, Re z; 0, 1]: (b) E and (c) H on the section     *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* g * incl(b(z)) is in G for Im z > 0; b(z) [1 t; 0 1] = b(z + y t) and     *)
(* b(z) diag(e^t,e^-t) = b(x + i y e^2t) (e^-t I).                           *)
(* ------------------------------------------------------------------------- *)

let LTCL_SECTION_IN_GL = prove
 (`!(k:A ring) (w:A->real) g z.
        w IN real_infinite_places k /\
        g IN group_carrier(general_linear_group(adele_ring k)) /\
        &0 < Im z
        ==> ring_matrix_mul (adele_ring k) g
              (arch_gl_incl_at k w
                ((lambda i j. Cx(iwasawa_section_gl z$i$j)):complex^2^2))
            IN group_carrier(general_linear_group(adele_ring k))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[IWASAWA_SECTION_CX_MAT2] THEN
  MATCH_MP_TAC LTCL_ARCH_GL_MUL_INCL_MAT2_IN_GL THEN
  ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC);;

let LTCL_SECTION_MUL_E = prove
 (`!(k:A ring) (w:A->real) g z t.
        w IN real_infinite_places k /\
        g IN group_carrier(general_linear_group(adele_ring k))
        ==> ring_matrix_mul (adele_ring k)
              (ring_matrix_mul (adele_ring k) g
                (arch_gl_incl_at k w
                  ((lambda i j. Cx(iwasawa_section_gl z$i$j)):complex^2^2)))
              (arch_gl_incl_at k w
                (ring_mat2 (Cx(&1)) (Cx t) (Cx(&0)) (Cx(&1)))) =
            ring_matrix_mul (adele_ring k) g
              (arch_gl_incl_at k w
                ((lambda i j. Cx(iwasawa_section_gl
                                  (complex(Re z + Im z * t,Im z))$i$j))
                 :complex^2^2))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[IWASAWA_SECTION_CX_MAT2] THEN
  ASM_SIMP_TAC[LTCL_ARCH_GL_INCL_MAT2_MUL] THEN REWRITE_TAC[RE; IM] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[RING_MAT2_EQ; CX_INJ] THEN REAL_ARITH_TAC);;

let LTCL_SECTION_MUL_H = prove
 (`!(k:A ring) (w:A->real) g z t.
        w IN real_infinite_places k /\
        g IN group_carrier(general_linear_group(adele_ring k))
        ==> ring_matrix_mul (adele_ring k)
              (ring_matrix_mul (adele_ring k) g
                (arch_gl_incl_at k w
                  ((lambda i j. Cx(iwasawa_section_gl z$i$j)):complex^2^2)))
              (arch_gl_incl_at k w
                (ring_mat2 (Cx(exp t)) (Cx(&0)) (Cx(&0)) (Cx(exp(--t))))) =
            ring_matrix_mul (adele_ring k)
              (ring_matrix_mul (adele_ring k) g
                (arch_gl_incl_at k w
                  ((lambda i j. Cx(iwasawa_section_gl
                                    (complex(Re z,Im z * exp(&2 * t)))$i$j))
                   :complex^2^2)))
              (arch_gl_incl_at k w
                (ring_mat2 (Cx(exp(--t))) (Cx(&0)) (Cx(&0))
                           (Cx(exp(--t)))))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[IWASAWA_SECTION_CX_MAT2] THEN
  ASM_SIMP_TAC[LTCL_ARCH_GL_INCL_MAT2_MUL] THEN REWRITE_TAC[RE; IM] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[RING_MAT2_EQ; CX_INJ] THEN
  SUBGOAL_THEN `exp(&2 * t) * exp(--t) = exp t` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM REAL_EXP_ADD] THEN AP_TERM_TAC THEN REAL_ARITH_TAC;
    ASM_REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The chain rule for the section function z |-> f(g * incl(b(z))) of any    *)
(* function f along a curve c in the plane.                                  *)
(* ------------------------------------------------------------------------- *)

let LTCL_SECTION_CURVE_DERIVATIVE = prove
 (`!(k:A ring) (w:A->real)
    (f:((((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)->complex)
    g (c:real^1->complex) c' D.
        (\z. f(ring_matrix_mul (adele_ring k) g
                  (arch_gl_incl_at k w
                    ((lambda i j. Cx(iwasawa_section_gl z$i$j))
                     :complex^2^2))))
        differentiable (at (c(lift(&0)))) /\
        (c has_vector_derivative c') (at (lift(&0))) /\
        frechet_derivative
         (\z. f(ring_matrix_mul (adele_ring k) g
                   (arch_gl_incl_at k w
                     ((lambda i j. Cx(iwasawa_section_gl z$i$j))
                      :complex^2^2))))
         (at (c(lift(&0)))) c' = D
        ==> ((\t. f(ring_matrix_mul (adele_ring k) g
                       (arch_gl_incl_at k w
                         ((lambda i j. Cx(iwasawa_section_gl (c t)$i$j))
                          :complex^2^2))))
             has_vector_derivative D) (at (lift(&0)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (ASSUME_TAC o
    GEN_REWRITE_RULE I [FRECHET_DERIVATIVE_WORKS])
    (CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM))) THEN
  FIRST_X_ASSUM(fun th1 -> FIRST_X_ASSUM(fun th2 ->
    MP_TAC(MATCH_MP HAS_VECTOR_DERIVATIVE_DIFF_CHAIN_AT (CONJ th1 th2)))) THEN
  REWRITE_TAC[o_DEF]);;

(* ------------------------------------------------------------------------- *)
(* Step (b): E f = y f_x on the section, for any function f whose section    *)
(* function is differentiable at z (f_x is the derivative of the section     *)
(* function in the direction 1; no smoothness or weight is assumed).         *)
(* ------------------------------------------------------------------------- *)

let LTCL_ARCH_DERIV_E_SECTION = prove
 (`!(k:A ring) (w:A->real) f g z.
        w IN real_infinite_places k /\
        g IN group_carrier(general_linear_group(adele_ring k)) /\
        (\z. f(ring_matrix_mul (adele_ring k) g
                  (arch_gl_incl_at k w
                    ((lambda i j. Cx(iwasawa_section_gl z$i$j))
                     :complex^2^2))))
        differentiable (at z)
        ==> arch_deriv_at k w
              (\t. ring_mat2 (Cx(&1)) (Cx t) (Cx(&0)) (Cx(&1))) f
              (ring_matrix_mul (adele_ring k) g
                (arch_gl_incl_at k w
                  ((lambda i j. Cx(iwasawa_section_gl z$i$j))
                   :complex^2^2))) =
            Cx(Im z) *
            frechet_derivative
             (\z. f(ring_matrix_mul (adele_ring k) g
                       (arch_gl_incl_at k w
                         ((lambda i j. Cx(iwasawa_section_gl z$i$j))
                          :complex^2^2))))
             (at z) (Cx(&1))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC LTCL_ARCH_DERIV_AT_UNIQUE THEN
  ASM_SIMP_TAC[LTCL_SECTION_MUL_E] THEN
  MATCH_MP_TAC LTCL_SECTION_CURVE_DERIVATIVE THEN
  EXISTS_TAC `complex(Im(z:complex),&0)` THEN
  REWRITE_TAC[LIFT_DROP; REAL_MUL_RZERO; REAL_ADD_RID; COMPLEX] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`\s:real. Re(z:complex) + Im z * s`; `\s:real. Im(z:complex)`;
      `Im(z:complex)`; `&0:real`; `&0:real`]
     LTCL_HAS_VECTOR_DERIVATIVE_COMPLEX) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[HAS_REAL_DERIVATIVE_CONST] THEN
    REAL_DIFF_TAC THEN REAL_ARITH_TAC;
    FIRST_ASSUM(MP_TAC o MATCH_MP LINEAR_FRECHET_DERIVATIVE) THEN
    DISCH_THEN(MP_TAC o SPECL [`Im(z:complex)`; `Cx(&1)`] o
      MATCH_MP LINEAR_CMUL) THEN
    REWRITE_TAC[COMPLEX_CMUL; COMPLEX_MUL_RID; GSYM CX_DEF]]);;

(* ------------------------------------------------------------------------- *)
(* Step (c): H f = 2 y f_y - f on the section, for any function f with       *)
(* the scalar law whose section function is differentiable at z.             *)
(* ------------------------------------------------------------------------- *)

let LTCL_ARCH_DERIV_H_SECTION = prove
 (`!(k:A ring) (w:A->real) f g z.
        w IN real_infinite_places k /\
        g IN group_carrier(general_linear_group(adele_ring k)) /\
        &0 < Im z /\
        (!t g. &0 < t /\
               g IN group_carrier(general_linear_group(adele_ring k))
               ==> f(ring_matrix_mul (adele_ring k) g
                        (arch_gl_incl_at k w
                          (ring_mat2 (Cx t) (Cx(&0)) (Cx(&0)) (Cx t)))) =
                   Cx t * f g) /\
        (\z. f(ring_matrix_mul (adele_ring k) g
                  (arch_gl_incl_at k w
                    ((lambda i j. Cx(iwasawa_section_gl z$i$j))
                     :complex^2^2))))
        differentiable (at z)
        ==> arch_deriv_at k w
              (\t. ring_mat2 (Cx(exp t)) (Cx(&0)) (Cx(&0)) (Cx(exp(--t))))
              f
              (ring_matrix_mul (adele_ring k) g
                (arch_gl_incl_at k w
                  ((lambda i j. Cx(iwasawa_section_gl z$i$j))
                   :complex^2^2))) =
            Cx(&2 * Im z) *
            frechet_derivative
             (\z. f(ring_matrix_mul (adele_ring k) g
                       (arch_gl_incl_at k w
                         ((lambda i j. Cx(iwasawa_section_gl z$i$j))
                          :complex^2^2))))
             (at z) ii -
            f(ring_matrix_mul (adele_ring k) g
                 (arch_gl_incl_at k w
                   ((lambda i j. Cx(iwasawa_section_gl z$i$j))
                    :complex^2^2)))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC LTCL_ARCH_DERIV_AT_UNIQUE THEN
  ASM_SIMP_TAC[LTCL_SECTION_MUL_H] THEN
  SUBGOAL_THEN
   `!t. (f:((((A->complex)->complex)#
             ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
           ->complex)
          (ring_matrix_mul (adele_ring k)
             (ring_matrix_mul (adele_ring k) g
               (arch_gl_incl_at k (w:A->real)
                 ((lambda i j. Cx(iwasawa_section_gl
                                   (complex(Re z,Im z * exp(&2 * t)))$i$j))
                  :complex^2^2)))
             (arch_gl_incl_at k w
               (ring_mat2 (Cx(exp(--t))) (Cx(&0)) (Cx(&0))
                          (Cx(exp(--t)))))) =
        Cx(exp(--t)) *
        f(ring_matrix_mul (adele_ring k) g
             (arch_gl_incl_at k w
               ((lambda i j. Cx(iwasawa_section_gl
                                 (complex(Re z,Im z * exp(&2 * t)))$i$j))
                :complex^2^2)))`
   (fun th -> REWRITE_TAC[th])
  THENL
   [GEN_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC[REAL_EXP_POS_LT] THEN MATCH_MP_TAC LTCL_SECTION_IN_GL THEN
    ASM_SIMP_TAC[IM; REAL_LT_MUL; REAL_EXP_POS_LT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((\t. (f:((((A->complex)->complex)#
               ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
             ->complex)
            (ring_matrix_mul (adele_ring k) g
               (arch_gl_incl_at k (w:A->real)
                 ((lambda i j. Cx(iwasawa_section_gl
                              (complex(Re z,Im z * exp(&2 * drop t)))$i$j))
                  :complex^2^2))))
     has_vector_derivative
     Cx(&2 * Im z) *
     frechet_derivative
      (\z. f(ring_matrix_mul (adele_ring k) g
                (arch_gl_incl_at k w
                  ((lambda i j. Cx(iwasawa_section_gl z$i$j))
                   :complex^2^2))))
      (at z) ii) (at (lift(&0)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC LTCL_SECTION_CURVE_DERIVATIVE THEN
    EXISTS_TAC `complex(&0,&2 * Im(z:complex))` THEN
    REWRITE_TAC[LIFT_DROP; REAL_MUL_RZERO; REAL_EXP_0; REAL_MUL_RID;
                COMPLEX] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`\s:real. Re(z:complex)`; `\s:real. Im(z:complex) * exp(&2 * s)`;
        `&0:real`; `&2 * Im(z:complex)`; `&0:real`]
       LTCL_HAS_VECTOR_DERIVATIVE_COMPLEX) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      REWRITE_TAC[HAS_REAL_DERIVATIVE_CONST] THEN
      REAL_DIFF_TAC THEN REWRITE_TAC[REAL_MUL_RZERO; REAL_EXP_0] THEN
      REAL_ARITH_TAC;
      FIRST_ASSUM(MP_TAC o MATCH_MP LINEAR_FRECHET_DERIVATIVE) THEN
      DISCH_THEN(MP_TAC o SPECL [`&2 * Im(z:complex)`; `ii`] o
        MATCH_MP LINEAR_CMUL) THEN
      REWRITE_TAC[COMPLEX_CMUL] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      AP_TERM_TAC THEN
      REWRITE_TAC[COMPLEX_EQ; RE; IM; RE_MUL_CX; IM_MUL_CX; RE_II; IM_II] THEN
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((\t:real^1. Cx(exp(--drop t))) has_vector_derivative Cx(--(&1)))
    (at (lift(&0)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`\s:real. exp(--s)`; `--(&1):real`; `&0:real`]
      LTCL_HAS_VECTOR_DERIVATIVE_CX) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    REAL_DIFF_TAC THEN REWRITE_TAC[REAL_NEG_0; REAL_EXP_0] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(fun th1 -> FIRST_X_ASSUM(fun th2 ->
    MP_TAC(MATCH_MP HAS_VECTOR_DERIVATIVE_BILINEAR_AT
      (CONJ th1 (CONJ th2 BILINEAR_COMPLEX_MUL))))) THEN
  REWRITE_TAC[LIFT_DROP; REAL_NEG_0; REAL_EXP_0; REAL_MUL_RZERO;
              REAL_MUL_RID; COMPLEX; COMPLEX_MUL_LID] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[CX_NEG] THEN CONV_TAC COMPLEX_RING);;

(* ========================================================================= *)
(* T1: the section function of a smooth f is twice continuously              *)
(* differentiable; (d) the Casimir operator on the section; T2               *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* T1. The section function is u composed with the affine map z |->          *)
(* (Im z, Re z, 0, 1) into the open set det <> 0 of real^4.                  *)
(* ------------------------------------------------------------------------- *)

let LTCL_ARCH_SMOOTH_SECTION_C2 = prove
 (`!(k:A ring) (w:A->real) f g.
        arch_smooth_at k w f /\
        g IN group_carrier(general_linear_group(adele_ring k))
        ==> continuously_differentiable 2 upper_halfplane
              (\z. f(ring_matrix_mul (adele_ring k) g
                      (arch_gl_incl_at k w
                        ((lambda i j. Cx(iwasawa_section_gl z$i$j))
                         :complex^2^2))))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[arch_smooth_at; IWASAWA_SECTION_CX_MAT2] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
  DISCH_THEN(fun th -> FIRST_ASSUM(ASSUME_TAC o MATCH_MP th)) THEN
  MP_TAC(ISPECL
   [`2`;
    `\x:real^4.
       (f:((((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
          ->complex)
       (ring_matrix_mul (adele_ring k) g
         (arch_gl_incl_at k (w:A->real)
           (ring_mat2 (Cx(x$1)) (Cx(x$2)) (Cx(x$3)) (Cx(x$4)))))`;
    `\z:complex. vector[Im z; Re z; &0; &0]:real^4`;
    `vector[&0;&0;&0;&1]:real^4`;
    `{x:real^4 | ~(det(ring_mat2 (x$1) (x$2) (x$3) (x$4):real^2^2) = &0)}`;
    `upper_halfplane`]
   CONTINUOUSLY_DIFFERENTIABLE_COMPOSE_AFFINE) THEN
  REWRITE_TAC[VECTOR_ADD_COMPONENT; VECTOR_4; REAL_ADD_LID; REAL_ADD_RID] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[OPEN_UPPER_HALFPLANE] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[linear; CART_EQ; DIMINDEX_4; FORALL_4; VECTOR_ADD_COMPONENT;
                VECTOR_MUL_COMPONENT; VECTOR_4; IM_ADD; RE_ADD; IM_CMUL;
                RE_CMUL] THEN
    REAL_ARITH_TAC;
    MATCH_MP_TAC LTCL_SMOOTH_ON_IMP_C2 THEN
    ASM_REWRITE_TAC[LTCL_OPEN_REAL_MAT2_DET_NZ];
    REWRITE_TAC[IN_UPPER_HALFPLANE; IN_ELIM_THM; DET_2; RING_MAT2_COMPONENT;
                VECTOR_ADD_COMPONENT; VECTOR_4] THEN
    REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Step (d): the Casimir operator of a smooth f of weight n with the         *)
(* scalar law, at the points g * incl(b(z)), in terms of the section         *)
(* function v:  -y^2 (v_xx + v_yy) + y v_y + i n y v_x - (3/4) v.            *)
(* ------------------------------------------------------------------------- *)

let LTCL_ARCH_CASIMIR_REAL_SECTION = prove
 (`!(k:A ring) (w:A->real) f (n:int) g z.
        w IN real_infinite_places k /\
        arch_smooth_at k w f /\
        has_arch_character_at0 k w (arch_weight_char_real n) f /\
        (!t g. &0 < t /\
               g IN group_carrier(general_linear_group(adele_ring k))
               ==> f(ring_matrix_mul (adele_ring k) g
                      (arch_gl_incl_at k w
                        (ring_mat2 (Cx t) (Cx(&0)) (Cx(&0)) (Cx t)))) =
                   Cx t * f g) /\
        g IN group_carrier(general_linear_group(adele_ring k)) /\
        &0 < Im z
        ==> arch_casimir_real k w f
              (ring_matrix_mul (adele_ring k) g
                (arch_gl_incl_at k w
                  ((lambda i j. Cx(iwasawa_section_gl z$i$j))
                   :complex^2^2))) =
            --(Cx(Im z pow 2)) *
            (frechet_derivative
              (\y. frechet_derivative
                    (\z. f(ring_matrix_mul (adele_ring k) g
                            (arch_gl_incl_at k w
                              ((lambda i j. Cx(iwasawa_section_gl z$i$j))
                               :complex^2^2))))
                    (at y) (Cx(&1)))
              (at z) (Cx(&1)) +
             frechet_derivative
              (\y. frechet_derivative
                    (\z. f(ring_matrix_mul (adele_ring k) g
                            (arch_gl_incl_at k w
                              ((lambda i j. Cx(iwasawa_section_gl z$i$j))
                               :complex^2^2))))
                    (at y) ii)
              (at z) ii) +
            Cx(Im z) *
            frechet_derivative
             (\z. f(ring_matrix_mul (adele_ring k) g
                     (arch_gl_incl_at k w
                       ((lambda i j. Cx(iwasawa_section_gl z$i$j))
                        :complex^2^2))))
             (at z) ii +
            ii * Cx(real_of_int n) * Cx(Im z) *
            frechet_derivative
             (\z. f(ring_matrix_mul (adele_ring k) g
                     (arch_gl_incl_at k w
                       ((lambda i j. Cx(iwasawa_section_gl z$i$j))
                        :complex^2^2))))
             (at z) (Cx(&1)) -
            Cx(&3 / &4) *
            f(ring_matrix_mul (adele_ring k) g
               (arch_gl_incl_at k w
                 ((lambda i j. Cx(iwasawa_section_gl z$i$j))
                  :complex^2^2)))`,
  let lemma = prove
   (`!(q:complex->complex) q' (v:complex->complex) v' c d z.
        (q has_derivative q') (at z) /\ (v has_derivative v') (at z)
        ==> ((\y. Cx(c * Im y) * q y - d * v y) has_derivative
             (\h. (Cx(c * Im z) * q' h + Cx(c * Im h) * q z) - d * v' h))
            (at z)`,
    REPEAT STRIP_TAC THEN MATCH_MP_TAC HAS_DERIVATIVE_SUB THEN CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`( * ):complex->complex->complex`;
        `\y:complex. Cx(c * Im y)`; `q:complex->complex`;
        `\h:complex. Cx(c * Im h)`; `q':complex->complex`; `z:complex`]
       HAS_DERIVATIVE_BILINEAR_AT) THEN
      ASM_REWRITE_TAC[BILINEAR_COMPLEX_MUL] THEN
      DISCH_THEN MATCH_MP_TAC THEN
      MATCH_MP_TAC HAS_DERIVATIVE_LINEAR THEN
      REWRITE_TAC[linear; IM_ADD; IM_CMUL; COMPLEX_CMUL; GSYM CX_ADD;
                  GSYM CX_MUL; CX_INJ] THEN
      REAL_ARITH_TAC;
      MP_TAC(ISPECL
       [`( * ):complex->complex->complex`;
        `\y:complex. (d:complex)`; `v:complex->complex`;
        `\h:complex. (vec 0:complex)`; `v':complex->complex`;
        `z:complex`]
       HAS_DERIVATIVE_BILINEAR_AT) THEN
      ASM_REWRITE_TAC[BILINEAR_COMPLEX_MUL; HAS_DERIVATIVE_CONST;
                      COMPLEX_VEC_0; COMPLEX_MUL_LZERO; COMPLEX_ADD_RID] THEN
      DISCH_THEN ACCEPT_TAC]) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "WR") (CONJUNCTS_THEN2
   (LABEL_TAC "SM") (CONJUNCTS_THEN2 (LABEL_TAC "WT") (CONJUNCTS_THEN2
   (LABEL_TAC "SC") (CONJUNCTS_THEN2 (LABEL_TAC "GG")
   (LABEL_TAC "ZP")))))) THEN
  REWRITE_TAC[arch_casimir_real; LET_DEF; LET_END_DEF] THEN
  USE_THEN "WR" (fun th1 -> USE_THEN "SC" (fun th2 ->
    LABEL_TAC "HSC"
     (MATCH_MP LTCL_ARCH_DERIV_H_SCALAR_LAW (CONJ th1 th2)))) THEN
  USE_THEN "SM" (fun th1 -> USE_THEN "GG" (fun th2 ->
    MP_TAC(MATCH_MP LTCL_ARCH_SMOOTH_SECTION_C2 (CONJ th1 th2)))) THEN
  ABBREV_TAC
   `v = \z:complex.
       (f:((((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
          ->complex)
       (ring_matrix_mul (adele_ring k) g
         (arch_gl_incl_at k (w:A->real)
           ((lambda i j. Cx(iwasawa_section_gl z$i$j)):complex^2^2)))` THEN
  REWRITE_TAC[CONTINUOUSLY_DIFFERENTIABLE_2; IN_UPPER_HALFPLANE] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC))) THEN
  SUBGOAL_THEN `open {z:complex | &0 < Im z}` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM real_gt; OPEN_HALFSPACE_IM_GT]; ALL_TAC] THEN
  (* E f and H f on the section *)
  SUBGOAL_THEN
   `!y. &0 < Im y
        ==> arch_deriv_at k (w:A->real)
              (\t. ring_mat2 (Cx(&1)) (Cx t) (Cx(&0)) (Cx(&1))) f
              (ring_matrix_mul (adele_ring k) g
                (arch_gl_incl_at k w
                  ((lambda i j. Cx(iwasawa_section_gl y$i$j))
                   :complex^2^2))) =
            Cx(Im y) * frechet_derivative (v:complex->complex) (at y) (Cx(&1))`
  (LABEL_TAC "E1") THENL
   [X_GEN_TAC `y:complex` THEN DISCH_TAC THEN EXPAND_TAC "v" THEN
    MATCH_MP_TAC LTCL_ARCH_DERIV_E_SECTION THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. &0 < Im y
        ==> arch_deriv_at k (w:A->real)
              (\t. ring_mat2 (Cx(exp t)) (Cx(&0)) (Cx(&0)) (Cx(exp(--t)))) f
              (ring_matrix_mul (adele_ring k) g
                (arch_gl_incl_at k w
                  ((lambda i j. Cx(iwasawa_section_gl y$i$j))
                   :complex^2^2))) =
            Cx(&2 * Im y) * frechet_derivative (v:complex->complex) (at y) ii -
            Cx(&1) * v y`
  (LABEL_TAC "H1") THENL
   [X_GEN_TAC `y:complex` THEN DISCH_TAC THEN
    REWRITE_TAC[COMPLEX_MUL_LID] THEN EXPAND_TAC "v" THEN
    MATCH_MP_TAC LTCL_ARCH_DERIV_H_SECTION THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. &0 < Im y
        ==> arch_deriv_at k (w:A->real)
              (\t. ring_mat2 (Cx(&1)) (Cx(&0)) (Cx t) (Cx(&1))) f
              (ring_matrix_mul (adele_ring k) g
                (arch_gl_incl_at k w
                  ((lambda i j. Cx(iwasawa_section_gl y$i$j))
                   :complex^2^2))) =
            Cx(&1 * Im y) *
            frechet_derivative (v:complex->complex) (at y) (Cx(&1)) -
            (ii * Cx(real_of_int n)) * v y`
  (LABEL_TAC "F1") THENL
   [X_GEN_TAC `y:complex` THEN DISCH_TAC THEN
    USE_THEN "E1" (MP_TAC o SPEC `y:complex`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[REAL_MUL_LID] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    EXPAND_TAC "v" THEN
    MATCH_MP_TAC(COMPLEX_RING
     `(e:complex) - x = i * n * u ==> x = e - (i * n) * u`) THEN
    MATCH_MP_TAC LTCL_ARCH_DERIV_E_SUB_F THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC LTCL_SECTION_IN_GL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the section functions of F f and H f are differentiable at z *)
  SUBGOAL_THEN
   `((\y. arch_deriv_at k (w:A->real)
           (\t. ring_mat2 (Cx(&1)) (Cx(&0)) (Cx t) (Cx(&1))) f
           (ring_matrix_mul (adele_ring k) g
             (arch_gl_incl_at k w
               ((lambda i j. Cx(iwasawa_section_gl y$i$j)):complex^2^2))))
     has_derivative
     (\h. (Cx(&1 * Im z) *
           frechet_derivative
            (\y. frechet_derivative (v:complex->complex) (at y) (Cx(&1)))
            (at z) h +
           Cx(&1 * Im h) * frechet_derivative v (at z) (Cx(&1))) -
          (ii * Cx(real_of_int n)) * frechet_derivative v (at z) h))
    (at z)`
  (LABEL_TAC "DF") THENL
   [MATCH_MP_TAC HAS_DERIVATIVE_TRANSFORM_WITHIN_OPEN THEN
    EXISTS_TAC
     `\y:complex.
        Cx(&1 * Im y) *
        frechet_derivative (v:complex->complex) (at y) (Cx(&1)) -
        (ii * Cx(real_of_int n)) * v y` THEN
    EXISTS_TAC `{z:complex | &0 < Im z}` THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
     [X_GEN_TAC `y:complex` THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN
      USE_THEN "F1" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      MP_TAC(ISPECL
       [`\y:complex. frechet_derivative (v:complex->complex) (at y) (Cx(&1))`;
        `frechet_derivative
          (\y:complex. frechet_derivative (v:complex->complex) (at y)
                                          (Cx(&1))) (at z)`;
        `v:complex->complex`;
        `frechet_derivative (v:complex->complex) (at z)`;
        `&1:real`; `ii * Cx(real_of_int n)`; `z:complex`] lemma) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_SIMP_TAC[GSYM FRECHET_DERIVATIVE_WORKS]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((\y. arch_deriv_at k (w:A->real)
           (\t. ring_mat2 (Cx(exp t)) (Cx(&0)) (Cx(&0)) (Cx(exp(--t)))) f
           (ring_matrix_mul (adele_ring k) g
             (arch_gl_incl_at k w
               ((lambda i j. Cx(iwasawa_section_gl y$i$j)):complex^2^2))))
     has_derivative
     (\h. (Cx(&2 * Im z) *
           frechet_derivative
            (\y. frechet_derivative (v:complex->complex) (at y) ii)
            (at z) h +
           Cx(&2 * Im h) * frechet_derivative v (at z) ii) -
          Cx(&1) * frechet_derivative v (at z) h))
    (at z)`
  (LABEL_TAC "DH") THENL
   [MATCH_MP_TAC HAS_DERIVATIVE_TRANSFORM_WITHIN_OPEN THEN
    EXISTS_TAC
     `\y:complex.
        Cx(&2 * Im y) * frechet_derivative (v:complex->complex) (at y) ii -
        Cx(&1) * v y` THEN
    EXISTS_TAC `{z:complex | &0 < Im z}` THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
     [X_GEN_TAC `y:complex` THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN
      USE_THEN "H1" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      MP_TAC(ISPECL
       [`\y:complex. frechet_derivative (v:complex->complex) (at y) ii`;
        `frechet_derivative
          (\y:complex. frechet_derivative (v:complex->complex) (at y) ii)
          (at z)`;
        `v:complex->complex`;
        `frechet_derivative (v:complex->complex) (at z)`;
        `&2:real`; `Cx(&1)`; `z:complex`] lemma) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_SIMP_TAC[GSYM FRECHET_DERIVATIVE_WORKS]];
    ALL_TAC] THEN
  (* E (F f) and H (H f) at the point *)
  SUBGOAL_THEN
   `arch_deriv_at k (w:A->real)
      (\t. ring_mat2 (Cx(&1)) (Cx t) (Cx(&0)) (Cx(&1)))
      (arch_deriv_at k w
        (\t. ring_mat2 (Cx(&1)) (Cx(&0)) (Cx t) (Cx(&1))) f)
      (ring_matrix_mul (adele_ring k) g
        (arch_gl_incl_at k w
          ((lambda i j. Cx(iwasawa_section_gl z$i$j)):complex^2^2))) =
    Cx(Im z) *
    ((Cx(&1 * Im z) *
      frechet_derivative
       (\y. frechet_derivative (v:complex->complex) (at y) (Cx(&1)))
       (at z) (Cx(&1)) +
      Cx(&1 * Im(Cx(&1))) * frechet_derivative v (at z) (Cx(&1))) -
     (ii * Cx(real_of_int n)) * frechet_derivative v (at z) (Cx(&1)))`
  SUBST1_TAC THENL
   [USE_THEN "DF" (fun th ->
      REWRITE_TAC[GSYM(REWRITE_RULE[]
       (AP_THM (MATCH_MP HAS_FRECHET_DERIVATIVE_UNIQUE_AT th) `Cx(&1)`))]) THEN
    MATCH_MP_TAC LTCL_ARCH_DERIV_E_SECTION THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "DF" (ACCEPT_TAC o MATCH_MP HAS_DERIVATIVE_IMP_DIFFERENTIABLE);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `arch_deriv_at k (w:A->real)
      (\t. ring_mat2 (Cx(exp t)) (Cx(&0)) (Cx(&0)) (Cx(exp(--t))))
      (arch_deriv_at k w
        (\t. ring_mat2 (Cx(exp t)) (Cx(&0)) (Cx(&0)) (Cx(exp(--t)))) f)
      (ring_matrix_mul (adele_ring k) g
        (arch_gl_incl_at k w
          ((lambda i j. Cx(iwasawa_section_gl z$i$j)):complex^2^2))) =
    Cx(&2 * Im z) *
    ((Cx(&2 * Im z) *
      frechet_derivative
       (\y. frechet_derivative (v:complex->complex) (at y) ii)
       (at z) ii +
      Cx(&2 * Im ii) * frechet_derivative v (at z) ii) -
     Cx(&1) * frechet_derivative v (at z) ii) -
    arch_deriv_at k w
      (\t. ring_mat2 (Cx(exp t)) (Cx(&0)) (Cx(&0)) (Cx(exp(--t)))) f
      (ring_matrix_mul (adele_ring k) g
        (arch_gl_incl_at k w
          ((lambda i j. Cx(iwasawa_section_gl z$i$j)):complex^2^2)))`
  SUBST1_TAC THENL
   [USE_THEN "DH" (fun th ->
      REWRITE_TAC[GSYM(REWRITE_RULE[]
       (AP_THM (MATCH_MP HAS_FRECHET_DERIVATIVE_UNIQUE_AT th) `ii`))]) THEN
    MATCH_MP_TAC LTCL_ARCH_DERIV_H_SECTION THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "DH" (ACCEPT_TAC o MATCH_MP HAS_DERIVATIVE_IMP_DIFFERENTIABLE);
    ALL_TAC] THEN
  USE_THEN "H1" (MP_TAC o SPEC `z:complex`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `(f:((((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
       ->complex)
    (ring_matrix_mul (adele_ring k) g
      (arch_gl_incl_at k (w:A->real)
        ((lambda i j. Cx(iwasawa_section_gl z$i$j)):complex^2^2))) =
    v z`
  SUBST1_TAC THENL [EXPAND_TAC "v" THEN REFL_TAC; ALL_TAC] THEN
  REWRITE_TAC[IM_CX; IM_II; REAL_MUL_LID; REAL_MUL_RID; REAL_MUL_RZERO;
              CX_MUL; CX_POW; CX_DIV] THEN
  ABBREV_TAC
   `vxx = frechet_derivative
           (\y. frechet_derivative (v:complex->complex) (at y) (Cx(&1)))
           (at z) (Cx(&1))` THEN
  ABBREV_TAC
   `vyy = frechet_derivative
           (\y. frechet_derivative (v:complex->complex) (at y) ii)
           (at z) ii` THEN
  CONV_TAC COMPLEX_FIELD);;

(* ========================================================================= *)
(* The Casimir operator is the hyperbolic Laplacian of weight n of the       *)
(* normalized section Phi = y^(-1/2) v                                       *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Phi(z) = Im(z)^(-1/2) f(g * incl(b(z))) is twice continuously             *)
(* differentiable on the upper half plane (f smooth at w).                   *)
(* ------------------------------------------------------------------------- *)

let LTCL_ARCH_SMOOTH_NORMALIZED_SECTION_C2 = prove
 (`!(k:A ring) (w:A->real) f g.
        arch_smooth_at k w f /\
        g IN group_carrier(general_linear_group(adele_ring k))
        ==> continuously_differentiable 2 upper_halfplane
              (\z. Cx(inv(sqrt(Im z))) *
                   f(ring_matrix_mul (adele_ring k) g
                      (arch_gl_incl_at k w
                        ((lambda i j. Cx(iwasawa_section_gl z$i$j))
                         :complex^2^2))))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP LTCL_ARCH_SMOOTH_SECTION_C2) THEN
  DISCH_THEN(MP_TAC o MATCH_MP LTCL_C2_INV_SQRT_IM_MUL) THEN
  REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The Casimir operator is the hyperbolic Laplacian of weight n: for a       *)
(* smooth f of weight n with the scalar law, at the points of the section    *)
(*   arch_casimir_real k w f (g * incl(b(z))) =                              *)
(*   y^(1/2) hyperbolic_laplacian n Phi z.                                   *)
(* ------------------------------------------------------------------------- *)

let LTCL_ARCH_CASIMIR_REAL_WEIGHT_LAPLACIAN = prove
 (`!(k:A ring) (w:A->real) f (n:int) g z.
        w IN real_infinite_places k /\
        arch_smooth_at k w f /\
        has_arch_character_at0 k w (arch_weight_char_real n) f /\
        (!t g. &0 < t /\
               g IN group_carrier(general_linear_group(adele_ring k))
               ==> f(ring_matrix_mul (adele_ring k) g
                      (arch_gl_incl_at k w
                        (ring_mat2 (Cx t) (Cx(&0)) (Cx(&0)) (Cx t)))) =
                   Cx t * f g) /\
        g IN group_carrier(general_linear_group(adele_ring k)) /\
        z IN upper_halfplane
        ==> arch_casimir_real k w f
              (ring_matrix_mul (adele_ring k) g
                (arch_gl_incl_at k w
                  ((lambda i j. Cx(iwasawa_section_gl z$i$j))
                   :complex^2^2))) =
            Cx(sqrt(Im z)) *
            hyperbolic_laplacian (real_of_int n)
              (\z. Cx(inv(sqrt(Im z))) *
                   f(ring_matrix_mul (adele_ring k) g
                      (arch_gl_incl_at k w
                        ((lambda i j. Cx(iwasawa_section_gl z$i$j))
                         :complex^2^2)))) z`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL LTCL_ARCH_CASIMIR_REAL_SECTION) THEN
  ASM_REWRITE_TAC[GSYM IN_UPPER_HALFPLANE] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPEC_ALL LTCL_ARCH_SMOOTH_SECTION_C2) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun c2 ->
    MP_TAC(ISPECL [`real_of_int n`; rand(concl c2); `z:complex`]
      LTCL_HYPERBOLIC_LAPLACIAN_INV_SQRT_MUL) THEN
    ASM_REWRITE_TAC[c2]) THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[hyperbolic_laplacian; CX_MUL; GSYM COMPLEX_MUL_ASSOC] THEN
  MATCH_MP_TAC(COMPLEX_RING
   `(a:complex) = a' /\ b = b' /\ c = c' /\ d = d'
    ==> a + b + c - d = (a' + c') + b' - d'`) THEN
  REPEAT CONJ_TAC THEN REFL_TAC);;

(* ------------------------------------------------------------------------- *)
(* The eigenfunction form: for an eigenfunction f of the Casimir operator    *)
(* with the eigenvalue lam, Phi is an eigenfunction of the hyperbolic        *)
(* Laplacian of weight n with the eigenvalue lam.                            *)
(* ------------------------------------------------------------------------- *)

let LTCL_CASIMIR_EIGENFUNCTION_WEIGHT_LAPLACIAN = prove
 (`!(k:A ring) (w:A->real) f (n:int) lam g.
        w IN real_infinite_places k /\
        arch_smooth_at k w f /\
        has_arch_character_at0 k w (arch_weight_char_real n) f /\
        (!t g. &0 < t /\
               g IN group_carrier(general_linear_group(adele_ring k))
               ==> f(ring_matrix_mul (adele_ring k) g
                      (arch_gl_incl_at k w
                        (ring_mat2 (Cx t) (Cx(&0)) (Cx(&0)) (Cx t)))) =
                   Cx t * f g) /\
        (!g. g IN group_carrier(general_linear_group(adele_ring k))
             ==> arch_casimir_real k w f g = lam * f g) /\
        g IN group_carrier(general_linear_group(adele_ring k))
        ==> continuously_differentiable 2 upper_halfplane
              (\z. Cx(inv(sqrt(Im z))) *
                   f(ring_matrix_mul (adele_ring k) g
                      (arch_gl_incl_at k w
                        ((lambda i j. Cx(iwasawa_section_gl z$i$j))
                         :complex^2^2)))) /\
            (!z. z IN upper_halfplane
                 ==> hyperbolic_laplacian (real_of_int n)
                       (\z. Cx(inv(sqrt(Im z))) *
                            f(ring_matrix_mul (adele_ring k) g
                               (arch_gl_incl_at k w
                                 ((lambda i j. Cx(iwasawa_section_gl z$i$j))
                                  :complex^2^2)))) z =
                     lam *
                     Cx(inv(sqrt(Im z))) *
                     f(ring_matrix_mul (adele_ring k) g
                        (arch_gl_incl_at k w
                          ((lambda i j. Cx(iwasawa_section_gl z$i$j))
                           :complex^2^2))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC LTCL_ARCH_SMOOTH_NORMALIZED_SECTION_C2 THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL LTCL_ARCH_CASIMIR_REAL_WEIGHT_LAPLACIAN) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_matrix_mul (adele_ring k) g
      (arch_gl_incl_at k (w:A->real)
        ((lambda i j. Cx(iwasawa_section_gl z$i$j)):complex^2^2))
    IN group_carrier(general_linear_group(adele_ring (k:A ring)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC LTCL_SECTION_IN_GL THEN
    ASM_REWRITE_TAC[GSYM IN_UPPER_HALFPLANE];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  FIRST_X_ASSUM(ASSUME_TAC o GEN_REWRITE_RULE I [IN_UPPER_HALFPLANE]) THEN
  SUBGOAL_THEN `~(Cx(sqrt(Im z)) = Cx(&0))` MP_TAC THENL
   [ASM_SIMP_TAC[CX_INJ; SQRT_EQ_0; REAL_LT_IMP_LE; REAL_LT_IMP_NZ];
    ALL_TAC] THEN
  REWRITE_TAC[CX_INV] THEN CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* T4. For weight 1 and eigenvalue 1/4 the function F(z) = f(g *             *)
(* incl(b(z))) / Im z of arch_holomorphic_at (FLT/cuspgeneral.ml) is         *)
(* harmonic of weight one: its shadow xi_1 F = 2 i y cnj(dbar F)             *)
(* (shadow_operator, Modular/harmonic_weight_one.ml) is holomorphic on the   *)
(* upper half plane; in terms of derivatives, y (F_xx + F_yy) = i F_x - F_y. *)
(* ------------------------------------------------------------------------- *)

the_interface := ltcasimirlaplace_saved_interface;;
