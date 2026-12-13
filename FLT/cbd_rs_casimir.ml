(* ========================================================================= *)
(* The Casimir operators on GL2(C) and the bounded spherical Whittaker       *)
(* function (Langlands-Tunnell, Rankin-Selberg; no automorphic input).       *)
(*                                                                           *)
(* The main statements of this file:                                         *)
(*   LOCAL_CASIMIR_HOL_MUL_DET, LOCAL_CASIMIR_BAR_MUL_DET   both operators   *)
(*     commute with the multiplication by a function of the determinant      *)
(*     (no hypothesis on the functions);                                     *)
(*   LOCAL_CASIMIR_BAR_LEFT_TRANSLATE   local_casimir_bar commutes with left *)
(*     translations (for local_casimir_hol: CR_LOCAL_CASIMIR_HOL_LEFT_       *)
(*     TRANSLATE of FLT/cbd_real_twisted.ml);                                *)
(*   GL2_COMPLEX_CASIMIR_HYPERBOLIC_LAPLACIAN   for wf smooth on the         *)
(*     invertible matrices and right invariant under SU(2), at the matrix    *)
(*     [sqrt y, x / sqrt y; 0, 1 / sqrt y] both operators are -(1/4) (y^2    *)
(*     (v_11 + v_22 + v_33) - y v_3), v the function of (Re x, Im x, y):     *)
(*     the Laplacian of hyperbolic 3-space;                                  *)
(*   GL2_COMPLEX_CASIMIR_WHITTAKER_RADIAL   with the law wf([1 x; 0 1] m) =  *)
(*     cexp(ii * Cx(Re(kap * x))) * wf m in addition: for V(y) = wf(diag(    *)
(*     sqrt y, 1 / sqrt y)) both operators are -(1/4) (y^2 V'' - y V' -      *)
(*     |kap|^2 y^2 V);                                                       *)
(*   GL2_COMPLEX_BOUNDED_WHITTAKER_UNIQUE   two functions with these laws,   *)
(*     the same character om of the centre (and of the unitary matrices on   *)
(*     the right), the same eigenvalue of local_casimir_hol and bounded on   *)
(*     diag(t, 1 / t), t >= 1, are linearly dependent on the invertible      *)
(*     matrices (kap not 0);                                                 *)
(*   GL2_COMPLEX_BOUNDED_WHITTAKER_UNIQUE_PRODUCT   the same for functions   *)
(*     of finitely many matrix variables;                                    *)
(*   RS_WHITTAKER_UNIQUE   the main statement.                               *)
(*                                                                           *)
(* Route. (1) The six curves of the two operators have determinant 1 and     *)
(* "the derivative at 0, or 0" is homogeneous: the first three statements.   *)
(* (2) A right SU(2)-invariant u on                                          *)
(* the matrices of determinant 1 is a function us of the point (x, y) of     *)
(* the upper half space: u [a b; c d] = us((a cnj c + b cnj d) / n, 1 / n),  *)
(* n = |c|^2 + |d|^2 (GL2_COMPLEX_IWASAWA_SL2, CBDRSA_SECTION_               *)
(* REPRESENTATION). (3) At the identity matrix the inner derivatives along   *)
(* the six curves are derivatives of us along explicit curves of the half    *)
(* space (CBDRSA_INNER_UNIPOTENT, _TORUS, _ROTATION: the chain rule, no      *)
(* second order expansion), the outer ones are derivatives along the two     *)
(* horizontal lines through (0,0,1) and along (0,0,e^(2t)) (CBDRSA_OUTER_    *)
(* LINES, _TORUS), and the terms with diag(e^(it), e^(-it)) vanish: both     *)
(* operators at the identity are -(1/4) (us_11 + us_22 + us_33 - us_3) at    *)
(* (0,0,1), given that the mixed partials us_12, us_21 agree there (CBDRSA_  *)
(* CASIMIR_IDENTITY). (4) The section function of a function that is smooth  *)
(* in the eight real coordinates is twice differentiable on the half space   *)
(* with us_12 = us_21 (SMOOTH_ON_COMPOSE_TWICE_DIFFERENTIABLE, CBDRSA_CHART_ *)
(* C2 with HIGHER_PARTIAL_SWAP of FLT/archcasimir.ml on the open set         *)
(* of the invertible matrices, CBDRSA_SECTION_C2). (5) A general point: the  *)
(* left translate by the matrix of p = (x, y) is again right invariant, its  *)
(* section function is v(x + y q1, x' + y q2, y q3), and both operators      *)
(* commute with left translations. (6) Radial form: the law under [1 x; 0 1] *)
(* gives v_1 = i Re(kap) v, v_2 = -i Im(kap) v on the half space. (7)        *)
(* Uniqueness: om(1) = 1, so both functions are right invariant under U(2);  *)
(* u = V / sqrt y solves u'' = (|kap|^2 - (4 lam - 3/4) / y^2) u and is      *)
(* bounded for y >= 1: BOUNDED_SOLUTIONS_DEPENDENT of Modular/hecke_mean_    *)
(* square.ml; an invertible matrix is [1 x; 0 1] (z I) diag(e^a, e^-a) k     *)
(* with k unitary (CR_IWASAWA_DECOMPOSITION of                               *)
(* FLT/cbd_real_iwasawa.ml). (8) Products: induction on the finite set       *)
(* of variables, with (7)                                                    *)
(* in one variable at a time.                                                *)
(*                                                                           *)
(* General lemmas:                                                           *)
(* COMPLEX_ROW_ISOMETRY_SPECIAL_UNITARY_MAT2,                                *)
(* COMPLEX_ROW_ISOMETRY_DIAGONAL_CEXP, GL2_COMPLEX_IWASAWA_SL2;              *)
(* HAS_VECTOR_DERIVATIVE_CURVE_FRECHET, VECTOR_DERIVATIVE_OR_ZERO_EQ,        *)
(* HAS_DERIVATIVE_COMPONENT_COMPLEX_MUL, HIGHER_PARTIAL_SING, HIGHER_        *)
(* PARTIAL_CONS, FRECHET_DERIVATIVE_VECTOR_3; SMOOTH_ON_COMPOSE_TWICE_       *)
(* DIFFERENTIABLE, DIFFERENTIABLE_LIFT_COMPONENT_COMPOSE, DIFFERENTIABLE_    *)
(* LIFT_COMPONENT_MUL, HAS_REAL_DERIVATIVE_INV_SQRT; HAS_DERIVATIVE_COMPOSE_ *)
(* SCALING, HIGHER_PARTIAL_COMPOSE_SCALING; HIGHER_PARTIAL_EQ_VECTOR_        *)
(* DERIVATIVE_LINE, HIGHER_PARTIAL_EIGENFUNCTION_2; HAS_VECTOR_DERIVATIVE_   *)
(* CX_DROP_AT.                                                               *)
(*                                                                           *)
(* Names: the main statements and the general lemmas have names in the       *)
(* style of the library; all other names of this file begin with CBDRSA_.    *)
(*                                                                           *)
(* Loading: FLT/cbd_real_adelic.ml (it brings local_casimir_hol and          *)
(* local_casimir_bar of FLT/archgl2.ml, complex_row_isometry of              *)
(* FLT/infinite_adele_mixed.ml, smooth_on and higher_partial of              *)
(* FLT/cinfinity.ml), then Modular/hecke_mean_square.ml. The loads           *)
(* run with type_invention_error off; the value on entry is put back         *)
(* before the text of this file.                                             *)
(* ========================================================================= *)
(* Pruned for this repository: 59 of the 65 theorems of this file are kept.  *)

let cbd_rs_casimir_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/cbd_real_adelic.ml";;
type_invention_error := false;;
needs "Modular/hecke_mean_square.ml";;
type_invention_error := cbd_rs_casimir_saved_tie;;

let cbd_rs_casimir_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* ========================================================================= *)
(* General lemmas (no notion of this file).                                  *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Special unitary matrices and the Iwasawa form in SL2(C).                  *)
(* ------------------------------------------------------------------------- *)

(* The matrices [p q; -cnj q, cnj p] / r with r^2 = |p|^2 + |q|^2 are row    *)
(* isometries of determinant 1 (the special unitary group in the form of     *)
(* complex_row_isometry).                                                    *)
let COMPLEX_ROW_ISOMETRY_SPECIAL_UNITARY_MAT2 = prove
 (`!(p:complex) (q:complex) (r:real).
     &0 < r /\ r pow 2 = norm p pow 2 + norm q pow 2
     ==> complex_row_isometry
           (ring_mat2 (p / Cx r) (q / Cx r) (--cnj q / Cx r) (cnj p / Cx r)) /\
         ring_matrix_det complex_ring
           (ring_mat2 (p / Cx r) (q / Cx r) (--cnj q / Cx r) (cnj p / Cx r)) =
         Cx(&1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[COMPLEX_ROW_ISOMETRY_MAT2; COMPLEX_RING_MATRIX_DET_MAT2] THEN
  SUBGOAL_THEN
   `~(Cx r = Cx(&0)) /\ p * cnj p + q * cnj q = Cx r * Cx r`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[COMPLEX_MUL_CNJ; GSYM CX_POW; GSYM CX_ADD; GSYM CX_MUL;
                CX_INJ] THEN
    UNDISCH_TAC `r pow 2 = norm(p:complex) pow 2 + norm(q:complex) pow 2` THEN
    UNDISCH_TAC `&0 < r` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(p / Cx r) * (cnj p / Cx r) - (q / Cx r) * (--cnj q / Cx r) = Cx(&1)`
  SUBST1_TAC THENL
   [UNDISCH_TAC `p * cnj p + q * cnj q = Cx r * Cx r` THEN
    UNDISCH_TAC `~(Cx r = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_NORM_CX; REAL_ABS_NUM] THEN
  MAP_EVERY X_GEN_TAC [`x:complex`; `y:complex`] THEN
  SUBGOAL_THEN
   `x * (p / Cx r) + y * (--cnj q / Cx r) = (x * p - y * cnj q) / Cx r /\
    x * (q / Cx r) + y * (cnj p / Cx r) = (x * q + y * cnj p) / Cx r`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [REWRITE_TAC[complex_div] THEN CONV_TAC COMPLEX_RING; ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_NORM_DIV; COMPLEX_NORM_CX; REAL_POW_DIV] THEN
  SUBGOAL_THEN
   `norm(x * p - y * cnj q) pow 2 + norm(x * q + y * cnj p) pow 2 =
    (norm x pow 2 + norm y pow 2) * (norm p pow 2 + norm q pow 2)`
  MP_TAC THENL
   [REWRITE_TAC[COMPLEX_SQNORM; complex_sub; complex_mul; complex_add;
                complex_neg; cnj; RE; IM] THEN
    CONV_TAC REAL_RING;
    ALL_TAC] THEN
  UNDISCH_THEN `r pow 2 = norm(p:complex) pow 2 + norm(q:complex) pow 2`
   (SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[REAL_ARITH `&0 < (r:real) ==> abs r = r`] THEN
  UNDISCH_TAC `&0 < (r:real)` THEN CONV_TAC REAL_FIELD);;

(* The diagonal rotations diag(e^(i t), e^(-i t)) are special unitary.       *)
let COMPLEX_ROW_ISOMETRY_DIAGONAL_CEXP = prove
 (`!t. complex_row_isometry
         (ring_mat2 (cexp(Cx t * ii)) (Cx(&0)) (Cx(&0))
                    (cexp(--(Cx t * ii)))) /\
       ring_matrix_det complex_ring
         (ring_mat2 (cexp(Cx t * ii)) (Cx(&0)) (Cx(&0))
                    (cexp(--(Cx t * ii)))) = Cx(&1)`,
  GEN_TAC THEN
  REWRITE_TAC[COMPLEX_ROW_ISOMETRY_MAT2; COMPLEX_RING_MATRIX_DET_MAT2] THEN
  SUBGOAL_THEN
   `cexp(Cx t * ii) * cexp(--(Cx t * ii)) - Cx(&0) * Cx(&0) = Cx(&1)`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM CEXP_ADD; COMPLEX_ADD_RINV; CEXP_0; COMPLEX_MUL_LZERO;
                COMPLEX_SUB_RZERO];
    ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_NORM_CX; REAL_ABS_NUM; COMPLEX_MUL_RZERO;
              COMPLEX_ADD_RID; COMPLEX_ADD_LID; COMPLEX_NORM_MUL; NORM_CEXP;
              RE_NEG; RE_MUL_II; IM_CX; REAL_NEG_0; REAL_EXP_0;
              REAL_MUL_RID]);;

(* The Iwasawa form of a matrix of determinant 1: a special unitary k with   *)
(* [a b; c d] k = [sqrt y, x / sqrt y; 0, 1 / sqrt y], where y = 1 / (|c|^2  *)
(* + |d|^2) and x = (a cnj c + b cnj d) / (|c|^2 + |d|^2): the point (x,y)   *)
(* of hyperbolic 3-space under the matrix.                                   *)
let GL2_COMPLEX_IWASAWA_SL2 = prove
 (`!(a:complex) (b:complex) (c:complex) (d:complex).
     a * d - b * c = Cx(&1)
     ==> ?k. complex_row_isometry k /\
             ring_matrix_det complex_ring k = Cx(&1) /\
             ring_matrix_mul complex_ring (ring_mat2 a b c d) k =
             ring_mat2 (Cx(sqrt(inv(norm c pow 2 + norm d pow 2))))
                       (((a * cnj c + b * cnj d) /
                         Cx(norm c pow 2 + norm d pow 2)) /
                        Cx(sqrt(inv(norm c pow 2 + norm d pow 2))))
                       (Cx(&0))
                       (Cx(inv(sqrt(inv(norm c pow 2 + norm d pow 2)))))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < norm(c:complex) pow 2 + norm(d:complex) pow 2`
  ASSUME_TAC THENL
   [MATCH_MP_TAC COMPLEX_NORM_SUMSQ_POS THEN
    UNDISCH_TAC `a * d - b * c = Cx(&1)` THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  ABBREV_TAC `n = norm(c:complex) pow 2 + norm(d:complex) pow 2` THEN
  SUBGOAL_THEN `&0 < sqrt n /\ sqrt n pow 2 = n` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[SQRT_POS_LT; SQRT_POW_2; REAL_LT_IMP_LE]; ALL_TAC] THEN
  EXISTS_TAC `ring_mat2 (d / Cx(sqrt n)) (cnj c / Cx(sqrt n))
                        (--c / Cx(sqrt n)) (cnj d / Cx(sqrt n))` THEN
  MP_TAC(SPECL [`d:complex`; `cnj c`; `sqrt n`]
    COMPLEX_ROW_ISOMETRY_SPECIAL_UNITARY_MAT2) THEN
  REWRITE_TAC[CNJ_CNJ; COMPLEX_NORM_CNJ] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `norm(c:complex) pow 2 + norm(d:complex) pow 2 = n` THEN
    REAL_ARITH_TAC;
    DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
  REWRITE_TAC[COMPLEX_RING_MATRIX_MUL_MAT2; RING_MAT2_EQ; SQRT_INV;
              REAL_INV_INV; CX_INV; COMPLEX_INV_INV] THEN
  SUBGOAL_THEN
   `~(Cx(sqrt n) = Cx(&0)) /\ Cx n = Cx(sqrt n) * Cx(sqrt n) /\
    c * cnj c + d * cnj d = Cx(sqrt n) * Cx(sqrt n)`
  (CONJUNCTS_THEN2 MP_TAC (CONJUNCTS_THEN2 SUBST1_TAC MP_TAC)) THENL
   [REWRITE_TAC[COMPLEX_MUL_CNJ; GSYM CX_POW; GSYM CX_ADD; GSYM CX_MUL;
                CX_INJ] THEN
    ASM_REWRITE_TAC[GSYM REAL_POW_2] THEN
    UNDISCH_TAC `&0 < sqrt n` THEN REAL_ARITH_TAC;
    UNDISCH_TAC `a * d - b * c = Cx(&1)` THEN CONV_TAC COMPLEX_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* Derivatives along curves, products with a coordinate, the first iterated  *)
(* partials.                                                                 *)
(* ------------------------------------------------------------------------- *)

(* The chain rule along a curve, with the Frechet derivative of the outer    *)
(* function.                                                                 *)
let HAS_VECTOR_DERIVATIVE_CURVE_FRECHET = prove
 (`!(f:real^N->real^M) (c:real^1->real^N) (y:real^N) (w:real^N) (a:real^1).
     c a = y /\ (c has_vector_derivative w) (at a) /\ f differentiable (at y)
     ==> ((\t. f(c t)) has_vector_derivative frechet_derivative f (at y) w)
         (at a)`,
  REPEAT STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[has_vector_derivative]) THEN
  REWRITE_TAC[has_vector_derivative] THEN
  FIRST_ASSUM(ASSUME_TAC o GEN_REWRITE_RULE I [FRECHET_DERIVATIVE_WORKS]) THEN
  MP_TAC(ISPECL [`c:real^1->real^N`; `f:real^N->real^M`;
    `\h:real^1. drop h % (w:real^N)`;
    `frechet_derivative (f:real^N->real^M) (at (y:real^N))`;
    `a:real^1`] DIFF_CHAIN_AT) THEN
  ASM_SIMP_TAC[o_DEF; LINEAR_CMUL; LINEAR_FRECHET_DERIVATIVE]);;

(* "The derivative at a point, or 0" of a function with a vector derivative. *)
let VECTOR_DERIVATIVE_OR_ZERO_EQ = prove
 (`!(p:real^1->complex) (d:complex) (a:real^1).
     (p has_vector_derivative d) (at a)
     ==> (if p differentiable (at a) then vector_derivative p (at a)
          else Cx(&0)) = d`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP HAS_VECTOR_DERIVATIVE_IMP_DIFFERENTIABLE)
  THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC VECTOR_DERIVATIVE_AT THEN
  ASM_REWRITE_TAC[]);;

(* The product of a coordinate and a complex function.                       *)
let HAS_DERIVATIVE_COMPONENT_COMPLEX_MUL = prove
 (`!(f:real^N->complex) (f':real^N->complex) (k:num) (y:real^N).
     (f has_derivative f') (at y)
     ==> ((\x. Cx(x$k) * f x) has_derivative
          (\h. Cx(y$k) * f' h + Cx(h$k) * f y)) (at y)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\x:real^N. x$k`; `\h:real^N. h$k`; `f:real^N->complex`;
                 `f':real^N->complex`; `y:real^N`] HAS_DERIVATIVE_MUL_AT) THEN
  ASM_REWRITE_TAC[o_DEF; HAS_DERIVATIVE_LIFT_COMPONENT; COMPLEX_CMUL]);;

(* The iterated partials of length one, and the first step in general.       *)
let HIGHER_PARTIAL_SING = prove
 (`!(f:real^M->real^N) i x.
     higher_partial [i] f x = frechet_derivative f (at x) (basis i)`,
  REWRITE_TAC[higher_partial]);;

let HIGHER_PARTIAL_CONS = prove
 (`!(f:real^M->real^N) k l x.
     higher_partial (CONS k l) f x =
     frechet_derivative (higher_partial l f) (at x) (basis k)`,
  REWRITE_TAC[higher_partial]);;

(* The Frechet derivative of a function on real^3 at the multiples of the    *)
(* basis vectors.                                                            *)
let FRECHET_DERIVATIVE_VECTOR_3 = prove
 (`!(f:real^3->real^N) (y:real^3) (c:real).
     f differentiable (at y)
     ==> frechet_derivative f (at y) (vector[c; &0; &0]) =
         c % higher_partial [1] f y /\
         frechet_derivative f (at y) (vector[&0; c; &0]) =
         c % higher_partial [2] f y /\
         frechet_derivative f (at y) (vector[&0; &0; c]) =
         c % higher_partial [3] f y`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP LINEAR_FRECHET_DERIVATIVE) THEN
  REWRITE_TAC[higher_partial] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[GSYM(MATCH_MP LINEAR_CMUL th)]) THEN
  REPEAT CONJ_TAC THEN AP_TERM_TAC THEN
  SIMP_TAC[CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3; VECTOR_MUL_COMPONENT;
           BASIS_COMPONENT; ARITH] THEN
  REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The composition of a smooth function with a map that is twice             *)
(* differentiable: the chain rule, and the derivative again.                 *)
(* ------------------------------------------------------------------------- *)

let SMOOTH_ON_COMPOSE_TWICE_DIFFERENTIABLE = prove
 (`!(f:real^M->real^P) (b:real^N->real^M) (b':real^N->real^N->real^M) s t.
     open s /\ smooth_on s f /\ open t /\
     (!x. x IN t ==> b x IN s /\ (b has_derivative b' x) (at x)) /\
     (!x h. x IN t ==> (\x. b' x h) differentiable (at x))
     ==> !x h. x IN t
               ==> (\x. f(b x)) differentiable (at x) /\
                   frechet_derivative (\x. f(b x)) (at x) h =
                   frechet_derivative f (at (b x)) (b' x h) /\
                   (\x. frechet_derivative (\x. f(b x)) (at x) h)
                   differentiable (at x)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "b1")
     (LABEL_TAC "b2"))))) THEN
  SUBGOAL_THEN `!z. z IN s ==> (f:real^M->real^P) differentiable (at z)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_ON_IMP_DIFFERENTIABLE_AT THEN
    EXISTS_TAC `s:real^M->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN t
        ==> ((\x. (f:real^M->real^P)((b:real^N->real^M) x)) has_derivative
             (\h. frechet_derivative f (at (b x))
                    ((b':real^N->real^N->real^M) x h))) (at x)`
  (LABEL_TAC "c1") THENL
   [X_GEN_TAC `x:real^N` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`b:real^N->real^M`; `f:real^M->real^P`;
      `(b':real^N->real^N->real^M) x`;
      `frechet_derivative (f:real^M->real^P) (at ((b:real^N->real^M) x))`;
      `x:real^N`] DIFF_CHAIN_AT) THEN
    REWRITE_TAC[o_DEF; GSYM FRECHET_DERIVATIVE_WORKS] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x h. x IN t
          ==> frechet_derivative
                (\x. (f:real^M->real^P)((b:real^N->real^M) x)) (at x) h =
              frechet_derivative f (at (b x))
                ((b':real^N->real^N->real^M) x h)`
  (LABEL_TAC "c2") THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "c1" (MP_TAC o SPEC `x:real^N`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM o MATCH_MP FRECHET_DERIVATIVE_AT) THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:real^N`; `h:real^N`] THEN DISCH_TAC THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC HAS_DERIVATIVE_IMP_DIFFERENTIABLE THEN
    EXISTS_TAC
     `\h. frechet_derivative (f:real^M->real^P) (at ((b:real^N->real^M) x))
            ((b':real^N->real^N->real^M) x h)` THEN
    USE_THEN "c1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    USE_THEN "c2" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\x. vsum (1..dimindex(:M))
           (\k. ((b':real^N->real^N->real^M) x h)$k %
                higher_partial [k] (f:real^M->real^P)
                  ((b:real^N->real^M) x)))
    differentiable (at x)`
  MP_TAC THENL
   [MATCH_MP_TAC DIFFERENTIABLE_VSUM THEN
    REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN
    X_GEN_TAC `k:num` THEN STRIP_TAC THEN
    MATCH_MP_TAC DIFFERENTIABLE_MUL_AT THEN CONJ_TAC THENL
     [REWRITE_TAC[o_DEF] THEN
      USE_THEN "b2" (MP_TAC o SPECL [`x:real^N`; `h:real^N`]) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      GEN_REWRITE_TAC LAND_CONV [DIFFERENTIABLE_COMPONENTWISE_AT] THEN
      DISCH_THEN(MP_TAC o SPEC `k:num`) THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL
       [`b:real^N->real^M`; `higher_partial [k] (f:real^M->real^P)`;
        `x:real^N`] DIFFERENTIABLE_CHAIN_AT) THEN
      REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
       [MATCH_MP_TAC HAS_DERIVATIVE_IMP_DIFFERENTIABLE THEN
        EXISTS_TAC `(b':real^N->real^N->real^M) x` THEN ASM_SIMP_TAC[];
        MATCH_MP_TAC SMOOTH_ON_IMP_DIFFERENTIABLE_AT THEN
        EXISTS_TAC `s:real^M->bool` THEN ASM_SIMP_TAC[] THEN
        MATCH_MP_TAC SMOOTH_ON_HIGHER_PARTIAL THEN
        ASM_REWRITE_TAC[ALL]]];
    ALL_TAC] THEN
  REWRITE_TAC[differentiable] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `d:real^N->real^P` THEN DISCH_TAC THEN
  MATCH_MP_TAC HAS_DERIVATIVE_TRANSFORM_WITHIN_OPEN THEN
  EXISTS_TAC
   `\x. vsum (1..dimindex(:M))
           (\k. ((b':real^N->real^N->real^M) x h)$k %
                higher_partial [k] (f:real^M->real^P)
                  ((b:real^N->real^M) x))` THEN
  EXISTS_TAC `t:real^N->bool` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `y:real^N` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[] THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC FRECHET_DERIVATIVE_EQ_VSUM_HIGHER_PARTIAL THEN
  ASM_SIMP_TAC[]);;

(* Differentiability of lift(u(x$k)) and of lift(x$j * u(x$k)) from the real *)
(* differentiability of u (FLT/cinfinity.ml has the derivatives).            *)
let DIFFERENTIABLE_LIFT_COMPONENT_COMPOSE = prove
 (`!(u:real->real) (k:num) (p:real^N).
     u real_differentiable (atreal (p$k))
     ==> (\x:real^N. lift(u(x$k))) differentiable (at p)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[real_differentiable] THEN
  DISCH_THEN(X_CHOOSE_TAC `d:real`) THEN
  MATCH_MP_TAC HAS_DERIVATIVE_IMP_DIFFERENTIABLE THEN
  EXISTS_TAC `\h:real^N. lift(d * h$k)` THEN
  MATCH_MP_TAC HAS_DERIVATIVE_LIFT_COMPONENT_COMPOSE THEN
  ASM_REWRITE_TAC[]);;

let DIFFERENTIABLE_LIFT_COMPONENT_MUL = prove
 (`!(u:real->real) (j:num) (k:num) (p:real^N).
     u real_differentiable (atreal (p$k))
     ==> (\x:real^N. lift(x$j * u(x$k))) differentiable (at p)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[real_differentiable] THEN
  DISCH_THEN(X_CHOOSE_TAC `d:real`) THEN
  MP_TAC(ISPECL [`\x:real. x`; `&1`; `u:real->real`; `d:real`; `j:num`;
                 `k:num`; `p:real^N`] HAS_DERIVATIVE_LIFT_COMPONENT_MUL) THEN
  ASM_REWRITE_TAC[HAS_REAL_DERIVATIVE_ID] THEN
  DISCH_THEN(fun th ->
    MATCH_MP_TAC HAS_DERIVATIVE_IMP_DIFFERENTIABLE THEN
    EXISTS_TAC (rand(rator(concl th))) THEN ACCEPT_TAC th));;

(* The derivative of 1 / sqrt y (Multivariate/realanalysis.ml).              *)
let HAS_REAL_DERIVATIVE_INV_SQRT = prove
 (`!y. &0 < y
       ==> ((\y. inv(sqrt y)) has_real_derivative
            (--inv(sqrt y pow 2) * inv(&2 * sqrt y))) (atreal y)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`sqrt`; `inv:real->real`; `inv(&2 * sqrt y)`;
                 `--inv(sqrt y pow 2)`; `y:real`] REAL_DIFF_CHAIN_ATREAL) THEN
  REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[HAS_REAL_DERIVATIVE_SQRT] THEN
  MATCH_MP_TAC HAS_REAL_DERIVATIVE_INV_BASIC THEN
  ASM_SIMP_TAC[SQRT_EQ_0; REAL_LT_IMP_NZ]);;

(* ------------------------------------------------------------------------- *)
(* First and second derivatives of x |-> f(a + c % x).                       *)
(* ------------------------------------------------------------------------- *)

let HAS_DERIVATIVE_COMPOSE_SCALING = prove
 (`!(f:real^N->real^M) (a:real^N) (c:real) (x:real^N).
     f differentiable (at (a + c % x))
     ==> ((\x. f(a + c % x)) has_derivative
          (\h. c % frechet_derivative f (at (a + c % x)) h)) (at x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\x:real^N. (a:real^N) + c % x`; `f:real^N->real^M`;
    `\h:real^N. c % h`;
    `frechet_derivative (f:real^N->real^M) (at (a + c % x))`;
    `x:real^N`] DIFF_CHAIN_AT) THEN
  ASM_REWRITE_TAC[o_DEF; GSYM FRECHET_DERIVATIVE_WORKS] THEN
  ANTS_TAC THENL
   [MP_TAC(ISPECL
     [`\x:real^N. a:real^N`; `\h:real^N. vec 0:real^N`;
      `\x:real^N. c % x`; `\h:real^N. c % h`;
      `at(x:real^N)`] HAS_DERIVATIVE_ADD) THEN
    REWRITE_TAC[HAS_DERIVATIVE_CONST; VECTOR_ADD_LID] THEN
    DISCH_THEN MATCH_MP_TAC THEN MATCH_MP_TAC HAS_DERIVATIVE_LINEAR THEN
    REWRITE_TAC[linear] THEN CONJ_TAC THEN REPEAT GEN_TAC THEN
    VECTOR_ARITH_TAC;
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `h:real^N` THEN
    MATCH_MP_TAC LINEAR_CMUL THEN ASM_SIMP_TAC[LINEAR_FRECHET_DERIVATIVE]]);;

let HIGHER_PARTIAL_COMPOSE_SCALING = prove
 (`!(f:real^N->real^M) (a:real^N) (c:real) t.
     open t /\ (!x. x IN t ==> f differentiable (at (a + c % x)))
     ==> !x. x IN t
             ==> (\x. f(a + c % x)) differentiable (at x) /\
                 (!i. higher_partial [i] (\x. f(a + c % x)) x =
                      c % higher_partial [i] f (a + c % x)) /\
                 (!i k. higher_partial [i] f differentiable
                        (at (a + c % x))
                        ==> higher_partial [i] (\x. f(a + c % x))
                            differentiable (at x) /\
                            higher_partial [k; i] (\x. f(a + c % x)) x =
                            c % c % higher_partial [k; i] f (a + c % x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!x. x IN t
        ==> ((\x. (f:real^N->real^M)(a + c % x)) has_derivative
             (\h. c % frechet_derivative f (at (a + c % x)) h)) (at x)`
  (LABEL_TAC "d1") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC HAS_DERIVATIVE_COMPOSE_SCALING THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x i. x IN t
          ==> higher_partial [i] (\x. (f:real^N->real^M)(a + c % x)) x =
              c % higher_partial [i] f (a + c % x)`
  (LABEL_TAC "d2") THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[higher_partial] THEN
    USE_THEN "d1" (MP_TAC o SPEC `x:real^N`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM o MATCH_MP FRECHET_DERIVATIVE_AT) THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `x:real^N` THEN DISCH_TAC THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC HAS_DERIVATIVE_IMP_DIFFERENTIABLE THEN
    EXISTS_TAC
     `\h. c % frechet_derivative (f:real^N->real^M) (at (a + c % x)) h` THEN
    USE_THEN "d1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    GEN_TAC THEN USE_THEN "d2" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`i:num`; `k:num`] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(higher_partial [i] (\x. (f:real^N->real^M)(a + c % x)) has_derivative
     (\h. c % c % frechet_derivative (higher_partial [i] f)
                    (at (a + c % x)) h)) (at x)`
  (fun th ->
    CONJ_TAC THENL
     [MATCH_MP_TAC HAS_DERIVATIVE_IMP_DIFFERENTIABLE THEN
      EXISTS_TAC (rand(rator(concl th))) THEN ACCEPT_TAC th;
      REWRITE_TAC[HIGHER_PARTIAL_CONS] THEN
      SUBST1_TAC(SYM(MATCH_MP FRECHET_DERIVATIVE_AT th)) THEN
      REWRITE_TAC[]]) THEN
  MATCH_MP_TAC HAS_DERIVATIVE_TRANSFORM_WITHIN_OPEN THEN
  EXISTS_TAC `\x. c % higher_partial [i] (f:real^N->real^M) (a + c % x)` THEN
  EXISTS_TAC `t:real^N->bool` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `y:real^N` THEN DISCH_TAC THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC HAS_DERIVATIVE_CMUL THEN
    MATCH_MP_TAC HAS_DERIVATIVE_COMPOSE_SCALING THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* A partial derivative from the derivative along a line; eigenfunctions of  *)
(* a partial derivative.                                                     *)
(* ------------------------------------------------------------------------- *)

let HIGHER_PARTIAL_EQ_VECTOR_DERIVATIVE_LINE = prove
 (`!(f:real^M->real^N) (q:real^M) (i:num) (d:real^N).
     f differentiable (at q) /\
     ((\s:real^1. f(q + drop s % basis i)) has_vector_derivative d)
     (at (lift(&0)))
     ==> higher_partial [i] f q = d`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:real^M->real^N`; `q:real^M`; `i:num`; `lift(&0)`]
    HAS_VECTOR_DERIVATIVE_LINE_HIGHER_PARTIAL) THEN
  ASM_REWRITE_TAC[LIFT_DROP; VECTOR_MUL_LZERO; VECTOR_ADD_RID] THEN
  DISCH_TAC THEN MATCH_MP_TAC VECTOR_DERIVATIVE_UNIQUE_AT THEN
  MAP_EVERY EXISTS_TAC
   [`\s:real^1. (f:real^M->real^N)(q + drop s % basis i)`; `lift(&0)`] THEN
  ASM_REWRITE_TAC[]);;

let HIGHER_PARTIAL_EIGENFUNCTION_2 = prove
 (`!(f:real^N->complex) (s:real^N->bool) (i:num) (c:complex).
     open s /\ (!x. x IN s ==> f differentiable (at x)) /\
     (!x. x IN s ==> higher_partial [i] f x = c * f x)
     ==> !x. x IN s ==> higher_partial [i; i] f x = c * c * f x`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[HIGHER_PARTIAL_CONS] THEN
  SUBGOAL_THEN
   `frechet_derivative (higher_partial [i] (f:real^N->complex)) (at x) =
    frechet_derivative (\x. c * f x) (at x)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC FRECHET_DERIVATIVE_TRANSFORM_WITHIN_OPEN THEN
    EXISTS_TAC `s:real^N->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((\x. c * (f:real^N->complex) x) has_derivative
     (\h. c * frechet_derivative f (at x) h)) (at x)`
  (SUBST1_TAC o MATCH_MP HAS_FRECHET_DERIVATIVE_UNIQUE_AT) THENL
   [MP_TAC(ISPECL
     [`f:real^N->complex`; `\z:complex. c * z`;
      `frechet_derivative (f:real^N->complex) (at x)`;
      `\z:complex. c * z`; `x:real^N`] DIFF_CHAIN_AT) THEN
    ASM_SIMP_TAC[HAS_DERIVATIVE_COMPLEX_CMUL; o_DEF;
                 GSYM FRECHET_DERIVATIVE_WORKS];
    REWRITE_TAC[] THEN ASM_SIMP_TAC[GSYM HIGHER_PARTIAL_SING]]);;

(* ------------------------------------------------------------------------- *)
(* The derivative of Cx(u(drop t)) for a real function u                     *)
(* (the form "at" of HAS_VECTOR_DERIVATIVE_CX_DROP_WITHIN of FLT/            *)
(* radialgreen.ml).                                                          *)
(* ------------------------------------------------------------------------- *)

let HAS_VECTOR_DERIVATIVE_CX_DROP_AT = prove
 (`!(u:real->real) (u':real) (t:real^1).
     (u has_real_derivative u') (atreal (drop t))
     ==> ((\s:real^1. Cx(u(drop s))) has_vector_derivative Cx u') (at t)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[has_vector_derivative] THEN
  MP_TAC(ISPECL [`u:real->real`; `u':real`; `drop`; `drop`; `t:real^1`]
    HAS_DERIVATIVE_CX_REAL_COMPOSE) THEN
  ASM_REWRITE_TAC[LIFT_DROP; HAS_DERIVATIVE_ID] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; COMPLEX_CMUL; CX_MUL] THEN GEN_TAC THEN
  CONV_TAC COMPLEX_RING);;

(* ========================================================================= *)
(* The two Casimir operators on GL2(C).                                      *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The determinant factor and left translations.                             *)
(* ------------------------------------------------------------------------- *)

let LOCAL_CASIMIR_BAR_LEFT_TRANSLATE = prove
 (`!(wf:complex^2^2->complex) (a:complex^2^2) (m:complex^2^2).
     local_casimir_bar (\x. wf(ring_matrix_mul complex_ring a x)) m =
     local_casimir_bar wf (ring_matrix_mul complex_ring a m)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[local_casimir_bar] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[COMPLEX_RING_MATRIX_MUL_ASSOC_2]);;

(* ------------------------------------------------------------------------- *)
(* Tools of this file.                                                       *)
(* ------------------------------------------------------------------------- *)

(* From a theorem (or a conjunction of theorems, each under universal        *)
(* quantifiers) "(p has_vector_derivative d) (at a)" to the equations for    *)
(* the derivative or 0 in the form of local_casimir_hol and local_casimir_   *)
(* bar.                                                                      *)
let CBDRSA_OR_ZERO_RULE (th:thm) =
  let one c =
    let vs,_ = strip_forall(concl c) in
    GENL vs (MATCH_MP VECTOR_DERIVATIVE_OR_ZERO_EQ (SPEC_ALL c)) in
  end_itlist CONJ (map one (CONJUNCTS th));;

(* A tactic for "((\x. lift(e[drop x])) has_vector_derivative lift d) (at    *)
(* (lift a))": to the real derivative of \s. e[s] by REAL_DIFF_TAC, which    *)
(* leaves the side conditions and the equation for d.                        *)
let CBDRSA_LIFT_VD_TAC : tactic = fun (asl,w) ->
  let f = rand(rator(rator w)) and f' = rand(rator w) and net = rand w in
  let x,bod = dest_abs f in
  let s = variant (frees w) (mk_var("s",`:real`)) in
  let e = subst [s,mk_comb(`drop`,x)] (rand bod) in
  let th = INST [mk_abs(s,e),`f:real->real`; rand f',`f':real`;
                 rand(rand net),`x:real`] HAS_REAL_VECTOR_DERIVATIVE_AT in
  (MP_TAC th THEN REWRITE_TAC[o_DEF] THEN
   DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
   REAL_DIFF_TAC) (asl,w);;

(* A curve in real^3 given by its three components.                          *)
let CBDRSA_CURVE_3_TAC : tactic =
  ONCE_REWRITE_TAC[HAS_VECTOR_DERIVATIVE_COMPONENTWISE_AT] THEN
  REWRITE_TAC[DIMINDEX_3; FORALL_3; VECTOR_3] THEN
  REPEAT CONJ_TAC THEN CBDRSA_LIFT_VD_TAC;;

(* ========================================================================= *)
(* A right SU(2)-invariant function u on the matrices of determinant 1 in    *)
(* terms of its section function us(q) = u [sqrt y, x / sqrt y; 0, 1 / sqrt  *)
(* y], q = (Re x, Im x, y).                                                  *)
(* ========================================================================= *)

let CBDRSA_SECTION_REPRESENTATION = prove
 (`!(u:complex^2^2->complex) (us:real^3->complex).
     (!m y. ~(ring_matrix_det complex_ring m = Cx(&0)) /\
            complex_row_isometry y /\
            ring_matrix_det complex_ring y = Cx(&1)
            ==> u(ring_matrix_mul complex_ring m y) = u m) /\
     (!q. us q = u(ring_mat2 (Cx(sqrt(q$3)))
                             (complex(q$1,q$2) / Cx(sqrt(q$3)))
                             (Cx(&0)) (Cx(inv(sqrt(q$3))))))
     ==> !a b c d.
           a * d - b * c = Cx(&1)
           ==> u(ring_mat2 a b c d) =
               us(vector[Re((a * cnj c + b * cnj d) /
                            Cx(norm c pow 2 + norm d pow 2));
                         Im((a * cnj c + b * cnj d) /
                            Cx(norm c pow 2 + norm d pow 2));
                         inv(norm c pow 2 + norm d pow 2)])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[VECTOR_3; COMPLEX] THEN
  FIRST_ASSUM(X_CHOOSE_THEN `k:complex^2^2` STRIP_ASSUME_TAC o
    MATCH_MP GL2_COMPLEX_IWASAWA_SL2) THEN
  FIRST_X_ASSUM(fun th ->
    GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [SYM th]) THEN
  CONV_TAC SYM_CONV THEN FIRST_ASSUM MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[COMPLEX_RING_MATRIX_DET_MAT2; CX_INJ] THEN
  REAL_ARITH_TAC);;

(* The matrices [1 z; 0 1] [1 0; t 1] and [1 z; 0 1] [1 0; i t, 1].          *)
let CBDRSA_REP_UNIPOTENT = prove
 (`!(u:complex^2^2->complex) (us:real^3->complex).
     (!m y. ~(ring_matrix_det complex_ring m = Cx(&0)) /\
            complex_row_isometry y /\
            ring_matrix_det complex_ring y = Cx(&1)
            ==> u(ring_matrix_mul complex_ring m y) = u m) /\
     (!q. us q = u(ring_mat2 (Cx(sqrt(q$3)))
                             (complex(q$1,q$2) / Cx(sqrt(q$3)))
                             (Cx(&0)) (Cx(inv(sqrt(q$3))))))
     ==> (!z t. u(ring_mat2 (Cx(&1) + z * Cx t) z (Cx t) (Cx(&1))) =
                us(vector[Re z + t / (t pow 2 + &1); Im z;
                          inv(t pow 2 + &1)])) /\
         (!z t. u(ring_mat2 (Cx(&1) + z * Cx t * ii) z (Cx t * ii) (Cx(&1))) =
                us(vector[Re z; Im z - t / (t pow 2 + &1);
                          inv(t pow 2 + &1)]))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP CBDRSA_SECTION_REPRESENTATION) THEN
  CONJ_TAC THEN REPEAT GEN_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL
     [`Cx(&1) + z * Cx t`; `z:complex`; `Cx t`; `Cx(&1)`]) THEN
    ANTS_TAC THENL [CONV_TAC COMPLEX_RING; DISCH_THEN SUBST1_TAC] THEN
    AP_TERM_TAC THEN
    REWRITE_TAC[CNJ_CX; COMPLEX_NORM_CX; REAL_POW2_ABS; REAL_ABS_NUM;
                REAL_POW_ONE] THEN
    SUBGOAL_THEN
     `((Cx(&1) + z * Cx t) * Cx t + z * Cx(&1)) / Cx(t pow 2 + &1) =
      z + Cx(t / (t pow 2 + &1))`
    SUBST1_TAC THENL
     [REWRITE_TAC[CX_DIV; CX_ADD; CX_POW] THEN
      SUBGOAL_THEN `~(Cx t pow 2 + Cx(&1) = Cx(&0))` MP_TAC THENL
       [REWRITE_TAC[GSYM CX_POW; GSYM CX_ADD; CX_INJ] THEN
        MP_TAC(SPEC `t:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC;
        CONV_TAC COMPLEX_FIELD];
      REWRITE_TAC[RE_ADD; IM_ADD; RE_CX; IM_CX; REAL_ADD_RID]];
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`Cx(&1) + z * Cx t * ii`; `z:complex`; `Cx t * ii`; `Cx(&1)`]) THEN
    ANTS_TAC THENL [CONV_TAC COMPLEX_RING; DISCH_THEN SUBST1_TAC] THEN
    AP_TERM_TAC THEN
    REWRITE_TAC[CNJ_MUL; CNJ_CX; CNJ_II; COMPLEX_NORM_MUL; COMPLEX_NORM_CX;
                COMPLEX_NORM_II; REAL_MUL_RID; REAL_POW2_ABS; REAL_ABS_NUM;
                REAL_POW_ONE] THEN
    SUBGOAL_THEN
     `((Cx(&1) + z * Cx t * ii) * Cx t * --ii + z * Cx(&1)) /
      Cx(t pow 2 + &1) =
      z - ii * Cx(t / (t pow 2 + &1))`
    SUBST1_TAC THENL
     [REWRITE_TAC[CX_DIV; CX_ADD; CX_POW] THEN
      SUBGOAL_THEN `~(Cx t pow 2 + Cx(&1) = Cx(&0))` MP_TAC THENL
       [REWRITE_TAC[GSYM CX_POW; GSYM CX_ADD; CX_INJ] THEN
        MP_TAC(SPEC `t:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC;
        MP_TAC COMPLEX_POW_II_2 THEN CONV_TAC COMPLEX_FIELD];
      REWRITE_TAC[RE_SUB; IM_SUB; RE_MUL_II; IM_MUL_II; RE_CX; IM_CX;
                  REAL_NEG_0; REAL_SUB_RZERO]]]);;

(* The diagonal matrices diag(e^(s + t), e^(-(s + t))).                      *)
let CBDRSA_REP_TORUS = prove
 (`!(u:complex^2^2->complex) (us:real^3->complex).
     (!q. us q = u(ring_mat2 (Cx(sqrt(q$3)))
                             (complex(q$1,q$2) / Cx(sqrt(q$3)))
                             (Cx(&0)) (Cx(inv(sqrt(q$3))))))
     ==> !s t. u(ring_mat2 (cexp(Cx s) * cexp(Cx t)) (Cx(&0)) (Cx(&0))
                           (cexp(--Cx s) * cexp(--Cx t))) =
               us(vector[&0; &0; exp(&2 * (s + t))])`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN
  ASM_REWRITE_TAC[VECTOR_3] THEN AP_TERM_TAC THEN
  SUBGOAL_THEN `sqrt(exp(&2 * (s + t))) = exp(s + t)` SUBST1_TAC THENL
   [MATCH_MP_TAC SQRT_UNIQUE THEN
    REWRITE_TAC[REAL_EXP_POS_LE; REAL_EXP_N];
    ALL_TAC] THEN
  REWRITE_TAC[RING_MAT2_EQ; GSYM REAL_EXP_NEG; CX_EXP; CX_ADD; CX_NEG;
              COMPLEX_NEG_ADD; CEXP_ADD; GSYM CX_DEF; complex_div;
              COMPLEX_MUL_LZERO]);;

(* Right multiplication of a diagonal matrix by diag(e^(i t), e^(-i t)).     *)
let CBDRSA_REP_ROTATION = prove
 (`!(u:complex^2^2->complex).
     (!m y. ~(ring_matrix_det complex_ring m = Cx(&0)) /\
            complex_row_isometry y /\
            ring_matrix_det complex_ring y = Cx(&1)
            ==> u(ring_matrix_mul complex_ring m y) = u m)
     ==> (!a d t. ~(a * d = Cx(&0))
                  ==> u(ring_mat2 (a * cexp(Cx t * ii)) (Cx(&0)) (Cx(&0))
                                  (d * cexp(--(Cx t * ii)))) =
                      u(ring_mat2 a (Cx(&0)) (Cx(&0)) d)) /\
         (!a d t. ~(a * d = Cx(&0))
                  ==> u(ring_mat2 (cexp(Cx t * ii) * a) (Cx(&0)) (Cx(&0))
                                  (cexp(--(Cx t * ii)) * d)) =
                      u(ring_mat2 a (Cx(&0)) (Cx(&0)) d))`,
  GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`ring_mat2 a (Cx(&0)) (Cx(&0)) d:complex^2^2`;
      `ring_mat2 (cexp(Cx t * ii)) (Cx(&0)) (Cx(&0))
                 (cexp(--(Cx t * ii))):complex^2^2`]) THEN
    REWRITE_TAC[COMPLEX_ROW_ISOMETRY_DIAGONAL_CEXP] THEN
    REWRITE_TAC[COMPLEX_RING_MATRIX_DET_MAT2; COMPLEX_RING_MATRIX_MUL_MAT2;
                COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO; COMPLEX_ADD_LID;
                COMPLEX_ADD_RID; COMPLEX_SUB_RZERO] THEN
    ASM_REWRITE_TAC[];
    DISCH_TAC THEN REPEAT STRIP_TAC THEN
    ONCE_REWRITE_TAC[COMPLEX_MUL_SYM] THEN ASM_SIMP_TAC[]]);;

(* ========================================================================= *)
(* The first order right derivatives of an SU(2)-invariant function along    *)
(* the six curves, at the matrices [1 z; 0 1] and at the diagonal matrices.  *)
(* us is the section function; its partials are higher_partial [i] us.       *)
(* ========================================================================= *)

let CBDRSA_HAS_VECTOR_DERIVATIVE_CONST = prove
 (`!(c:complex) (a:real^1).
     ((\t:real^1. c) has_vector_derivative Cx(&0)) (at a)`,
  REWRITE_TAC[GSYM COMPLEX_VEC_0; HAS_VECTOR_DERIVATIVE_CONST]);;

(* Along [1 0; t 1] and [1 0; i t, 1] at [1 z; 0 1].                         *)
let CBDRSA_INNER_UNIPOTENT = prove
 (`!(u:complex^2^2->complex) (us:real^3->complex).
     (!m y. ~(ring_matrix_det complex_ring m = Cx(&0)) /\
            complex_row_isometry y /\
            ring_matrix_det complex_ring y = Cx(&1)
            ==> u(ring_matrix_mul complex_ring m y) = u m) /\
     (!q. us q = u(ring_mat2 (Cx(sqrt(q$3)))
                             (complex(q$1,q$2) / Cx(sqrt(q$3)))
                             (Cx(&0)) (Cx(inv(sqrt(q$3)))))) /\
     (!q. &0 < q$3 ==> us differentiable (at q))
     ==> (!z. ((\t:real^1. u(ring_mat2 (Cx(&1) + z * Cx(drop t)) z
                                       (Cx(drop t)) (Cx(&1))))
               has_vector_derivative
               higher_partial [1] us (vector[Re z; Im z; &1]))
              (at (lift(&0)))) /\
         (!z. ((\t:real^1. u(ring_mat2 (Cx(&1) + z * Cx(drop t) * ii) z
                                       (Cx(drop t) * ii) (Cx(&1))))
               has_vector_derivative
               --(higher_partial [2] us (vector[Re z; Im z; &1])))
              (at (lift(&0))))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    REWRITE_TAC[MATCH_MP CBDRSA_REP_UNIPOTENT
                 (CONJ (CONJUNCT1 th) (CONJUNCT1(CONJUNCT2 th)))] THEN
    ASSUME_TAC(CONJUNCT2(CONJUNCT2 th))) THEN
  CONJ_TAC THEN X_GEN_TAC `z:complex` THEN
  (SUBGOAL_THEN
    `(us:real^3->complex) differentiable (at (vector[Re z; Im z; &1]))`
   ASSUME_TAC THENL
    [FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[VECTOR_3] THEN
     REAL_ARITH_TAC;
     ALL_TAC]) THENL
   [MP_TAC(ISPECL
     [`us:real^3->complex`;
      `\t:real^1. vector[Re z + drop t / (drop t pow 2 + &1); Im z;
                         inv(drop t pow 2 + &1)]:real^3`;
      `vector[Re z; Im z; &1]:real^3`; `vector[&1; &0; &0]:real^3`;
      `lift(&0)`] HAS_VECTOR_DERIVATIVE_CURVE_FRECHET);
    MP_TAC(ISPECL
     [`us:real^3->complex`;
      `\t:real^1. vector[Re z; Im z - drop t / (drop t pow 2 + &1);
                         inv(drop t pow 2 + &1)]:real^3`;
      `vector[Re z; Im z; &1]:real^3`; `vector[&0; -- &1; &0]:real^3`;
      `lift(&0)`] HAS_VECTOR_DERIVATIVE_CURVE_FRECHET)] THEN
  ASM_SIMP_TAC[FRECHET_DERIVATIVE_VECTOR_3; COMPLEX_CMUL; CX_NEG;
               COMPLEX_MUL_LID; COMPLEX_MUL_LNEG] THEN
  DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[LIFT_DROP] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
    REWRITE_TAC[REAL_ADD_RID];
    CBDRSA_CURVE_3_TAC THEN CONV_TAC NUM_REDUCE_CONV THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN REWRITE_TAC[];
    REWRITE_TAC[LIFT_DROP] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
    REWRITE_TAC[REAL_SUB_RZERO];
    CBDRSA_CURVE_3_TAC THEN CONV_TAC NUM_REDUCE_CONV THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN REWRITE_TAC[]]);;

(* Along diag(e^t, e^-t) at diag(e^s, e^-s) and at the identity.             *)
let CBDRSA_INNER_TORUS = prove
 (`!(u:complex^2^2->complex) (us:real^3->complex).
     (!q. us q = u(ring_mat2 (Cx(sqrt(q$3)))
                             (complex(q$1,q$2) / Cx(sqrt(q$3)))
                             (Cx(&0)) (Cx(inv(sqrt(q$3)))))) /\
     (!q. &0 < q$3 ==> us differentiable (at q))
     ==> (!s. ((\t:real^1. u(ring_mat2 (cexp(Cx s) * cexp(Cx(drop t)))
                                       (Cx(&0)) (Cx(&0))
                                       (cexp(--Cx s) * cexp(--Cx(drop t)))))
               has_vector_derivative
               Cx(&2 * exp(&2 * s)) *
               higher_partial [3] us (vector[&0; &0; exp(&2 * s)]))
              (at (lift(&0)))) /\
         ((\t:real^1. u(ring_mat2 (cexp(Cx(drop t))) (Cx(&0)) (Cx(&0))
                                  (cexp(--Cx(drop t)))))
          has_vector_derivative
          Cx(&2) * higher_partial [3] us (vector[&0; &0; &1]))
         (at (lift(&0)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [X_GEN_TAC `s:real` THEN
    FIRST_X_ASSUM(fun th ->
      REWRITE_TAC[MATCH_MP CBDRSA_REP_TORUS th]) THEN
    SUBGOAL_THEN
     `(us:real^3->complex) differentiable
      (at (vector[&0; &0; exp(&2 * s)]))`
    ASSUME_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN
      REWRITE_TAC[VECTOR_3; REAL_EXP_POS_LT];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`us:real^3->complex`;
      `\t:real^1. vector[&0; &0; exp(&2 * (s + drop t))]:real^3`;
      `vector[&0; &0; exp(&2 * s)]:real^3`;
      `vector[&0; &0; &2 * exp(&2 * s)]:real^3`;
      `lift(&0)`] HAS_VECTOR_DERIVATIVE_CURVE_FRECHET) THEN
    ASM_SIMP_TAC[FRECHET_DERIVATIVE_VECTOR_3; COMPLEX_CMUL] THEN
    DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [REWRITE_TAC[LIFT_DROP; REAL_ADD_RID];
      CBDRSA_CURVE_3_TAC THEN REWRITE_TAC[REAL_ADD_RID] THEN
      REAL_ARITH_TAC];
    DISCH_THEN(MP_TAC o SPEC `&0`) THEN
    REWRITE_TAC[CEXP_0; COMPLEX_NEG_0; COMPLEX_MUL_LID; REAL_MUL_RZERO;
                REAL_EXP_0; REAL_MUL_RID]]);;

(* Along diag(e^(i t), e^(-i t)): the function does not change; and along    *)
(* diag(e^t, e^-t) at diag(e^(i s), e^(-i s)).                               *)
let CBDRSA_INNER_ROTATION = prove
 (`!(u:complex^2^2->complex) (us:real^3->complex).
     (!m y. ~(ring_matrix_det complex_ring m = Cx(&0)) /\
            complex_row_isometry y /\
            ring_matrix_det complex_ring y = Cx(&1)
            ==> u(ring_matrix_mul complex_ring m y) = u m) /\
     (!q. us q = u(ring_mat2 (Cx(sqrt(q$3)))
                             (complex(q$1,q$2) / Cx(sqrt(q$3)))
                             (Cx(&0)) (Cx(inv(sqrt(q$3)))))) /\
     (!q. &0 < q$3 ==> us differentiable (at q))
     ==> (!s. ((\t:real^1. u(ring_mat2
                 (cexp(Cx s) * cexp(Cx(drop t) * ii)) (Cx(&0)) (Cx(&0))
                 (cexp(--Cx s) * cexp(--(Cx(drop t) * ii)))))
               has_vector_derivative Cx(&0)) (at (lift(&0)))) /\
         (!s. ((\t:real^1. u(ring_mat2
                 (cexp(Cx s * ii) * cexp(Cx(drop t) * ii)) (Cx(&0)) (Cx(&0))
                 (cexp(--(Cx s * ii)) * cexp(--(Cx(drop t) * ii)))))
               has_vector_derivative Cx(&0)) (at (lift(&0)))) /\
         ((\t:real^1. u(ring_mat2 (cexp(Cx(drop t) * ii)) (Cx(&0)) (Cx(&0))
                                  (cexp(--(Cx(drop t) * ii)))))
          has_vector_derivative Cx(&0)) (at (lift(&0))) /\
         (!s. ((\t:real^1. u(ring_mat2
                 (cexp(Cx s * ii) * cexp(Cx(drop t))) (Cx(&0)) (Cx(&0))
                 (cexp(--(Cx s * ii)) * cexp(--Cx(drop t)))))
               has_vector_derivative
               Cx(&2) * higher_partial [3] us (vector[&0; &0; &1]))
              (at (lift(&0))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDRSA_REP_ROTATION) THEN
  MP_TAC(SPECL [`u:complex^2^2->complex`; `us:real^3->complex`]
    CBDRSA_INNER_TORUS) THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(ASSUME_TAC o CONJUNCT2)] THEN
  SUBGOAL_THEN
   `(!s t. (u:complex^2^2->complex)
             (ring_mat2 (cexp(Cx s) * cexp(Cx t * ii)) (Cx(&0)) (Cx(&0))
                        (cexp(--Cx s) * cexp(--(Cx t * ii)))) =
           u(ring_mat2 (cexp(Cx s)) (Cx(&0)) (Cx(&0)) (cexp(--Cx s)))) /\
    (!s t. u(ring_mat2 (cexp(Cx s * ii) * cexp(Cx t * ii)) (Cx(&0)) (Cx(&0))
                       (cexp(--(Cx s * ii)) * cexp(--(Cx t * ii)))) =
           u(ring_mat2 (cexp(Cx s * ii)) (Cx(&0)) (Cx(&0))
                       (cexp(--(Cx s * ii))))) /\
    (!t. u(ring_mat2 (cexp(Cx t * ii)) (Cx(&0)) (Cx(&0))
                     (cexp(--(Cx t * ii)))) =
         u(ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(&0)) (Cx(&1)))) /\
    (!s t. u(ring_mat2 (cexp(Cx s * ii) * cexp(Cx t)) (Cx(&0)) (Cx(&0))
                       (cexp(--(Cx s * ii)) * cexp(--Cx t))) =
           u(ring_mat2 (cexp(Cx t)) (Cx(&0)) (Cx(&0)) (cexp(--Cx t))))`
  (fun th -> REWRITE_TAC[th; CBDRSA_HAS_VECTOR_DERIVATIVE_CONST]) THENL
   [REPEAT CONJ_TAC THEN REPEAT GEN_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[COMPLEX_ENTIRE; CEXP_NZ];
      FIRST_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[COMPLEX_ENTIRE; CEXP_NZ];
      FIRST_ASSUM(MP_TAC o SPECL [`Cx(&1)`; `Cx(&1)`; `t:real`]) THEN
      REWRITE_TAC[COMPLEX_MUL_LID; COMPLEX_MUL_RID; CX_INJ; REAL_OF_NUM_EQ;
                  ARITH];
      FIRST_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[COMPLEX_ENTIRE; CEXP_NZ]];
    ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* The second derivatives: the first order expressions along the two lines   *)
(* through (0,0,1) and along the curve (0,0,e^(2 t)), in the shapes in which *)
(* the two Casimir operators produce them.                                   *)
(* ========================================================================= *)

let CBDRSA_DERIVATIVE_OR_ZERO_CONST = prove
 (`!(c:complex) (a:real^1).
     (if (\t:real^1. c) differentiable (at a)
      then vector_derivative (\t:real^1. c) (at a) else Cx(&0)) = Cx(&0)`,
  REWRITE_TAC[DIFFERENTIABLE_CONST; VECTOR_DERIVATIVE_CONST_AT;
              COMPLEX_VEC_0]);;

(* A function along the two coordinate lines through (0,0,1).                *)
let CBDRSA_LINES = prove
 (`!(f:real^3->complex).
     f differentiable (at (vector[&0; &0; &1]))
     ==> ((\t:real^1. f(vector[drop t; &0; &1])) has_vector_derivative
          higher_partial [1] f (vector[&0; &0; &1])) (at (lift(&0))) /\
         ((\t:real^1. f(vector[&0; drop t; &1])) has_vector_derivative
          higher_partial [2] f (vector[&0; &0; &1])) (at (lift(&0)))`,
  GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`f:real^3->complex`; `\t:real^1. vector[drop t; &0; &1]:real^3`;
      `vector[&0; &0; &1]:real^3`; `vector[&1; &0; &0]:real^3`;
      `lift(&0)`] HAS_VECTOR_DERIVATIVE_CURVE_FRECHET);
    MP_TAC(ISPECL
     [`f:real^3->complex`; `\t:real^1. vector[&0; drop t; &1]:real^3`;
      `vector[&0; &0; &1]:real^3`; `vector[&0; &1; &0]:real^3`;
      `lift(&0)`] HAS_VECTOR_DERIVATIVE_CURVE_FRECHET)] THEN
  ASM_SIMP_TAC[FRECHET_DERIVATIVE_VECTOR_3; COMPLEX_CMUL; COMPLEX_MUL_LID]
  THEN
  DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[LIFT_DROP];
    CBDRSA_CURVE_3_TAC THEN REAL_ARITH_TAC;
    REWRITE_TAC[LIFT_DROP];
    CBDRSA_CURVE_3_TAC THEN REAL_ARITH_TAC]);;

(* The combinations (A - i (-B)) / 2 and (A + i (-B)) / 2 along the lines.   *)
let CBDRSA_OUTER_LINES = prove
 (`!(f1:real^3->complex) (f2:real^3->complex).
     f1 differentiable (at (vector[&0; &0; &1])) /\
     f2 differentiable (at (vector[&0; &0; &1]))
     ==> ((\t:real^1. Cx(&1 / &2) *
                      (f1(vector[drop t; &0; &1]) -
                       ii * --(f2(vector[drop t; &0; &1]))))
          has_vector_derivative
          Cx(&1 / &2) *
          (higher_partial [1] f1 (vector[&0; &0; &1]) -
           ii * --(higher_partial [1] f2 (vector[&0; &0; &1]))))
         (at (lift(&0))) /\
         ((\t:real^1. Cx(&1 / &2) *
                      (f1(vector[&0; drop t; &1]) -
                       ii * --(f2(vector[&0; drop t; &1]))))
          has_vector_derivative
          Cx(&1 / &2) *
          (higher_partial [2] f1 (vector[&0; &0; &1]) -
           ii * --(higher_partial [2] f2 (vector[&0; &0; &1]))))
         (at (lift(&0))) /\
         ((\t:real^1. Cx(&1 / &2) *
                      (f1(vector[drop t; &0; &1]) +
                       ii * --(f2(vector[drop t; &0; &1]))))
          has_vector_derivative
          Cx(&1 / &2) *
          (higher_partial [1] f1 (vector[&0; &0; &1]) +
           ii * --(higher_partial [1] f2 (vector[&0; &0; &1]))))
         (at (lift(&0))) /\
         ((\t:real^1. Cx(&1 / &2) *
                      (f1(vector[&0; drop t; &1]) +
                       ii * --(f2(vector[&0; drop t; &1]))))
          has_vector_derivative
          Cx(&1 / &2) *
          (higher_partial [2] f1 (vector[&0; &0; &1]) +
           ii * --(higher_partial [2] f2 (vector[&0; &0; &1]))))
         (at (lift(&0)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN(STRIP_ASSUME_TAC o MATCH_MP CBDRSA_LINES)) THEN
  REPEAT CONJ_TAC THEN
  MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_COMPLEX_LMUL THENL
   [MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_SUB;
    MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_SUB;
    MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_ADD;
    MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_ADD] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_COMPLEX_LMUL THEN
  MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_NEG THEN ASM_REWRITE_TAC[]);;

(* The product e^(2 t) f(0,0,e^(2 t)).                                       *)
let CBDRSA_OUTER_TORUS = prove
 (`!(f:real^3->complex).
     f differentiable (at (vector[&0; &0; &1]))
     ==> ((\t:real^1. Cx(&1 / &2) *
                      (Cx(&2 * exp(&2 * drop t)) *
                       f(vector[&0; &0; exp(&2 * drop t)])))
          has_vector_derivative
          Cx(&2) * higher_partial [3] f (vector[&0; &0; &1]) +
          Cx(&2) * f(vector[&0; &0; &1])) (at (lift(&0)))`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `((\q:real^3. Cx(q$3) * (f:real^3->complex) q) has_derivative
     (\h. Cx((vector[&0; &0; &1]:real^3)$3) *
          frechet_derivative f (at (vector[&0; &0; &1])) h +
          Cx(h$3) * f(vector[&0; &0; &1]))) (at (vector[&0; &0; &1]))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC HAS_DERIVATIVE_COMPONENT_COMPLEX_MUL THEN
    REWRITE_TAC[ETA_AX] THEN ASM_REWRITE_TAC[GSYM FRECHET_DERIVATIVE_WORKS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\t:real^1. Cx(&1 / &2) *
                (Cx(&2 * exp(&2 * drop t)) *
                 (f:real^3->complex)(vector[&0; &0; exp(&2 * drop t)]))) =
    (\t. Cx(exp(&2 * drop t)) * f(vector[&0; &0; exp(&2 * drop t)]))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; CX_MUL] THEN GEN_TAC THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\q:real^3. Cx(q$3) * (f:real^3->complex) q`;
    `\t:real^1. vector[&0; &0; exp(&2 * drop t)]:real^3`;
    `vector[&0; &0; &1]:real^3`; `vector[&0; &0; &2]:real^3`;
    `lift(&0)`] HAS_VECTOR_DERIVATIVE_CURVE_FRECHET) THEN
  REWRITE_TAC[VECTOR_3] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REWRITE_TAC[LIFT_DROP; REAL_MUL_RZERO; REAL_EXP_0];
      CBDRSA_CURVE_3_TAC THEN REWRITE_TAC[REAL_MUL_RZERO; REAL_EXP_0] THEN
      REAL_ARITH_TAC;
      FIRST_ASSUM(ACCEPT_TAC o MATCH_MP HAS_DERIVATIVE_IMP_DIFFERENTIABLE)];
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o MATCH_MP FRECHET_DERIVATIVE_AT) THEN
  REWRITE_TAC[VECTOR_3] THEN
  ASM_SIMP_TAC[FRECHET_DERIVATIVE_VECTOR_3; COMPLEX_CMUL; COMPLEX_MUL_LID]);;

(* ========================================================================= *)
(* The two Casimir operators at the identity matrix of a right SU(2)-        *)
(* invariant function u, in terms of the partials of its section function    *)
(* us at (0,0,1): -(1/4) (us_11 + us_22 + us_33 - us_3).                     *)
(* ========================================================================= *)

let CBDRSA_CASIMIR_IDENTITY = prove
 (`!(u:complex^2^2->complex) (us:real^3->complex).
     (!m y. ~(ring_matrix_det complex_ring m = Cx(&0)) /\
            complex_row_isometry y /\
            ring_matrix_det complex_ring y = Cx(&1)
            ==> u(ring_matrix_mul complex_ring m y) = u m) /\
     (!q. us q = u(ring_mat2 (Cx(sqrt(q$3)))
                             (complex(q$1,q$2) / Cx(sqrt(q$3)))
                             (Cx(&0)) (Cx(inv(sqrt(q$3)))))) /\
     (!q. &0 < q$3 ==> us differentiable (at q)) /\
     higher_partial [1] us differentiable (at (vector[&0; &0; &1])) /\
     higher_partial [2] us differentiable (at (vector[&0; &0; &1])) /\
     higher_partial [3] us differentiable (at (vector[&0; &0; &1])) /\
     higher_partial [1; 2] us (vector[&0; &0; &1]) =
     higher_partial [2; 1] us (vector[&0; &0; &1])
     ==> local_casimir_hol u
           (ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(&0)) (Cx(&1))) =
         --Cx(&1 / &4) *
         (higher_partial [1; 1] us (vector[&0; &0; &1]) +
          higher_partial [2; 2] us (vector[&0; &0; &1]) +
          higher_partial [3; 3] us (vector[&0; &0; &1]) -
          higher_partial [3] us (vector[&0; &0; &1])) /\
         local_casimir_bar u
           (ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(&0)) (Cx(&1))) =
         --Cx(&1 / &4) *
         (higher_partial [1; 1] us (vector[&0; &0; &1]) +
          higher_partial [2; 2] us (vector[&0; &0; &1]) +
          higher_partial [3; 3] us (vector[&0; &0; &1]) -
          higher_partial [3] us (vector[&0; &0; &1]))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`u:complex^2^2->complex`; `us:real^3->complex`]
    CBDRSA_INNER_UNIPOTENT) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(LABEL_TAC "iu" o CBDRSA_OR_ZERO_RULE)] THEN
  MP_TAC(SPECL [`u:complex^2^2->complex`; `us:real^3->complex`]
    CBDRSA_INNER_TORUS) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(LABEL_TAC "it" o CBDRSA_OR_ZERO_RULE)] THEN
  MP_TAC(SPECL [`u:complex^2^2->complex`; `us:real^3->complex`]
    CBDRSA_INNER_ROTATION) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(LABEL_TAC "ir" o CBDRSA_OR_ZERO_RULE)] THEN
  MP_TAC(ISPECL [`higher_partial [1] (us:real^3->complex)`;
                 `higher_partial [2] (us:real^3->complex)`]
    CBDRSA_OUTER_LINES) THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(LABEL_TAC "ol" o CBDRSA_OR_ZERO_RULE)] THEN
  MP_TAC(ISPEC `higher_partial [3] (us:real^3->complex)`
    CBDRSA_OUTER_TORUS) THEN
  ANTS_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(LABEL_TAC "ot" o CBDRSA_OR_ZERO_RULE)] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[local_casimir_hol]; REWRITE_TAC[local_casimir_bar]] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[COMPLEX_RING_MATRIX_MUL_MAT2; COMPLEX_MUL_LID; COMPLEX_MUL_RID;
              COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO; COMPLEX_ADD_LID;
              COMPLEX_ADD_RID] THEN
  USE_THEN "iu" (fun t1 -> USE_THEN "it" (fun t2 -> USE_THEN "ir" (fun t3 ->
    REWRITE_TAC[t1; t2; t3]))) THEN
  REWRITE_TAC[COMPLEX_MUL_RZERO; COMPLEX_SUB_RZERO; COMPLEX_ADD_RID; RE_CX;
              IM_CX; RE_MUL_CX; IM_MUL_CX; RE_II; IM_II; REAL_MUL_RZERO;
              REAL_MUL_RID; CBDRSA_DERIVATIVE_OR_ZERO_CONST] THEN
  USE_THEN "ol" (fun t1 -> USE_THEN "ot" (fun t2 -> REWRITE_TAC[t1; t2])) THEN
  REWRITE_TAC[GSYM HIGHER_PARTIAL_APPEND; APPEND] THEN
  UNDISCH_TAC
   `higher_partial [1; 2] (us:real^3->complex) (vector[&0; &0; &1]) =
    higher_partial [2; 1] us (vector[&0; &0; &1])` THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC COMPLEX_POW_II_2 THEN CONV_TAC COMPLEX_RING);;

(* The open half space of real^3.                                            *)
let CBDRSA_OPEN_HALFSPACE = prove
 (`open {x:real^3 | &0 < x$3}`,
  REWRITE_TAC[GSYM real_gt; OPEN_HALFSPACE_COMPONENT_GT]);;

(* ========================================================================= *)
(* The section function of a smooth function on GL2(C) is twice              *)
(* differentiable on the half space, with a symmetric (1,2) derivative.      *)
(* First for a general smooth f on an open set of real^8 and a chart bv of   *)
(* the half space with derivative bd whose values at basis 1, basis 2 are    *)
(* multiples of basis 3, basis 4 by 1 / sqrt(x$3); then for the coordinates  *)
(* of [sqrt y, x / sqrt y; 0, 1 / sqrt y].                                   *)
(* ========================================================================= *)

let CBDRSA_CHART_C2 = prove
 (`!(f:real^8->complex) (bv:real^3->real^8) (bd:real^3->real^3->real^8) s.
     open s /\ smooth_on s f /\
     (!x. &0 < x$3 ==> bv x IN s /\ (bv has_derivative bd x) (at x)) /\
     (!x h. &0 < x$3 ==> (\x. bd x h) differentiable (at x)) /\
     (!x. bd x (basis 1) = inv(sqrt(x$3)) % basis 3 /\
          bd x (basis 2) = inv(sqrt(x$3)) % basis 4)
     ==> !p. &0 < p$3
             ==> (\x. f(bv x)) differentiable (at p) /\
                 (!i. higher_partial [i] (\x. f(bv x)) differentiable (at p))
                   /\
                 higher_partial [1; 2] (\x. f(bv x)) p =
                 higher_partial [2; 1] (\x. f(bv x)) p`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "b1") (CONJUNCTS_THEN2 (LABEL_TAC "b2")
     (LABEL_TAC "b3"))))) THEN
  X_GEN_TAC `p:real^3` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`f:real^8->complex`; `bv:real^3->real^8`; `bd:real^3->real^3->real^8`;
    `s:real^8->bool`; `{x:real^3 | &0 < x$3}`]
   SMOOTH_ON_COMPOSE_TWICE_DIFFERENTIABLE) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM; CBDRSA_OPEN_HALFSPACE] THEN
  DISCH_THEN(LABEL_TAC "c") THEN
  SUBGOAL_THEN `!z. z IN s ==> (f:real^8->complex) differentiable (at z)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_ON_IMP_DIFFERENTIABLE_AT THEN
    EXISTS_TAC `s:real^8->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m z. 1 <= m /\ m <= 8 /\ z IN s
          ==> higher_partial [m] (f:real^8->complex) differentiable (at z)`
  (LABEL_TAC "hp") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_ON_IMP_DIFFERENTIABLE_AT THEN
    EXISTS_TAC `s:real^8->bool` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SMOOTH_ON_HIGHER_PARTIAL THEN
    ASM_REWRITE_TAC[ALL; DIMINDEX_8_LOCAL];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[];
    REWRITE_TAC[higher_partial] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i m k n.
      1 <= m /\ m <= 8 /\
      (!x. (bd:real^3->real^3->real^8) x (basis i) =
           inv(sqrt(x$3)) % basis m) /\
      bd (p:real^3) (basis k) = inv(sqrt(p$3)) % basis n /\
      (basis k:real^3)$3 = &0
      ==> frechet_derivative
            (\x. frechet_derivative (\x. (f:real^8->complex)(bv x)) (at x)
                   (basis i)) (at p) (basis k) =
          inv(sqrt(p$3)) %
          (inv(sqrt(p$3)) % higher_partial [n] (higher_partial [m] f) (bv p))`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `frechet_derivative
        (\x. frechet_derivative (\x. (f:real^8->complex)(bv x)) (at x)
               (basis i)) (at (p:real^3)) =
      frechet_derivative
        (\x. inv(sqrt(x$3)) % higher_partial [m] f (bv x)) (at p)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC FRECHET_DERIVATIVE_TRANSFORM_WITHIN_OPEN THEN
      EXISTS_TAC `{x:real^3 | &0 < x$3}` THEN
      ASM_REWRITE_TAC[IN_ELIM_THM; CBDRSA_OPEN_HALFSPACE] THEN
      X_GEN_TAC `y:real^3` THEN DISCH_TAC THEN
      USE_THEN "c" (MP_TAC o SPECL [`y:real^3`; `basis i:real^3`]) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(SUBST1_TAC o CONJUNCT1 o CONJUNCT2) THEN
      ASM_REWRITE_TAC[higher_partial] THEN MATCH_MP_TAC LINEAR_CMUL THEN
      MATCH_MP_TAC LINEAR_FRECHET_DERIVATIVE THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`\x:real^3. inv(sqrt(x$3))`;
      `\h:real^3. (--inv(sqrt((p:real^3)$3) pow 2) *
                   inv(&2 * sqrt(p$3))) * h$3`;
      `\x:real^3. higher_partial [m] (f:real^8->complex) (bv x)`;
      `\h:real^3. frechet_derivative (higher_partial [m] (f:real^8->complex))
                    (at (bv (p:real^3))) (bd p h)`;
      `p:real^3`] HAS_DERIVATIVE_MUL_AT) THEN
    REWRITE_TAC[o_DEF] THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [MP_TAC(ISPECL
         [`\y:real. inv(sqrt y)`;
          `--inv(sqrt((p:real^3)$3) pow 2) * inv(&2 * sqrt(p$3))`;
          `3`; `p:real^3`] HAS_DERIVATIVE_LIFT_COMPONENT_COMPOSE) THEN
        ASM_SIMP_TAC[HAS_REAL_DERIVATIVE_INV_SQRT];
        MP_TAC(ISPECL
         [`bv:real^3->real^8`; `higher_partial [m] (f:real^8->complex)`;
          `(bd:real^3->real^3->real^8) p`;
          `frechet_derivative (higher_partial [m] (f:real^8->complex))
             (at (bv (p:real^3)))`;
          `p:real^3`] DIFF_CHAIN_AT) THEN
        REWRITE_TAC[o_DEF; GSYM FRECHET_DERIVATIVE_WORKS] THEN
        DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM o MATCH_MP FRECHET_DERIVATIVE_AT) THEN
    ASM_REWRITE_TAC[REAL_MUL_RZERO; VECTOR_MUL_LZERO; VECTOR_ADD_RID] THEN
    AP_TERM_TAC THEN REWRITE_TAC[higher_partial] THEN
    MATCH_MP_TAC LINEAR_CMUL THEN MATCH_MP_TAC LINEAR_FRECHET_DERIVATIVE THEN
    USE_THEN "hp" (MP_TAC o SPECL [`m:num`; `(bv:real^3->real^8) p`]) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; REWRITE_TAC[higher_partial]];
    ALL_TAC] THEN
  REWRITE_TAC[higher_partial] THEN
  FIRST_ASSUM(MP_TAC o SPECL [`2`; `4`; `1`; `3`]) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`1`; `3`; `2`; `4`]) THEN
  ASM_SIMP_TAC[BASIS_COMPONENT; DIMINDEX_3; ARITH] THEN
  REPEAT(DISCH_THEN SUBST1_TAC) THEN
  REPEAT AP_TERM_TAC THEN
  REWRITE_TAC[GSYM HIGHER_PARTIAL_APPEND; APPEND] THEN
  MATCH_MP_TAC HIGHER_PARTIAL_SWAP THEN
  EXISTS_TAC `s:real^8->bool` THEN
  ASM_SIMP_TAC[DIMINDEX_8_LOCAL; ARITH]);;

(* The coordinates in real^8 of [sqrt y, x / sqrt y; 0, 1 / sqrt y], with    *)
(* q = (Re x, Im x, y): their derivative, its differentiability, and its     *)
(* values at the vectors with third component 0.                             *)

let CBDRSA_REAL_DIFFERENTIABLE_TAC =
  REAL_DIFFERENTIABLE_TAC THEN
  ASM_SIMP_TAC[REAL_ENTIRE; REAL_POW_EQ_0; SQRT_EQ_0; REAL_OF_NUM_EQ; ARITH;
               REAL_LT_IMP_NZ];;

let CBDRSA_SECTION_COORDS_DERIVATIVE = prove
 (`!q:real^3.
     &0 < q$3
     ==> ((\x:real^3. vector[sqrt(x$3); &0; x$1 * inv(sqrt(x$3));
                             x$2 * inv(sqrt(x$3)); &0; &0; inv(sqrt(x$3));
                             &0]:real^8)
          has_derivative
          (\h:real^3. vector
             [inv(&2 * sqrt(q$3)) * h$3;
              &0;
              q$1 * (--inv(sqrt(q$3) pow 2) * inv(&2 * sqrt(q$3))) * h$3 +
              &1 * h$1 * inv(sqrt(q$3));
              q$2 * (--inv(sqrt(q$3) pow 2) * inv(&2 * sqrt(q$3))) * h$3 +
              &1 * h$2 * inv(sqrt(q$3));
              &0; &0;
              (--inv(sqrt(q$3) pow 2) * inv(&2 * sqrt(q$3))) * h$3;
              &0])) (at q)`,
  X_GEN_TAC `q:real^3` THEN DISCH_TAC THEN
  ONCE_REWRITE_TAC[HAS_DERIVATIVE_COMPONENTWISE_AT] THEN
  REWRITE_TAC[DIMINDEX_8_LOCAL; FORALL_8_LOCAL; VECTOR_8_LOCAL] THEN
  REWRITE_TAC[LIFT_NUM; HAS_DERIVATIVE_CONST] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`sqrt`; `inv(&2 * sqrt((q:real^3)$3))`; `3`; `q:real^3`]
      HAS_DERIVATIVE_LIFT_COMPONENT_COMPOSE) THEN
    ASM_SIMP_TAC[HAS_REAL_DERIVATIVE_SQRT];
    MP_TAC(ISPECL
     [`\x:real. x`; `&1`; `\y:real. inv(sqrt y)`;
      `--inv(sqrt((q:real^3)$3) pow 2) * inv(&2 * sqrt(q$3))`;
      `1`; `3`; `q:real^3`] HAS_DERIVATIVE_LIFT_COMPONENT_MUL) THEN
    ASM_SIMP_TAC[HAS_REAL_DERIVATIVE_ID; HAS_REAL_DERIVATIVE_INV_SQRT];
    MP_TAC(ISPECL
     [`\x:real. x`; `&1`; `\y:real. inv(sqrt y)`;
      `--inv(sqrt((q:real^3)$3) pow 2) * inv(&2 * sqrt(q$3))`;
      `2`; `3`; `q:real^3`] HAS_DERIVATIVE_LIFT_COMPONENT_MUL) THEN
    ASM_SIMP_TAC[HAS_REAL_DERIVATIVE_ID; HAS_REAL_DERIVATIVE_INV_SQRT];
    MP_TAC(ISPECL
     [`\y:real. inv(sqrt y)`;
      `--inv(sqrt((q:real^3)$3) pow 2) * inv(&2 * sqrt(q$3))`;
      `3`; `q:real^3`] HAS_DERIVATIVE_LIFT_COMPONENT_COMPOSE) THEN
    ASM_SIMP_TAC[HAS_REAL_DERIVATIVE_INV_SQRT]]);;

let CBDRSA_SECTION_COORDS_SECOND = prove
 (`!(q:real^3) (h:real^3).
     &0 < q$3
     ==> (\x:real^3. vector
             [inv(&2 * sqrt(x$3)) * h$3;
              &0;
              x$1 * (--inv(sqrt(x$3) pow 2) * inv(&2 * sqrt(x$3))) * h$3 +
              &1 * h$1 * inv(sqrt(x$3));
              x$2 * (--inv(sqrt(x$3) pow 2) * inv(&2 * sqrt(x$3))) * h$3 +
              &1 * h$2 * inv(sqrt(x$3));
              &0; &0;
              (--inv(sqrt(x$3) pow 2) * inv(&2 * sqrt(x$3))) * h$3;
              &0]:real^8) differentiable (at q)`,
  REPEAT STRIP_TAC THEN
  ONCE_REWRITE_TAC[DIFFERENTIABLE_COMPONENTWISE_AT] THEN
  REWRITE_TAC[DIMINDEX_8_LOCAL; FORALL_8_LOCAL; VECTOR_8_LOCAL] THEN
  REWRITE_TAC[LIFT_NUM; DIFFERENTIABLE_CONST] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC(REWRITE_RULE[] (ISPECL
     [`\y:real. inv(&2 * sqrt y) * (h:real^3)$3`; `3`; `q:real^3`]
     DIFFERENTIABLE_LIFT_COMPONENT_COMPOSE)) THEN
    CBDRSA_REAL_DIFFERENTIABLE_TAC;
    REWRITE_TAC[LIFT_ADD] THEN MATCH_MP_TAC DIFFERENTIABLE_ADD THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC(REWRITE_RULE[] (ISPECL
       [`\y:real. (--inv(sqrt y pow 2) * inv(&2 * sqrt y)) * (h:real^3)$3`;
        `1`; `3`; `q:real^3`] DIFFERENTIABLE_LIFT_COMPONENT_MUL)) THEN
      CBDRSA_REAL_DIFFERENTIABLE_TAC;
      MATCH_MP_TAC(REWRITE_RULE[] (ISPECL
       [`\y:real. &1 * (h:real^3)$1 * inv(sqrt y)`; `3`; `q:real^3`]
       DIFFERENTIABLE_LIFT_COMPONENT_COMPOSE)) THEN
      CBDRSA_REAL_DIFFERENTIABLE_TAC];
    REWRITE_TAC[LIFT_ADD] THEN MATCH_MP_TAC DIFFERENTIABLE_ADD THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC(REWRITE_RULE[] (ISPECL
       [`\y:real. (--inv(sqrt y pow 2) * inv(&2 * sqrt y)) * (h:real^3)$3`;
        `2`; `3`; `q:real^3`] DIFFERENTIABLE_LIFT_COMPONENT_MUL)) THEN
      CBDRSA_REAL_DIFFERENTIABLE_TAC;
      MATCH_MP_TAC(REWRITE_RULE[] (ISPECL
       [`\y:real. &1 * (h:real^3)$2 * inv(sqrt y)`; `3`; `q:real^3`]
       DIFFERENTIABLE_LIFT_COMPONENT_COMPOSE)) THEN
      CBDRSA_REAL_DIFFERENTIABLE_TAC];
    MATCH_MP_TAC(REWRITE_RULE[] (ISPECL
     [`\y:real. (--inv(sqrt y pow 2) * inv(&2 * sqrt y)) * (h:real^3)$3`;
      `3`; `q:real^3`] DIFFERENTIABLE_LIFT_COMPONENT_COMPOSE)) THEN
    CBDRSA_REAL_DIFFERENTIABLE_TAC]);;

let CBDRSA_SECTION_COORDS_BASIS = prove
 (`!(q:real^3) (h:real^3).
     h$3 = &0
     ==> (vector
           [inv(&2 * sqrt(q$3)) * h$3;
            &0;
            q$1 * (--inv(sqrt(q$3) pow 2) * inv(&2 * sqrt(q$3))) * h$3 +
            &1 * h$1 * inv(sqrt(q$3));
            q$2 * (--inv(sqrt(q$3) pow 2) * inv(&2 * sqrt(q$3))) * h$3 +
            &1 * h$2 * inv(sqrt(q$3));
            &0; &0;
            (--inv(sqrt(q$3) pow 2) * inv(&2 * sqrt(q$3))) * h$3;
            &0]:real^8) =
         (h$1 * inv(sqrt(q$3))) % basis 3 + (h$2 * inv(sqrt(q$3))) % basis 4`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[CART_EQ; DIMINDEX_8_LOCAL; FORALL_8_LOCAL; VECTOR_8_LOCAL;
               VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT; BASIS_COMPONENT;
               ARITH] THEN
  REAL_ARITH_TAC);;

(* The section function v(q) = wf [sqrt y, x / sqrt y; 0, 1 / sqrt y] of a   *)
(* function wf that is smooth on the invertible matrices (in the eight real  *)
(* coordinates).                                                             *)

let CBDRSA_SECTION_C2 = prove
 (`!(wf:complex^2^2->complex) (v:real^3->complex) (p:real^3).
     smooth_on
       {x:real^8 | ~(ring_matrix_det complex_ring
                       (ring_mat2 (complex(x$1,x$2)) (complex(x$3,x$4))
                                  (complex(x$5,x$6)) (complex(x$7,x$8))
                        :complex^2^2) = Cx(&0))}
       (\x:real^8. wf (ring_mat2 (complex(x$1,x$2)) (complex(x$3,x$4))
                                 (complex(x$5,x$6)) (complex(x$7,x$8))
                       :complex^2^2)) /\
     (!q. v q = wf(ring_mat2 (Cx(sqrt(q$3)))
                             (complex(q$1,q$2) / Cx(sqrt(q$3)))
                             (Cx(&0)) (Cx(inv(sqrt(q$3)))))) /\
     &0 < p$3
     ==> v differentiable (at p) /\
         (!i. higher_partial [i] v differentiable (at p)) /\
         higher_partial [1; 2] v p = higher_partial [2; 1] v p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(v:real^3->complex) =
    (\x. (\x:real^8. (wf:complex^2^2->complex)
            (ring_mat2 (complex(x$1,x$2)) (complex(x$3,x$4))
                       (complex(x$5,x$6)) (complex(x$7,x$8))
             :complex^2^2))
         ((\x:real^3. vector[sqrt(x$3); &0; x$1 * inv(sqrt(x$3));
                             x$2 * inv(sqrt(x$3)); &0; &0; inv(sqrt(x$3));
                             &0]:real^8) x))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; VECTOR_8_LOCAL] THEN GEN_TAC THEN
    ASM_REWRITE_TAC[] THEN AP_TERM_TAC THEN
    REWRITE_TAC[RING_MAT2_EQ; COMPLEX_EQ; RE; IM; RE_CX; IM_CX; RE_DIV_CX;
                IM_DIV_CX; real_div];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\x:real^8. (wf:complex^2^2->complex)
        (ring_mat2 (complex(x$1,x$2)) (complex(x$3,x$4))
                   (complex(x$5,x$6)) (complex(x$7,x$8)):complex^2^2)`;
    `\x:real^3. vector[sqrt(x$3); &0; x$1 * inv(sqrt(x$3));
                       x$2 * inv(sqrt(x$3)); &0; &0; inv(sqrt(x$3));
                       &0]:real^8`;
    `\(q:real^3) (h:real^3). vector
       [inv(&2 * sqrt(q$3)) * h$3;
        &0;
        q$1 * (--inv(sqrt(q$3) pow 2) * inv(&2 * sqrt(q$3))) * h$3 +
        &1 * h$1 * inv(sqrt(q$3));
        q$2 * (--inv(sqrt(q$3) pow 2) * inv(&2 * sqrt(q$3))) * h$3 +
        &1 * h$2 * inv(sqrt(q$3));
        &0; &0;
        (--inv(sqrt(q$3) pow 2) * inv(&2 * sqrt(q$3))) * h$3;
        &0]:real^8`;
    `{x:real^8 | ~(ring_matrix_det complex_ring
                     (ring_mat2 (complex(x$1,x$2)) (complex(x$3,x$4))
                                (complex(x$5,x$6)) (complex(x$7,x$8))
                      :complex^2^2) = Cx(&0))}`]
   CBDRSA_CHART_C2) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[CR_ADELIC_OPEN_GL2C_COORDS] THEN REPEAT CONJ_TAC THENL
     [X_GEN_TAC `x:real^3` THEN DISCH_TAC THEN CONJ_TAC THENL
       [REWRITE_TAC[IN_ELIM_THM; VECTOR_8_LOCAL; COMPLEX_RING_MATRIX_DET_MAT2;
                    GSYM CX_DEF; COMPLEX_MUL_RZERO; COMPLEX_SUB_RZERO] THEN
        REWRITE_TAC[GSYM CX_MUL; CX_INJ] THEN
        SUBGOAL_THEN `sqrt((x:real^3)$3) * inv(sqrt(x$3)) = &1`
        SUBST1_TAC THENL
         [MATCH_MP_TAC REAL_MUL_RINV THEN
          ASM_SIMP_TAC[SQRT_EQ_0; REAL_LT_IMP_NZ];
          REAL_ARITH_TAC];
        MATCH_MP_TAC CBDRSA_SECTION_COORDS_DERIVATIVE THEN
        ASM_REWRITE_TAC[]];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC CBDRSA_SECTION_COORDS_SECOND THEN
      ASM_REWRITE_TAC[];
      GEN_TAC THEN
      MP_TAC(ISPECL [`x:real^3`; `basis 1:real^3`]
        CBDRSA_SECTION_COORDS_BASIS) THEN
      MP_TAC(ISPECL [`x:real^3`; `basis 2:real^3`]
        CBDRSA_SECTION_COORDS_BASIS) THEN
      SIMP_TAC[BASIS_COMPONENT; DIMINDEX_3; ARITH; REAL_MUL_LID;
               REAL_MUL_LZERO; VECTOR_MUL_LZERO; VECTOR_ADD_LID;
               VECTOR_ADD_RID] THEN
      REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[]];
    DISCH_THEN(MP_TAC o SPEC `p:real^3`) THEN ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* A1: both Casimir operators of a smooth right SU(2)-invariant function at  *)
(* the point [sqrt y, x / sqrt y; 0, 1 / sqrt y] are -(1/4) times the        *)
(* Laplacian of hyperbolic 3-space of the section function.                  *)
(* ========================================================================= *)

(* The product of two matrices of the section.                               *)
let CBDRSA_SECTION_MUL = prove
 (`!(p:real^3) (q:real^3).
     &0 < p$3
     ==> ring_matrix_mul complex_ring
           (ring_mat2 (Cx(sqrt(p$3))) (complex(p$1,p$2) / Cx(sqrt(p$3)))
                      (Cx(&0)) (Cx(inv(sqrt(p$3)))))
           (ring_mat2 (Cx(sqrt(q$3))) (complex(q$1,q$2) / Cx(sqrt(q$3)))
                      (Cx(&0)) (Cx(inv(sqrt(q$3))))) =
         ring_mat2 (Cx(sqrt(p$3 * q$3)))
                   (complex(p$1 + p$3 * q$1,p$2 + p$3 * q$2) /
                    Cx(sqrt(p$3 * q$3)))
                   (Cx(&0)) (Cx(inv(sqrt(p$3 * q$3))))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `complex((p:real^3)$1 + p$3 * (q:real^3)$1,p$2 + p$3 * q$2) =
    complex(p$1,p$2) + Cx(p$3) * complex(q$1,q$2)`
  SUBST1_TAC THENL
   [REWRITE_TAC[COMPLEX_EQ; RE; IM; RE_ADD; IM_ADD; RE_MUL_CX; IM_MUL_CX];
    ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_RING_MATRIX_MUL_MAT2; RING_MAT2_EQ; SQRT_MUL;
              REAL_INV_MUL; CX_MUL; CX_INV; complex_div; COMPLEX_INV_MUL] THEN
  SUBGOAL_THEN
   `Cx(sqrt((p:real^3)$3)) * inv(Cx(sqrt(p$3))) = Cx(&1) /\
    Cx(p$3) = Cx(sqrt(p$3)) * Cx(sqrt(p$3))`
  MP_TAC THENL
   [REWRITE_TAC[GSYM CX_INV; GSYM CX_MUL; CX_INJ] THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_MUL_RINV THEN
      ASM_SIMP_TAC[SQRT_EQ_0; REAL_LT_IMP_NZ];
      REWRITE_TAC[GSYM REAL_POW_2] THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC SQRT_POW_2 THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]];
    CONV_TAC COMPLEX_RING]);;

let GL2_COMPLEX_CASIMIR_HYPERBOLIC_LAPLACIAN = prove
 (`!(wf:complex^2^2->complex) (p:real^3).
     smooth_on
       {x:real^8 |
        ~(ring_matrix_det complex_ring
            (ring_mat2 (complex(x$1,x$2)) (complex(x$3,x$4))
                       (complex(x$5,x$6)) (complex(x$7,x$8))
             :complex^2^2) = Cx(&0))}
       (\x:real^8.
            wf (ring_mat2 (complex(x$1,x$2)) (complex(x$3,x$4))
                          (complex(x$5,x$6)) (complex(x$7,x$8))
                :complex^2^2)) /\
     (!m y. ~(ring_matrix_det complex_ring m = Cx(&0)) /\
            complex_row_isometry y /\
            ring_matrix_det complex_ring y = Cx(&1)
            ==> wf(ring_matrix_mul complex_ring m y) = wf m) /\
     &0 < p$3
     ==> local_casimir_hol wf
           (ring_mat2 (Cx(sqrt(p$3))) (complex(p$1,p$2) / Cx(sqrt(p$3)))
                      (Cx(&0)) (Cx(inv(sqrt(p$3)))):complex^2^2) =
         --Cx(&1 / &4) *
         (Cx(p$3 pow 2) *
          (frechet_derivative
            (\q. frechet_derivative
                  (\q:real^3.
                      wf (ring_mat2 (Cx(sqrt(q$3)))
                                    (complex(q$1,q$2) / Cx(sqrt(q$3)))
                                    (Cx(&0)) (Cx(inv(sqrt(q$3)))):complex^2^2))
                  (at q) (basis 1))
            (at p) (basis 1) +
           frechet_derivative
            (\q. frechet_derivative
                  (\q:real^3.
                      wf (ring_mat2 (Cx(sqrt(q$3)))
                                    (complex(q$1,q$2) / Cx(sqrt(q$3)))
                                    (Cx(&0)) (Cx(inv(sqrt(q$3)))):complex^2^2))
                  (at q) (basis 2))
            (at p) (basis 2) +
           frechet_derivative
            (\q. frechet_derivative
                  (\q:real^3.
                      wf (ring_mat2 (Cx(sqrt(q$3)))
                                    (complex(q$1,q$2) / Cx(sqrt(q$3)))
                                    (Cx(&0)) (Cx(inv(sqrt(q$3)))):complex^2^2))
                  (at q) (basis 3))
            (at p) (basis 3)) -
          Cx(p$3) *
          frechet_derivative
           (\q:real^3.
               wf (ring_mat2 (Cx(sqrt(q$3)))
                             (complex(q$1,q$2) / Cx(sqrt(q$3)))
                             (Cx(&0)) (Cx(inv(sqrt(q$3)))):complex^2^2))
           (at p) (basis 3)) /\
         local_casimir_bar wf
           (ring_mat2 (Cx(sqrt(p$3))) (complex(p$1,p$2) / Cx(sqrt(p$3)))
                      (Cx(&0)) (Cx(inv(sqrt(p$3)))):complex^2^2) =
         --Cx(&1 / &4) *
         (Cx(p$3 pow 2) *
          (frechet_derivative
            (\q. frechet_derivative
                  (\q:real^3.
                      wf (ring_mat2 (Cx(sqrt(q$3)))
                                    (complex(q$1,q$2) / Cx(sqrt(q$3)))
                                    (Cx(&0)) (Cx(inv(sqrt(q$3)))):complex^2^2))
                  (at q) (basis 1))
            (at p) (basis 1) +
           frechet_derivative
            (\q. frechet_derivative
                  (\q:real^3.
                      wf (ring_mat2 (Cx(sqrt(q$3)))
                                    (complex(q$1,q$2) / Cx(sqrt(q$3)))
                                    (Cx(&0)) (Cx(inv(sqrt(q$3)))):complex^2^2))
                  (at q) (basis 2))
            (at p) (basis 2) +
           frechet_derivative
            (\q. frechet_derivative
                  (\q:real^3.
                      wf (ring_mat2 (Cx(sqrt(q$3)))
                                    (complex(q$1,q$2) / Cx(sqrt(q$3)))
                                    (Cx(&0)) (Cx(inv(sqrt(q$3)))):complex^2^2))
                  (at q) (basis 3))
            (at p) (basis 3)) -
          Cx(p$3) *
          frechet_derivative
           (\q:real^3.
               wf (ring_mat2 (Cx(sqrt(q$3)))
                             (complex(q$1,q$2) / Cx(sqrt(q$3)))
                             (Cx(&0)) (Cx(inv(sqrt(q$3)))):complex^2^2))
           (at p) (basis 3))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC
   `v = \q:real^3. (wf:complex^2^2->complex)
          (ring_mat2 (Cx(sqrt(q$3))) (complex(q$1,q$2) / Cx(sqrt(q$3)))
                     (Cx(&0)) (Cx(inv(sqrt(q$3)))))` THEN
  REWRITE_TAC[GSYM HIGHER_PARTIAL_SING; ETA_AX;
              GSYM HIGHER_PARTIAL_APPEND; APPEND] THEN
  SUBGOAL_THEN
   `!q:real^3. &0 < q$3
               ==> (v:real^3->complex) differentiable (at q) /\
                   (!i. higher_partial [i] v differentiable (at q)) /\
                   higher_partial [1; 2] v q = higher_partial [2; 1] v q`
  (LABEL_TAC "sv") THENL
   [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC CBDRSA_SECTION_C2 THEN
    EXISTS_TAC `wf:complex^2^2->complex` THEN ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "v" THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:real^3. &0 < x$3
               ==> &0 < (vector[(p:real^3)$1; p$2; &0] + p$3 % x:real^3)$3`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    REWRITE_TAC[VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT; VECTOR_3;
                REAL_ADD_LID] THEN
    MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `vector[(p:real^3)$1; p$2; &0] + p$3 % vector[&0; &0; &1]:real^3 = p`
  (LABEL_TAC "pj") THENL
   [SIMP_TAC[CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_ADD_COMPONENT;
             VECTOR_MUL_COMPONENT; VECTOR_3] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`v:real^3->complex`; `vector[(p:real^3)$1; p$2; &0]:real^3`;
    `(p:real^3)$3`; `{x:real^3 | &0 < x$3}`]
   HIGHER_PARTIAL_COMPOSE_SCALING) THEN
  REWRITE_TAC[CBDRSA_OPEN_HALFSPACE; IN_ELIM_THM] THEN ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]; DISCH_THEN(LABEL_TAC "af")] THEN
  SUBGOAL_THEN
   `(!i. higher_partial [i]
           (\x. (v:real^3->complex)(vector[(p:real^3)$1; p$2; &0] + p$3 % x))
         differentiable (at (vector[&0; &0; &1]))) /\
    (!i. higher_partial [i]
           (\x. (v:real^3->complex)(vector[(p:real^3)$1; p$2; &0] + p$3 % x))
           (vector[&0; &0; &1]) =
         p$3 % higher_partial [i] v p) /\
    (!i k. higher_partial [k; i]
             (\x. (v:real^3->complex)(vector[(p:real^3)$1; p$2; &0] + p$3 % x))
             (vector[&0; &0; &1]) =
           p$3 % p$3 % higher_partial [k; i] v p)`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "af" (MP_TAC o SPEC `vector[&0; &0; &1]:real^3`) THEN
    REWRITE_TAC[VECTOR_3; REAL_LT_01] THEN
    USE_THEN "pj" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "sv" (MP_TAC o SPEC `p:real^3`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  (* the matrix of p: determinant 1; the abbreviation gm comes after these  *)
  (* two facts, so that it is the latest assumption with gm on the right    *)
  SUBGOAL_THEN
   `ring_matrix_det complex_ring
      (ring_mat2 (Cx(sqrt((p:real^3)$3))) (complex(p$1,p$2) / Cx(sqrt(p$3)))
                 (Cx(&0)) (Cx(inv(sqrt(p$3))))) = Cx(&1) /\
    ring_matrix_mul complex_ring
      (ring_mat2 (Cx(sqrt((p:real^3)$3))) (complex(p$1,p$2) / Cx(sqrt(p$3)))
                 (Cx(&0)) (Cx(inv(sqrt(p$3)))))
      (ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(&0)) (Cx(&1))) =
    ring_mat2 (Cx(sqrt((p:real^3)$3))) (complex(p$1,p$2) / Cx(sqrt(p$3)))
              (Cx(&0)) (Cx(inv(sqrt(p$3))))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[COMPLEX_RING_MATRIX_DET_MAT2; COMPLEX_MUL_RZERO;
                  COMPLEX_SUB_RZERO] THEN
      REWRITE_TAC[GSYM CX_MUL; CX_INJ] THEN
      MATCH_MP_TAC REAL_MUL_RINV THEN
      ASM_SIMP_TAC[SQRT_EQ_0; REAL_LT_IMP_NZ];
      REWRITE_TAC[COMPLEX_RING_MATRIX_MUL_MAT2; COMPLEX_MUL_RID;
                  COMPLEX_MUL_RZERO; COMPLEX_ADD_RID; COMPLEX_ADD_LID]];
    ALL_TAC] THEN
  ABBREV_TAC
   `gm:complex^2^2 =
    ring_mat2 (Cx(sqrt((p:real^3)$3))) (complex(p$1,p$2) / Cx(sqrt(p$3)))
              (Cx(&0)) (Cx(inv(sqrt(p$3))))` THEN
  MP_TAC(ISPECL
   [`\x:complex^2^2. (wf:complex^2^2->complex)
                     (ring_matrix_mul complex_ring gm x)`;
    `\x:real^3. (v:real^3->complex)
                (vector[(p:real^3)$1; p$2; &0] + p$3 % x)`]
   CBDRSA_CASIMIR_IDENTITY) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`m:complex^2^2`; `y:complex^2^2`] THEN
      STRIP_TAC THEN REWRITE_TAC[COMPLEX_RING_MATRIX_MUL_ASSOC_2] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[COMPLEX_RING_MATRIX_DET_MUL_2; COMPLEX_ENTIRE;
                      CX_INJ] THEN
      REAL_ARITH_TAC;
      X_GEN_TAC `q:real^3` THEN EXPAND_TAC "gm" THEN EXPAND_TAC "v" THEN
      MP_TAC(SPECL [`p:real^3`; `q:real^3`] CBDRSA_SECTION_MUL) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
      REWRITE_TAC[VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT; VECTOR_3;
                  REAL_ADD_LID];
      X_GEN_TAC `q:real^3` THEN DISCH_TAC THEN ASM_SIMP_TAC[];
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[CR_LOCAL_CASIMIR_HOL_LEFT_TRANSLATE;
                  LOCAL_CASIMIR_BAR_LEFT_TRANSLATE] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[COMPLEX_CMUL; CX_POW] THEN CONV_TAC COMPLEX_RING);;

(* ========================================================================= *)
(* The radial form: for wf with the character law under [1 x; 0 1] on the    *)
(* left, both operators at diag(sqrt y, 1 / sqrt y) in terms of V(y) =       *)
(* wf(diag(sqrt y, 1 / sqrt y)).                                             *)
(* ========================================================================= *)

let CBDRSA_VERTICAL_LINE = prove
 (`!(f:real^3->complex) (t:real^1).
     f differentiable (at (vector[&0; &0; drop t]))
     ==> ((\s:real^1. f(vector[&0; &0; drop s])) has_vector_derivative
          higher_partial [3] f (vector[&0; &0; drop t])) (at t)`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `!x. vector[&0; &0; x]:real^3 = vec 0 + x % basis 3`
  (fun th -> REWRITE_TAC[th]) THENL
   [SIMP_TAC[CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3; VECTOR_ADD_COMPONENT;
             VECTOR_MUL_COMPONENT; VEC_COMPONENT; BASIS_COMPONENT; ARITH] THEN
    REAL_ARITH_TAC;
    MATCH_ACCEPT_TAC HAS_VECTOR_DERIVATIVE_LINE_HIGHER_PARTIAL]);;

let CBDRSA_CEXP_LINE = prove
 (`!a:real. ((\s:real^1. cexp(ii * Cx(a * drop s))) has_vector_derivative
             ii * Cx a) (at (lift(&0)))`,
  GEN_TAC THEN
  SUBGOAL_THEN
   `(\s:real^1. cexp(ii * Cx(a * drop s))) =
    (\s. (\z. cexp(ii * Cx a * z)) (Cx(drop s)))`
  SUBST1_TAC THENL [REWRITE_TAC[CX_MUL]; ALL_TAC] THEN
  MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_REAL_COMPLEX THEN
  REWRITE_TAC[LIFT_DROP] THEN COMPLEX_DIFF_TAC THEN
  REWRITE_TAC[COMPLEX_MUL_RZERO; CEXP_0] THEN CONV_TAC COMPLEX_RING);;

let CBDRSA_SECTION_DET = prove
 (`!q:real^3.
     &0 < q$3
     ==> ring_matrix_det complex_ring
           (ring_mat2 (Cx(sqrt(q$3))) (complex(q$1,q$2) / Cx(sqrt(q$3)))
                      (Cx(&0)) (Cx(inv(sqrt(q$3))))) = Cx(&1)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[COMPLEX_RING_MATRIX_DET_MAT2; COMPLEX_MUL_RZERO;
              COMPLEX_SUB_RZERO] THEN
  REWRITE_TAC[GSYM CX_MUL; CX_INJ] THEN MATCH_MP_TAC REAL_MUL_RINV THEN
  ASM_SIMP_TAC[SQRT_EQ_0; REAL_LT_IMP_NZ]);;

let CBDRSA_SECTION_TRANSLATE = prove
 (`!(q:real^3) (x:complex).
     ring_matrix_mul complex_ring
       (ring_mat2 (Cx(&1)) x (Cx(&0)) (Cx(&1)))
       (ring_mat2 (Cx(sqrt(q$3))) (complex(q$1,q$2) / Cx(sqrt(q$3)))
                  (Cx(&0)) (Cx(inv(sqrt(q$3))))) =
     ring_mat2 (Cx(sqrt(q$3)))
               (complex(q$1 + Re x,q$2 + Im x) / Cx(sqrt(q$3)))
               (Cx(&0)) (Cx(inv(sqrt(q$3))))`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `complex((q:real^3)$1 + Re x,q$2 + Im x) = complex(q$1,q$2) + x`
  SUBST1_TAC THENL
   [REWRITE_TAC[COMPLEX_EQ; RE; IM; RE_ADD; IM_ADD]; ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_RING_MATRIX_MUL_MAT2; RING_MAT2_EQ; CX_INV;
              complex_div] THEN
  CONV_TAC COMPLEX_RING);;

let GL2_COMPLEX_CASIMIR_WHITTAKER_RADIAL = prove
 (`!(wf:complex^2^2->complex) kap.
     smooth_on
       {x:real^8 |
        ~(ring_matrix_det complex_ring
            (ring_mat2 (complex(x$1,x$2)) (complex(x$3,x$4))
                       (complex(x$5,x$6)) (complex(x$7,x$8))
             :complex^2^2) = Cx(&0))}
       (\x:real^8.
            wf (ring_mat2 (complex(x$1,x$2)) (complex(x$3,x$4))
                          (complex(x$5,x$6)) (complex(x$7,x$8))
                :complex^2^2)) /\
     (!m y. ~(ring_matrix_det complex_ring m = Cx(&0)) /\
            complex_row_isometry y /\
            ring_matrix_det complex_ring y = Cx(&1)
            ==> wf(ring_matrix_mul complex_ring m y) = wf m) /\
     (!x m. ~(ring_matrix_det complex_ring m = Cx(&0))
            ==> wf(ring_matrix_mul complex_ring
                 (ring_mat2 (Cx(&1)) x (Cx(&0)) (Cx(&1))) m) =
                cexp(ii * Cx(Re(kap * x))) * wf m)
     ==> ?(v1:real^1->complex) (v2:real^1->complex).
           !t. &0 < drop t
               ==> ((\s. wf (ring_mat2 (Cx(sqrt(drop s))) (Cx(&0)) (Cx(&0))
                                    (Cx(inv(sqrt(drop s)))):complex^2^2))
                    has_vector_derivative v1 t) (at t) /\
                   (v1 has_vector_derivative v2 t) (at t) /\
                   local_casimir_hol wf
                     (ring_mat2 (Cx(sqrt(drop t))) (Cx(&0)) (Cx(&0))
                                (Cx(inv(sqrt(drop t)))):complex^2^2) =
                   --Cx(&1 / &4) *
                   (Cx(drop t pow 2) * v2 t - Cx(drop t) * v1 t -
                    Cx(norm kap pow 2 * drop t pow 2) *
                    wf (ring_mat2 (Cx(sqrt(drop t))) (Cx(&0)) (Cx(&0))
                                  (Cx(inv(sqrt(drop t)))):complex^2^2)) /\
                   local_casimir_bar wf
                     (ring_mat2 (Cx(sqrt(drop t))) (Cx(&0)) (Cx(&0))
                                (Cx(inv(sqrt(drop t)))):complex^2^2) =
                   local_casimir_hol wf
                     (ring_mat2 (Cx(sqrt(drop t))) (Cx(&0)) (Cx(&0))
                                (Cx(inv(sqrt(drop t)))):complex^2^2)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "nl"))) THEN
  ABBREV_TAC
   `v = \q:real^3. (wf:complex^2^2->complex)
          (ring_mat2 (Cx(sqrt(q$3))) (complex(q$1,q$2) / Cx(sqrt(q$3)))
                     (Cx(&0)) (Cx(inv(sqrt(q$3)))))` THEN
  SUBGOAL_THEN
   `!q:real^3. &0 < q$3
               ==> (v:real^3->complex) differentiable (at q) /\
                   (!i. higher_partial [i] v differentiable (at q)) /\
                   higher_partial [1; 2] v q = higher_partial [2; 1] v q`
  (LABEL_TAC "sv") THENL
   [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC CBDRSA_SECTION_C2 THEN
    EXISTS_TAC `wf:complex^2^2->complex` THEN ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "v" THEN REWRITE_TAC[];
    ALL_TAC] THEN
  (* the value on the vertical line *)
  SUBGOAL_THEN
   `!y. (wf:complex^2^2->complex)
        (ring_mat2 (Cx(sqrt y)) (Cx(&0)) (Cx(&0)) (Cx(inv(sqrt y)))) =
        v(vector[&0; &0; y]:real^3)`
  (LABEL_TAC "vt") THENL
   [GEN_TAC THEN EXPAND_TAC "v" THEN
    REWRITE_TAC[VECTOR_3; GSYM CX_DEF; complex_div; COMPLEX_MUL_LZERO];
    ALL_TAC] THEN
  (* the character law for the section function *)
  SUBGOAL_THEN
   `!(q:real^3) x.
      &0 < q$3
      ==> (v:real^3->complex)(vector[q$1 + Re x; q$2 + Im x; q$3]) =
          cexp(ii * Cx(Re(kap * x))) * v q`
  (LABEL_TAC "ch") THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "v" THEN REWRITE_TAC[VECTOR_3] THEN
    REWRITE_TAC[GSYM CBDRSA_SECTION_TRANSLATE] THEN
    USE_THEN "nl" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[CBDRSA_SECTION_DET; CX_INJ] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  (* the partials in the directions 1 and 2 *)
  SUBGOAL_THEN
   `!q:real^3.
      &0 < q$3
      ==> higher_partial [1] (v:real^3->complex) q =
          (ii * Cx(Re kap)) * v q /\
          higher_partial [2] v q = (ii * Cx(--Im kap)) * v q`
  (LABEL_TAC "p1") THENL
   [X_GEN_TAC `q:real^3` THEN DISCH_TAC THEN CONJ_TAC THEN
    MATCH_MP_TAC HIGHER_PARTIAL_EQ_VECTOR_DERIVATIVE_LINE THEN
    ASM_SIMP_TAC[] THENL
     [SUBGOAL_THEN
       `(\s:real^1. (v:real^3->complex)(q + drop s % basis 1)) =
        (\s. v q * cexp(ii * Cx(Re kap * drop s)))`
      SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `s:real^1` THEN
        USE_THEN "ch" (MP_TAC o SPECL [`q:real^3`; `Cx(drop s)`]) THEN
        REWRITE_TAC[RE_CX; IM_CX; REAL_ADD_RID; RE_MUL_CX] THEN
        ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
        GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [COMPLEX_MUL_SYM] THEN
        DISCH_THEN(SUBST1_TAC o SYM) THEN AP_TERM_TAC THEN
        SIMP_TAC[CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3;
                 VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT; BASIS_COMPONENT;
                 ARITH] THEN
        REAL_ARITH_TAC;
        GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV) [COMPLEX_MUL_SYM] THEN
        MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_COMPLEX_LMUL THEN
        REWRITE_TAC[CBDRSA_CEXP_LINE]];
      SUBGOAL_THEN
       `(\s:real^1. (v:real^3->complex)(q + drop s % basis 2)) =
        (\s. v q * cexp(ii * Cx(--Im kap * drop s)))`
      SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `s:real^1` THEN
        USE_THEN "ch" (MP_TAC o SPECL [`q:real^3`; `ii * Cx(drop s)`]) THEN
        REWRITE_TAC[COMPLEX_MUL_ASSOC; RE_MUL_CX; RE_MUL_II; IM_MUL_II;
                    RE_CX; IM_CX; RE_II; IM_II; REAL_MUL_LZERO;
                    REAL_MUL_LID; REAL_NEG_0; REAL_ADD_RID] THEN
        ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
        GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [COMPLEX_MUL_SYM] THEN
        DISCH_THEN(SUBST1_TAC o SYM) THEN AP_TERM_TAC THEN
        SIMP_TAC[CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3;
                 VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT; BASIS_COMPONENT;
                 ARITH] THEN
        REAL_ARITH_TAC;
        GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV) [COMPLEX_MUL_SYM] THEN
        MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_COMPLEX_LMUL THEN
        REWRITE_TAC[CBDRSA_CEXP_LINE]]];
    ALL_TAC] THEN
  (* the second partials *)
  MP_TAC(ISPECL
   [`v:real^3->complex`; `{x:real^3 | &0 < x$3}`; `1`; `ii * Cx(Re kap)`]
   HIGHER_PARTIAL_EIGENFUNCTION_2) THEN
  REWRITE_TAC[CBDRSA_OPEN_HALFSPACE; IN_ELIM_THM] THEN ANTS_TAC THENL
   [CONJ_TAC THEN X_GEN_TAC `x:real^3` THEN DISCH_TAC THEN ASM_SIMP_TAC[];
    DISCH_THEN(LABEL_TAC "e1")] THEN
  MP_TAC(ISPECL
   [`v:real^3->complex`; `{x:real^3 | &0 < x$3}`; `2`; `ii * Cx(--Im kap)`]
   HIGHER_PARTIAL_EIGENFUNCTION_2) THEN
  REWRITE_TAC[CBDRSA_OPEN_HALFSPACE; IN_ELIM_THM] THEN ANTS_TAC THENL
   [CONJ_TAC THEN X_GEN_TAC `x:real^3` THEN DISCH_TAC THEN ASM_SIMP_TAC[];
    DISCH_THEN(LABEL_TAC "e2")] THEN
  MAP_EVERY EXISTS_TAC
   [`\t:real^1. higher_partial [3] (v:real^3->complex)
                  (vector[&0; &0; drop t])`;
    `\t:real^1. higher_partial [3; 3] (v:real^3->complex)
                  (vector[&0; &0; drop t])`] THEN
  X_GEN_TAC `t:real^1` THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < (vector[&0; &0; drop t]:real^3)$3` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VECTOR_3]; ALL_TAC] THEN
  MP_TAC(SPECL [`wf:complex^2^2->complex`; `vector[&0; &0; drop t]:real^3`]
    GL2_COMPLEX_CASIMIR_HYPERBOLIC_LAPLACIAN) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM HIGHER_PARTIAL_SING; ETA_AX;
              GSYM HIGHER_PARTIAL_APPEND; APPEND; VECTOR_3; GSYM CX_DEF;
              complex_div; COMPLEX_MUL_LZERO] THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC CBDRSA_VERTICAL_LINE THEN ASM_SIMP_TAC[];
    MP_TAC(ISPECL [`higher_partial [3] (v:real^3->complex)`; `t:real^1`]
      CBDRSA_VERTICAL_LINE) THEN
    ASM_SIMP_TAC[] THEN
    REWRITE_TAC[GSYM HIGHER_PARTIAL_APPEND; APPEND];
    REWRITE_TAC[COMPLEX_SQNORM] THEN
    REWRITE_TAC[CX_MUL; CX_ADD; CX_POW; CX_NEG] THEN
    MP_TAC COMPLEX_POW_II_2 THEN CONV_TAC COMPLEX_RING]);;

(* ========================================================================= *)
(* A2: uniqueness of the bounded spherical Whittaker function on GL2(C).     *)
(* First: a function with the laws under [1 x; 0 1] on the left and under    *)
(* the scalars and the unitary matrices that vanishes on the matrices        *)
(* diag(e^t, e^-t) vanishes on all invertible matrices.                      *)
(* ========================================================================= *)

let CBDRSA_MAT2_MUL_ID = prove
 (`!m:complex^2^2.
     ring_matrix_mul complex_ring
       (ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(&0)) (Cx(&1))) m = m /\
     ring_matrix_mul complex_ring m
       (ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(&0)) (Cx(&1))) = m`,
  REWRITE_TAC[FORALL_RING_MAT2; COMPLEX_RING_MATRIX_MUL_MAT2;
              COMPLEX_MUL_LID; COMPLEX_MUL_RID; COMPLEX_MUL_LZERO;
              COMPLEX_MUL_RZERO; COMPLEX_ADD_LID; COMPLEX_ADD_RID]);;

let CBDRSA_ROW_ISOMETRY_ID = prove
 (`complex_row_isometry (ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(&0)) (Cx(&1)))`,
  REWRITE_TAC[GSYM COMPLEX_RING_MATRIX_1_MAT2; COMPLEX_ROW_ISOMETRY_1]);;

(* The Iwasawa decomposition (FLT/cbd_real_iwasawa.ml) with the chart        *)
(* written out.                                                              *)
let CBDRSA_IWASAWA_FORM = prove
 (`!m:complex^2^2.
     ~(ring_matrix_det complex_ring m = Cx(&0))
     ==> ?(q:real^4) k.
           complex_row_isometry k /\
           m = ring_matrix_mul complex_ring
                 (ring_mat2 (Cx(exp(q$1))) (Cx(exp(q$1)) * complex(q$3,q$4))
                            (Cx(&0)) (Cx(exp(q$2)))) k`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC `m:complex^2^2` CR_IWASAWA_DECOMPOSITION) THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `~(ring_matrix_det complex_ring (m:complex^2^2) = Cx(&0))` THEN
    SPEC_TAC(`m:complex^2^2`,`m:complex^2^2`) THEN
    REWRITE_TAC[FORALL_RING_MAT2; IN_GENERAL_LINEAR_GROUP_COMPLEX_MAT2;
                COMPLEX_RING_MATRIX_DET_MAT2];
    REWRITE_TAC[cbd_real_iwasawa_chart] THEN
    DISCH_THEN(X_CHOOSE_THEN `k:complex^2^2` STRIP_ASSUME_TAC) THEN
    MAP_EVERY EXISTS_TAC
     [`cbd_real_iwasawa_coords (m:complex^2^2)`; `k:complex^2^2`] THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

(* The upper triangular matrix of the chart as [1 x; 0 1] (z I) diag(e^a,    *)
(* e^-a).                                                                    *)
let CBDRSA_CHART_FACTOR = prove
 (`!q:real^4.
     ring_mat2 (Cx(exp(q$1))) (Cx(exp(q$1)) * complex(q$3,q$4))
               (Cx(&0)) (Cx(exp(q$2))) =
     ring_matrix_mul complex_ring
       (ring_mat2 (Cx(&1)) (Cx(exp(q$1 - q$2)) * complex(q$3,q$4))
                  (Cx(&0)) (Cx(&1)))
       (ring_matrix_mul complex_ring
          (ring_mat2 (Cx(exp((q$1 + q$2) / &2))) (Cx(&0)) (Cx(&0))
                     (Cx(exp((q$1 + q$2) / &2))))
          (ring_mat2 (Cx(exp((q$1 - q$2) / &2))) (Cx(&0)) (Cx(&0))
                     (Cx(inv(exp((q$1 - q$2) / &2))))))`,
  GEN_TAC THEN
  REWRITE_TAC[COMPLEX_RING_MATRIX_MUL_MAT2; RING_MAT2_EQ; COMPLEX_MUL_LID;
              COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO; COMPLEX_ADD_LID;
              COMPLEX_ADD_RID] THEN
  SUBGOAL_THEN
   `Cx(exp(((q:real^4)$1 + q$2) / &2)) * Cx(exp((q$1 - q$2) / &2)) =
    Cx(exp(q$1)) /\
    Cx(exp((q$1 + q$2) / &2)) * Cx(inv(exp((q$1 - q$2) / &2))) =
    Cx(exp(q$2)) /\
    Cx(exp(q$1 - q$2)) * Cx(exp(q$2)) = Cx(exp(q$1))`
  MP_TAC THENL
   [REWRITE_TAC[GSYM CX_MUL; CX_INJ; GSYM REAL_EXP_NEG; GSYM REAL_EXP_ADD] THEN
    REPEAT CONJ_TAC THEN AP_TERM_TAC THEN REAL_ARITH_TAC;
    CONV_TAC COMPLEX_RING]);;

let CBDRSA_WHITTAKER_VANISH = prove
 (`!(wf:complex^2^2->complex) kap om.
     (!x m. ~(ring_matrix_det complex_ring m = Cx(&0))
            ==> wf(ring_matrix_mul complex_ring
                     (ring_mat2 (Cx(&1)) x (Cx(&0)) (Cx(&1))) m) =
                cexp(ii * Cx(Re(kap * x))) * wf m) /\
     (!z m y. ~(z = Cx(&0)) /\ ~(ring_matrix_det complex_ring m = Cx(&0)) /\
              complex_row_isometry y
              ==> wf(ring_matrix_mul complex_ring
                       (ring_matrix_mul complex_ring
                          (ring_mat2 z (Cx(&0)) (Cx(&0)) z) m) y) =
                  om z * wf m) /\
     (!t. wf(ring_mat2 (Cx(exp t)) (Cx(&0)) (Cx(&0)) (Cx(inv(exp t)))) =
          Cx(&0))
     ==> !m. ~(ring_matrix_det complex_ring m = Cx(&0)) ==> wf m = Cx(&0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "nl")
   (CONJUNCTS_THEN2 (LABEL_TAC "zu") (LABEL_TAC "tv"))) THEN
  X_GEN_TAC `m:complex^2^2` THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP CBDRSA_IWASAWA_FORM) THEN
  DISCH_THEN(X_CHOOSE_THEN `q:real^4` (X_CHOOSE_THEN `k:complex^2^2`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))) THEN
  USE_THEN "zu" (MP_TAC o REWRITE_RULE[CBDRSA_MAT2_MUL_ID] o SPECL
   [`Cx(&1)`;
    `ring_mat2 (Cx(exp((q:real^4)$1))) (Cx(exp(q$1)) * complex(q$3,q$4))
               (Cx(&0)) (Cx(exp(q$2))):complex^2^2`;
    `k:complex^2^2`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[COMPLEX_RING_MATRIX_DET_MAT2; COMPLEX_MUL_RZERO;
                    COMPLEX_SUB_RZERO; COMPLEX_ENTIRE; CX_INJ; REAL_EXP_NZ;
                    REAL_OF_NUM_EQ; ARITH];
    DISCH_THEN SUBST1_TAC] THEN
  ONCE_REWRITE_TAC[CBDRSA_CHART_FACTOR] THEN
  USE_THEN "nl" (MP_TAC o SPECL
   [`Cx(exp((q:real^4)$1 - q$2)) * complex(q$3,q$4)`;
    `ring_matrix_mul complex_ring
       (ring_mat2 (Cx(exp(((q:real^4)$1 + q$2) / &2))) (Cx(&0)) (Cx(&0))
                  (Cx(exp((q$1 + q$2) / &2))))
       (ring_mat2 (Cx(exp((q$1 - q$2) / &2))) (Cx(&0)) (Cx(&0))
                  (Cx(inv(exp((q$1 - q$2) / &2)))))`]) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[COMPLEX_RING_MATRIX_DET_MUL_2; COMPLEX_RING_MATRIX_DET_MAT2;
                COMPLEX_MUL_RZERO; COMPLEX_SUB_RZERO; COMPLEX_ENTIRE; CX_INJ;
                REAL_EXP_NZ; REAL_INV_EQ_0];
    DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "zu" (MP_TAC o REWRITE_RULE[CBDRSA_MAT2_MUL_ID] o SPECL
   [`Cx(exp(((q:real^4)$1 + q$2) / &2))`;
    `ring_mat2 (Cx(exp(((q:real^4)$1 - q$2) / &2))) (Cx(&0)) (Cx(&0))
               (Cx(inv(exp((q$1 - q$2) / &2)))):complex^2^2`;
    `ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(&0)) (Cx(&1)):complex^2^2`]) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[CBDRSA_ROW_ISOMETRY_ID; COMPLEX_RING_MATRIX_DET_MAT2;
                COMPLEX_MUL_RZERO; COMPLEX_SUB_RZERO; COMPLEX_ENTIRE; CX_INJ;
                REAL_EXP_NZ; REAL_INV_EQ_0];
    DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "tv" (fun th -> REWRITE_TAC[th; COMPLEX_MUL_RZERO]));;

(* ========================================================================= *)
(* The radial equation in normal form: if V' = va, va' = vb and -(1/4) (t^2  *)
(* vb - t va - k2 t^2 V) = lam V on t > 0, then u = V / sqrt t has u' =      *)
(* (va - V / (2 t)) / sqrt t and u'' = (k2 - (4 lam - 3/4) / t^2) u.         *)
(* ========================================================================= *)

let CBDRSA_INV_SQRT_SECOND = prove
 (`!t. &0 < t
       ==> ((\t. --inv(sqrt t pow 2) * inv(&2 * sqrt t)) has_real_derivative
            (&3 / &4 * inv(sqrt t pow 5))) (atreal t)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(sqrt t = &0)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[SQRT_EQ_0; REAL_LT_IMP_NZ]; ALL_TAC] THEN
  REAL_DIFF_TAC THEN CONV_TAC NUM_REDUCE_CONV THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  UNDISCH_TAC `~(sqrt t = &0)` THEN CONV_TAC REAL_FIELD);;

let CBDRSA_RADIAL_ODE = prove
 (`!(vf:real^1->complex) (va:real^1->complex) (vb:real^1->complex)
    (lam:complex) (k2:real).
     (!t. &0 < drop t
          ==> (vf has_vector_derivative va t) (at t) /\
              (va has_vector_derivative vb t) (at t) /\
              --Cx(&1 / &4) *
              (Cx(drop t pow 2) * vb t - Cx(drop t) * va t -
               Cx(k2 * drop t pow 2) * vf t) = lam * vf t)
     ==> !t. &0 < drop t
             ==> ((\t. Cx(inv(sqrt(drop t))) * vf t) has_vector_derivative
                  (Cx(inv(sqrt(drop t))) * va t +
                   Cx(--inv(sqrt(drop t) pow 2) * inv(&2 * sqrt(drop t))) *
                   vf t)) (at t) /\
                 ((\t. Cx(inv(sqrt(drop t))) * va t +
                       Cx(--inv(sqrt(drop t) pow 2) *
                          inv(&2 * sqrt(drop t))) * vf t)
                  has_vector_derivative
                  (Cx k2 - (Cx(&4) * lam - Cx(&3 / &4)) / Cx(drop t pow 2)) *
                  (Cx(inv(sqrt(drop t))) * vf t)) (at t)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN X_GEN_TAC `t:real^1` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `t:real^1`) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `((\s:real^1. Cx(inv(sqrt(drop s)))) has_vector_derivative
     Cx(--inv(sqrt(drop t) pow 2) * inv(&2 * sqrt(drop t)))) (at t) /\
    ((\s:real^1. Cx(--inv(sqrt(drop s) pow 2) * inv(&2 * sqrt(drop s))))
     has_vector_derivative
     Cx(&3 / &4 * inv(sqrt(drop t) pow 5))) (at t)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`\y:real. inv(sqrt y)`;
        `--inv(sqrt(drop t) pow 2) * inv(&2 * sqrt(drop t))`; `t:real^1`]
       HAS_VECTOR_DERIVATIVE_CX_DROP_AT);
      MP_TAC(ISPECL
       [`\y:real. --inv(sqrt y pow 2) * inv(&2 * sqrt y)`;
        `&3 / &4 * inv(sqrt(drop t) pow 5)`; `t:real^1`]
       HAS_VECTOR_DERIVATIVE_CX_DROP_AT)] THEN
    ASM_SIMP_TAC[HAS_REAL_DERIVATIVE_INV_SQRT; CBDRSA_INV_SQRT_SECOND];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`( * ):complex->complex->complex`;
      `\s:real^1. Cx(inv(sqrt(drop s)))`; `vf:real^1->complex`;
      `Cx(--inv(sqrt(drop t) pow 2) * inv(&2 * sqrt(drop t)))`;
      `(va:real^1->complex) t`; `t:real^1`]
     HAS_VECTOR_DERIVATIVE_BILINEAR_AT) THEN
    ASM_REWRITE_TAC[BILINEAR_COMPLEX_MUL];
    DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`\s:real^1. Cx(inv(sqrt(drop s))) * (va:real^1->complex) s`;
    `Cx(inv(sqrt(drop t))) * (vb:real^1->complex) t +
     Cx(--inv(sqrt(drop t) pow 2) * inv(&2 * sqrt(drop t))) *
     (va:real^1->complex) t`;
    `\s:real^1. Cx(--inv(sqrt(drop s) pow 2) * inv(&2 * sqrt(drop s))) *
                (vf:real^1->complex) s`;
    `Cx(--inv(sqrt(drop t) pow 2) * inv(&2 * sqrt(drop t))) *
     (va:real^1->complex) t +
     Cx(&3 / &4 * inv(sqrt(drop t) pow 5)) * (vf:real^1->complex) t`;
    `at (t:real^1)`] HAS_VECTOR_DERIVATIVE_ADD) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`( * ):complex->complex->complex`;
        `\s:real^1. Cx(inv(sqrt(drop s)))`; `va:real^1->complex`;
        `Cx(--inv(sqrt(drop t) pow 2) * inv(&2 * sqrt(drop t)))`;
        `(vb:real^1->complex) t`; `t:real^1`]
       HAS_VECTOR_DERIVATIVE_BILINEAR_AT);
      MP_TAC(ISPECL
       [`( * ):complex->complex->complex`;
        `\s:real^1. Cx(--inv(sqrt(drop s) pow 2) * inv(&2 * sqrt(drop s)))`;
        `vf:real^1->complex`;
        `Cx(&3 / &4 * inv(sqrt(drop t) pow 5))`;
        `(va:real^1->complex) t`; `t:real^1`]
       HAS_VECTOR_DERIVATIVE_BILINEAR_AT)] THEN
    ASM_REWRITE_TAC[BILINEAR_COMPLEX_MUL];
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  SUBGOAL_THEN
   `~(Cx(sqrt(drop t)) = Cx(&0)) /\
    Cx(drop t) = Cx(sqrt(drop t)) * Cx(sqrt(drop t))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM CX_MUL; CX_INJ; GSYM REAL_POW_2] THEN
    ASM_SIMP_TAC[SQRT_POW_2; REAL_LT_IMP_LE; SQRT_EQ_0; REAL_LT_IMP_NZ];
    ALL_TAC] THEN
  UNDISCH_TAC
   `--Cx(&1 / &4) *
    (Cx(drop t pow 2) * (vb:real^1->complex) t - Cx(drop t) * va t -
     Cx(k2 * drop t pow 2) * vf t) = lam * vf t` THEN
  REWRITE_TAC[CX_MUL; CX_POW; CX_INV; CX_NEG; CX_DIV] THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `~(Cx(sqrt(drop t)) = Cx(&0))` THEN
  CONV_TAC COMPLEX_FIELD);;

(* The potential q(t) = k2 - c / t^2 is bounded on compact subsets of t > 0  *)
(* and has nonnegative real part for large t; the function V / sqrt t is     *)
(* bounded for t >= 1 when wf is bounded on diag(t, 1 / t), t >= 1.          *)

let CBDRSA_POTENTIAL_BOUNDS = prove
 (`!(k2:real) (c:complex).
     &0 < k2
     ==> (!a b. &0 < a
                ==> ?bd. !t:real^1.
                           a <= drop t /\ drop t <= b
                           ==> norm(Cx k2 - c / Cx(drop t pow 2)) <= bd) /\
         (!t:real^1. &1 + norm c / k2 <= drop t
                     ==> &0 <= Re(Cx k2 - c / Cx(drop t pow 2)))`,
  REPEAT STRIP_TAC THENL
   [EXISTS_TAC `abs k2 + norm(c:complex) * inv(a pow 2)` THEN
    X_GEN_TAC `t:real^1` THEN STRIP_TAC THEN
    MATCH_MP_TAC(NORM_ARITH
     `norm(x:complex) <= d /\ norm(y:complex) <= e
      ==> norm(x - y) <= d + e`) THEN
    REWRITE_TAC[COMPLEX_NORM_CX; COMPLEX_NORM_DIV; REAL_LE_REFL; real_div;
                REAL_ABS_POW] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[NORM_POS_LE] THEN
    MATCH_MP_TAC REAL_LE_INV2 THEN ASM_SIMP_TAC[REAL_POW_LT] THEN
    MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC;
    REWRITE_TAC[RE_SUB; RE_CX; RE_DIV_CX; REAL_SUB_LE] THEN
    SUBGOAL_THEN `&0 <= norm(c:complex) / k2` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_DIV THEN
      ASM_SIMP_TAC[NORM_POS_LE; REAL_LT_IMP_LE];
      ALL_TAC] THEN
    SUBGOAL_THEN `&1 <= drop t /\ norm(c:complex) / k2 <= drop t`
    STRIP_ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `norm(c:complex) <= drop t * k2` ASSUME_TAC THENL
     [ASM_SIMP_TAC[GSYM REAL_LE_LDIV_EQ]; ALL_TAC] THEN
    SUBGOAL_THEN `drop t <= drop t pow 2` ASSUME_TAC THENL
     [MATCH_MP_TAC(REAL_ARITH `&0 <= (x - &1) * x ==> x <= x pow 2`) THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `drop t * k2 <= drop t pow 2 * k2` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 < drop t pow 2` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_POW_LT THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
    MP_TAC(SPEC `c:complex` COMPLEX_NORM_GE_RE_IM) THEN
    ASM_REAL_ARITH_TAC]);;

let CBDRSA_RADIAL_BOUND = prove
 (`!(wf:complex^2^2->complex) (bd:real).
     (!t. &1 <= t
          ==> norm(wf(ring_mat2 (Cx t) (Cx(&0)) (Cx(&0)) (Cx(inv t)))) <= bd)
     ==> !t:real^1.
           &1 <= drop t
           ==> norm(Cx(inv(sqrt(drop t))) *
                    wf(ring_mat2 (Cx(sqrt(drop t))) (Cx(&0)) (Cx(&0))
                                 (Cx(inv(sqrt(drop t)))))) <= bd`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&1 <= sqrt(drop t)` ASSUME_TAC THENL
   [MP_TAC(SPECL [`&1`; `drop t`] SQRT_MONO_LE) THEN
    ASM_REWRITE_TAC[SQRT_1];
    ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX; REAL_ABS_INV] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC
   `&1 * norm((wf:complex^2^2->complex)
               (ring_mat2 (Cx(sqrt(drop t))) (Cx(&0)) (Cx(&0))
                          (Cx(inv(sqrt(drop t))))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[NORM_POS_LE] THEN
    MATCH_MP_TAC REAL_INV_LE_1 THEN ASM_REAL_ARITH_TAC;
    REWRITE_TAC[REAL_MUL_LID] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[]]);;

let CBDRSA_SQRT_EXP = prove
 (`!x. sqrt(exp(&2 * x)) = exp x`,
  GEN_TAC THEN MATCH_MP_TAC SQRT_UNIQUE THEN
  REWRITE_TAC[REAL_EXP_POS_LE; REAL_EXP_N]);;

let GL2_COMPLEX_BOUNDED_WHITTAKER_UNIQUE = prove
 (`!(wf1:complex^2^2->complex) (wf2:complex^2^2->complex) kap lam om.
     ~(kap = Cx(&0)) /\
     (!wf. wf = wf1 \/ wf = wf2
           ==> smooth_on
                 {x:real^8 |
                  ~(ring_matrix_det complex_ring
                      (ring_mat2 (complex(x$1,x$2)) (complex(x$3,x$4))
                                 (complex(x$5,x$6)) (complex(x$7,x$8))
                       :complex^2^2) = Cx(&0))}
                 (\x:real^8.
                      wf (ring_mat2 (complex(x$1,x$2)) (complex(x$3,x$4))
                                    (complex(x$5,x$6)) (complex(x$7,x$8))
                          :complex^2^2)) /\
               (?bd. !t. &1 <= t
                         ==> norm(wf (ring_mat2 (Cx(t)) (Cx(&0)) (Cx(&0))
                                       (Cx(inv(t))):complex^2^2))
                             <= bd) /\
               (!x m. ~(ring_matrix_det complex_ring m = Cx(&0))
                      ==> wf(ring_matrix_mul complex_ring
                           (ring_mat2 (Cx(&1)) x (Cx(&0)) (Cx(&1))) m) =
                          cexp(ii * Cx(Re(kap * x))) * wf m) /\
               (!z m y. ~(z = Cx(&0)) /\
                        ~(ring_matrix_det complex_ring m = Cx(&0)) /\
                        complex_row_isometry y
                        ==> wf(ring_matrix_mul complex_ring
                              (ring_matrix_mul complex_ring
                                (ring_mat2 z (Cx(&0)) (Cx(&0)) z) m) y) =
                            om z * wf m) /\
               (!m. ~(ring_matrix_det complex_ring m = Cx(&0))
                    ==> local_casimir_hol wf m = lam * wf m))
     ==> ?c1 c2. ~(c1 = Cx(&0) /\ c2 = Cx(&0)) /\
                 !m. ~(ring_matrix_det complex_ring m = Cx(&0))
                     ==> c1 * wf1 m + c2 * wf2 m = Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC
   `!m:complex^2^2. ~(ring_matrix_det complex_ring m = Cx(&0))
                    ==> (wf1:complex^2^2->complex) m = Cx(&0)`
  THENL
   [MAP_EVERY EXISTS_TAC [`Cx(&1)`; `Cx(&0)`] THEN CONJ_TAC THENL
     [REWRITE_TAC[CX_INJ] THEN REAL_ARITH_TAC;
      REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[COMPLEX_MUL_LID; COMPLEX_MUL_LZERO; COMPLEX_ADD_RID]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [NOT_FORALL_THM]) THEN
  REWRITE_TAC[NOT_IMP] THEN
  DISCH_THEN(X_CHOOSE_THEN `m0:complex^2^2` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(MP_TAC o SPEC `wf1:complex^2^2->complex`) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `wf2:complex^2^2->complex`) THEN
  REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "s2") (CONJUNCTS_THEN2
   (X_CHOOSE_THEN `bd2:real` (LABEL_TAC "b2")) (CONJUNCTS_THEN2
     (LABEL_TAC "n2") (CONJUNCTS_THEN2 (LABEL_TAC "z2")
       (LABEL_TAC "c2"))))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "s1") (CONJUNCTS_THEN2
   (X_CHOOSE_THEN `bd1:real` (LABEL_TAC "b1")) (CONJUNCTS_THEN2
     (LABEL_TAC "n1") (CONJUNCTS_THEN2 (LABEL_TAC "z1")
       (LABEL_TAC "c1"))))) THEN
  (* om(1) = 1, so that both functions are right invariant under U(2) *)
  SUBGOAL_THEN `(om:complex->complex)(Cx(&1)) = Cx(&1)` ASSUME_TAC THENL
   [USE_THEN "z1" (MP_TAC o REWRITE_RULE[CBDRSA_MAT2_MUL_ID] o SPECL
     [`Cx(&1)`; `m0:complex^2^2`;
      `ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(&0)) (Cx(&1)):complex^2^2`]) THEN
    ASM_REWRITE_TAC[CBDRSA_ROW_ISOMETRY_ID; CX_INJ; REAL_OF_NUM_EQ; ARITH] THEN
    UNDISCH_TAC `~((wf1:complex^2^2->complex) m0 = Cx(&0))` THEN
    CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!m y. ~(ring_matrix_det complex_ring m = Cx(&0)) /\
           complex_row_isometry y
           ==> (wf1:complex^2^2->complex)(ring_matrix_mul complex_ring m y) =
               wf1 m) /\
    (!m y. ~(ring_matrix_det complex_ring m = Cx(&0)) /\
           complex_row_isometry y
           ==> (wf2:complex^2^2->complex)(ring_matrix_mul complex_ring m y) =
               wf2 m)`
  (CONJUNCTS_THEN2 (LABEL_TAC "u1") (LABEL_TAC "u2")) THENL
   [CONJ_TAC THEN REPEAT STRIP_TAC THENL
     [USE_THEN "z1" (MP_TAC o REWRITE_RULE[CBDRSA_MAT2_MUL_ID] o SPECL
       [`Cx(&1)`; `m:complex^2^2`; `y:complex^2^2`]);
      USE_THEN "z2" (MP_TAC o REWRITE_RULE[CBDRSA_MAT2_MUL_ID] o SPECL
       [`Cx(&1)`; `m:complex^2^2`; `y:complex^2^2`])] THEN
    ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ; ARITH; COMPLEX_MUL_LID];
    ALL_TAC] THEN
  (* the radial functions and their equations *)
  MP_TAC(SPECL [`wf1:complex^2^2->complex`; `kap:complex`]
    GL2_COMPLEX_CASIMIR_WHITTAKER_RADIAL) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "s1" ACCEPT_TAC;
      REPEAT STRIP_TAC THEN USE_THEN "u1" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      USE_THEN "n1" ACCEPT_TAC];
    DISCH_THEN(X_CHOOSE_THEN `va1:real^1->complex`
     (X_CHOOSE_THEN `vb1:real^1->complex` (LABEL_TAC "r1")))] THEN
  MP_TAC(SPECL [`wf2:complex^2^2->complex`; `kap:complex`]
    GL2_COMPLEX_CASIMIR_WHITTAKER_RADIAL) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "s2" ACCEPT_TAC;
      REPEAT STRIP_TAC THEN USE_THEN "u2" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      USE_THEN "n2" ACCEPT_TAC];
    DISCH_THEN(X_CHOOSE_THEN `va2:real^1->complex`
     (X_CHOOSE_THEN `vb2:real^1->complex` (LABEL_TAC "r2")))] THEN
  SUBGOAL_THEN
   `!t:real^1. &0 < drop t
               ==> ~(ring_matrix_det complex_ring
                      (ring_mat2 (Cx(sqrt(drop t))) (Cx(&0)) (Cx(&0))
                                 (Cx(inv(sqrt(drop t))))) = Cx(&0))`
  (LABEL_TAC "dt") THENL
   [REPEAT STRIP_TAC THEN POP_ASSUM MP_TAC THEN
    REWRITE_TAC[COMPLEX_RING_MATRIX_DET_MAT2; COMPLEX_MUL_RZERO;
                COMPLEX_SUB_RZERO] THEN
    REWRITE_TAC[GSYM CX_MUL; CX_INJ] THEN
    SUBGOAL_THEN `sqrt(drop t) * inv(sqrt(drop t)) = &1` SUBST1_TAC THENL
     [MATCH_MP_TAC REAL_MUL_RINV THEN
      ASM_SIMP_TAC[SQRT_EQ_0; REAL_LT_IMP_NZ];
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\t:real^1. (wf1:complex^2^2->complex)
        (ring_mat2 (Cx(sqrt(drop t))) (Cx(&0)) (Cx(&0))
                   (Cx(inv(sqrt(drop t)))))`;
    `va1:real^1->complex`; `vb1:real^1->complex`; `lam:complex`;
    `norm(kap:complex) pow 2`] CBDRSA_RADIAL_ODE) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `t:real^1` THEN DISCH_TAC THEN
    USE_THEN "r1" (MP_TAC o SPEC `t:real^1`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC LAND_CONV [SYM th]) THEN
    USE_THEN "c1" MATCH_MP_TAC THEN USE_THEN "dt" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(LABEL_TAC "o1")] THEN
  MP_TAC(ISPECL
   [`\t:real^1. (wf2:complex^2^2->complex)
        (ring_mat2 (Cx(sqrt(drop t))) (Cx(&0)) (Cx(&0))
                   (Cx(inv(sqrt(drop t)))))`;
    `va2:real^1->complex`; `vb2:real^1->complex`; `lam:complex`;
    `norm(kap:complex) pow 2`] CBDRSA_RADIAL_ODE) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `t:real^1` THEN DISCH_TAC THEN
    USE_THEN "r2" (MP_TAC o SPEC `t:real^1`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC LAND_CONV [SYM th]) THEN
    USE_THEN "c2" MATCH_MP_TAC THEN USE_THEN "dt" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(LABEL_TAC "o2")] THEN
  (* the ODE lemma: two bounded solutions of u'' = q u are dependent *)
  SUBGOAL_THEN `&0 < norm(kap:complex) pow 2` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LT THEN ASM_REWRITE_TAC[COMPLEX_NORM_NZ];
    ALL_TAC] THEN
  MP_TAC(SPECL [`norm(kap:complex) pow 2`; `Cx(&4) * lam - Cx(&3 / &4)`]
    CBDRSA_POTENTIAL_BOUNDS) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN
   `&0 <= norm(Cx(&4) * lam - Cx(&3 / &4)) / norm(kap:complex) pow 2`
  ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_DIV THEN
    ASM_SIMP_TAC[NORM_POS_LE; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= bd1 /\ &0 <= bd2` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [USE_THEN "b1" (MP_TAC o SPEC `&1`);
      USE_THEN "b2" (MP_TAC o SPEC `&1`)] THEN
    REWRITE_TAC[REAL_LE_REFL] THEN
    MATCH_MP_TAC(REAL_ARITH `&0 <= x ==> x <= b ==> &0 <= b`) THEN
    REWRITE_TAC[NORM_POS_LE];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\t:real^1. Cx(norm(kap:complex) pow 2) -
                (Cx(&4) * lam - Cx(&3 / &4)) / Cx(drop t pow 2)`;
    `\t:real^1. Cx(inv(sqrt(drop t))) *
                (wf1:complex^2^2->complex)
                (ring_mat2 (Cx(sqrt(drop t))) (Cx(&0)) (Cx(&0))
                           (Cx(inv(sqrt(drop t)))))`;
    `\t:real^1. Cx(inv(sqrt(drop t))) * (va1:real^1->complex) t +
                Cx(--inv(sqrt(drop t) pow 2) * inv(&2 * sqrt(drop t))) *
                (wf1:complex^2^2->complex)
                (ring_mat2 (Cx(sqrt(drop t))) (Cx(&0)) (Cx(&0))
                           (Cx(inv(sqrt(drop t)))))`;
    `\t:real^1. Cx(inv(sqrt(drop t))) *
                (wf2:complex^2^2->complex)
                (ring_mat2 (Cx(sqrt(drop t))) (Cx(&0)) (Cx(&0))
                           (Cx(inv(sqrt(drop t)))))`;
    `\t:real^1. Cx(inv(sqrt(drop t))) * (va2:real^1->complex) t +
                Cx(--inv(sqrt(drop t) pow 2) * inv(&2 * sqrt(drop t))) *
                (wf2:complex^2^2->complex)
                (ring_mat2 (Cx(sqrt(drop t))) (Cx(&0)) (Cx(&0))
                           (Cx(inv(sqrt(drop t)))))`;
    `&0`;
    `lift(&1 + norm(Cx(&4) * lam - Cx(&3 / &4)) / norm(kap:complex) pow 2)`;
    `bd1 + bd2:real`] BOUNDED_SOLUTIONS_DEPENDENT) THEN
  REWRITE_TAC[LIFT_DROP] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "o1" ACCEPT_TAC;
      USE_THEN "o2" ACCEPT_TAC;
      ASM_REAL_ARITH_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `t:real^1` THEN DISCH_TAC THEN
      SUBGOAL_THEN `&1 <= drop t` ASSUME_TAC THENL
       [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC(REAL_ARITH
         `x <= b1 /\ &0 <= b2 ==> x <= b1 + b2`) THEN
        ASM_REWRITE_TAC[] THEN
        USE_THEN "b1" (MP_TAC o MATCH_MP CBDRSA_RADIAL_BOUND) THEN
        DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC(REAL_ARITH
         `x <= b2 /\ &0 <= b1 ==> x <= b1 + b2`) THEN
        ASM_REWRITE_TAC[] THEN
        USE_THEN "b2" (MP_TAC o MATCH_MP CBDRSA_RADIAL_BOUND) THEN
        DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `ca:complex` (X_CHOOSE_THEN `cb:complex`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "dep")))) THEN
  MAP_EVERY EXISTS_TAC [`ca:complex`; `cb:complex`] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\m:complex^2^2. ca * (wf1:complex^2^2->complex) m +
                     cb * (wf2:complex^2^2->complex) m`;
    `kap:complex`; `om:complex->complex`] CBDRSA_WHITTAKER_VANISH) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`x:complex`; `m:complex^2^2`] THEN DISCH_TAC THEN
    USE_THEN "n1" (MP_TAC o SPECL [`x:complex`; `m:complex^2^2`]) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "n2" (MP_TAC o SPECL [`x:complex`; `m:complex^2^2`]) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    CONV_TAC COMPLEX_RING;
    MAP_EVERY X_GEN_TAC [`z:complex`; `m:complex^2^2`; `y:complex^2^2`] THEN
    DISCH_TAC THEN
    USE_THEN "z1" (MP_TAC o SPECL
     [`z:complex`; `m:complex^2^2`; `y:complex^2^2`]) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "z2" (MP_TAC o SPECL
     [`z:complex`; `m:complex^2^2`; `y:complex^2^2`]) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    CONV_TAC COMPLEX_RING;
    X_GEN_TAC `t:real` THEN
    USE_THEN "dep" (MP_TAC o SPEC `lift(exp(&2 * t))`) THEN
    REWRITE_TAC[LIFT_DROP; REAL_EXP_POS_LT; CBDRSA_SQRT_EXP] THEN
    SUBGOAL_THEN `~(Cx(inv(exp t)) = Cx(&0))` MP_TAC THENL
     [REWRITE_TAC[CX_INJ; REAL_INV_EQ_0; REAL_EXP_NZ];
      CONV_TAC COMPLEX_FIELD]]);;

(* ========================================================================= *)
(* A3: the product form. Functions of finitely many matrix variables that    *)
(* satisfy the hypotheses of A2 in each variable are linearly dependent on   *)
(* the invertible tuples. Induction on the set of variables.                 *)
(* ========================================================================= *)

let CBDRSA_DEPENDENT_PAIR = prove
 (`!(a:complex) (b:complex).
     ?c1 c2. ~(c1 = Cx(&0) /\ c2 = Cx(&0)) /\ c1 * a + c2 * b = Cx(&0)`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `a = Cx(&0)` THENL
   [MAP_EVERY EXISTS_TAC [`Cx(&1)`; `Cx(&0)`] THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_RZERO; COMPLEX_MUL_LZERO; COMPLEX_ADD_RID;
                    CX_INJ] THEN
    REAL_ARITH_TAC;
    MAP_EVERY EXISTS_TAC [`b:complex`; `--a:complex`] THEN
    POP_ASSUM MP_TAC THEN CONV_TAC COMPLEX_RING]);;

let CBDRSA_UPDATE_ID = prove
 (`!(x:A->B) (i:A). (\j. if j = i then x i else x j) = x`,
  REPEAT GEN_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[]);;

(* In the induction step: the function x |-> f(x with x0 i at i) satisfies   *)
(* the two hypotheses for the smaller set, from the facts labelled dl (the   *)
(* dependence on the components in i INSERT s) and ll (the laws in each      *)
(* variable) for f.                                                          *)
let CBDRSA_PRODUCT_STEP_TAC (dl:string) (ll:string) : tactic =
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`x:K->complex^2^2`; `y:K->complex^2^2`] THEN
    DISCH_TAC THEN REWRITE_TAC[] THEN USE_THEN dl MATCH_MP_TAC THEN
    X_GEN_TAC `k:K` THEN REWRITE_TAC[IN_INSERT] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC
     [`k:K`; `x:K->complex^2^2`; `wf:complex^2^2->complex`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `~(k:K = i)` ASSUME_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `(k:K) IN s` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    USE_THEN ll (MP_TAC o SPECL
     [`k:K`; `\j:K. if j = i then (x0:K->complex^2^2) i else x j`;
      `wf:complex^2^2->complex`]) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [ASM_REWRITE_TAC[IN_INSERT];
        X_GEN_TAC `j:K` THEN REWRITE_TAC[IN_INSERT] THEN
        COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
        FIRST_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[IN_INSERT];
        FIRST_X_ASSUM SUBST1_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
        X_GEN_TAC `m:complex^2^2` THEN AP_TERM_TAC THEN
        REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `j:K` THEN
        ASM_CASES_TAC `(j:K) = i` THEN ASM_REWRITE_TAC[]];
      DISCH_THEN ACCEPT_TAC]];;

(* The theorem: induction on the finite set s (for all f1, f2).              *)
let GL2_COMPLEX_BOUNDED_WHITTAKER_UNIQUE_PRODUCT = prove
 (`!(s:K->bool) (f1:(K->complex^2^2)->complex) (f2:(K->complex^2^2)->complex)
    (kap:K->complex) (lam:K->complex) (om:K->complex->complex).
     FINITE s /\
     (!i. i IN s ==> ~(kap i = Cx(&0))) /\
     (!f. f = f1 \/ f = f2
          ==> (!x y. (!i. i IN s ==> x i = y i) ==> f x = f y) /\
              (!i x wf.
                 i IN s /\
                 (!j. j IN s
                      ==> ~(ring_matrix_det complex_ring (x j) =
                            Cx(&0))) /\
                 wf = (\m. f(\j. if j = i then m else x j))
                 ==> smooth_on
                       {x:real^8 |
                        ~(ring_matrix_det complex_ring
                            (ring_mat2 (complex(x$1,x$2)) (complex(x$3,x$4))
                                       (complex(x$5,x$6)) (complex(x$7,x$8))
                             :complex^2^2) = Cx(&0))}
                       (\x:real^8.
                            wf (ring_mat2 (complex(x$1,x$2)) (complex(x$3,x$4))
                                          (complex(x$5,x$6)) (complex(x$7,x$8))
                                :complex^2^2)) /\
                     (?bd. !t. &1 <= t
                               ==> norm(wf (ring_mat2 (Cx(t)) (Cx(&0)) (Cx(&0))
                                             (Cx(inv(t))):complex^2^2))
                                   <= bd) /\
                     (!x m. ~(ring_matrix_det complex_ring m = Cx(&0))
                            ==> wf(ring_matrix_mul complex_ring
                                 (ring_mat2 (Cx(&1)) x (Cx(&0)) (Cx(&1))) m) =
                                cexp(ii * Cx(Re(kap i * x))) * wf m) /\
                     (!z m y. ~(z = Cx(&0)) /\
                              ~(ring_matrix_det complex_ring m = Cx(&0)) /\
                              complex_row_isometry y
                              ==> wf(ring_matrix_mul complex_ring
                                    (ring_matrix_mul complex_ring
                                      (ring_mat2 z (Cx(&0)) (Cx(&0)) z) m) y) =
                                  om i z * wf m) /\
                     (!m. ~(ring_matrix_det complex_ring m = Cx(&0))
                          ==> local_casimir_hol wf m = lam i * wf m)))
     ==> ?c1 c2. ~(c1 = Cx(&0) /\ c2 = Cx(&0)) /\
                 !x. (!j. j IN s
                          ==> ~(ring_matrix_det complex_ring (x j) =
                                Cx(&0)))
                     ==> c1 * f1 x + c2 * f2 x = Cx(&0)`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  MAP_EVERY (fun t -> SPEC_TAC(t,t))
   [`f2:(K->complex^2^2)->complex`; `f1:(K->complex^2^2)->complex`] THEN
  POP_ASSUM MP_TAC THEN SPEC_TAC(`s:K->bool`,`s:K->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[NOT_IN_EMPTY] THEN REPEAT GEN_TAC THEN
    DISCH_THEN(fun th ->
      ASSUME_TAC(REWRITE_RULE[]
        (SPEC `f1:(K->complex^2^2)->complex` th)) THEN
      ASSUME_TAC(REWRITE_RULE[]
        (SPEC `f2:(K->complex^2^2)->complex` th))) THEN
    MP_TAC(SPECL
     [`(f1:(K->complex^2^2)->complex) (\j. ARB)`;
      `(f2:(K->complex^2^2)->complex) (\j. ARB)`] CBDRSA_DEPENDENT_PAIR) THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `c1:complex` THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `c2:complex` THEN
    STRIP_TAC THEN CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    X_GEN_TAC `x:K->complex^2^2` THEN
    SUBGOAL_THEN
     `(f1:(K->complex^2^2)->complex) x = f1 (\j. ARB) /\
      (f2:(K->complex^2^2)->complex) x = f2 (\j. ARB)`
    (CONJUNCTS_THEN SUBST1_TAC) THENL
     [CONJ_TAC THEN FIRST_ASSUM MATCH_ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`i:K`; `s:K->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
  MAP_EVERY X_GEN_TAC
   [`f1:(K->complex^2^2)->complex`; `f2:(K->complex^2^2)->complex`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "kp") (LABEL_TAC "hy")) THEN
  ASM_CASES_TAC
   `!x:K->complex^2^2.
      (!j. j IN i INSERT s
           ==> ~(ring_matrix_det complex_ring (x j) = Cx(&0)))
      ==> (f1:(K->complex^2^2)->complex) x = Cx(&0)`
  THENL
   [MAP_EVERY EXISTS_TAC [`Cx(&1)`; `Cx(&0)`] THEN CONJ_TAC THENL
     [REWRITE_TAC[CX_INJ] THEN REAL_ARITH_TAC;
      X_GEN_TAC `x:K->complex^2^2` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `x:K->complex^2^2`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
      REWRITE_TAC[COMPLEX_MUL_RZERO; COMPLEX_MUL_LZERO; COMPLEX_ADD_RID]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [NOT_FORALL_THM]) THEN
  REWRITE_TAC[NOT_IMP] THEN
  DISCH_THEN(X_CHOOSE_THEN `x0:K->complex^2^2` STRIP_ASSUME_TAC) THEN
  USE_THEN "hy" (MP_TAC o SPEC `f1:(K->complex^2^2)->complex`) THEN
  REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "d1") (LABEL_TAC "l1")) THEN
  USE_THEN "hy" (MP_TAC o SPEC `f2:(K->complex^2^2)->complex`) THEN
  REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "d2") (LABEL_TAC "l2")) THEN
  (* the key relation, from A2 in the variable i *)
  SUBGOAL_THEN
   `!(f:(K->complex^2^2)->complex) (x:K->complex^2^2).
      (f = f1 \/ f = f2) /\
      (!j. j IN i INSERT s
           ==> ~(ring_matrix_det complex_ring (x j) = Cx(&0)))
      ==> f x * (f1:(K->complex^2^2)->complex) x0 =
          f(\j. if j = i then x0 i else x j) *
          f1(\j. if j = i then x i else x0 j)`
  (LABEL_TAC "st") THENL
   [REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
    USE_THEN "hy" (MP_TAC o SPEC `f:(K->complex^2^2)->complex`) THEN
    ANTS_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(MP_TAC o CONJUNCT2)] THEN
    DISCH_THEN(MP_TAC o SPECL
     [`i:K`; `x:K->complex^2^2`;
      `\m:complex^2^2. (f:(K->complex^2^2)->complex)
                       (\j. if j = i then m else x j)`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[IN_INSERT]; DISCH_TAC] THEN
    USE_THEN "l1" (MP_TAC o SPECL
     [`i:K`; `x0:K->complex^2^2`;
      `\m:complex^2^2. (f1:(K->complex^2^2)->complex)
                       (\j. if j = i then m else x0 j)`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[IN_INSERT]; DISCH_TAC] THEN
    MP_TAC(ISPECL
     [`\m:complex^2^2. (f1:(K->complex^2^2)->complex)
                       (\j. if j = i then m else x0 j)`;
      `\m:complex^2^2. (f:(K->complex^2^2)->complex)
                       (\j. if j = i then m else x j)`;
      `(kap:K->complex) i`; `(lam:K->complex) i`;
      `(om:K->complex->complex) i`]
     GL2_COMPLEX_BOUNDED_WHITTAKER_UNIQUE) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [USE_THEN "kp" MATCH_MP_TAC THEN REWRITE_TAC[IN_INSERT];
        GEN_TAC THEN DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC) THEN
        FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `d1:complex` (X_CHOOSE_THEN `d2:complex`
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "dd")))) THEN
    USE_THEN "dd" (MP_TAC o SPEC `(x0:K->complex^2^2) i`) THEN
    ANTS_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[IN_INSERT]; ALL_TAC] THEN
    USE_THEN "dd" (MP_TAC o SPEC `(x:K->complex^2^2) i`) THEN
    ANTS_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[IN_INSERT]; ALL_TAC] THEN
    REWRITE_TAC[CBDRSA_UPDATE_ID] THEN
    UNDISCH_TAC `~(d1 = Cx(&0) /\ d2 = Cx(&0))` THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  (* the induction hypothesis for x |-> f1(x[i := x0 i]), f2(x[i := x0 i]) *)
  USE_THEN "ih" (MP_TAC o SPECL
   [`\x:K->complex^2^2. (f1:(K->complex^2^2)->complex)
                        (\j. if j = i then x0 i else x j)`;
    `\x:K->complex^2^2. (f2:(K->complex^2^2)->complex)
                        (\j. if j = i then x0 i else x j)`]) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [X_GEN_TAC `j:K` THEN DISCH_TAC THEN USE_THEN "kp" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[IN_INSERT];
      ALL_TAC] THEN
    GEN_TAC THEN DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC) THENL
     [CBDRSA_PRODUCT_STEP_TAC "d1" "l1"; CBDRSA_PRODUCT_STEP_TAC "d2" "l2"];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c1:complex` (X_CHOOSE_THEN `c2:complex`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ihc")))) THEN
  MAP_EVERY EXISTS_TAC [`c1:complex`; `c2:complex`] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  X_GEN_TAC `x:K->complex^2^2` THEN DISCH_TAC THEN
  USE_THEN "ihc" (MP_TAC o SPEC `x:K->complex^2^2`) THEN
  ANTS_TAC THENL
   [X_GEN_TAC `j:K` THEN DISCH_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[IN_INSERT];
    ALL_TAC] THEN
  USE_THEN "st" (MP_TAC o SPECL
   [`f1:(K->complex^2^2)->complex`; `x:K->complex^2^2`]) THEN
  REWRITE_TAC[] THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  USE_THEN "st" (MP_TAC o SPECL
   [`f2:(K->complex^2^2)->complex`; `x:K->complex^2^2`]) THEN
  REWRITE_TAC[] THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  UNDISCH_TAC `~((f1:(K->complex^2^2)->complex) x0 = Cx(&0))` THEN
  CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* The statement RS_WHITTAKER_UNIQUE: bounded on all invertible matrices     *)
(* gives bounded on diag(t, 1/t), and one Casimir equation is enough.        *)
(* ------------------------------------------------------------------------- *)

the_interface := cbd_rs_casimir_saved_interface;;
