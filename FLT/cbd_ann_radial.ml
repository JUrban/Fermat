(* ========================================================================= *)
(* Langlands-Tunnell at 3: the radial theorem on GL2(C).                     *)
(*                                                                           *)
(*   GL2C_SPHERICAL_EIGENFUNCTION_UNIQUE  for a function om on the nonzero   *)
(*       complex numbers and a complex number lam there is a function std    *)
(*       such that every function af on the complex 2 x 2 matrices that is   *)
(*       invariant on both sides under SU(2) (su2_bi_invariant), has the     *)
(*       central character om, has two derivatives along the flow            *)
(*       c |-> c * diag(e^t, e^-t) on GL2(C) and is an eigenfunction of      *)
(*       local_casimir_hol with the eigenvalue lam on GL2(C), is             *)
(*       af 1 * std on GL2(C).                                               *)
(*                                                                           *)
(* It is the statement GL2C_SPHERICAL_EIGENFUNCTION_UNIQUE that the proof of *)
(* the principle of Selberg (FLT/cbd_ann_selberg.ml) uses at the             *)
(* complex places. Pure calculus on complex 2 x 2 matrices: no adeles, no    *)
(* constant of FLT/cbd_defs.ml; the file needs only                          *)
(* FLT/archcasimir.ml (su2_bi_invariant and local_casimir_hol are            *)
(* defined in FLT/archgl2.ml, inv_frob_sq in FLT/archcasimir.ml).            *)
(*                                                                           *)
(* THE PROOF. Write m t = diag(e^t, e^-t) and p t = af(m t).                 *)
(* 1. Cartan decomposition (SU2_BI_INVARIANT_ORBIT and the lemmas before it, *)
(*    copies at the top level of the local lemmas FIBRE_SU2_.. inside        *)
(*    FIBRE_TWISTED_AVERAGE_PROFILE of FLT/archcasimir.ml): for c of         *)
(*    determinant 1, af c = p(radius(inv_frob_sq c)) with                    *)
(*    radius x = log((sqrt(x + 2) + sqrt(x - 2)) / 2)                        *)
(*    (CBDRAD_CARTAN_DET). In particular p is even.                          *)
(* 2. p' t = a1(m t) and p'' t = a2(m t) for the two derivatives a1, a2 of   *)
(*    the hypothesis (CBDRAD_PROFILE_DERIV), p' is odd and p'' is even.      *)
(* 3. The operator in radial form (CBDRAD_CASIMIR_DIAGONAL): for t > 0       *)
(*      local_casimir_hol af (m t) =                                         *)
(*      -(a2(m t) / 16 - a1(m t) / 4 +                                       *)
(*        e^2t / (2 (e^2t - e^-2t)) * a1(m t)).                              *)
(*    The terms along the diagonal come from the hypothesis and the right    *)
(*    invariance; for the unipotent term, af along a curve in SL2(C) is      *)
(*    p(radius(inv_frob_sq)) and the chain rule applies (CBDRAD_CURVE_       *)
(*    DERIV).                                                                *)
(* 4. u t = (e^2t - e^-2t) p t solves u'' = (4 - 16 lam) u on the line       *)
(*    with u 0 = 0 and u' 0 = 4 af 1 (CBDRAD_PROFILE_ODE; for t < 0 by the   *)
(*    symmetry, at 0 because p' 0 = 0). Two solutions with u 0 = 0 are       *)
(*    dependent (SECOND_ORDER_ODE_ZERO_INITIAL_DEPENDENT) and a solution     *)
(*    with u 0 = u' 0 = 0 is 0 (SECOND_ORDER_ODE_ZERO_INITIAL_ZERO).         *)
(* 5. A matrix c of GL2(C) is (c / z) * z with z * z = det c, and c / z has  *)
(*    determinant 1: the central character reduces everything to the         *)
(*    diagonal (CBDRAD_REDUCTION). The function std is the quotient of a     *)
(*    reference function with value not 0 at 1 by this value, or 0 if there  *)
(*    is none (CBDRAD_PROPORTIONAL_BY_CHOICE).                               *)
(*                                                                           *)
(* THE FILE. The first part holds general lemmas, those                      *)
(* without prefix in standard form: vector derivatives of functions of one   *)
(* real variable (HAS_VECTOR_DERIVATIVE_SHIFT_AT, _REFLECT_AT, _REAL_CHAIN_  *)
(* AT), linear equations of the first and of the second order on the line    *)
(* (LINEAR_ODE_FIRST_ORDER_ZERO_INITIAL and                                  *)
(* SECOND_ORDER_ODE_ZERO_INITIAL_DEPENDENT are taken over from               *)
(* FLT/cbd_ann_selberg.ml with their proofs;                                 *)
(* SECOND_ORDER_ODE_ZERO_INITIAL_ZERO is new), and the Cartan decomposition  *)
(* for                                                                       *)
(* SU(2) (SU2_BI_INVARIANT_..). The second part is the radial theorem; its   *)
(* quotations are written with abbreviations (cbdrad_macros: the six curves  *)
(* of local_casimir_hol, the hypothesis on the flow, radius) that an ML      *)
(* function puts in, so no new constant is defined. Numeral priorities are   *)
(* pinned for the text; the interface, the implicit types and                *)
(* type_invention_error are restored at the end.                             *)
(* ========================================================================= *)

let cbd_ann_radial_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/archcasimir.ml";;
type_invention_error := true;;

let cbd_ann_radial_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* ========================================================================= *)
(* Vector derivatives of functions of one real variable.                     *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* A vector derivative with another expression for its value (local tool),   *)
(* and the product rule for complex functions of a real variable (the        *)
(* statement of HAS_VECTOR_DERIVATIVE_COMPLEX_MUL of                         *)
(* Modular/horocycle_decay.ml, which this file does not load).               *)
(* ------------------------------------------------------------------------- *)

let CBDRAD_VD_EQ = prove
 (`!(f:real^1->complex) d' d x.
        (f has_vector_derivative d') (at x) /\ d' = d
        ==> (f has_vector_derivative d) (at x)`,
  MESON_TAC[]);;

let CBDRAD_VD_MUL = prove
 (`!(f:real^1->complex) (u:real^1->complex) f' u' x.
        (f has_vector_derivative f') (at x) /\
        (u has_vector_derivative u') (at x)
        ==> ((\x. f x * u x) has_vector_derivative (f x * u' + f' * u x))
            (at x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`( * ):complex->complex->complex`; `f:real^1->complex`;
    `u:real^1->complex`; `f':complex`; `u':complex`; `x:real^1`]
   HAS_VECTOR_DERIVATIVE_BILINEAR_AT) THEN
  ASM_REWRITE_TAC[BILINEAR_COMPLEX_MUL]);;

(* ------------------------------------------------------------------------- *)
(* Translation and reflection of the argument.                               *)
(* ------------------------------------------------------------------------- *)

let HAS_VECTOR_DERIVATIVE_SHIFT_AT = prove
 (`!(p:real^1->real^N) s d.
        ((\h. p(s + h)) has_vector_derivative d) (at (vec 0))
        ==> (p has_vector_derivative d) (at s)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\h:real^1. (p:real^1->real^N)(s + h)`; `\h:real^1. drop h % (d:real^N)`;
    `\x:real^1. x - s`; `vec 1:real^1`; `s:real^1`]
   HAS_VECTOR_DERIVATIVE_DIFF_CHAIN_AT) THEN
  REWRITE_TAC[o_DEF; VECTOR_SUB_REFL; VECTOR_ARITH `s + x - s:real^1 = x`;
              ETA_AX; DROP_VEC; VECTOR_MUL_LID] THEN
  DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`\x:real^1. x`; `vec 1:real^1`; `\x:real^1. s:real^1`;
      `vec 0:real^1`; `at (s:real^1)`] HAS_VECTOR_DERIVATIVE_SUB) THEN
    REWRITE_TAC[HAS_VECTOR_DERIVATIVE_ID; HAS_VECTOR_DERIVATIVE_CONST;
                VECTOR_SUB_RZERO];
    ASM_REWRITE_TAC[GSYM has_vector_derivative]]);;

let HAS_VECTOR_DERIVATIVE_REFLECT_AT = prove
 (`!(p:real^1->real^N) d x.
        (p has_vector_derivative d) (at (--x))
        ==> ((\t. p(--t)) has_vector_derivative --d) (at x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`p:real^1->real^N`; `\h:real^1. drop h % (d:real^N)`;
    `\t:real^1. --t`; `--(vec 1):real^1`; `x:real^1`]
   HAS_VECTOR_DERIVATIVE_DIFF_CHAIN_AT) THEN
  REWRITE_TAC[o_DEF; DROP_NEG; DROP_VEC; VECTOR_MUL_LNEG;
              VECTOR_MUL_LID] THEN
  DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_NEG THEN
    REWRITE_TAC[HAS_VECTOR_DERIVATIVE_ID];
    ASM_REWRITE_TAC[GSYM has_vector_derivative]]);;

(* ------------------------------------------------------------------------- *)
(* The chain rule for a real function inside a function of one real          *)
(* variable, and the case of the embedding of the                            *)
(* reals in the complex numbers (local: it is the form "at" of               *)
(* HAS_VECTOR_DERIVATIVE_CX_DROP_WITHIN of FLT/radialgreen.ml, which         *)
(* this file does not load).                                                 *)
(* ------------------------------------------------------------------------- *)

let HAS_VECTOR_DERIVATIVE_REAL_CHAIN_AT = prove
 (`!(p:real^1->real^N) p' (h:real->real) h' s.
        (h has_real_derivative h') (atreal s) /\
        (p has_vector_derivative p') (at (lift(h s)))
        ==> ((\t. p(lift(h(drop t)))) has_vector_derivative (h' % p'))
            (at (lift s))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[HAS_REAL_VECTOR_DERIVATIVE_AT] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`lift o (h:real->real) o drop`; `p:real^1->real^N`; `lift h'`;
    `p':real^N`; `lift s`] VECTOR_DIFF_CHAIN_AT) THEN
  ASM_REWRITE_TAC[o_THM; LIFT_DROP] THEN
  REWRITE_TAC[o_DEF; LIFT_DROP]);;

let CBDRAD_VD_CX_DROP = prove
 (`!(h:real->real) h' s.
        (h has_real_derivative h') (atreal s)
        ==> ((\t:real^1. Cx(h(drop t))) has_vector_derivative Cx h')
            (at (lift s))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\x:real^1. Cx(drop x)`; `Cx(&1)`; `h:real->real`; `h':real`; `s:real`]
   HAS_VECTOR_DERIVATIVE_REAL_CHAIN_AT) THEN
  ASM_REWRITE_TAC[LIFT_DROP; COMPLEX_CMUL; COMPLEX_MUL_RID] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_REAL_COMPLEX THEN
  REWRITE_TAC[HAS_COMPLEX_DERIVATIVE_ID]);;

(* ------------------------------------------------------------------------- *)
(* The "derivative or 0" of the definition of local_casimir_hol at a point   *)
(* where the function has a derivative.                                      *)
(* ------------------------------------------------------------------------- *)

let CBDRAD_DERIV_OR_ZERO = prove
 (`!(f:real^1->complex) d x.
        (f has_vector_derivative d) (at x)
        ==> (if f differentiable (at x) then vector_derivative f (at x)
             else Cx(&0)) = d`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP VECTOR_DERIVATIVE_AT) THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC
   [MATCH_MP HAS_VECTOR_DERIVATIVE_IMP_DIFFERENTIABLE th]));;

(* ========================================================================= *)
(* Linear equations of the first and of the second order with constant       *)
(* coefficient on the line (the first two are taken over from                *)
(* FLT/cbd_ann_selberg.ml, with their proofs).                               *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* A solution of h' = a * h on the line with h(0) = 0 is 0.                  *)
(* ------------------------------------------------------------------------- *)

let LINEAR_ODE_FIRST_ORDER_ZERO_INITIAL = prove
 (`!(h:real^1->complex) a.
        (!t. (h has_vector_derivative a * h t) (at t)) /\
        h(vec 0) = Cx(&0)
        ==> !t. h t = Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!t:real^1. cexp(--a * Cx(drop t)) * (h:real^1->complex) t = Cx(&0)`
  MP_TAC THENL
   [ALL_TAC; REWRITE_TAC[COMPLEX_ENTIRE; CEXP_NZ]] THEN
  MP_TAC(ISPECL
   [`\t:real^1. cexp(--a * Cx(drop t)) * (h:real^1->complex) t`;
    `(:real^1)`; `vec 0:real^1`; `Cx(&0)`] HAS_DERIVATIVE_ZERO_UNIQUE) THEN
  REWRITE_TAC[CONVEX_UNIV; IN_UNIV; WITHIN_UNIV] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[COMPLEX_MUL_RZERO] THEN
  X_GEN_TAC `t:real^1` THEN
  MP_TAC(ISPECL
   [`\t:real^1. cexp(--a * Cx(drop t))`; `h:real^1->complex`;
    `--a * cexp(--a * Cx(drop t))`; `a * (h:real^1->complex) t`;
    `t:real^1`] CBDRAD_VD_MUL) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_REAL_COMPLEX THEN
    COMPLEX_DIFF_TAC THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  REWRITE_TAC[has_vector_derivative;
              COMPLEX_RING `e * a * h + (--a * e) * h = Cx(&0)`] THEN
  REWRITE_TAC[COMPLEX_CMUL; COMPLEX_MUL_RZERO; GSYM COMPLEX_VEC_0]);;

(* ------------------------------------------------------------------------- *)
(* Two solutions on the line of u'' = c * u that vanish at 0 are dependent,  *)
(* with the derivatives at 0 as coefficients: y = u2'(0) u1 - u1'(0) u2 has  *)
(* y(0) = y'(0) = 0, so y' + w0 y = 0 for a square root w0 of c (it solves   *)
(* p' = w0 p), and then y = 0.                                               *)
(* ------------------------------------------------------------------------- *)

let SECOND_ORDER_ODE_ZERO_INITIAL_DEPENDENT = prove
 (`!(u1:real^1->complex) u1' u2 u2' c.
     (!t. (u1 has_vector_derivative u1' t) (at t) /\
          (u1' has_vector_derivative c * u1 t) (at t)) /\
     (!t. (u2 has_vector_derivative u2' t) (at t) /\
          (u2' has_vector_derivative c * u2 t) (at t)) /\
     u1(vec 0) = Cx(&0) /\ u2(vec 0) = Cx(&0)
     ==> !t. u2'(vec 0) * u1 t = u1'(vec 0) * u2 t`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "o1")
   (CONJUNCTS_THEN2 (LABEL_TAC "o2") STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `!t:real^1.
        ((\t. (u2':real^1->complex)(vec 0) * (u1:real^1->complex) t -
              (u1':real^1->complex)(vec 0) * (u2:real^1->complex) t)
         has_vector_derivative
         (u2'(vec 0) * u1' t - u1'(vec 0) * u2' t)) (at t) /\
        ((\t. u2'(vec 0) * u1' t - u1'(vec 0) * u2' t)
         has_vector_derivative
         (c * (u2'(vec 0) * u1 t - u1'(vec 0) * u2 t))) (at t)`
  (LABEL_TAC "y") THENL
   [X_GEN_TAC `t:real^1` THEN
    USE_THEN "o1" (STRIP_ASSUME_TAC o SPEC `t:real^1`) THEN
    USE_THEN "o2" (STRIP_ASSUME_TAC o SPEC `t:real^1`) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_SUB THEN
      ASM_SIMP_TAC[HAS_VECTOR_DERIVATIVE_COMPLEX_LMUL];
      REWRITE_TAC[COMPLEX_RING
       `c * (a * u - b * v):complex = a * c * u - b * c * v`] THEN
      MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_SUB THEN
      ASM_SIMP_TAC[HAS_VECTOR_DERIVATIVE_COMPLEX_LMUL]];
    ALL_TAC] THEN
  ABBREV_TAC `w0 = csqrt c` THEN
  SUBGOAL_THEN `w0 * w0 = c:complex` ASSUME_TAC THENL
   [EXPAND_TAC "w0" THEN REWRITE_TAC[GSYM COMPLEX_POW_2; CSQRT];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\t:real^1.
        ((u2':real^1->complex)(vec 0) * (u1':real^1->complex) t -
         u1'(vec 0) * (u2':real^1->complex) t) +
        w0 * (u2'(vec 0) * (u1:real^1->complex) t -
              u1'(vec 0) * (u2:real^1->complex) t)`;
    `w0:complex`] LINEAR_ODE_FIRST_ORDER_ZERO_INITIAL) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [X_GEN_TAC `t:real^1` THEN
      USE_THEN "y" (STRIP_ASSUME_TAC o SPEC `t:real^1`) THEN
      MATCH_MP_TAC CBDRAD_VD_EQ THEN
      EXISTS_TAC
       `c * ((u2':real^1->complex)(vec 0) * (u1:real^1->complex) t -
             (u1':real^1->complex)(vec 0) * (u2:real^1->complex) t) +
        w0 * (u2'(vec 0) * u1' t - u1'(vec 0) * u2' t)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_ADD THEN
        ASM_SIMP_TAC[HAS_VECTOR_DERIVATIVE_COMPLEX_LMUL];
        UNDISCH_TAC `w0 * w0 = c:complex` THEN CONV_TAC COMPLEX_RING];
      ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING];
    DISCH_THEN(LABEL_TAC "p")] THEN
  MP_TAC(ISPECL
   [`\t:real^1.
        (u2':real^1->complex)(vec 0) * (u1:real^1->complex) t -
        (u1':real^1->complex)(vec 0) * (u2:real^1->complex) t`;
    `--w0:complex`] LINEAR_ODE_FIRST_ORDER_ZERO_INITIAL) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [X_GEN_TAC `t:real^1` THEN
      MATCH_MP_TAC CBDRAD_VD_EQ THEN
      EXISTS_TAC
       `(u2':real^1->complex)(vec 0) * (u1':real^1->complex) t -
        (u1':real^1->complex)(vec 0) * (u2':real^1->complex) t` THEN
      CONJ_TAC THENL
       [USE_THEN "y" (ACCEPT_TAC o CONJUNCT1 o SPEC `t:real^1`);
        USE_THEN "p" (MP_TAC o SPEC `t:real^1`) THEN
        CONV_TAC COMPLEX_RING];
      ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING];
    DISCH_THEN(fun th ->
      X_GEN_TAC `t:real^1` THEN MP_TAC(SPEC `t:real^1` th)) THEN
    CONV_TAC COMPLEX_RING]);;

(* ------------------------------------------------------------------------- *)
(* A solution on the line of u'' = c * u with u(0) = u'(0) = 0 is 0: for a   *)
(* square root w0 of c the function u' + w0 u solves p' = w0 p, so it is 0,  *)
(* and then u' = -w0 u.                                                      *)
(* ------------------------------------------------------------------------- *)

let SECOND_ORDER_ODE_ZERO_INITIAL_ZERO = prove
 (`!(u:real^1->complex) u' c.
     (!t. (u has_vector_derivative u' t) (at t) /\
          (u' has_vector_derivative c * u t) (at t)) /\
     u(vec 0) = Cx(&0) /\ u'(vec 0) = Cx(&0)
     ==> !t. u t = Cx(&0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "o1") STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `w0 = csqrt c` THEN
  SUBGOAL_THEN `w0 * w0 = c:complex` ASSUME_TAC THENL
   [EXPAND_TAC "w0" THEN REWRITE_TAC[GSYM COMPLEX_POW_2; CSQRT];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\t:real^1. (u':real^1->complex) t + w0 * (u:real^1->complex) t`;
    `w0:complex`] LINEAR_ODE_FIRST_ORDER_ZERO_INITIAL) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [X_GEN_TAC `t:real^1` THEN
      USE_THEN "o1" (STRIP_ASSUME_TAC o SPEC `t:real^1`) THEN
      MATCH_MP_TAC CBDRAD_VD_EQ THEN
      EXISTS_TAC
       `c * (u:real^1->complex) t + w0 * (u':real^1->complex) t` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_ADD THEN
        ASM_SIMP_TAC[HAS_VECTOR_DERIVATIVE_COMPLEX_LMUL];
        UNDISCH_TAC `w0 * w0 = c:complex` THEN CONV_TAC COMPLEX_RING];
      ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING];
    DISCH_THEN(LABEL_TAC "p")] THEN
  MP_TAC(ISPECL
   [`u:real^1->complex`; `--w0:complex`]
   LINEAR_ODE_FIRST_ORDER_ZERO_INITIAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  X_GEN_TAC `t:real^1` THEN
  MATCH_MP_TAC CBDRAD_VD_EQ THEN
  EXISTS_TAC `(u':real^1->complex) t` THEN CONJ_TAC THENL
   [USE_THEN "o1" (ACCEPT_TAC o CONJUNCT1 o SPEC `t:real^1`);
    USE_THEN "p" (MP_TAC o SPEC `t:real^1`) THEN CONV_TAC COMPLEX_RING]);;

(* ========================================================================= *)
(* The Cartan decomposition for functions on the complex                     *)
(* 2 x 2 matrices that are invariant on both sides under SU(2)               *)
(* (su2_bi_invariant): a matrix of determinant D > 0 is in the double coset  *)
(* of the positive diagonal matrix with the same inv_frob_sq. The first      *)
(* seven lemmas are the local lemmas FIBRE_SU2_STEP, _QR, _PHASE,            *)
(* FIBRE_SVD_ANGLE, FIBRE_SU2_REAL_DIAG_AT, _DIAG_NORMAL and _ORBIT inside   *)
(* FIBRE_TWISTED_AVERAGE_PROFILE of FLT/archcasimir.ml, copied to the        *)
(* top level with their proofs (CBDRAD_SVD_ANGLE is the auxiliary statement  *)
(* on the angle). The last one is the invariance on the right alone.         *)
(* ========================================================================= *)

let SU2_BI_INVARIANT_STEP = prove
 (`!(f:complex^2^2->complex) (a:complex) (b:complex) (c:complex)
    (d:complex) (p:complex) (q:complex) (r:complex) (s:complex).
     su2_bi_invariant f /\ norm a pow 2 + norm b pow 2 = &1 /\
     norm c pow 2 + norm d pow 2 = &1
     ==> f(ring_mat2 p q r s) =
         f(ring_mat2 ((a * p + b * r) * c - (a * q + b * s) * cnj d)
                     ((a * p + b * r) * d + (a * q + b * s) * cnj c)
                     ((cnj a * r - cnj b * p) * c -
                      (cnj a * s - cnj b * q) * cnj d)
                     ((cnj a * r - cnj b * p) * d +
                      (cnj a * s - cnj b * q) * cnj c))`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`a:complex`; `b:complex`; `c:complex`; `d:complex`;
    `ring_mat2 (p:complex) q r s`] o REWRITE_RULE[su2_bi_invariant]) THEN
  ASM_REWRITE_TAC[] THEN
  SIMP_TAC[RING_MATRIX_MUL_MAT2; COMPLEX_RING_CLAUSES; COMPLEX_RING_SUB;
           IN_UNIV] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN AP_TERM_TAC THEN
  REWRITE_TAC[RING_MAT2_EQ] THEN REPEAT CONJ_TAC THEN CONV_TAC COMPLEX_RING);;

let SU2_BI_INVARIANT_QR = prove
 (`!(f:complex^2^2->complex) (p:complex) (q:complex) (r:complex)
    (s:complex) (D:real).
     su2_bi_invariant f /\ &0 < D /\ p * s - q * r = Cx D
     ==> f(ring_mat2 p q r s) =
         f(ring_mat2 (Cx(sqrt(norm p pow 2 + norm r pow 2)))
                     ((cnj p * q + cnj r * s) /
                      Cx(sqrt(norm p pow 2 + norm r pow 2)))
                     (Cx(&0))
                     (Cx(D / sqrt(norm p pow 2 + norm r pow 2))))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < norm(p:complex) pow 2 + norm(r:complex) pow 2`
  ASSUME_TAC THENL
   [ASM_CASES_TAC `p = Cx(&0)` THENL
     [SUBGOAL_THEN `~(r = Cx(&0))` ASSUME_TAC THENL
       [DISCH_TAC THEN UNDISCH_TAC `p * s - q * r = Cx D` THEN
        ASM_REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO;
                        COMPLEX_SUB_REFL; CX_INJ] THEN ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC(REAL_ARITH `&0 < (y:real) /\ (x:real) = &0 ==> &0 < x +
            y`) THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC REAL_POW_LT THEN
          ASM_REWRITE_TAC[COMPLEX_NORM_NZ; COMPLEX_VEC_0];
          ASM_REWRITE_TAC[COMPLEX_NORM_0] THEN
          CONV_TAC REAL_RAT_REDUCE_CONV]];
      MATCH_MP_TAC(REAL_ARITH `&0 < (x:real) /\ &0 <= (y:real) ==> &0 < x +
          y`) THEN
      REWRITE_TAC[REAL_LE_POW_2] THEN MATCH_MP_TAC REAL_POW_LT THEN
      ASM_REWRITE_TAC[COMPLEX_NORM_NZ; COMPLEX_VEC_0]];
    ALL_TAC] THEN
  ABBREV_TAC `n = sqrt(norm(p:complex) pow 2 + norm(r:complex) pow 2)` THEN
  SUBGOAL_THEN `&0 < n /\
                n pow 2 = norm(p:complex) pow 2 + norm(r:complex) pow 2`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "n" THEN ASM_SIMP_TAC[SQRT_POS_LT; SQRT_POW_2; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:complex^2^2->complex`; `cnj p / Cx n`; `cnj r / Cx n`;
                 `Cx(&1)`; `Cx(&0)`; `p:complex`; `q:complex`; `r:complex`;
                 `s:complex`] SU2_BI_INVARIANT_STEP) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[COMPLEX_NORM_DIV; COMPLEX_NORM_CNJ; COMPLEX_NORM_CX;
                    COMPLEX_NORM_0] THEN
    CONJ_TAC THENL [ALL_TAC; CONV_TAC REAL_RAT_REDUCE_CONV] THEN
    ASM_SIMP_TAC[REAL_ARITH `&0 < (n:real) ==> abs n = n`] THEN
    UNDISCH_TAC `n pow 2 = norm(p:complex) pow 2 + norm(r:complex) pow 2` THEN
    UNDISCH_TAC `&0 < (n:real)` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[RING_MAT2_EQ] THEN
  REWRITE_TAC[CNJ_DIV; CNJ_CNJ; CNJ_CX; CX_DIV] THEN
  SUBGOAL_THEN `~(Cx n = Cx(&0)) /\
    Cx n pow 2 = Cx(norm(p:complex) pow 2) + Cx(norm(r:complex) pow 2)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [REWRITE_TAC[CX_INJ] THEN ASM_REAL_ARITH_TAC;
                    ASM_REWRITE_TAC[GSYM CX_POW; GSYM CX_ADD]];
    ALL_TAC] THEN
  MP_TAC(REWRITE_RULE[GSYM CX_POW] (SPEC `p:complex` COMPLEX_MUL_CNJ)) THEN
  MP_TAC(REWRITE_RULE[GSYM CX_POW] (SPEC `r:complex` COMPLEX_MUL_CNJ)) THEN
  UNDISCH_TAC `p * s - q * r = Cx D` THEN
  UNDISCH_TAC `Cx n pow 2 = Cx(norm(p:complex) pow 2) +
               Cx(norm(r:complex) pow 2)` THEN
  UNDISCH_TAC `~(Cx n = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD);;

let SU2_BI_INVARIANT_PHASE = prove
 (`!(f:complex^2^2->complex) (n:real) (w:complex) (d:real).
     su2_bi_invariant f
     ==> f(ring_mat2 (Cx n) w (Cx(&0)) (Cx d)) =
         f(ring_mat2 (Cx n) (Cx(norm w)) (Cx(&0)) (Cx d))`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `w = Cx(&0)` THENL
   [ASM_REWRITE_TAC[COMPLEX_NORM_0]; ALL_TAC] THEN
  ABBREV_TAC `a = csqrt(Cx(norm(w:complex)) / w)` THEN
  SUBGOAL_THEN `a pow 2 * w = Cx(norm(w:complex)) /\ norm(a:complex) pow 2 =
      &1
      /\
                cnj a * a = Cx(&1)` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `a pow 2 = Cx(norm(w:complex)) / w` ASSUME_TAC THENL
     [EXPAND_TAC "a" THEN REWRITE_TAC[CSQRT]; ALL_TAC] THEN
    SUBGOAL_THEN `norm(a:complex) pow 2 = &1` ASSUME_TAC THENL
     [REWRITE_TAC[GSYM COMPLEX_NORM_POW] THEN
      ASM_REWRITE_TAC[COMPLEX_NORM_DIV; COMPLEX_NORM_CX; REAL_ABS_NORM] THEN
      ASM_SIMP_TAC[REAL_DIV_REFL; COMPLEX_NORM_ZERO];
      ALL_TAC] THEN
    ASM_SIMP_TAC[COMPLEX_DIV_RMUL] THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_CNJ; GSYM CX_POW];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:complex^2^2->complex`; `a:complex`; `Cx(&0)`; `cnj a`;
                 `Cx(&0)`; `Cx n`; `w:complex`; `Cx(&0)`; `Cx d`]
                SU2_BI_INVARIANT_STEP) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[COMPLEX_NORM_CNJ; COMPLEX_NORM_0] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV;
    ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[RING_MAT2_EQ; CNJ_CNJ; CNJ_CX] THEN
  UNDISCH_TAC `a pow 2 * w = Cx(norm(w:complex))` THEN
  UNDISCH_TAC `cnj a * a = Cx(&1)` THEN CONV_TAC COMPLEX_RING);;

let CBDRAD_SVD_ANGLE = prove
 (`!(n:real) (w:real) (d:real).
     &0 <= n * w
     ==> ?t. (n * cos t + w * sin t) * (w * cos t - n * sin t) +
             (d * sin t) * (d * cos t) = &0`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\t:real. (n * cos t + w * sin t) * (w * cos t - n * sin t) +
              (d * sin t) * (d * cos t)`; `(&0:real)`; `pi / &2`; `(&0:real)`]
   REAL_IVT_DECREASING) THEN
  REWRITE_TAC[SIN_0; COS_0; SIN_PI2; COS_PI2] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MP_TAC PI_POS THEN REAL_ARITH_TAC;
      REPEAT(MATCH_MP_TAC REAL_CONTINUOUS_ON_ADD ORELSE
             MATCH_MP_TAC REAL_CONTINUOUS_ON_SUB ORELSE
             MATCH_MP_TAC REAL_CONTINUOUS_ON_MUL ORELSE CONJ_TAC) THEN
      REWRITE_TAC[ETA_AX; REAL_CONTINUOUS_ON_SIN; REAL_CONTINUOUS_ON_COS;
                  REAL_CONTINUOUS_ON_CONST];
      ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC];
    MESON_TAC[]]);;

let SU2_BI_INVARIANT_REAL_DIAG_AT = prove
 (`!(f:complex^2^2->complex) (n:real) (w:real) (d:real) (c:real) (s:real).
     su2_bi_invariant f /\ &0 < n /\ &0 < d /\ c pow 2 + s pow 2 = &1 /\
     (n * c + w * s) * (w * c - n * s) + (d * s) * (d * c) = &0
     ==> ?m1 m2. &0 < m1 /\ &0 < m2 /\ m1 * m2 = n * d /\
                 m1 pow 2 + m2 pow 2 = n pow 2 + w pow 2 + d pow 2 /\
                 f(ring_mat2 (Cx n) (Cx w) (Cx(&0)) (Cx d)) =
                 f(ring_mat2 (Cx m1) (Cx(&0)) (Cx(&0)) (Cx m2))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < ((n:real) * (c:real) + (w:real) * (s:real)) pow 2 +
      ((d:real) * s) pow 2` ASSUME_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH `&0 <= (x:real) /\ ~(x = &0) ==> &0 < x`) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_ADD THEN REWRITE_TAC[REAL_LE_POW_2]; ALL_TAC] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `((n:real) * (c:real) + (w:real) * (s:real)) pow 2 = &0 /\
        ((d:real) * s) pow 2 = &0`
    MP_TAC THENL
     [MP_TAC(SPEC `(n:real) * (c:real) + (w:real) * (s:real)` REAL_LE_POW_2)
         THEN
      MP_TAC(SPEC `(d:real) * (s:real)` REAL_LE_POW_2) THEN
          ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[REAL_POW_EQ_0; ARITH_EQ] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(n:real) * (d:real) = &0` MP_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`(n:real) * (c:real) + (w:real) * (s:real) = &0`; `(d:real) * (s:real)
           =
           &0`; `(c:real) pow 2 + (s:real) pow 2 = &1`] THEN
      CONV_TAC REAL_RING;
      ASM_SIMP_TAC[REAL_ENTIRE; REAL_LT_IMP_NZ]];
    ALL_TAC] THEN
  ABBREV_TAC `(m1:real) = sqrt(((n:real) * (c:real) + (w:real) * (s:real)) pow
      2
      + ((d:real) * s) pow 2)` THEN
  SUBGOAL_THEN `&0 < (m1:real) /\ m1 pow 2 = ((n:real) * (c:real) + (w:real) *
      (s:real)) pow 2 + ((d:real) * s) pow 2`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "m1" THEN ASM_SIMP_TAC[SQRT_POS_LT; SQRT_POW_2;
       REAL_LT_IMP_LE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:complex^2^2->complex`; `Cx(((n:real) * (c:real) + (w:real)
      *
      (s:real)) / (m1:real))`;
                 `Cx(((d:real) * (s:real)) / (m1:real))`; `Cx (c:real)`;
                     `Cx(--(s:real))`; `Cx (n:real)`; `Cx (w:real)`;
                 `Cx(&0)`; `Cx (d:real)`] SU2_BI_INVARIANT_STEP) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[COMPLEX_NORM_CX; REAL_ABS_NEG; REAL_POW2_ABS] THEN
    MAP_EVERY UNDISCH_TAC
     [`&0 < (m1:real)`; `(m1:real) pow 2 = ((n:real) * (c:real) + (w:real) *
         (s:real)) pow 2 + ((d:real) * s) pow 2`] THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  MAP_EVERY EXISTS_TAC [`m1:real`; `(n:real) * (d:real) / (m1:real)`] THEN
  REWRITE_TAC[CNJ_CX; GSYM CX_MUL; GSYM CX_ADD; GSYM CX_SUB; GSYM CX_NEG] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[]; ASM_SIMP_TAC[REAL_LT_DIV; REAL_LT_MUL]; ALL_TAC;
    ALL_TAC; AP_TERM_TAC THEN REWRITE_TAC[RING_MAT2_EQ; CX_INJ] THEN
    REPEAT CONJ_TAC] THEN
  MAP_EVERY UNDISCH_TAC
   [`((n:real) * (c:real) + (w:real) * (s:real)) * (w * c - n * s) + ((d:real)
       *
       s) * (d * c) = &0`;
    `(c:real) pow 2 + (s:real) pow 2 = &1`; `&0 < (m1:real)`;
    `(m1:real) pow 2 = ((n:real) * (c:real) + (w:real) * (s:real)) pow 2 +
        ((d:real) * s) pow 2`] THEN
  CONV_TAC REAL_FIELD);;

let SU2_BI_INVARIANT_DIAG_NORMAL = prove
 (`!(f:complex^2^2->complex) (m1:real) (m2:real) (D:real) (x:real).
     su2_bi_invariant f /\ &0 < m1 /\ &0 < m2 /\ D = m1 * m2 /\
     x = m1 pow 2 + m2 pow 2
     ==> f(ring_mat2 (Cx m1) (Cx(&0)) (Cx(&0)) (Cx m2)) =
         f(ring_mat2 (Cx((sqrt(x + &2 * D) + sqrt(x - &2 * D)) / &2))
                     (Cx(&0)) (Cx(&0))
                     (Cx((sqrt(x + &2 * D) - sqrt(x - &2 * D)) / &2)))`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `sqrt(((m1:real) pow 2 + (m2:real) pow 2) + &2 * m1 * m2) = m1 + m2 /\
    sqrt((m1 pow 2 + m2 pow 2) - &2 * m1 * m2) = abs(m1 - m2)`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [CONJ_TAC THEN MATCH_MP_TAC SQRT_UNIQUE THEN
    REWRITE_TAC[REAL_ABS_POS; REAL_POW2_ABS] THEN
    TRY(CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC]) THEN
    CONV_TAC REAL_RING;
    ALL_TAC] THEN
  ASM_CASES_TAC `(m2:real) <= m1` THENL
   [SUBGOAL_THEN `(((m1:real) + m2) + abs(m1 - m2)) / &2 = m1 /\
                  ((m1 + m2) - abs(m1 - m2)) / &2 = m2`
    (CONJUNCTS_THEN SUBST1_TAC) THENL [ASM_REAL_ARITH_TAC; REFL_TAC];
    SUBGOAL_THEN `(((m1:real) + m2) + abs(m1 - m2)) / &2 = m2 /\
                  ((m1 + m2) - abs(m1 - m2)) / &2 = m1`
    (CONJUNCTS_THEN SUBST1_TAC) THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(ISPECL [`f:complex^2^2->complex`; `Cx(&0)`; `Cx(&1)`; `Cx(&0)`;
                   `--Cx(&1)`; `Cx(m1:real)`; `Cx(&0)`; `Cx(&0)`;
                   `Cx(m2:real)`] SU2_BI_INVARIANT_STEP) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[COMPLEX_NORM_CX; NORM_NEG; COMPLEX_NORM_0] THEN
      CONV_TAC REAL_RAT_REDUCE_CONV;
      ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[RING_MAT2_EQ; CNJ_CX; CNJ_NEG] THEN CONV_TAC COMPLEX_RING]);;

let SU2_BI_INVARIANT_ORBIT = prove
 (`!(f:complex^2^2->complex) (p:complex) (q:complex) (r:complex)
    (s:complex) (D:real) (x:real).
     su2_bi_invariant f /\ &0 < D /\ p * s - q * r = Cx D /\
     inv_frob_sq(ring_mat2 p q r s) = x
     ==> f(ring_mat2 p q r s) =
         f(ring_mat2 (Cx((sqrt(x + &2 * D) + sqrt(x - &2 * D)) / &2))
                     (Cx(&0)) (Cx(&0))
                     (Cx((sqrt(x + &2 * D) - sqrt(x - &2 * D)) / &2)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`f:complex^2^2->complex`; `p:complex`; `q:complex`;
                `r:complex`; `s:complex`; `D:real`] SU2_BI_INVARIANT_QR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `&0 < norm(p:complex) pow 2 + norm(r:complex) pow 2`
  ASSUME_TAC THENL
   [ASM_CASES_TAC `p = Cx(&0)` THENL
     [SUBGOAL_THEN `~(r = Cx(&0))` ASSUME_TAC THENL
       [DISCH_TAC THEN UNDISCH_TAC `p * s - q * r = Cx D` THEN
        ASM_REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO;
                        COMPLEX_SUB_REFL; CX_INJ] THEN ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC(REAL_ARITH `&0 < (y:real) /\ (x:real) = &0 ==> &0 < x +
            y`) THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC REAL_POW_LT THEN
          ASM_REWRITE_TAC[COMPLEX_NORM_NZ; COMPLEX_VEC_0];
          ASM_REWRITE_TAC[COMPLEX_NORM_0] THEN
          CONV_TAC REAL_RAT_REDUCE_CONV]];
      MATCH_MP_TAC(REAL_ARITH `&0 < (x:real) /\ &0 <= (y:real) ==> &0 < x +
          y`) THEN
      REWRITE_TAC[REAL_LE_POW_2] THEN MATCH_MP_TAC REAL_POW_LT THEN
      ASM_REWRITE_TAC[COMPLEX_NORM_NZ; COMPLEX_VEC_0]];
    ALL_TAC] THEN
  ABBREV_TAC `n = sqrt(norm(p:complex) pow 2 + norm(r:complex) pow 2)` THEN
  SUBGOAL_THEN `&0 < (n:real) /\
                n pow 2 = norm(p:complex) pow 2 + norm(r:complex) pow 2`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "n" THEN ASM_SIMP_TAC[SQRT_POS_LT; SQRT_POW_2; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  ABBREV_TAC `w = (cnj p * q + cnj r * s) / Cx(n:real)` THEN
  MP_TAC(SPECL [`f:complex^2^2->complex`; `n:real`; `w:complex`;
                `(D:real) / n`] SU2_BI_INVARIANT_PHASE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPECL [`n:real`; `norm(w:complex)`; `(D:real) / n`]
               CBDRAD_SVD_ANGLE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_MUL; NORM_POS_LE; REAL_LT_IMP_LE]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `t:real`) THEN
  MP_TAC(SPECL [`f:complex^2^2->complex`; `n:real`; `norm(w:complex)`;
                `(D:real) / n`; `cos t`; `sin t`]
               SU2_BI_INVARIANT_REAL_DIAG_AT) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_DIV] THEN MP_TAC(SPEC `t:real` SIN_CIRCLE) THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `m1:real` (X_CHOOSE_THEN `m2:real`
    STRIP_ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SU2_BI_INVARIANT_DIAG_NORMAL THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [UNDISCH_TAC `(m1:real) * m2 = n * D / n` THEN UNDISCH_TAC `&0 < (n:real)`
       THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN `norm(w:complex) = norm(cnj p * q + cnj r * s) / n`
  ASSUME_TAC THENL
   [EXPAND_TAC "w" THEN
    ASM_SIMP_TAC[COMPLEX_NORM_DIV; COMPLEX_NORM_CX;
                 REAL_ARITH `&0 < (n:real) ==> abs n = n`];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `norm(cnj p * q + cnj r * s) pow 2 + norm(p * s - q * r) pow 2 =
    (norm(p:complex) pow 2 + norm(r:complex) pow 2) *
    (norm(q:complex) pow 2 + norm(s:complex) pow 2)`
  MP_TAC THENL
   [REWRITE_TAC[GSYM CX_INJ; CX_ADD; CX_MUL; CX_POW] THEN
    REWRITE_TAC[GSYM COMPLEX_MUL_CNJ] THEN
    REWRITE_TAC[CNJ_ADD; CNJ_MUL; CNJ_SUB; CNJ_CNJ] THEN CONV_TAC
        COMPLEX_RING;
    ALL_TAC] THEN
  ASM_SIMP_TAC[COMPLEX_NORM_CX; REAL_ARITH `&0 < (D:real) ==> abs D = D`] THEN
  EXPAND_TAC "x" THEN REWRITE_TAC[inv_frob_sq; RING_MAT2_COMPONENT] THEN
  MAP_EVERY UNDISCH_TAC
   [`(m1:real) pow 2 + m2 pow 2 = n pow 2 + norm(w:complex) pow 2 + (D / n)
       pow
       2`;
    `norm(w:complex) = norm(cnj p * q + cnj r * s) / n`;
    `(n:real) pow 2 = norm(p:complex) pow 2 + norm(r:complex) pow 2`;
    `&0 < (n:real)`; `&0 < (D:real)`] THEN
  CONV_TAC REAL_FIELD);;

let SU2_BI_INVARIANT_RIGHT = prove
 (`!(f:complex^2^2->complex) (c:complex) (d:complex) (x:complex^2^2).
      su2_bi_invariant f /\ norm c pow 2 + norm d pow 2 = &1
      ==> f(ring_matrix_mul complex_ring x
             (ring_mat2 c d (--(cnj d)) (cnj c))) = f x`,
  REWRITE_TAC[su2_bi_invariant] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`Cx(&1)`; `Cx(&0)`; `c:complex`; `d:complex`; `x:complex^2^2`]) THEN
  ASM_REWRITE_TAC[COMPLEX_NORM_CX; REAL_ABS_NUM; CNJ_CX; COMPLEX_NEG_0] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN AP_TERM_TAC THEN AP_THM_TAC THEN
  AP_TERM_TAC THEN SPEC_TAC(`x:complex^2^2`,`x:complex^2^2`) THEN
  REWRITE_TAC[FORALL_RING_MAT2] THEN
  SIMP_TAC[RING_MATRIX_MUL_MAT2; COMPLEX_RING_CLAUSES; IN_UNIV;
           RING_MAT2_EQ] THEN
  REPEAT GEN_TAC THEN REPEAT CONJ_TAC THEN CONV_TAC COMPLEX_RING);;

(* ========================================================================= *)
(* The radial theorem on GL2(C).                                             *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Abbreviations for the quotations of this part: the six curves of the      *)
(* definition of local_casimir_hol (mhc t = diag(e^t, e^-t) is also the flow *)
(* of the hypothesis), the hypothesis "ga is the derivative of fa along the  *)
(* flow on GL2(C)" (dflow fa ga), the radius of a matrix of determinant 1    *)
(* as a function of its inv_frob_sq (the matrix is in the double coset of    *)
(* mhc(radius x)) and the derivative radd of radius. Quotations are written  *)
(* with these names as free variables; cbdrad_tm puts the terms in and       *)
(* beta-reduces. No constant is defined.                                     *)
(* ------------------------------------------------------------------------- *)

let cbdrad_macros =
 [`mhc:real->complex^2^2`,
  `\t:real. ring_mat2 (cexp(Cx t)) (Cx(&0)) (Cx(&0)) (cexp(--Cx t))`;
  `mihc:real->complex^2^2`,
  `\t:real. ring_mat2 (cexp(Cx t * ii)) (Cx(&0)) (Cx(&0))
                      (cexp(--(Cx t * ii)))`;
  `mec:real->complex^2^2`,
  `\t:real. ring_mat2 (Cx(&1)) (Cx t) (Cx(&0)) (Cx(&1))`;
  `miec:real->complex^2^2`,
  `\t:real. ring_mat2 (Cx(&1)) (Cx t * ii) (Cx(&0)) (Cx(&1))`;
  `mfc:real->complex^2^2`,
  `\t:real. ring_mat2 (Cx(&1)) (Cx(&0)) (Cx t) (Cx(&1))`;
  `mifc:real->complex^2^2`,
  `\t:real. ring_mat2 (Cx(&1)) (Cx(&0)) (Cx t * ii) (Cx(&1))`;
  `dflow:(complex^2^2->complex)->(complex^2^2->complex)->bool`,
  `\(fa:complex^2^2->complex) (ga:complex^2^2->complex).
      !c. ~(ring_matrix_det complex_ring c = Cx(&0))
          ==> ((\t:real^1.
                  fa(ring_matrix_mul complex_ring c
                      (ring_mat2 (cexp(Cx(drop t))) (Cx(&0)) (Cx(&0))
                                 (cexp(--Cx(drop t))))))
               has_vector_derivative ga c) (at (vec 0))`;
  `radius:real->real`,
  `\x:real. log((sqrt(x + &2) + sqrt(x - &2)) / &2)`;
  `radd:real->real`,
  `\x:real. inv(&2 * sqrt(x + &2) * sqrt(x - &2))`];;

let cbdrad_tm (tm:term) =
  let tm' = vsubst (map (fun (v,t) -> (t,v)) cbdrad_macros) tm in
  let tm'' = rand(concl(REDEPTH_CONV BETA_CONV tm')) in
  let names = map (fst o dest_var o fst) cbdrad_macros in
  if exists (fun v -> mem (fst(dest_var v)) names) (frees tm'')
  then failwith "cbdrad_tm: an abbreviation is left (wrong type?)"
  else tm'';;

(* In the quotations of this part the abbreviations and the standing        *)
(* variables have their types without annotations (put back at the end of    *)
(* the file).                                                                *)

let cbdrad_saved_implicit_types = !the_implicit_types;;
the_implicit_types :=
  map (dest_var o fst) cbdrad_macros @
  ["af",`:complex^2^2->complex`; "a1",`:complex^2^2->complex`;
   "a2",`:complex^2^2->complex`; "af1",`:complex^2^2->complex`;
   "af2",`:complex^2^2->complex`; "om",`:complex->complex`;
   "lam",`:complex`;
   "dop",`:(real->complex^2^2)->(complex^2^2->complex)->
           complex^2^2->complex`] @
  !the_implicit_types;;

(* The conjuncts of the antecedent of the goal as assumptions h1, h2, ...    *)

let CBDRAD_LABEL_HYPS_TAC : tactic =
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    EVERY(map2 (fun i c -> LABEL_TAC ("h" ^ string_of_int i) c)
               (1--length cs) cs));;

(* From a derivative to the statement that there is one.                     *)

let CBDRAD_EXISTS_VD_TAC : thm_tactic =
  fun th -> EXISTS_TAC(rand(rator(concl th))) THEN ACCEPT_TAC th;;

(* ------------------------------------------------------------------------- *)
(* Complex 2 x 2 matrices in the form ring_mat2: product and determinant     *)
(* (the statements of COMPLEX_RING_MATRIX_MUL_MAT2, FLT/                     *)
(* cbd_real_iwasawa.ml, and COMPLEX_RING_MATRIX_DET_MAT2, FLT/               *)
(* infinite_adele_mixed.ml, which this file does not load), then the         *)
(* matrices of the curves.                                                   *)
(* ------------------------------------------------------------------------- *)

let CBDRAD_MUL_MAT2 = prove
 (`!(a:complex) (b:complex) (c:complex) (d:complex) (a':complex)
    (b':complex) (c':complex) (d':complex).
     ring_matrix_mul complex_ring (ring_mat2 a b c d) (ring_mat2 a' b' c' d') =
     ring_mat2 (a * a' + b * c') (a * b' + b * d')
               (c * a' + d * c') (c * b' + d * d')`,
  SIMP_TAC[RING_MATRIX_MUL_MAT2; COMPLEX_RING_CLAUSES; IN_UNIV]);;

let CBDRAD_DET_MAT2 = prove
 (`!(a:complex) (b:complex) (c:complex) (d:complex).
     ring_matrix_det complex_ring (ring_mat2 a b c d) = a * d - b * c`,
  SIMP_TAC[RING_MATRIX_DET_MAT2; COMPLEX_RING_CLAUSES; IN_UNIV] THEN
  REWRITE_TAC[ring_sub; COMPLEX_RING_CLAUSES; GSYM complex_sub]);;

(* The flows along mhc and mihc keep the determinant and commute.            *)

let CBDRAD_DET_MUL_MH = prove
 (cbdrad_tm
   `!(c:complex^2^2) t.
      ring_matrix_det complex_ring (ring_matrix_mul complex_ring c (mhc t)) =
      ring_matrix_det complex_ring c`,
  REWRITE_TAC[FORALL_RING_MAT2; CBDRAD_MUL_MAT2; CBDRAD_DET_MAT2] THEN
  REPEAT GEN_TAC THEN MP_TAC(SPEC `Cx t` CEXP_NEG_RMUL) THEN
  CONV_TAC COMPLEX_RING);;

let CBDRAD_DET_MUL_MIH = prove
 (cbdrad_tm
   `!(c:complex^2^2) t.
      ring_matrix_det complex_ring (ring_matrix_mul complex_ring c (mihc t)) =
      ring_matrix_det complex_ring c`,
  REWRITE_TAC[FORALL_RING_MAT2; CBDRAD_MUL_MAT2; CBDRAD_DET_MAT2] THEN
  REPEAT GEN_TAC THEN MP_TAC(SPEC `Cx t * ii` CEXP_NEG_RMUL) THEN
  CONV_TAC COMPLEX_RING);;

let CBDRAD_MH_MIH_COMMUTE = prove
 (cbdrad_tm
   `!(c:complex^2^2) s t.
      ring_matrix_mul complex_ring
        (ring_matrix_mul complex_ring c (mihc s)) (mhc t) =
      ring_matrix_mul complex_ring
        (ring_matrix_mul complex_ring c (mhc t)) (mihc s)`,
  REWRITE_TAC[FORALL_RING_MAT2; CBDRAD_MUL_MAT2; RING_MAT2_EQ] THEN
  REPEAT GEN_TAC THEN REPEAT CONJ_TAC THEN CONV_TAC COMPLEX_RING);;

(* The diagonal matrices mhc t: a one-parameter group in SL2(C).             *)

let CBDRAD_MH_ADD = prove
 (cbdrad_tm
   `!s t. ring_matrix_mul complex_ring (mhc s) (mhc t) = mhc(s + t)`,
  REWRITE_TAC[CBDRAD_MUL_MAT2; RING_MAT2_EQ; CX_ADD; COMPLEX_NEG_ADD;
              CEXP_ADD] THEN
  REPEAT GEN_TAC THEN REPEAT CONJ_TAC THEN CONV_TAC COMPLEX_RING);;

let CBDRAD_DET_MH = prove
 (cbdrad_tm `!t. ring_matrix_det complex_ring (mhc t) = Cx(&1)`,
  REWRITE_TAC[CBDRAD_DET_MAT2; CEXP_NEG_RMUL; COMPLEX_MUL_LZERO;
              COMPLEX_SUB_RZERO]);;

let CBDRAD_FROB_MH = prove
 (cbdrad_tm `!t. inv_frob_sq(mhc t) = exp t pow 2 + exp(--t) pow 2`,
  REWRITE_TAC[inv_frob_sq; RING_MAT2_COMPONENT; NORM_CEXP; RE_CX; RE_NEG;
              COMPLEX_NORM_CX; REAL_ABS_NUM] THEN
  REAL_ARITH_TAC);;

(* The curves mhc t0 * n(z) * nbar(w) for the unipotent matrices             *)
(* n(z) = [1 z; 0 1] and nbar(w) = [1 0; w 1]: the product, its determinant  *)
(* and its inv_frob_sq along w = s * e with |e| = 1.                         *)

let CBDRAD_UNIPOTENT_PRODUCT = prove
 (cbdrad_tm
   `!t0 z w.
      ring_matrix_mul complex_ring
        (ring_matrix_mul complex_ring (mhc t0)
           (ring_mat2 (Cx(&1)) z (Cx(&0)) (Cx(&1))))
        (ring_mat2 (Cx(&1)) (Cx(&0)) w (Cx(&1))) =
      ring_mat2 (cexp(Cx t0) * (Cx(&1) + z * w)) (cexp(Cx t0) * z)
                (cexp(--Cx t0) * w) (cexp(--Cx t0))`,
  REWRITE_TAC[CBDRAD_MUL_MAT2; RING_MAT2_EQ] THEN
  REPEAT GEN_TAC THEN REPEAT CONJ_TAC THEN CONV_TAC COMPLEX_RING);;

let CBDRAD_DET_CURVE = prove
 (cbdrad_tm
   `!t0 z w.
      ring_matrix_det complex_ring
       (ring_matrix_mul complex_ring
         (ring_matrix_mul complex_ring (mhc t0)
            (ring_mat2 (Cx(&1)) z (Cx(&0)) (Cx(&1))))
         (ring_mat2 (Cx(&1)) (Cx(&0)) w (Cx(&1)))) = Cx(&1)`,
  REWRITE_TAC[CBDRAD_UNIPOTENT_PRODUCT; CBDRAD_DET_MAT2] THEN
  REPEAT GEN_TAC THEN MP_TAC(SPEC `Cx t0` CEXP_NEG_RMUL) THEN
  CONV_TAC COMPLEX_RING);;

let CBDRAD_NORM_LINE = prove
 (`!(z:complex) (e:complex) s.
      norm(Cx(&1) + z * (Cx s * e)) pow 2 =
      (&1 + s * Re(z * e)) pow 2 + (s * Im(z * e)) pow 2`,
  REPEAT GEN_TAC THEN REWRITE_TAC[COMPLEX_SQNORM] THEN
  SUBGOAL_THEN `z * (Cx s * e) = Cx s * (z * e)` SUBST1_TAC THENL
   [CONV_TAC COMPLEX_RING; ALL_TAC] THEN
  REWRITE_TAC[RE_ADD; IM_ADD; RE_CX; IM_CX; RE_MUL_CX; IM_MUL_CX] THEN
  REAL_ARITH_TAC);;

let CBDRAD_FROB_CURVE = prove
 (cbdrad_tm
   `!t0 z (e:complex) s.
      norm e = &1
      ==> inv_frob_sq
           (ring_matrix_mul complex_ring
             (ring_matrix_mul complex_ring (mhc t0)
                (ring_mat2 (Cx(&1)) z (Cx(&0)) (Cx(&1))))
             (ring_mat2 (Cx(&1)) (Cx(&0)) (Cx s * e) (Cx(&1)))) =
          exp t0 pow 2 *
          ((&1 + s * Re(z * e)) pow 2 + (s * Im(z * e)) pow 2) +
          exp t0 pow 2 * norm z pow 2 +
          exp(--t0) pow 2 * s pow 2 + exp(--t0) pow 2`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[CBDRAD_UNIPOTENT_PRODUCT; inv_frob_sq; RING_MAT2_COMPONENT;
              COMPLEX_NORM_MUL; NORM_CEXP; RE_CX; RE_NEG; REAL_POW_MUL;
              CBDRAD_NORM_LINE; COMPLEX_NORM_CX; REAL_POW2_ABS] THEN
  ASM_REWRITE_TAC[REAL_POW_ONE; REAL_MUL_RID] THEN REAL_ARITH_TAC);;

(* A matrix of GL2(C) is a matrix of determinant 1 times a scalar.           *)

let CBDRAD_SCALAR_NORMALIZE = prove
 (`!(c:complex^2^2) z.
      z * z = ring_matrix_det complex_ring c /\ ~(z = Cx(&0))
      ==> ring_matrix_det complex_ring
           (ring_matrix_mul complex_ring c
              (ring_mat2 (inv z) (Cx(&0)) (Cx(&0)) (inv z))) = Cx(&1) /\
          ring_matrix_mul complex_ring
           (ring_matrix_mul complex_ring c
              (ring_mat2 (inv z) (Cx(&0)) (Cx(&0)) (inv z)))
           (ring_mat2 z (Cx(&0)) (Cx(&0)) z) = c`,
  REWRITE_TAC[FORALL_RING_MAT2; CBDRAD_MUL_MAT2; CBDRAD_DET_MAT2;
              RING_MAT2_EQ] THEN
  REPEAT GEN_TAC THEN CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* Invariance along the curve mihc (its matrices are in SU(2)).              *)
(* ------------------------------------------------------------------------- *)

let CBDRAD_RIGHT_MIH = prove
 (cbdrad_tm
   `!(f:complex^2^2->complex) (x:complex^2^2) s.
      su2_bi_invariant f
      ==> f(ring_matrix_mul complex_ring x (mihc s)) = f x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`f:complex^2^2->complex`; `cexp(Cx s * ii)`; `Cx(&0)`; `x:complex^2^2`]
   SU2_BI_INVARIANT_RIGHT) THEN
  ASM_REWRITE_TAC[CNJ_CX; COMPLEX_NEG_0; CNJ_CEXP; CNJ_MUL; CNJ_II;
                  COMPLEX_MUL_RNEG; NORM_CEXP; RE_MUL_II; IM_CX;
                  REAL_NEG_0; REAL_EXP_0; COMPLEX_NORM_CX; REAL_ABS_NUM] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The Cartan decomposition on SL2(C) in the form used here: a matrix of     *)
(* determinant 1 has inv_frob_sq at least 2 and is in the double coset of    *)
(* mhc(radius(inv_frob_sq)).                                                 *)
(* ------------------------------------------------------------------------- *)

let CBDRAD_FROB_GE = prove
 (`!(p:complex) (q:complex) (r:complex) (s:complex).
      p * s - q * r = Cx(&1)
      ==> &2 <= inv_frob_sq(ring_mat2 p q r s)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[inv_frob_sq; RING_MAT2_COMPONENT] THEN
  MP_TAC(ISPECL [`p * s:complex`; `q * r:complex`]
   (NORM_ARITH `!x y:real^N. norm(x - y) <= norm x + norm y`)) THEN
  ASM_REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX; REAL_ABS_NUM] THEN
  MP_TAC(SPEC `norm(p:complex) - norm(s:complex)` REAL_LE_POW_2) THEN
  MP_TAC(SPEC `norm(q:complex) - norm(r:complex)` REAL_LE_POW_2) THEN
  REAL_ARITH_TAC);;

let CBDRAD_CARTAN = prove
 (cbdrad_tm
   `!(f:complex^2^2->complex) (p:complex) (q:complex) (r:complex)
     (s:complex).
      su2_bi_invariant f /\ p * s - q * r = Cx(&1)
      ==> f(ring_mat2 p q r s) =
          f(mhc(radius(inv_frob_sq(ring_mat2 p q r s))))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `x = inv_frob_sq(ring_mat2 (p:complex) q r s)` THEN
  SUBGOAL_THEN `&2 <= x` ASSUME_TAC THENL
   [EXPAND_TAC "x" THEN MATCH_MP_TAC CBDRAD_FROB_GE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`f:complex^2^2->complex`; `p:complex`; `q:complex`; `r:complex`;
    `s:complex`; `&1`; `x:real`] SU2_BI_INVARIANT_ORBIT) THEN
  ASM_REWRITE_TAC[REAL_LT_01; REAL_MUL_RID] THEN DISCH_THEN SUBST1_TAC THEN
  AP_TERM_TAC THEN REWRITE_TAC[RING_MAT2_EQ] THEN
  SUBGOAL_THEN
   `&0 < sqrt(x + &2) /\ &0 <= sqrt(x - &2) /\
    sqrt(x + &2) pow 2 = x + &2 /\ sqrt(x - &2) pow 2 = x - &2`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC SQRT_POS_LT; MATCH_MP_TAC SQRT_POS_LE;
      MATCH_MP_TAC SQRT_POW_2; MATCH_MP_TAC SQRT_POW_2] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `al = (sqrt(x + &2) + sqrt(x - &2)) / &2` THEN
  SUBGOAL_THEN `&0 < al` ASSUME_TAC THENL
   [EXPAND_TAC "al" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(sqrt(x + &2) - sqrt(x - &2)) / &2 = inv al` SUBST1_TAC THENL
   [EXPAND_TAC "al" THEN
    MAP_EVERY UNDISCH_TAC
     [`&0 < sqrt(x + &2)`; `&0 <= sqrt(x - &2)`;
      `sqrt(x + &2) pow 2 = x + &2`; `sqrt(x - &2) pow 2 = x - &2`] THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  REWRITE_TAC[GSYM CX_NEG; GSYM CX_EXP; REAL_EXP_NEG; CX_INJ] THEN
  ASM_SIMP_TAC[EXP_LOG]);;

let CBDRAD_CARTAN_DET = prove
 (cbdrad_tm
   `!(f:complex^2^2->complex) (c:complex^2^2).
      su2_bi_invariant f /\ ring_matrix_det complex_ring c = Cx(&1)
      ==> f c = f(mhc(radius(inv_frob_sq c)))`,
  GEN_TAC THEN REWRITE_TAC[FORALL_RING_MAT2; CBDRAD_DET_MAT2] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CBDRAD_CARTAN THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The function radius and its derivative radd for arguments above 2, and    *)
(* their values at inv_frob_sq(mhc t) = e^2t + e^-2t for t > 0.              *)
(* ------------------------------------------------------------------------- *)

let CBDRAD_SQRT_POS = prove
 (`!x. &2 < x ==> &0 < sqrt(x + &2) /\ &0 < sqrt(x - &2)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SQRT_POS_LT THEN ASM_REAL_ARITH_TAC);;

let CBDRAD_RADIUS_DERIV = prove
 (cbdrad_tm
   `!x. &2 < x ==> (radius has_real_derivative radd x) (atreal x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `x:real` CBDRAD_SQRT_POS) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN REAL_DIFF_TAC THEN
  REPEAT CONJ_TAC THEN TRY ASM_REAL_ARITH_TAC THEN
  MAP_EVERY UNDISCH_TAC [`&0 < sqrt(x + &2)`; `&0 < sqrt(x - &2)`] THEN
  CONV_TAC REAL_FIELD);;

let CBDRAD_RADD_DIFFERENTIABLE = prove
 (cbdrad_tm `!x. &2 < x ==> radd real_differentiable (atreal x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `x:real` CBDRAD_SQRT_POS) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN REAL_DIFFERENTIABLE_TAC THEN
  REWRITE_TAC[REAL_ENTIRE] THEN ASM_REAL_ARITH_TAC);;

let CBDRAD_EXP_GAP = prove
 (`!t. &0 < t ==> &0 < exp t pow 2 - exp(--t) pow 2`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[REAL_SUB_LT] THEN
  MATCH_MP_TAC REAL_POW_LT2 THEN
  REWRITE_TAC[ARITH_EQ; REAL_EXP_POS_LE; REAL_EXP_MONO_LT] THEN
  ASM_REAL_ARITH_TAC);;

let CBDRAD_FROB_GT = prove
 (`!t. &0 < t ==> &2 < exp t pow 2 + exp(--t) pow 2`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`exp t - exp(--t)`; `2`] REAL_POW_LT) THEN
  MP_TAC(SPEC `t:real` REAL_EXP_NEG_MUL) THEN
  SUBGOAL_THEN `exp(--t) < exp t` MP_TAC THENL
   [REWRITE_TAC[REAL_EXP_MONO_LT] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REAL_ARITH_TAC);;

let CBDRAD_SQRT_EXP = prove
 (`!t. &0 < t
       ==> sqrt((exp t pow 2 + exp(--t) pow 2) + &2) = exp t + exp(--t) /\
           sqrt((exp t pow 2 + exp(--t) pow 2) - &2) = exp t - exp(--t)`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC `t:real` REAL_EXP_NEG_MUL) THEN
  MP_TAC(SPEC `t:real` REAL_EXP_POS_LT) THEN
  MP_TAC(SPEC `--t:real` REAL_EXP_POS_LT) THEN
  SUBGOAL_THEN `exp(--t) < exp t` MP_TAC THENL
   [REWRITE_TAC[REAL_EXP_MONO_LT] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SPEC_TAC(`exp(--t)`,`eb:real`) THEN SPEC_TAC(`exp t`,`ea:real`) THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SQRT_UNIQUE THEN
  (CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC]) THEN
  UNDISCH_TAC `ea * eb = &1` THEN CONV_TAC REAL_RING);;

let CBDRAD_RADIUS_EXP = prove
 (cbdrad_tm
   `!t. &0 < t ==> radius(exp t pow 2 + exp(--t) pow 2) = t`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[CBDRAD_SQRT_EXP] THEN
  REWRITE_TAC[REAL_ARITH `((a + b) + (a - b)) / &2 = a`; LOG_EXP]);;

let CBDRAD_RADD_EXP = prove
 (cbdrad_tm
   `!t. &0 < t
        ==> radd(exp t pow 2 + exp(--t) pow 2) =
            inv(&2 * (exp t pow 2 - exp(--t) pow 2))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[CBDRAD_SQRT_EXP] THEN
  AP_TERM_TAC THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The profile t |-> af(mhc t) of a function with a derivative a1 along the  *)
(* flow: its derivative is t |-> a1(mhc t). For a function that is invariant *)
(* under SU(2) on both sides the profile is even, the profile of a1 is odd   *)
(* and the profile of a second derivative a2 is even.                        *)
(* ------------------------------------------------------------------------- *)

let CBDRAD_PROFILE_DERIV = prove
 (cbdrad_tm
   `!af a1. dflow af a1
            ==> !t. ((\s:real^1. af(mhc(drop s))) has_vector_derivative
                     a1(mhc t)) (at (lift t))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_SHIFT_AT THEN
  REWRITE_TAC[DROP_ADD; LIFT_DROP] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC (cbdrad_tm `mhc t`)) THEN
  REWRITE_TAC[CBDRAD_DET_MH; CBDRAD_MH_ADD; CX_INJ; REAL_OF_NUM_EQ;
              ARITH_EQ]);;

let CBDRAD_PROFILE_EVEN = prove
 (cbdrad_tm
   `!(f:complex^2^2->complex) t.
      su2_bi_invariant f ==> f(mhc(--t)) = f(mhc t)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:complex^2^2->complex`; cbdrad_tm `mhc(--t)`]
    CBDRAD_CARTAN_DET) THEN
  MP_TAC(ISPECL [`f:complex^2^2->complex`; cbdrad_tm `mhc t`]
    CBDRAD_CARTAN_DET) THEN
  ASM_REWRITE_TAC[CBDRAD_DET_MH; CBDRAD_FROB_MH; REAL_NEG_NEG] THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `exp(--t) pow 2 + exp t pow 2 = exp t pow 2 + exp(--t) pow 2`
   (fun th -> REWRITE_TAC[th]) THEN
  REAL_ARITH_TAC);;

let CBDRAD_PROFILE_ODD = prove
 (cbdrad_tm
   `!af a1. su2_bi_invariant af /\ dflow af a1
            ==> !t. a1(mhc(--t)) = --(a1(mhc t))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(LABEL_TAC "pd" o MATCH_MP CBDRAD_PROFILE_DERIV) THEN
  X_GEN_TAC `t:real` THEN
  MP_TAC(ISPECL
   [cbdrad_tm `\s:real^1. af(mhc(drop s))`; cbdrad_tm `a1(mhc(--t))`;
    `lift t`] HAS_VECTOR_DERIVATIVE_REFLECT_AT) THEN
  REWRITE_TAC[GSYM LIFT_NEG; DROP_NEG] THEN
  ASM_SIMP_TAC[CBDRAD_PROFILE_EVEN] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [cbdrad_tm `\s:real^1. af(mhc(drop s))`; `lift t`;
    cbdrad_tm `a1(mhc t)`; cbdrad_tm `--(a1(mhc(--t)))`]
   VECTOR_DERIVATIVE_UNIQUE_AT) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING);;

let CBDRAD_PROFILE_EVEN2 = prove
 (cbdrad_tm
   `!af a1 a2. su2_bi_invariant af /\ dflow af a1 /\ dflow a1 a2
               ==> !t. a2(mhc(--t)) = a2(mhc t)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`af`; `a1`] CBDRAD_PROFILE_ODD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "odd") THEN
  MP_TAC(ISPECL [`a1`; `a2`] CBDRAD_PROFILE_DERIV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "pd") THEN
  X_GEN_TAC `t:real` THEN
  MP_TAC(ISPECL
   [cbdrad_tm `\s:real^1. a1(mhc(drop s))`; cbdrad_tm `a2(mhc(--t))`;
    `lift t`] HAS_VECTOR_DERIVATIVE_REFLECT_AT) THEN
  REWRITE_TAC[GSYM LIFT_NEG; DROP_NEG] THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  USE_THEN "pd"
   (MP_TAC o MATCH_MP HAS_VECTOR_DERIVATIVE_NEG o SPEC `t:real`) THEN
  REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [cbdrad_tm `\s:real^1. --(a1(mhc(drop s)))`; `lift t`;
    cbdrad_tm `--(a2(mhc(--t)))`; cbdrad_tm `--(a2(mhc t))`]
   VECTOR_DERIVATIVE_UNIQUE_AT) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* The derivative of af along a curve m in SL2(C): af(m s) is the profile at *)
(* radius(inv_frob_sq(m s)), so the chain rule applies where inv_frob_sq is  *)
(* above 2. Then the curves s |-> mhc t0 * n(z) * nbar(s * e), |e| = 1.      *)
(* ------------------------------------------------------------------------- *)

let CBDRAD_CURVE_DERIV = prove
 (cbdrad_tm
   `!af a1.
      su2_bi_invariant af /\ dflow af a1
      ==> !(m:real->complex^2^2) (h:real->real) h' x0.
            (!s. ring_matrix_det complex_ring (m s) = Cx(&1)) /\
            (!s. inv_frob_sq(m s) = h s) /\
            (h has_real_derivative h') (atreal(&0)) /\
            h(&0) = x0 /\ &2 < x0
            ==> ((\s:real^1. af(m(drop s))) has_vector_derivative
                 Cx(radd x0 * h') * a1(mhc(radius x0))) (at (vec 0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   (cbdrad_tm
     `(\s:real^1. af((m:real->complex^2^2)(drop s))) =
      (\s:real^1. af(mhc(radius((h:real->real)(drop s)))))`)
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `s:real^1` THEN
    MP_TAC(ISPECL [`af`; `(m:real->complex^2^2)(drop s)`]
      CBDRAD_CARTAN_DET) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [cbdrad_tm `\s:real^1. af(mhc(drop s))`;
    cbdrad_tm `a1(mhc(radius(x0:real)))`;
    cbdrad_tm `\s:real. radius((h:real->real) s)`;
    cbdrad_tm `radd(x0:real) * h'`; `&0`]
   HAS_VECTOR_DERIVATIVE_REAL_CHAIN_AT) THEN
  ASM_REWRITE_TAC[LIFT_DROP; LIFT_NUM; COMPLEX_CMUL] THEN
  DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`h:real->real`; cbdrad_tm `radius`; `h':real`;
      cbdrad_tm `radd(x0:real)`; `&0`] REAL_DIFF_CHAIN_ATREAL) THEN
    ASM_REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC CBDRAD_RADIUS_DERIV THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`af`; `a1`] CBDRAD_PROFILE_DERIV) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MATCH_ACCEPT_TAC o SPEC (cbdrad_tm `radius(x0:real)`))]);;

let CBDRAD_UNIPOTENT_DERIV = prove
 (cbdrad_tm
   `!af a1 t0 z (e:complex).
      su2_bi_invariant af /\ dflow af a1 /\ &0 < t0 /\ norm e = &1
      ==> ((\s:real^1.
              af(ring_matrix_mul complex_ring
                  (ring_matrix_mul complex_ring (mhc t0)
                     (ring_mat2 (Cx(&1)) z (Cx(&0)) (Cx(&1))))
                  (ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(drop s) * e) (Cx(&1)))))
           has_vector_derivative
           Cx(radd(exp t0 pow 2 * (&1 + norm z pow 2) + exp(--t0) pow 2) *
              (&2 * exp t0 pow 2 * Re(z * e))) *
           a1(mhc(radius(exp t0 pow 2 * (&1 + norm z pow 2) +
                         exp(--t0) pow 2)))) (at (vec 0))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`af`; `a1`] CBDRAD_CURVE_DERIV) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL
   [cbdrad_tm
     `\s:real. ring_matrix_mul complex_ring
                (ring_matrix_mul complex_ring (mhc t0)
                   (ring_mat2 (Cx(&1)) z (Cx(&0)) (Cx(&1))))
                (ring_mat2 (Cx(&1)) (Cx(&0)) (Cx s * e) (Cx(&1)))`;
    `\s:real. exp t0 pow 2 *
              ((&1 + s * Re(z * e)) pow 2 + (s * Im(z * e)) pow 2) +
              exp t0 pow 2 * norm(z:complex) pow 2 +
              exp(--t0) pow 2 * s pow 2 + exp(--t0) pow 2`;
    `&2 * exp t0 pow 2 * Re(z * e)`;
    `exp t0 pow 2 * (&1 + norm(z:complex) pow 2) + exp(--t0) pow 2`]) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[CBDRAD_DET_CURVE];
    GEN_TAC THEN MATCH_MP_TAC CBDRAD_FROB_CURVE THEN ASM_REWRITE_TAC[];
    REAL_DIFF_TAC THEN CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC REAL_RING;
    CONV_TAC REAL_RING;
    MP_TAC(SPEC `t0:real` CBDRAD_FROB_GT) THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`exp t0 pow 2`; `norm(z:complex) pow 2`] REAL_LE_MUL) THEN
    REWRITE_TAC[REAL_LE_POW_2] THEN REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The coefficient function of the unipotent term has a derivative at 0, and *)
(* a function kf with a derivative at 0 times t (times t * ii) has the       *)
(* derivative kf 0 (kf 0 * ii) at 0.                                         *)
(* ------------------------------------------------------------------------- *)

let CBDRAD_KAPPA_DERIV = prove
 (cbdrad_tm
   `!a1 a2 (h:real->real) h' cst.
      dflow a1 a2 /\ (h has_real_derivative h') (atreal(&0)) /\ &2 < h(&0)
      ==> ?kd. ((\t:real^1. Cx(cst * radd(h(drop t))) *
                            a1(mhc(radius(h(drop t)))))
                has_vector_derivative kd) (at (vec 0))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `(h:real->real)(&0)` CBDRAD_RADD_DIFFERENTIABLE) THEN
  ASM_REWRITE_TAC[real_differentiable] THEN
  DISCH_THEN(X_CHOOSE_TAC `rd:real`) THEN
  SUBGOAL_THEN
   (cbdrad_tm
     `((\t:real^1. Cx(cst * radd((h:real->real)(drop t))))
       has_vector_derivative Cx(cst * (rd * h'))) (at (vec 0))`)
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM LIFT_NUM] THEN
    MP_TAC(ISPECL
     [cbdrad_tm `\s:real. cst * radd((h:real->real) s)`;
      `cst * (rd * h'):real`; `&0`] CBDRAD_VD_CX_DROP) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    MP_TAC(ISPECL
     [cbdrad_tm `\s:real. radd((h:real->real) s)`; `rd * h':real`;
      `cst:real`; `&0`] HAS_REAL_DERIVATIVE_LMUL_ATREAL) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    MP_TAC(ISPECL
     [`h:real->real`; cbdrad_tm `radd`; `h':real`; `rd:real`; `&0`]
     REAL_DIFF_CHAIN_ATREAL) THEN
    ASM_REWRITE_TAC[o_DEF];
    ALL_TAC] THEN
  SUBGOAL_THEN
   (cbdrad_tm
     `((\t:real^1. a1(mhc(radius((h:real->real)(drop t)))))
       has_vector_derivative
       Cx(radd(h(&0)) * h') * a2(mhc(radius(h(&0))))) (at (vec 0))`)
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [cbdrad_tm `\s:real^1. a1(mhc(drop s))`;
      cbdrad_tm `a2(mhc(radius((h:real->real)(&0))))`;
      cbdrad_tm `\s:real. radius((h:real->real) s)`;
      cbdrad_tm `radd((h:real->real)(&0)) * h'`; `&0`]
     HAS_VECTOR_DERIVATIVE_REAL_CHAIN_AT) THEN
    REWRITE_TAC[LIFT_DROP; LIFT_NUM; COMPLEX_CMUL] THEN
    DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`h:real->real`; cbdrad_tm `radius`; `h':real`;
        cbdrad_tm `radd((h:real->real)(&0))`; `&0`]
       REAL_DIFF_CHAIN_ATREAL) THEN
      ASM_REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
      MATCH_MP_TAC CBDRAD_RADIUS_DERIV THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`a1`; `a2`] CBDRAD_PROFILE_DERIV) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MATCH_ACCEPT_TAC o
        SPEC (cbdrad_tm `radius((h:real->real)(&0))`))];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [cbdrad_tm `\t:real^1. Cx(cst * radd((h:real->real)(drop t)))`;
    cbdrad_tm `\t:real^1. a1(mhc(radius((h:real->real)(drop t))))`;
    `Cx(cst * (rd * h'))`;
    cbdrad_tm `Cx(radd((h:real->real)(&0)) * h') * a2(mhc(radius(h(&0))))`;
    `vec 0:real^1`] CBDRAD_VD_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN CBDRAD_EXISTS_VD_TAC);;

let CBDRAD_KAPPA_LINE = prove
 (`!(kf:real^1->complex) kd.
      (kf has_vector_derivative kd) (at (vec 0))
      ==> ((\t. kf t * Cx(drop t)) has_vector_derivative kf(vec 0))
          (at (vec 0)) /\
          ((\t. kf t * (Cx(drop t) * ii)) has_vector_derivative
           kf(vec 0) * ii) (at (vec 0))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `((\t:real^1. Cx(drop t)) has_vector_derivative Cx(&1)) (at (vec 0))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_REAL_COMPLEX THEN
    REWRITE_TAC[HAS_COMPLEX_DERIVATIVE_ID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((\t:real^1. (kf:real^1->complex) t * Cx(drop t))
     has_vector_derivative kf(vec 0)) (at (vec 0))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CBDRAD_VD_EQ THEN
    EXISTS_TAC
     `(kf:real^1->complex)(vec 0) * Cx(&1) + kd * Cx(drop(vec 0))` THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`kf:real^1->complex`; `\t:real^1. Cx(drop t)`; `kd:complex`;
        `Cx(&1)`; `vec 0:real^1`] CBDRAD_VD_MUL) THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[DROP_VEC; COMPLEX_MUL_RZERO; COMPLEX_ADD_RID;
                  COMPLEX_MUL_RID]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(\t:real^1. (kf:real^1->complex) t * (Cx(drop t) * ii)) =
    (\t. ii * (kf t * Cx(drop t)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  MATCH_MP_TAC CBDRAD_VD_EQ THEN
  EXISTS_TAC `ii * (kf:real^1->complex)(vec 0)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_COMPLEX_LMUL THEN ASM_REWRITE_TAC[];
    CONV_TAC COMPLEX_RING]);;

(* ------------------------------------------------------------------------- *)
(* The operator local_casimir_hol in terms of an operator dop for the        *)
(* "derivative or 0" at 0 along a curve (the function dd of the definition): *)
(* the lemmas below are stated for every dop with the defining equation      *)
(* cbdrad_dop_eq, and CBDRAD_DOP_EXISTS gives one.                           *)
(* ------------------------------------------------------------------------- *)

let cbdrad_dop_eq =
 `!(m:real->complex^2^2) (q:complex^2^2->complex) (x:complex^2^2).
     dop m q x =
     if (\t:real^1. q(ring_matrix_mul complex_ring x (m(drop t))))
        differentiable (at (lift(&0)))
     then vector_derivative
           (\t:real^1. q(ring_matrix_mul complex_ring x (m(drop t))))
           (at (lift(&0)))
     else Cx(&0)`;;

let cbdrad_dop =
  find (fun v -> fst(dest_var v) = "dop") (frees cbdrad_dop_eq);;

let cbdrad_dop_thm (tm:term) =
  mk_forall(cbdrad_dop,mk_imp(cbdrad_dop_eq,cbdrad_tm tm));;

let CBDRAD_DOP_EXISTS = prove
 (mk_exists(cbdrad_dop,cbdrad_dop_eq),
  EXISTS_TAC
   `\(m:real->complex^2^2) (q:complex^2^2->complex) (x:complex^2^2).
       if (\t:real^1. q(ring_matrix_mul complex_ring x (m(drop t))))
          differentiable (at (lift(&0)))
       then vector_derivative
             (\t:real^1. q(ring_matrix_mul complex_ring x (m(drop t))))
             (at (lift(&0)))
       else Cx(&0)` THEN
  REWRITE_TAC[]);;

let CBDRAD_LOCAL_CASIMIR_HOL_FORM = prove
 (cbdrad_dop_thm
   `!(w:complex^2^2->complex) (x:complex^2^2).
      local_casimir_hol w x =
      --((Cx(&1 / &4) *
          (Cx(&1 / &2) *
           (dop mhc (\y. Cx(&1 / &2) * (dop mhc w y - ii * dop mihc w y)) x -
            ii *
            dop mihc (\y. Cx(&1 / &2) * (dop mhc w y - ii * dop mihc w y))
                x)) -
          Cx(&1 / &2) * (Cx(&1 / &2) * (dop mhc w x - ii * dop mihc w x))) +
         Cx(&1 / &2) *
         (dop mec (\y. Cx(&1 / &2) * (dop mfc w y - ii * dop mifc w y)) x -
          ii *
          dop miec (\y. Cx(&1 / &2) * (dop mfc w y - ii * dop mifc w y)) x))`,
  GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN
  ASM_REWRITE_TAC[local_casimir_hol] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN ASM_REWRITE_TAC[]);;

(* The value of dop where the function along the curve has a derivative.     *)

let CBDRAD_DOP_VALUE = prove
 (cbdrad_dop_thm
   `!(m:real->complex^2^2) (q:complex^2^2->complex) (x:complex^2^2) d.
      ((\t:real^1. q(ring_matrix_mul complex_ring x (m(drop t))))
       has_vector_derivative d) (at (vec 0))
      ==> dop m q x = d`,
  GEN_TAC THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[LIFT_NUM] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC CBDRAD_DERIV_OR_ZERO THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The diagonal terms: along mihc everything is constant (invariance on the  *)
(* right), along mhc the derivatives are those of the hypothesis.            *)
(* ------------------------------------------------------------------------- *)

let CBDRAD_DOP_MIH_ZERO = prove
 (cbdrad_dop_thm
   `!(f:complex^2^2->complex) (x:complex^2^2).
      su2_bi_invariant f ==> dop mihc f x = Cx(&0)`,
  GEN_TAC THEN DISCH_THEN(fun dth ->
    REPEAT STRIP_TAC THEN MATCH_MP_TAC(MATCH_MP CBDRAD_DOP_VALUE dth)) THEN
  ASM_SIMP_TAC[CBDRAD_RIGHT_MIH] THEN
  REWRITE_TAC[GSYM COMPLEX_VEC_0; HAS_VECTOR_DERIVATIVE_CONST]);;

let CBDRAD_DOP_MH = prove
 (cbdrad_dop_thm
   `!af a1 (c:complex^2^2).
      dflow af a1 /\ ~(ring_matrix_det complex_ring c = Cx(&0))
      ==> dop mhc af c = a1 c`,
  GEN_TAC THEN DISCH_THEN(fun dth ->
    REPEAT STRIP_TAC THEN MATCH_MP_TAC(MATCH_MP CBDRAD_DOP_VALUE dth)) THEN
  REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let CBDRAD_A1_MIH = prove
 (cbdrad_tm
   `!af a1 (c:complex^2^2) s.
      su2_bi_invariant af /\ dflow af a1 /\
      ~(ring_matrix_det complex_ring c = Cx(&0))
      ==> a1(ring_matrix_mul complex_ring c (mihc s)) = a1 c`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC VECTOR_DERIVATIVE_UNIQUE_AT THEN
  MAP_EVERY EXISTS_TAC
   [cbdrad_tm
     `\t:real^1. af(ring_matrix_mul complex_ring (c:complex^2^2)
                      (mhc(drop t)))`;
    `vec 0:real^1`] THEN
  CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC
     (cbdrad_tm
       `ring_matrix_mul complex_ring (c:complex^2^2) (mihc s)`)) THEN
    ASM_REWRITE_TAC[CBDRAD_DET_MUL_MIH; CBDRAD_MH_MIH_COMMUTE] THEN
    ASM_SIMP_TAC[CBDRAD_RIGHT_MIH];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let CBDRAD_DOP_MH_W = prove
 (cbdrad_dop_thm
   `!af a1 a2 (c:complex^2^2).
      su2_bi_invariant af /\ dflow af a1 /\ dflow a1 a2 /\
      ~(ring_matrix_det complex_ring c = Cx(&0))
      ==> dop mhc (\y. Cx(&1 / &2) * (dop mhc af y - ii * dop mihc af y)) c =
          Cx(&1 / &2) * a2 c`,
  GEN_TAC THEN DISCH_THEN(fun dth ->
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(MATCH_MP CBDRAD_DOP_VALUE dth) THEN
    SUBGOAL_THEN
     (cbdrad_tm
       `(!y. ~(ring_matrix_det complex_ring y = Cx(&0))
             ==> dop mhc af y = a1 y) /\
        (!y. dop mihc af y = Cx(&0))`)
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN REPEAT STRIP_TAC THENL
       [MATCH_MP_TAC(MATCH_MP CBDRAD_DOP_MH dth);
        MATCH_MP_TAC(MATCH_MP CBDRAD_DOP_MIH_ZERO dth)] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC]) THEN
  ASM_SIMP_TAC[CBDRAD_DET_MUL_MH; COMPLEX_MUL_RZERO; COMPLEX_SUB_RZERO] THEN
  MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_COMPLEX_LMUL THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let CBDRAD_DOP_MIH_W = prove
 (cbdrad_dop_thm
   `!af a1 (c:complex^2^2).
      su2_bi_invariant af /\ dflow af a1 /\
      ~(ring_matrix_det complex_ring c = Cx(&0))
      ==> dop mihc (\y. Cx(&1 / &2) * (dop mhc af y - ii * dop mihc af y)) c =
          Cx(&0)`,
  GEN_TAC THEN DISCH_THEN(fun dth ->
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(MATCH_MP CBDRAD_DOP_VALUE dth) THEN
    SUBGOAL_THEN
     (cbdrad_tm
       `(!y. ~(ring_matrix_det complex_ring y = Cx(&0))
             ==> dop mhc af y = a1 y) /\
        (!y. dop mihc af y = Cx(&0))`)
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN REPEAT STRIP_TAC THENL
       [MATCH_MP_TAC(MATCH_MP CBDRAD_DOP_MH dth);
        MATCH_MP_TAC(MATCH_MP CBDRAD_DOP_MIH_ZERO dth)] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC]) THEN
  ASM_SIMP_TAC[CBDRAD_DET_MUL_MIH; COMPLEX_MUL_RZERO; COMPLEX_SUB_RZERO] THEN
  SUBGOAL_THEN
   (cbdrad_tm
     `!s. a1(ring_matrix_mul complex_ring (c:complex^2^2) (mihc s)) = a1 c`)
   (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN MATCH_MP_TAC CBDRAD_A1_MIH THEN EXISTS_TAC `af` THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[GSYM COMPLEX_VEC_0; HAS_VECTOR_DERIVATIVE_CONST]]);;

(* ------------------------------------------------------------------------- *)
(* The unipotent term: del mfc mifc af at mhc t0 * n(z) is a coefficient     *)
(* times z, and del mec miec of that at mhc t0 is the coefficient at z = 0.  *)
(* ------------------------------------------------------------------------- *)

let CBDRAD_DOP_MF = prove
 (cbdrad_dop_thm
   `!af a1 t0 z.
      su2_bi_invariant af /\ dflow af a1 /\ &0 < t0
      ==> dop mfc af
            (ring_matrix_mul complex_ring (mhc t0)
               (ring_mat2 (Cx(&1)) z (Cx(&0)) (Cx(&1)))) =
          Cx(radd(exp t0 pow 2 * (&1 + norm z pow 2) + exp(--t0) pow 2) *
             (&2 * exp t0 pow 2 * Re z)) *
          a1(mhc(radius(exp t0 pow 2 * (&1 + norm z pow 2) +
                        exp(--t0) pow 2))) /\
          dop mifc af
            (ring_matrix_mul complex_ring (mhc t0)
               (ring_mat2 (Cx(&1)) z (Cx(&0)) (Cx(&1)))) =
          Cx(radd(exp t0 pow 2 * (&1 + norm z pow 2) + exp(--t0) pow 2) *
             (&2 * exp t0 pow 2 * Re(z * ii))) *
          a1(mhc(radius(exp t0 pow 2 * (&1 + norm z pow 2) +
                        exp(--t0) pow 2)))`,
  GEN_TAC THEN DISCH_THEN(fun dth ->
    REPEAT STRIP_TAC THEN MATCH_MP_TAC(MATCH_MP CBDRAD_DOP_VALUE dth)) THEN
  REWRITE_TAC[] THENL
   [MP_TAC(ISPECL [`af`; `a1`; `t0:real`; `z:complex`; `Cx(&1)`]
      CBDRAD_UNIPOTENT_DERIV) THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_RID; COMPLEX_NORM_CX; REAL_ABS_NUM];
    MP_TAC(ISPECL [`af`; `a1`; `t0:real`; `z:complex`; `ii`]
      CBDRAD_UNIPOTENT_DERIV) THEN
    ASM_REWRITE_TAC[COMPLEX_NORM_II]]);;

let CBDRAD_DEL_F = prove
 (cbdrad_dop_thm
   `!af a1 t0 z.
      su2_bi_invariant af /\ dflow af a1 /\ &0 < t0
      ==> Cx(&1 / &2) *
          (dop mfc af
             (ring_matrix_mul complex_ring (mhc t0)
                (ring_mat2 (Cx(&1)) z (Cx(&0)) (Cx(&1)))) -
           ii *
           dop mifc af
             (ring_matrix_mul complex_ring (mhc t0)
                (ring_mat2 (Cx(&1)) z (Cx(&0)) (Cx(&1))))) =
          (Cx(exp t0 pow 2 *
              radd(exp t0 pow 2 * (&1 + norm z pow 2) + exp(--t0) pow 2)) *
           a1(mhc(radius(exp t0 pow 2 * (&1 + norm z pow 2) +
                         exp(--t0) pow 2)))) * z`,
  GEN_TAC THEN DISCH_THEN(fun dth ->
    REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`af`; `a1`; `t0:real`; `z:complex`]
      (MATCH_MP CBDRAD_DOP_MF dth))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
  REWRITE_TAC[RE_MUL_II; CX_MUL; CX_NEG] THEN
  MP_TAC(SPEC `z:complex` COMPLEX_EXPAND) THEN CONV_TAC COMPLEX_RING);;

let CBDRAD_DOP_ME_V = prove
 (cbdrad_dop_thm
   `!af a1 a2 t0.
      su2_bi_invariant af /\ dflow af a1 /\ dflow a1 a2 /\ &0 < t0
      ==> dop mec (\y. Cx(&1 / &2) * (dop mfc af y - ii * dop mifc af y))
              (mhc t0) =
          Cx(exp t0 pow 2 * inv(&2 * (exp t0 pow 2 - exp(--t0) pow 2))) *
          a1(mhc t0) /\
          dop miec (\y. Cx(&1 / &2) * (dop mfc af y - ii * dop mifc af y))
              (mhc t0) =
          (Cx(exp t0 pow 2 * inv(&2 * (exp t0 pow 2 - exp(--t0) pow 2))) *
           a1(mhc t0)) * ii`,
  GEN_TAC THEN DISCH_THEN(fun dth ->
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPECL [`af`; `a1`; `t0:real`] (MATCH_MP CBDRAD_DEL_F dth)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "delf") THEN
    CONJ_TAC THEN MATCH_MP_TAC(MATCH_MP CBDRAD_DOP_VALUE dth)) THEN
  ASM_REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX; COMPLEX_NORM_II;
                  REAL_MUL_RID; REAL_POW2_ABS] THEN
  MP_TAC(ISPECL
   [`a1`; `a2`;
    `\s:real. exp t0 pow 2 * (&1 + s pow 2) + exp(--t0) pow 2`;
    `&0`; `exp t0 pow 2`] CBDRAD_KAPPA_DERIV) THEN
  REWRITE_TAC[] THEN
  (ANTS_TAC THENL
    [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
      [REAL_DIFF_TAC THEN CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC REAL_RING;
       MP_TAC(SPEC `t0:real` CBDRAD_FROB_GT) THEN ASM_REWRITE_TAC[] THEN
       REAL_ARITH_TAC];
     ALL_TAC]) THEN
  DISCH_THEN(X_CHOOSE_THEN `kd:complex`
   (MP_TAC o MATCH_MP CBDRAD_KAPPA_LINE)) THEN
  REWRITE_TAC[DROP_VEC] THEN
  (SUBGOAL_THEN
    `exp t0 pow 2 * (&1 + &0 pow 2) + exp(--t0) pow 2 =
     exp t0 pow 2 + exp(--t0) pow 2`
    (fun th -> REWRITE_TAC[th]) THENL [REAL_ARITH_TAC; ALL_TAC]) THEN
  ASM_SIMP_TAC[CBDRAD_RADIUS_EXP; CBDRAD_RADD_EXP] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]));;

(* ------------------------------------------------------------------------- *)
(* The operator on the diagonal, in radial form.                             *)
(* ------------------------------------------------------------------------- *)

let CBDRAD_CASIMIR_DIAGONAL = prove
 (cbdrad_tm
   `!af a1 a2 t0.
      su2_bi_invariant af /\ dflow af a1 /\ dflow a1 a2 /\ &0 < t0
      ==> local_casimir_hol af (mhc t0) =
          --(Cx(&1 / &16) * a2(mhc t0) - Cx(&1 / &4) * a1(mhc t0) +
             Cx(exp t0 pow 2 * inv(&2 * (exp t0 pow 2 - exp(--t0) pow 2))) *
             a1(mhc t0))`,
  REPEAT STRIP_TAC THEN X_CHOOSE_TAC cbdrad_dop CBDRAD_DOP_EXISTS THEN
  FIRST_X_ASSUM(fun dth ->
    REWRITE_TAC[MATCH_MP CBDRAD_LOCAL_CASIMIR_HOL_FORM dth] THEN
    MP_TAC(SPECL [`af`; `a1`; `a2`; cbdrad_tm `mhc t0`]
      (MATCH_MP CBDRAD_DOP_MH_W dth)) THEN
    MP_TAC(SPECL [`af`; `a1`; cbdrad_tm `mhc t0`]
      (MATCH_MP CBDRAD_DOP_MIH_W dth)) THEN
    MP_TAC(SPECL [`af`; `a1`; cbdrad_tm `mhc t0`]
      (MATCH_MP CBDRAD_DOP_MH dth)) THEN
    MP_TAC(SPECL [`af`; cbdrad_tm `mhc t0`]
      (MATCH_MP CBDRAD_DOP_MIH_ZERO dth)) THEN
    MP_TAC(SPECL [`af`; `a1`; `a2`; `t0:real`]
      (MATCH_MP CBDRAD_DOP_ME_V dth))) THEN
  ASM_REWRITE_TAC[CBDRAD_DET_MH; CX_INJ; REAL_OF_NUM_EQ; ARITH_EQ] THEN
  REPEAT(DISCH_THEN(fun th -> REWRITE_TAC[th])) THEN
  MP_TAC COMPLEX_POW_II_2 THEN CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* The equation of the profile. For t > 0 it is the eigenvalue equation with *)
(* CBDRAD_CASIMIR_DIAGONAL; at 0 both sides vanish (the profile of a1 is     *)
(* odd); for t < 0 it follows by the symmetry.                               *)
(* ------------------------------------------------------------------------- *)

let CBDRAD_EXP_GAP_NZ = prove
 (`!t. ~(t = &0) ==> ~(exp t pow 2 - exp(--t) pow 2 = &0)`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC `t:real` CBDRAD_EXP_GAP) THEN
  MP_TAC(SPEC `--t:real` CBDRAD_EXP_GAP) THEN
  REWRITE_TAC[REAL_NEG_NEG] THEN ASM_REAL_ARITH_TAC);;

let CBDRAD_RADIAL_EQUATION_POS = prove
 (cbdrad_tm
   `!af a1 a2 lam.
      su2_bi_invariant af /\ dflow af a1 /\ dflow a1 a2 /\
      (!c. ~(ring_matrix_det complex_ring c = Cx(&0))
           ==> local_casimir_hol af c = lam * af c)
      ==> !t. &0 < t
              ==> Cx(exp t pow 2 - exp(--t) pow 2) * a2(mhc t) +
                  Cx(&4 * (exp t pow 2 + exp(--t) pow 2)) * a1(mhc t) =
                  --(Cx(&16) * lam * Cx(exp t pow 2 - exp(--t) pow 2) *
                     af(mhc t))`,
  REPEAT GEN_TAC THEN CBDRAD_LABEL_HYPS_TAC THEN
  X_GEN_TAC `t:real` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`af`; `a1`; `a2`; `t:real`] CBDRAD_CASIMIR_DIAGONAL) THEN
  ASM_REWRITE_TAC[] THEN
  USE_THEN "h4" (MP_TAC o SPEC (cbdrad_tm `mhc t`)) THEN
  REWRITE_TAC[CBDRAD_DET_MH; CX_INJ; REAL_OF_NUM_EQ; ARITH_EQ] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPEC `t:real` CBDRAD_EXP_GAP) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP (REAL_ARITH `&0 < x ==> ~(x = &0)`)) THEN
  REWRITE_TAC[GSYM CX_INJ; CX_MUL; CX_INV; CX_SUB; CX_ADD] THEN
  CONV_TAC COMPLEX_FIELD);;

let CBDRAD_RADIAL_EQUATION = prove
 (cbdrad_tm
   `!af a1 a2 lam.
      su2_bi_invariant af /\ dflow af a1 /\ dflow a1 a2 /\
      (!c. ~(ring_matrix_det complex_ring c = Cx(&0))
           ==> local_casimir_hol af c = lam * af c)
      ==> !t. Cx(exp t pow 2 - exp(--t) pow 2) * a2(mhc t) +
              Cx(&4 * (exp t pow 2 + exp(--t) pow 2)) * a1(mhc t) =
              --(Cx(&16) * lam * Cx(exp t pow 2 - exp(--t) pow 2) *
                 af(mhc t))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`af`; `a1`; `a2`; `lam`] CBDRAD_RADIAL_EQUATION_POS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "pos") THEN
  MP_TAC(ISPECL [`af`; `a1`] CBDRAD_PROFILE_ODD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "odd") THEN
  MP_TAC(ISPECL [`af`; `a1`; `a2`] CBDRAD_PROFILE_EVEN2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "ev2") THEN
  MP_TAC(ISPECL [`af`] CBDRAD_PROFILE_EVEN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "ev0") THEN
  X_GEN_TAC `t:real` THEN
  DISJ_CASES_THEN2 ASSUME_TAC (DISJ_CASES_THEN2 SUBST1_TAC ASSUME_TAC)
   (REAL_ARITH `&0 < t \/ t = &0 \/ &0 < --t`) THENL
   [USE_THEN "pos" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    USE_THEN "odd" (MP_TAC o SPEC `&0`) THEN
    REWRITE_TAC[REAL_NEG_0; REAL_EXP_0] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN CONV_TAC COMPLEX_RING;
    USE_THEN "pos" (MP_TAC o SPEC `--t:real`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    USE_THEN "odd" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "ev2" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "ev0" (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[REAL_NEG_NEG; CX_SUB; CX_ADD; CX_MUL] THEN
    CONV_TAC COMPLEX_RING]);;

(* ------------------------------------------------------------------------- *)
(* u t = (e^2t - e^-2t) * af(mhc t) solves u'' = (4 - 16 lam) u on the line. *)
(* ------------------------------------------------------------------------- *)

let CBDRAD_PROFILE_ODE = prove
 (cbdrad_tm
   `!af a1 a2 lam.
      su2_bi_invariant af /\ dflow af a1 /\ dflow a1 a2 /\
      (!c. ~(ring_matrix_det complex_ring c = Cx(&0))
           ==> local_casimir_hol af c = lam * af c)
      ==> !t. ((\t:real^1. Cx(exp(drop t) pow 2 - exp(--(drop t)) pow 2) *
                           af(mhc(drop t)))
               has_vector_derivative
               (Cx(exp(drop t) pow 2 - exp(--(drop t)) pow 2) *
                a1(mhc(drop t)) +
                Cx(&2 * (exp(drop t) pow 2 + exp(--(drop t)) pow 2)) *
                af(mhc(drop t)))) (at t) /\
              ((\t:real^1. Cx(exp(drop t) pow 2 - exp(--(drop t)) pow 2) *
                           a1(mhc(drop t)) +
                           Cx(&2 * (exp(drop t) pow 2 +
                                    exp(--(drop t)) pow 2)) *
                           af(mhc(drop t)))
               has_vector_derivative
               (Cx(&4) - Cx(&16) * lam) *
               (Cx(exp(drop t) pow 2 - exp(--(drop t)) pow 2) *
                af(mhc(drop t)))) (at t)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`af`; `a1`; `a2`; `lam`] CBDRAD_RADIAL_EQUATION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "req") THEN
  MP_TAC(ISPECL [`af`; `a1`] CBDRAD_PROFILE_DERIV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "p0") THEN
  MP_TAC(ISPECL [`a1`; `a2`] CBDRAD_PROFILE_DERIV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "p1") THEN
  X_GEN_TAC `t:real^1` THEN
  USE_THEN "p0" (MP_TAC o SPEC `drop t`) THEN
  USE_THEN "p1" (MP_TAC o SPEC `drop t`) THEN
  REWRITE_TAC[LIFT_DROP] THEN DISCH_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `((\t:real^1. Cx(exp(drop t) pow 2 - exp(--(drop t)) pow 2))
     has_vector_derivative
     Cx(&2 * (exp(drop t) pow 2 + exp(--(drop t)) pow 2))) (at t) /\
    ((\t:real^1. Cx(&2 * (exp(drop t) pow 2 + exp(--(drop t)) pow 2)))
     has_vector_derivative
     Cx(&4 * (exp(drop t) pow 2 - exp(--(drop t)) pow 2))) (at t)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`\s:real. exp s pow 2 - exp(--s) pow 2`;
        `&2 * (exp(drop t) pow 2 + exp(--(drop t)) pow 2)`; `drop t`]
       CBDRAD_VD_CX_DROP);
      MP_TAC(ISPECL
       [`\s:real. &2 * (exp s pow 2 + exp(--s) pow 2)`;
        `&4 * (exp(drop t) pow 2 - exp(--(drop t)) pow 2)`; `drop t`]
       CBDRAD_VD_CX_DROP)] THEN
    REWRITE_TAC[LIFT_DROP] THEN DISCH_THEN MATCH_MP_TAC THEN
    REAL_DIFF_TAC THEN CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC REAL_RING;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`\t:real^1. Cx(exp(drop t) pow 2 - exp(--(drop t)) pow 2)`;
      cbdrad_tm `\t:real^1. af(mhc(drop t))`;
      `Cx(&2 * (exp(drop t) pow 2 + exp(--(drop t)) pow 2))`;
      cbdrad_tm `a1(mhc(drop(t:real^1)))`; `t:real^1`] CBDRAD_VD_MUL) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC CBDRAD_VD_EQ THEN
  EXISTS_TAC
   (cbdrad_tm
     `(Cx(exp(drop t) pow 2 - exp(--(drop t)) pow 2) * a2(mhc(drop t)) +
       Cx(&2 * (exp(drop t) pow 2 + exp(--(drop t)) pow 2)) *
       a1(mhc(drop t))) +
      (Cx(&2 * (exp(drop t) pow 2 + exp(--(drop t)) pow 2)) *
       a1(mhc(drop t)) +
       Cx(&4 * (exp(drop t) pow 2 - exp(--(drop t)) pow 2)) *
       af(mhc(drop(t:real^1))))`) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_ADD THEN CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`\t:real^1. Cx(exp(drop t) pow 2 - exp(--(drop t)) pow 2)`;
        cbdrad_tm `\t:real^1. a1(mhc(drop t))`;
        `Cx(&2 * (exp(drop t) pow 2 + exp(--(drop t)) pow 2))`;
        cbdrad_tm `a2(mhc(drop(t:real^1)))`; `t:real^1`] CBDRAD_VD_MUL);
      MP_TAC(ISPECL
       [`\t:real^1. Cx(&2 * (exp(drop t) pow 2 + exp(--(drop t)) pow 2))`;
        cbdrad_tm `\t:real^1. af(mhc(drop t))`;
        `Cx(&4 * (exp(drop t) pow 2 - exp(--(drop t)) pow 2))`;
        cbdrad_tm `a1(mhc(drop(t:real^1)))`; `t:real^1`] CBDRAD_VD_MUL)] THEN
    ASM_REWRITE_TAC[];
    USE_THEN "req" (MP_TAC o SPEC `drop t`) THEN
    REWRITE_TAC[CX_SUB; CX_ADD; CX_MUL] THEN CONV_TAC COMPLEX_RING]);;

(* ------------------------------------------------------------------------- *)
(* The statement of the radial theorem, and its hypothesis on af as the      *)
(* abbreviation cadm om lam af.                                              *)
(* ------------------------------------------------------------------------- *)

let cbdrad_statement =
 `!(om:complex->complex) (lam:complex).
     ?std. !af.
        su2_bi_invariant af /\
        (!z c. ~(z = Cx(&0)) /\
               ~(ring_matrix_det complex_ring c = Cx(&0))
               ==> af(ring_matrix_mul complex_ring c
                        (ring_mat2 z (Cx(&0)) (Cx(&0)) z)) =
                   om z * af c) /\
        (?a1 a2.
           (!c. ~(ring_matrix_det complex_ring c = Cx(&0))
                ==> ((\t:real^1.
                        af(ring_matrix_mul complex_ring c
                            (ring_mat2 (cexp(Cx(drop t))) (Cx(&0)) (Cx(&0))
                                       (cexp(--Cx(drop t))))))
                     has_vector_derivative a1 c) (at (vec 0))) /\
           (!c. ~(ring_matrix_det complex_ring c = Cx(&0))
                ==> ((\t:real^1.
                        a1(ring_matrix_mul complex_ring c
                            (ring_mat2 (cexp(Cx(drop t))) (Cx(&0)) (Cx(&0))
                                       (cexp(--Cx(drop t))))))
                     has_vector_derivative a2 c) (at (vec 0)))) /\
        (!c. ~(ring_matrix_det complex_ring c = Cx(&0))
             ==> local_casimir_hol af c = lam * af c)
        ==> !c. ~(ring_matrix_det complex_ring c = Cx(&0))
                ==> af c =
                    af(ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(&0)) (Cx(&1))) *
                    std c`;;

let cbdrad_adm =
  let avs,bod = strip_forall cbdrad_statement in
  let _,bod1 = dest_exists bod in
  let af,bod2 = dest_forall bod1 in
  list_mk_abs(avs @ [af],lhand bod2);;

let cbdrad_adm_tm (tm:term) =
  cbdrad_tm(vsubst [cbdrad_adm,mk_var("cadm",type_of cbdrad_adm)] tm);;

the_implicit_types := ("cadm",type_of cbdrad_adm) :: !the_implicit_types;;

(* ------------------------------------------------------------------------- *)
(* On the diagonal: a function with the hypotheses gives a solution u of     *)
(* u'' = (4 - 16 lam) u with u 0 = 0 and u' 0 = 4 af 1; two such functions   *)
(* are proportional on the diagonal, and one with af 1 = 0 vanishes there.   *)
(* ------------------------------------------------------------------------- *)

let CBDRAD_ADM_ODE = prove
 (cbdrad_adm_tm
   `!om lam af.
      cadm om lam af
      ==> ?v. (!t. ((\t:real^1.
                       Cx(exp(drop t) pow 2 - exp(--(drop t)) pow 2) *
                       af(mhc(drop t)))
                    has_vector_derivative v t) (at t) /\
                   (v has_vector_derivative
                    (Cx(&4) - Cx(&16) * lam) *
                    (Cx(exp(drop t) pow 2 - exp(--(drop t)) pow 2) *
                     af(mhc(drop t)))) (at t)) /\
              v(vec 0) =
              Cx(&4) * af(ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(&0)) (Cx(&1)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  EXISTS_TAC
   (cbdrad_tm
     `\t:real^1. Cx(exp(drop t) pow 2 - exp(--(drop t)) pow 2) *
                 a1(mhc(drop t)) +
                 Cx(&2 * (exp(drop t) pow 2 + exp(--(drop t)) pow 2)) *
                 af(mhc(drop t))`) THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`af`; `a1`; `a2`; `lam`] CBDRAD_PROFILE_ODE) THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[DROP_VEC; REAL_NEG_0; REAL_EXP_0; COMPLEX_NEG_0; CEXP_0] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN CONV_TAC COMPLEX_RING]);;

let CBDRAD_DIAGONAL_COMPARISON = prove
 (cbdrad_adm_tm
   `!om lam af1 af2.
      cadm om lam af1 /\ cadm om lam af2
      ==> !t. af2(ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(&0)) (Cx(&1))) *
              af1(mhc t) =
              af1(ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(&0)) (Cx(&1))) *
              af2(mhc t)`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  MP_TAC(ISPECL [`om`; `lam`; `af2`] CBDRAD_ADM_ODE) THEN
  MP_TAC(ISPECL [`om`; `lam`; `af1`] CBDRAD_ADM_ODE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `v1:real^1->complex` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `v2:real^1->complex` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [cbdrad_tm
     `\t:real^1. Cx(exp(drop t) pow 2 - exp(--(drop t)) pow 2) *
                 af1(mhc(drop t))`;
    `v1:real^1->complex`;
    cbdrad_tm
     `\t:real^1. Cx(exp(drop t) pow 2 - exp(--(drop t)) pow 2) *
                 af2(mhc(drop t))`;
    `v2:real^1->complex`; `Cx(&4) - Cx(&16) * lam`]
   SECOND_ORDER_ODE_ZERO_INITIAL_DEPENDENT) THEN
  ASM_REWRITE_TAC[DROP_VEC; REAL_NEG_0; REAL_EXP_0; REAL_SUB_REFL;
                  COMPLEX_MUL_LZERO] THEN
  DISCH_THEN(fun th -> X_GEN_TAC `t:real` THEN MP_TAC(SPEC `lift t` th)) THEN
  REWRITE_TAC[LIFT_DROP] THEN
  ASM_CASES_TAC `t = &0` THENL
   [ASM_REWRITE_TAC[COMPLEX_NEG_0; CEXP_0] THEN CONV_TAC COMPLEX_RING;
    MP_TAC(SPEC `t:real` CBDRAD_EXP_GAP_NZ) THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GSYM CX_INJ] THEN CONV_TAC COMPLEX_RING]);;

let CBDRAD_DIAGONAL_ZERO = prove
 (cbdrad_adm_tm
   `!om lam af.
      cadm om lam af /\
      af(ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(&0)) (Cx(&1))) = Cx(&0)
      ==> !t. af(mhc t) = Cx(&0)`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  MP_TAC(ISPECL [`om`; `lam`; `af`] CBDRAD_ADM_ODE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `v1:real^1->complex` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [cbdrad_tm
     `\t:real^1. Cx(exp(drop t) pow 2 - exp(--(drop t)) pow 2) *
                 af(mhc(drop t))`;
    `v1:real^1->complex`; `Cx(&4) - Cx(&16) * lam`]
   SECOND_ORDER_ODE_ZERO_INITIAL_ZERO) THEN
  ASM_REWRITE_TAC[DROP_VEC; REAL_NEG_0; REAL_EXP_0; REAL_SUB_REFL;
                  COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO] THEN
  DISCH_THEN(fun th -> X_GEN_TAC `t:real` THEN MP_TAC(SPEC `lift t` th)) THEN
  REWRITE_TAC[LIFT_DROP; COMPLEX_ENTIRE] THEN
  ASM_CASES_TAC `t = &0` THENL
   [ASM_REWRITE_TAC[COMPLEX_NEG_0; CEXP_0];
    MP_TAC(SPEC `t:real` CBDRAD_EXP_GAP_NZ) THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GSYM CX_INJ] THEN MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Reduction to the diagonal: for c in GL2(C) take z with z * z = det c;     *)
(* then c / z has determinant 1 and is in the double coset of a diagonal     *)
(* matrix mhc t, and the central character gives af c = om z * af(mhc t).    *)
(* ------------------------------------------------------------------------- *)

let CBDRAD_REDUCTION = prove
 (cbdrad_tm
   `!om (c:complex^2^2).
      ~(ring_matrix_det complex_ring c = Cx(&0))
      ==> ?z t. !f:complex^2^2->complex.
            su2_bi_invariant f /\
            (!w (y:complex^2^2).
                   ~(w = Cx(&0)) /\
                   ~(ring_matrix_det complex_ring y = Cx(&0))
                   ==> f(ring_matrix_mul complex_ring y
                          (ring_mat2 w (Cx(&0)) (Cx(&0)) w)) =
                       om w * f y)
            ==> f c = om z * f(mhc t)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `z = csqrt(ring_matrix_det complex_ring (c:complex^2^2))` THEN
  SUBGOAL_THEN `z * z = ring_matrix_det complex_ring (c:complex^2^2)`
  ASSUME_TAC THENL
   [EXPAND_TAC "z" THEN REWRITE_TAC[GSYM COMPLEX_POW_2; CSQRT]; ALL_TAC] THEN
  SUBGOAL_THEN `~(z = Cx(&0))` ASSUME_TAC THENL
   [ASM_MESON_TAC[COMPLEX_MUL_LZERO]; ALL_TAC] THEN
  ABBREV_TAC
   `c1 = ring_matrix_mul complex_ring (c:complex^2^2)
           (ring_mat2 (inv z) (Cx(&0)) (Cx(&0)) (inv z))` THEN
  SUBGOAL_THEN
   `ring_matrix_det complex_ring (c1:complex^2^2) = Cx(&1) /\
    ring_matrix_mul complex_ring c1 (ring_mat2 z (Cx(&0)) (Cx(&0)) z) = c`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`c:complex^2^2`; `z:complex`] CBDRAD_SCALAR_NORMALIZE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`z:complex`; cbdrad_tm `radius(inv_frob_sq(c1:complex^2^2))`] THEN
  X_GEN_TAC `f:complex^2^2->complex` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:complex^2^2->complex`; `c1:complex^2^2`]
    CBDRAD_CARTAN_DET) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`z:complex`; `c1:complex^2^2`]) THEN
  ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ; ARITH_EQ]);;

(* ------------------------------------------------------------------------- *)
(* Two functions with the hypotheses are proportional on GL2(C), and one     *)
(* with af 1 = 0 vanishes on GL2(C).                                         *)
(* ------------------------------------------------------------------------- *)

let CBDRAD_COMPARISON = prove
 (cbdrad_adm_tm
   `!om lam af1 af2.
      cadm om lam af1 /\ cadm om lam af2
      ==> !c. ~(ring_matrix_det complex_ring c = Cx(&0))
              ==> af2(ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(&0)) (Cx(&1))) *
                  af1 c =
                  af1(ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(&0)) (Cx(&1))) *
                  af2 c`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`om`; `lam`; `af1`; `af2`] CBDRAD_DIAGONAL_COMPARISON) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "dc") THEN
  X_GEN_TAC `c:complex^2^2` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`om`; `c:complex^2^2`] CBDRAD_REDUCTION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:complex`
   (X_CHOOSE_THEN `t:real` (LABEL_TAC "red"))) THEN
  SUBGOAL_THEN
   (cbdrad_tm
     `af1 (c:complex^2^2) = om z * af1(mhc t) /\
      af2 c = om z * af2(mhc t)`)
   (CONJUNCTS_THEN SUBST1_TAC) THENL
   [FIRST_X_ASSUM(CONJUNCTS_THEN STRIP_ASSUME_TAC o
      check (is_conj o concl)) THEN
    CONJ_TAC THEN USE_THEN "red" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "dc" (MP_TAC o SPEC `t:real`) THEN CONV_TAC COMPLEX_RING);;

let CBDRAD_ZERO = prove
 (cbdrad_adm_tm
   `!om lam af.
      cadm om lam af /\
      af(ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(&0)) (Cx(&1))) = Cx(&0)
      ==> !c. ~(ring_matrix_det complex_ring c = Cx(&0))
              ==> af c = Cx(&0)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`om`; `lam`; `af`] CBDRAD_DIAGONAL_ZERO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "dz") THEN
  X_GEN_TAC `c:complex^2^2` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`om`; `c:complex^2^2`] CBDRAD_REDUCTION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:complex`
   (X_CHOOSE_THEN `t:real` (LABEL_TAC "red"))) THEN
  SUBGOAL_THEN (cbdrad_tm `af (c:complex^2^2) = om z * af(mhc t)`)
  SUBST1_TAC THENL
   [FIRST_X_ASSUM(CONJUNCTS_THEN STRIP_ASSUME_TAC o
      check (is_conj o concl)) THEN
    USE_THEN "red" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "dz" (fun th -> REWRITE_TAC[th; COMPLEX_MUL_RZERO]));;

(* ------------------------------------------------------------------------- *)
(* A family of functions that are pairwise proportional on a set, with the   *)
(* values at a point x0 as coefficients, and that vanish on the set when     *)
(* they vanish at x0, consists of multiples of one function: a member with   *)
(* value not 0 at x0 divided by this value, or 0 if there is none.           *)
(* ------------------------------------------------------------------------- *)

let CBDRAD_PROPORTIONAL_BY_CHOICE = prove
 (`!(P:(A->complex)->bool) (Q:A->bool) (x0:A).
      (!f1 f2. P f1 /\ P f2
               ==> !x. Q x ==> f2 x0 * f1 x = f1 x0 * f2 x) /\
      (!f. P f /\ f x0 = Cx(&0) ==> !x. Q x ==> f x = Cx(&0))
      ==> ?s. !f. P f ==> !x. Q x ==> f x = f x0 * s x`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cmp") (LABEL_TAC "zero")) THEN
  ASM_CASES_TAC `?f0:A->complex. P f0 /\ ~(f0(x0:A) = Cx(&0))` THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `f0:A->complex` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `\x:A. (f0:A->complex) x / f0 x0` THEN
    X_GEN_TAC `f:A->complex` THEN DISCH_TAC THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    REMOVE_THEN "cmp" (MP_TAC o SPECL [`f:A->complex`; `f0:A->complex`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `x:A`) THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `~((f0:A->complex) x0 = Cx(&0))` THEN
    CONV_TAC COMPLEX_FIELD;
    EXISTS_TAC `\x:A. Cx(&0)` THEN
    X_GEN_TAC `f:A->complex` THEN DISCH_TAC THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    REWRITE_TAC[COMPLEX_MUL_RZERO] THEN
    REMOVE_THEN "zero" (MP_TAC o SPEC `f:A->complex`) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
      UNDISCH_TAC `~(?f0:A->complex. P f0 /\ ~(f0(x0:A) = Cx(&0)))` THEN
      REWRITE_TAC[] THEN EXISTS_TAC `f:A->complex` THEN ASM_REWRITE_TAC[];
      DISCH_THEN(MP_TAC o SPEC `x:A`) THEN ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The radial theorem.                                                       *)
(* ------------------------------------------------------------------------- *)

let GL2C_SPHERICAL_EIGENFUNCTION_UNIQUE = prove
 (cbdrad_statement,
  REPEAT GEN_TAC THEN MATCH_MP_TAC CBDRAD_PROPORTIONAL_BY_CHOICE THEN
  CONJ_TAC THENL
   [MATCH_ACCEPT_TAC(SPECL [`om`; `lam`] CBDRAD_COMPARISON);
    MATCH_ACCEPT_TAC(SPECL [`om`; `lam`] CBDRAD_ZERO)]);;

the_implicit_types := cbdrad_saved_implicit_types;;
the_interface := cbd_ann_radial_saved_interface;;
type_invention_error := cbd_ann_radial_saved_tie;;
