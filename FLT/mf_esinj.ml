(* ========================================================================= *)
(* Periods of weight-2 cusp forms on Gamma0(N) are parabolic homomorphisms,  *)
(* and the Eichler-Shimura map S_2 + conj S_2 -> Par is injective.           *)
(*                                                                           *)
(*   EPERIOD_PARABOLIC_HOM: for f in S_2(Gamma0(N)), eperiod f and           *)
(*   cnj o eperiod f are homomorphisms Gamma0(N) -> C that vanish on         *)
(*   the parabolic elements (trace +-2), that is sl2z_parabolic_hom.         *)
(*                                                                           *)
(*   EICHLER_SHIMURA_INJECTIVE: if eperiod f A + cnj(eperiod g A) = 0        *)
(*   for all A in Gamma0(N), with f and g in S_2(Gamma0(N)), then            *)
(*   f = g = 0 on the upper half-plane.                                      *)
(*                                                                           *)
(*   GAMMA0_EICHLER_SHIMURA_PERIODS_INDEPENDENT: for a linearly              *)
(*   independent family B in S_2(Gamma0(N)), the 2|B| homomorphisms          *)
(*   eichler_shimura_period (f,b), that is eperiod f for b = T and cnj       *)
(*   o eperiod f for b = F, are parabolic and linearly independent.          *)
(*                                                                           *)
(*   GAMMA0_WEIGHT_TWO_INDEPENDENT_LE_GENUS_FORMULA: such a family has at    *)
(*   most gamma0_genus_formula N members (with GAMMA0_PARABOLIC_HOMS_BOUND). *)
(*                                                                           *)
(* Parabolic elements. An element of SL2(Z) of trace 2 is g T^m g^-1 with g  *)
(* in SL2(Z) (SL2Z_TRACE2_CONJ: a primitive fixed vector,                    *)
(* INT_PRIMITIVE_VECTOR, is the first column of g). P(w) = cprim f (g w) is  *)
(* a primitive of f|_2 g (CPRIM_SLASH_HAS_DERIVATIVE), bounded at infinity   *)
(* (CPRIM_SLASH_BOUNDED). Since g T^N g^-1 is in Gamma0(N)                   *)
(* (GAMMA0_CONJ_TPOW_N), P(w + N) - P(w) is a constant, and it is 0 because  *)
(* P is bounded (BOUNDED_SHIFT_ZERO). If A = g T^m g^-1 is in Gamma0(N),     *)
(* then P(w + m) - P(w) = eperiod f A (EPERIOD_CONJ_SHIFT), and iterating N  *)
(* times (SHIFT_ITERATE) gives N eperiod f A = 0 (EPERIOD_TRACE2_ZERO).      *)
(* Trace -2 reduces to trace 2 by -A.                                        *)
(*                                                                           *)
(* The maximum principle (GAMMA0_INVARIANT_REAL_PRIMITIVE): if Phi is a      *)
(* primitive of fc in S_2(Gamma0(N)) and Re Phi is Gamma0(N)-invariant, then *)
(* fc = 0. For each coset representative g, Phi(g w) = H(q_N(w)) with H      *)
(* holomorphic on the unit disc (SLASH_PRIMITIVE_DISC, from                  *)
(* CUSP_QPRIMITIVE_DISC). Every z in the upper half-plane is A g w with      *)
(* A in Gamma0(N) and w                                                      *)
(* in the fundamental domain (MODULAR_FUNDAMENTAL_DOMAIN_EXISTS), where      *)
(* |q_N(w)| <= exp(-pi/N) (MODULAR_FUNDAMENTAL_DOMAIN_IM_HALF). So           *)
(* the largest of the finitely many maxima of |exp H| on the closed disc of  *)
(* that radius bounds |exp Phi| on all of the upper half-plane,              *)
(* and it is attained inside the                                             *)
(* unit disc; by MAXIMUM_MODULUS_PRINCIPLE exp H is constant for that coset, *)
(* so fc|_2 g = 0 and fc = 0.                                                *)
(*                                                                           *)
(* Injectivity: Re(cprim f + cprim g) and Re(i cprim f - i cprim g) are      *)
(* Gamma0(N)-invariant (EPERIOD_PRIMITIVE), so f + g = 0 and i f - i g = 0   *)
(* (GAMMA0_INVARIANT_REAL_PRIMITIVE).                                        *)
(* ========================================================================= *)

needs "FLT/mf_gamma0genus.ml";;
needs "FLT/mf_g0gens.ml";;
let mf_esinj_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* Parabolic elements of SL2(Z) are conjugate to +-T^m.                      *)
(* ------------------------------------------------------------------------- *)

let INT_PRIMITIVE_VECTOR = prove
 (`!u v:int. ~(u = &0 /\ v = &0)
             ==> ?p q k. u = p * k /\ v = q * k /\ ~(k = &0) /\ coprime(p,q)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`u:int`; `v:int`] (INTEGER_RULE
   `!u v:int. ?p q x y. u = gcd(u,v) * p /\ v = gcd(u,v) * q /\
                         gcd(u,v) = u * x + v * y`)) THEN
  DISCH_THEN(X_CHOOSE_THEN `p:int` (X_CHOOSE_THEN `q:int`
    (X_CHOOSE_THEN `x:int` (X_CHOOSE_THEN `y:int` STRIP_ASSUME_TAC)))) THEN
  MAP_EVERY EXISTS_TAC [`p:int`; `q:int`; `gcd(u:int,v)`] THEN
  SUBGOAL_THEN `~(gcd(u:int,v) = &0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[INTEGER_RULE
     `!u v:int. gcd(u,v) = &0 <=> u = &0 /\ v = &0`];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [UNDISCH_TAC `u:int = gcd(u,v) * p` THEN CONV_TAC INT_RING;
    UNDISCH_TAC `v:int = gcd(u,v) * q` THEN CONV_TAC INT_RING;
    ASM_REWRITE_TAC[];
    REWRITE_TAC[int_coprime] THEN MAP_EVERY EXISTS_TAC [`x:int`; `y:int`] THEN
    MATCH_MP_TAC(INT_RING
     `!g p q x y:int. ~(g = &0) /\ g = (g * p) * x + (g * q) * y
                 ==> p * x + q * y = &1`) THEN
    EXISTS_TAC `gcd(u:int,v)` THEN ASM_SMT_TAC[]]);;

let SL2Z_TRACE2_CONJ = prove
 (`!A. A IN group_carrier modular_group /\ A$1$1 + A$2$2 = &2
       ==> ?g m. g IN group_carrier modular_group /\
                 A =
                 ring_matrix_mul integer_ring
                     (ring_matrix_mul integer_ring g
                      (ring_mat2 (&1) m (&0) (&1))) (mat2_adj g)`,
  REWRITE_TAC[FORALL_MAT2; IN_MODULAR_GROUP_MAT2; RING_MAT2_COMPONENT] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN STRIP_TAC THEN
  ASM_CASES_TAC `b:int = &0 /\ a:int = &1` THENL
   [FIRST_X_ASSUM(CONJUNCTS_THEN SUBST_ALL_TAC) THEN
    MAP_EVERY EXISTS_TAC [`sl2_s`; `--c:int`] THEN
    REWRITE_TAC[MAT2_S_IN_SL2Z; sl2_s; INTEGER_MATRIX_MUL_MAT2; mat2_adj;
                MAT2_EQ] THEN
    ASM_INT_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`b:int`; `&1 - a:int`] INT_PRIMITIVE_VECTOR) THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `~(b:int = &0 /\ a:int = &1)` THEN INT_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:int` (X_CHOOSE_THEN `q:int`
    (X_CHOOSE_THEN `k:int` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `a * p + b * q = p /\ c * p + d * q = q:int`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP (INT_RING
     `~(k:int = &0) ==> !x y. x * k = y * k ==> x = y`)) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
    CONV_TAC INT_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN `?s r:int. p * s - r * q = &1` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `coprime(p:int,q)` THEN REWRITE_TAC[int_coprime] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:int` (X_CHOOSE_TAC `y:int`)) THEN
    MAP_EVERY EXISTS_TAC [`x:int`; `--y:int`] THEN
    POP_ASSUM MP_TAC THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`(ring_mat2 p r q s:mat2)`;
    `(s * a - r * c) * r + (s * b - r * d) * s:int`] THEN
  REWRITE_TAC[IN_MODULAR_GROUP_MAT2] THEN CONJ_TAC THENL
   [POP_ASSUM MP_TAC THEN INT_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[INTEGER_MATRIX_MUL_MAT2; mat2_adj; MAT2_EQ] THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
  CONV_TAC INT_RING);;

(* ------------------------------------------------------------------------- *)
(* Periods of weight-2 cusp forms vanish on parabolic elements.              *)
(* ------------------------------------------------------------------------- *)

let MOEBIUS_SL2Z_MUL = prove
 (`!A B z. A IN group_carrier modular_group /\
  B IN group_carrier modular_group /\ z IN upper_halfplane
           ==> fractional_linear (ring_matrix_mul integer_ring A B) z =
               fractional_linear A (fractional_linear B z)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FRACTIONAL_LINEAR_MUL_POS THEN
  ASM_SIMP_TAC[SL2Z_DET_POS; SL2Z_DET] THEN INT_ARITH_TAC);;

let CPRIM_SLASH_HAS_DERIVATIVE = prove
 (`!f g z. f holomorphic_on upper_halfplane /\
  g IN group_carrier modular_group /\ z IN upper_halfplane
           ==> ((\w. cprim f (fractional_linear g w)) has_complex_derivative
                modular_slash (&2) g f z) (at z)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_matrix_det integer_ring (g:mat2) = &1` ASSUME_TAC THENL
   [ASM_SIMP_TAC[SL2Z_DET]; ALL_TAC] THEN
  SUBGOAL_THEN `~(automorphy_factor g z = Cx(&0)) /\
      fractional_linear g z IN upper_halfplane`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC JFAC_NONZERO_UHP; MATCH_MP_TAC
      FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE] THEN
    ASM_REWRITE_TAC[INT_LT_01];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `modular_slash (&2) g f z =
    f(fractional_linear g z) *
        (Cx(real_of_int(ring_matrix_det integer_ring g)) /
         automorphy_factor g z pow 2)`
  SUBST1_TAC THENL
   [ASM_REWRITE_TAC[SLASH_APPLY; int_of_num_th] THEN CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN `(\w. cprim f (fractional_linear g w)) =
      cprim f o fractional_linear g`
  SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
  MATCH_MP_TAC COMPLEX_DIFF_CHAIN_AT THEN CONJ_TAC THENL
   [MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_FRACTIONAL_LINEAR THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC CPRIM_AT THEN ASM_REWRITE_TAC[]]);;

let GAMMA0_CONJ_TPOW_N = prove
 (`!N g. g IN group_carrier modular_group
         ==> ring_matrix_mul integer_ring
             (ring_matrix_mul integer_ring g (ring_mat2 (&1) (&N) (&0) (&1)))
                 (mat2_adj g) IN congruence_subgroup_0 N`,
  REWRITE_TAC[FORALL_MAT2; IN_MODULAR_GROUP_MAT2;
              IN_CONGRUENCE_SUBGROUP_0_MAT2; INTEGER_MATRIX_MUL_MAT2;
              mat2_adj; RING_MAT2_COMPONENT] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
   [POP_ASSUM MP_TAC THEN CONV_TAC INT_RING;
    REWRITE_TAC[int_divides] THEN EXISTS_TAC `--(c * c):int` THEN
    CONV_TAC INT_RING]);;

let EPERIOD_CONJ_SHIFT = prove
 (`!N f g m w.
        cusp_form 2 (congruence_subgroup_0 N) f /\
            g IN group_carrier modular_group /\ w IN upper_halfplane /\
        ring_matrix_mul integer_ring
            (ring_matrix_mul integer_ring g (ring_mat2 (&1) m (&0) (&1)))
                (mat2_adj g) IN congruence_subgroup_0 N
        ==> cprim f (fractional_linear g (w + Cx(real_of_int m))) -
            cprim f (fractional_linear g w) =
            eperiod f
                (ring_matrix_mul integer_ring
                 (ring_matrix_mul integer_ring g (ring_mat2 (&1) m (&0) (&1)))
                     (mat2_adj g))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `B =
      ring_matrix_mul integer_ring
          (ring_matrix_mul integer_ring g (ring_mat2 (&1) m (&0) (&1):mat2))
              (mat2_adj g)` THEN
  MP_TAC(ISPECL [`N:num`; `f:complex->complex`; `B:mat2`]
    CUSP_FORM_GAMMA0_PARTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:complex->complex`; `cprim f`; `B:mat2`;
                 `fractional_linear g w`] EPERIOD_PRIMITIVE) THEN
  ASM_SIMP_TAC[CPRIM; FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE; SL2Z_DET_POS] THEN
  DISCH_THEN SUBST1_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  AP_TERM_TAC THEN
  SUBGOAL_THEN `mat2_adj g IN group_carrier modular_group /\
      (ring_mat2 (&1) m (&0) (&1):mat2) IN
          group_carrier modular_group` STRIP_ASSUME_TAC
  THENL
  [ASM_SIMP_TAC[MAT2_ADJ_IN_SL2Z; MODULAR_GROUP_TRANSLATION]; ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM MOEBIUS_SL2Z_MUL] THEN
  UNDISCH_TAC
   `ring_matrix_mul integer_ring
       (ring_matrix_mul integer_ring g (ring_mat2 (&1) m (&0) (&1):mat2))
           (mat2_adj g) = B` THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[GSYM INTEGER_MATRIX_MUL_ASSOC] THEN
  ASM_SIMP_TAC[MAT2_MUL_ADJ_LEFT; SL2Z_DET; INTEGER_MATRIX_MUL_RID] THEN
  ASM_SIMP_TAC[MOEBIUS_SL2Z_MUL; FRACTIONAL_LINEAR_TRANSLATION]);;

let SHIFT_ITERATE = prove
 (`!(P:complex->complex) s c.
        (!w. w IN upper_halfplane ==> P(w + Cx s) = P w + c)
        ==> !k w. w IN upper_halfplane
            ==> P(w + Cx(&k * s)) = P w + Cx(&k) * c`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN INDUCT_TAC THEN
  REWRITE_TAC[REAL_MUL_LZERO; COMPLEX_ADD_RID; COMPLEX_MUL_LZERO] THEN
  X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
  SUBGOAL_THEN `w + Cx(&(SUC k) * s) = (w + Cx(&k * s)) + Cx s`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM REAL_OF_NUM_SUC; GSYM CX_ADD] THEN
    REWRITE_TAC[REAL_ADD_RDISTRIB; REAL_MUL_LID; CX_ADD] THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN `w + Cx(&k * s) IN upper_halfplane` ASSUME_TAC THENL
   [UNDISCH_TAC `(w:complex) IN upper_halfplane` THEN
    REWRITE_TAC[IN_UPPER_HALFPLANE; IM_ADD; IM_CX] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_SUC; CX_ADD] THEN CONV_TAC COMPLEX_RING);;

let BOUNDED_SHIFT_ZERO = prove
 (`!(P:complex->complex) s c.
        (!w. w IN upper_halfplane ==> P(w + Cx s) = P w + c) /\
        bounded_at_infinity P
        ==> c = Cx(&0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[BOUNDED_AT_INFINITY_ALT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `B:real` (X_CHOOSE_TAC `y:real`))) THEN
  MP_TAC(SPECL [`P:complex->complex`; `s:real`; `c:complex`]
    SHIFT_ITERATE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC `w0 = ii * Cx(abs y + &1)` THEN
  SUBGOAL_THEN `w0 IN upper_halfplane /\ y <= Im w0` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "w0" THEN REWRITE_TAC[IN_UPPER_HALFPLANE; IM_MUL_II; RE_CX] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `c = Cx(&0)` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `&0 < norm(c:complex)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[COMPLEX_NORM_NZ]; ALL_TAC] THEN
  MP_TAC(SPEC `(abs B + norm((P:complex->complex) w0) + &1) / norm(c:complex)`
    REAL_ARCH_SIMPLE) THEN
  DISCH_THEN(X_CHOOSE_TAC `k:num`) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `w0 + Cx(&k * s)` o check
   (fun th -> is_forall(concl th) &&
              can (find_term ((=) `B:real`)) (concl th))) THEN
  REWRITE_TAC[IM_ADD; IM_CX; REAL_ADD_RID] THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`k:num`; `w0:complex`] o check
   (fun th -> is_forall(concl th) &&
              can (find_term ((=) `c:complex`)) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC(NORM_ARITH
   `abs B + norm(p:complex) + &1 <= norm(x)
    ==> ~(norm(p + x) <= B)`) THEN
  REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX; REAL_ABS_NUM] THEN
  POP_ASSUM MP_TAC THEN ASM_SIMP_TAC[REAL_LE_LDIV_EQ]);;

let EPERIOD_TRACE2_ZERO = prove
 (`!N f A. ~(N = 0) /\ cusp_form 2 (congruence_subgroup_0 N) f /\
  A IN congruence_subgroup_0 N /\
           A$1$1 + A$2$2 = &2
           ==> eperiod f A = Cx(&0)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(A:mat2) IN group_carrier modular_group` ASSUME_TAC THENL
   [ASM_MESON_TAC[GAMMA0_SUBSET_SL2Z; SUBSET]; ALL_TAC] THEN
  MP_TAC(SPEC `A:mat2` SL2Z_TRACE2_CONJ) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:mat2` (X_CHOOSE_THEN `m:int`
    STRIP_ASSUME_TAC)) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_eq o concl)) THEN
  ABBREV_TAC `P = \w. cprim f (fractional_linear g w)` THEN
  SUBGOAL_THEN `!w. w IN upper_halfplane
      ==> (P:complex->complex)(w + Cx(&N)) = P w`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `!w. w IN upper_halfplane
          ==> (P:complex->complex)(w + Cx(&N)) =
              P w +
                  eperiod f
                      (ring_matrix_mul integer_ring
                       (ring_matrix_mul integer_ring g
                        (ring_mat2 (&1) (&N) (&0) (&1):mat2))
                                        (mat2_adj g))`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN EXPAND_TAC "P" THEN REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`N:num`; `f:complex->complex`; `g:mat2`; `&N:int`;
                     `w:complex`] EPERIOD_CONJ_SHIFT) THEN
      ASM_SIMP_TAC[GAMMA0_CONJ_TPOW_N; int_of_num_th] THEN
      CONV_TAC COMPLEX_RING;
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`P:complex->complex`; `&N`;
      `eperiod f
          (ring_matrix_mul integer_ring
           (ring_matrix_mul integer_ring g
            (ring_mat2 (&1) (&N) (&0) (&1):mat2))
               (mat2_adj g))`]
      BOUNDED_SHIFT_ZERO) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [EXPAND_TAC "P" THEN MATCH_MP_TAC CPRIM_SLASH_BOUNDED THEN
      EXISTS_TAC `N:num` THEN ASM_REWRITE_TAC[];
      DISCH_TAC THEN ASM_SIMP_TAC[COMPLEX_ADD_RID]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. w IN upper_halfplane
        ==> (P:complex->complex)(w + Cx(real_of_int m)) =
            P w +
                eperiod f
                    (ring_matrix_mul integer_ring
                     (ring_matrix_mul integer_ring g
                      (ring_mat2 (&1) m (&0) (&1):mat2))
                                      (mat2_adj g))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "P" THEN REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`N:num`; `f:complex->complex`; `g:mat2`; `m:int`;
                   `w:complex`] EPERIOD_CONJ_SHIFT) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  ABBREV_TAC
   `e =
       eperiod f
           (ring_matrix_mul integer_ring
            (ring_matrix_mul integer_ring g (ring_mat2 (&1) m (&0) (&1):mat2))
                (mat2_adj g))` THEN
  SUBGOAL_THEN
   `!w. w IN upper_halfplane
        ==> (P:complex->complex)(w + Cx(&N * real_of_int m)) = P w`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`P:complex->complex`; `&N`; `Cx(&0)`] SHIFT_ITERATE) THEN
    ASM_REWRITE_TAC[COMPLEX_ADD_RID; COMPLEX_MUL_RZERO] THEN DISCH_TAC THEN
    X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
    DISJ_CASES_TAC(SPEC `m:int` INT_IMAGE) THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `n:num` SUBST_ALL_TAC) THEN
    REWRITE_TAC[int_of_num_th; int_neg_th] THENL
     [ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    ABBREV_TAC `w' = w + Cx(&N * --(&n))` THEN
    SUBGOAL_THEN `(w':complex) IN upper_halfplane` ASSUME_TAC THENL
     [EXPAND_TAC "w'" THEN UNDISCH_TAC `(w:complex) IN upper_halfplane` THEN
      REWRITE_TAC[IN_UPPER_HALFPLANE; IM_ADD; IM_CX] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `w = w' + Cx(&n * &N)` SUBST1_TAC THENL
     [EXPAND_TAC "w'" THEN REWRITE_TAC[CX_ADD; CX_MUL; CX_NEG] THEN
      CONV_TAC COMPLEX_RING;
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`P:complex->complex`; `real_of_int m`; `e:complex`]
    SHIFT_ITERATE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`N:num`; `ii:complex`]) THEN
  ASM_SIMP_TAC[II_IN_UPPER_HALFPLANE] THEN
  REWRITE_TAC[COMPLEX_RING `p = p + c * e <=> c * e = Cx(&0)`] THEN
  ASM_REWRITE_TAC[COMPLEX_ENTIRE; CX_INJ; REAL_OF_NUM_EQ]);;

let EPERIOD_PARABOLIC_ZERO = prove
 (`!N f A. ~(N = 0) /\ cusp_form 2 (congruence_subgroup_0 N) f /\
  A IN congruence_subgroup_0 N /\
           sl2z_parabolic A
           ==> eperiod f A = Cx(&0)`,
  REWRITE_TAC[sl2z_parabolic] THEN REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC EPERIOD_TRACE2_ZERO THEN EXISTS_TAC `N:num` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `eperiod f A = eperiod f (mat2_neg A)` SUBST1_TAC THENL
   [REWRITE_TAC[eperiod; MOEBIUS_NEG]; ALL_TAC] THEN
  MATCH_MP_TAC EPERIOD_TRACE2_ZERO THEN EXISTS_TAC `N:num` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [SUBGOAL_THEN `mat2_neg A =
    ring_matrix_mul integer_ring (mat2_neg (ring_matrix_1 integer_ring)) A`
    SUBST1_TAC
    THENL
    [REWRITE_TAC[MAT2_NEG_MUL_LEFT; INTEGER_MATRIX_MUL_LID]; ALL_TAC] THEN
    MP_TAC(SPEC `N:num` SUBGROUP_OF_CONGRUENCE_SUBGROUP_0) THEN
    DISCH_THEN(MP_TAC o MATCH_MP SUBGROUP_SL2Z) THEN
    ASM_SIMP_TAC[MAT2_NEG_ID_IN_GAMMA0];
    UNDISCH_TAC `(A:mat2)$1$1 + A$2$2 = -- &2` THEN
    SPEC_TAC(`A:mat2`,`A:mat2`) THEN
    REWRITE_TAC[FORALL_MAT2; mat2_neg; RING_MAT2_COMPONENT] THEN
    INT_ARITH_TAC]);;

let EPERIOD_PARABOLIC_HOM = prove
 (`!N f. ~(N = 0) /\ cusp_form 2 (congruence_subgroup_0 N) f
         ==> sl2z_parabolic_hom (congruence_subgroup_0 N) (eperiod f) /\
             sl2z_parabolic_hom (congruence_subgroup_0 N)
                 (\A. cnj(eperiod f A))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[sl2z_parabolic_hom] THEN
  SUBGOAL_THEN
   `!A B. A IN congruence_subgroup_0 N /\ B IN congruence_subgroup_0 N
          ==> eperiod f (ring_matrix_mul integer_ring A B) =
              eperiod f A + eperiod f B`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC EPERIOD_MUL THEN
    ASM_SMT_TAC[CUSP_FORM_GAMMA0_PARTS];
    ALL_TAC] THEN
  ASM_SIMP_TAC[CNJ_ADD] THEN REPEAT STRIP_TAC THEN
  ASM_MESON_TAC[EPERIOD_PARABOLIC_ZERO; CNJ_CX]);;

(* ------------------------------------------------------------------------- *)
(* Primitives of weight-2 cusp forms at the cusps, as functions on the unit  *)
(* disc.                                                                     *)
(* ------------------------------------------------------------------------- *)

let CUSP_QPRIMITIVE_DISC = prove
 (`!h f. &0 < h /\ f holomorphic_on upper_halfplane /\
         (!z. z IN upper_halfplane ==> f(z + Cx h) = f z) /\
             (f --> Cx(&0)) at_im_posinfinity
         ==> ?R. R holomorphic_on ball(Cx(&0),&1) /\
                 !z. z IN upper_halfplane
                     ==> ((\z. R(nome h z)) has_complex_derivative f z)
                         (at z)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `f:complex->complex`]
         QEXPANSION_FUNCTION_EXISTS) THEN
  ASM_SIMP_TAC[VANISHING_IMP_BOUNDED_AT_INFINITY] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:complex->complex` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(g:complex->complex)(Cx(&0)) = Cx(&0)` ASSUME_TAC THENL
   [MATCH_MP_TAC QFUNCTION_VANISHING_0 THEN
    MAP_EVERY EXISTS_TAC [`h:real`; `f:complex->complex`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `k = \t. if t = Cx(&0) then complex_derivative g (Cx(&0))
            else ((g:complex->complex) t - g(Cx(&0))) / (t - Cx(&0))` THEN
  SUBGOAL_THEN `(k:complex->complex) holomorphic_on ball(Cx(&0),&1)`
  ASSUME_TAC THENL
   [EXPAND_TAC "k" THEN MATCH_MP_TAC POLE_LEMMA THEN
    ASM_SIMP_TAC[INTERIOR_OPEN; OPEN_BALL; CENTRE_IN_BALL; REAL_LT_01];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:complex->complex`; `ball(Cx(&0),&1)`;
                 `{}:complex->bool`] HOLOMORPHIC_CONVEX_PRIMITIVE) THEN
  ASM_SIMP_TAC[CONVEX_BALL; FINITE_EMPTY; HOLOMORPHIC_ON_IMP_CONTINUOUS_ON;
               INTERIOR_OPEN; OPEN_BALL; DIFF_EMPTY] THEN
  ANTS_TAC THENL
   [ASM_MESON_TAC[HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT; OPEN_BALL];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `r:complex->complex`) THEN
  SUBGOAL_THEN
   `!t. t IN ball(Cx(&0),&1) ==> (r has_complex_derivative k t) (at t)`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[HAS_COMPLEX_DERIVATIVE_WITHIN_OPEN; OPEN_BALL];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(Cx h = Cx(&0))` ASSUME_TAC THENL
   [REWRITE_TAC[CX_INJ] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  EXISTS_TAC `\t. Cx h / (Cx(&2) * Cx pi * ii) * (r:complex->complex) t` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN REWRITE_TAC[HOLOMORPHIC_ON_CONST] THEN
    REWRITE_TAC[holomorphic_on] THEN X_GEN_TAC `t:complex` THEN DISCH_TAC THEN
    EXISTS_TAC `(k:complex->complex) t` THEN
    MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_AT_WITHIN THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(f:complex->complex) z =
    Cx h / (Cx(&2) * Cx pi * ii) *
    (k(nome h z) * (Cx(&2) * Cx pi * ii / Cx h * nome h z))`
  SUBST1_TAC THENL
   [EXPAND_TAC "k" THEN REWRITE_TAC[NOME_NZ] THEN
    SUBGOAL_THEN `(g:complex->complex)(nome h z) = f z` SUBST1_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[COMPLEX_SUB_RZERO] THEN
    MP_TAC(SPECL [`h:real`; `z:complex`] NOME_NZ) THEN
    MP_TAC II_NZ THEN MP_TAC(REWRITE_RULE[GSYM CX_INJ] PI_NZ) THEN
    UNDISCH_TAC `~(Cx h = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_LMUL_AT THEN
  SUBGOAL_THEN
   `(\z. (r:complex->complex)(nome h z)) = r o (\z. nome h z)`
  SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
  MATCH_MP_TAC COMPLEX_DIFF_CHAIN_AT THEN
  REWRITE_TAC[HAS_COMPLEX_DERIVATIVE_QNOME] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[QNOME_IN_BALL]);;

let PRIMITIVE_SLASH_HAS_DERIVATIVE = prove
 (`!(fc:complex->complex) Phi g z.
        (!w. w IN upper_halfplane ==> (Phi has_complex_derivative fc w) (at w))
            /\
        g IN group_carrier modular_group /\ z IN upper_halfplane
        ==> ((\w. Phi(fractional_linear g w)) has_complex_derivative
             modular_slash (&2) g fc z) (at z)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_matrix_det integer_ring (g:mat2) = &1` ASSUME_TAC THENL
   [ASM_SIMP_TAC[SL2Z_DET]; ALL_TAC] THEN
  SUBGOAL_THEN `~(automorphy_factor g z = Cx(&0)) /\
      fractional_linear g z IN upper_halfplane`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC JFAC_NONZERO_UHP; MATCH_MP_TAC
      FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE] THEN
    ASM_REWRITE_TAC[INT_LT_01];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `modular_slash (&2) g fc z =
    fc(fractional_linear g z) *
        (Cx(real_of_int(ring_matrix_det integer_ring g)) /
         automorphy_factor g z pow 2)`
  SUBST1_TAC THENL
   [ASM_REWRITE_TAC[SLASH_APPLY; int_of_num_th] THEN CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN `(\w. (Phi:complex->complex)(fractional_linear g w)) =
      Phi o fractional_linear g`
  SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
  MATCH_MP_TAC COMPLEX_DIFF_CHAIN_AT THEN CONJ_TAC THENL
   [MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_FRACTIONAL_LINEAR THEN
    ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[]]);;

let CUSP_FORM_SLASH_PARTS = prove
 (`!N f g. ~(N = 0) /\ cusp_form 2 (congruence_subgroup_0 N) f /\
  g IN group_carrier modular_group
           ==> modular_slash (&2) g f holomorphic_on upper_halfplane /\
               (!z. z IN upper_halfplane
                ==> modular_slash (&2) g f (z + Cx(&N)) =
                    modular_slash (&2) g f z) /\
               ((modular_slash (&2) g f) --> Cx(&0)) at_im_posinfinity`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ASSUME `cusp_form 2 (congruence_subgroup_0 N) f`) THEN
  REWRITE_TAC[CUSP_FORM_ALT; cusp_form_mult; COMPLEX_MUL_LID] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `ring_matrix_det integer_ring (g:mat2) = &1` ASSUME_TAC THENL
   [ASM_SIMP_TAC[SL2Z_DET]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC HOLOMORPHIC_ON_SLASH THEN ASM_REWRITE_TAC[INT_LT_01];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC MODULAR_FORM_MULT_SLASH_PERIODIC THEN
    EXISTS_TAC `\A:mat2. Cx(&1)` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CUSP_FORM_MULT_IMP_MODULAR_FORM_MULT THEN
    ASM_REWRITE_TAC[GSYM CUSP_FORM_ALT];
    ASM_SIMP_TAC[]]);;

let SLASH_PRIMITIVE_DISC = prove
 (`!N (fc:complex->complex) Phi g.
        ~(N = 0) /\ cusp_form 2 (congruence_subgroup_0 N) fc /\
        (!w. w IN upper_halfplane ==> (Phi has_complex_derivative fc w) (at w))
            /\
        g IN group_carrier modular_group
        ==> ?H. H holomorphic_on ball(Cx(&0),&1) /\
                !w. w IN upper_halfplane
                    ==> Phi(fractional_linear g w) = H(nome (&N) w)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`N:num`; `fc:complex->complex`; `g:mat2`]
    CUSP_FORM_SLASH_PARTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`&N`; `modular_slash (&2) g fc`] CUSP_QPRIMITIVE_DISC) THEN
  ASM_SIMP_TAC[REAL_OF_NUM_LT; LT_NZ] THEN
  DISCH_THEN(X_CHOOSE_THEN `R:complex->complex` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
         [`modular_slash (&2) g fc`; `\w.
          (Phi:complex->complex)(fractional_linear g w)`;
                 `\w. (R:complex->complex)(nome (&N) w)`]
    UHP_PRIMITIVE_UNIQUE) THEN
  ASM_SIMP_TAC[PRIMITIVE_SLASH_HAS_DERIVATIVE] THEN
  DISCH_THEN(X_CHOOSE_TAC `c:complex`) THEN
  EXISTS_TAC `\t. (R:complex->complex) t + c` THEN
  ASM_SIMP_TAC[HOLOMORPHIC_ON_ADD; HOLOMORPHIC_ON_CONST]);;

(* ------------------------------------------------------------------------- *)
(* The maximum principle for Gamma0(N)-invariant real parts.                 *)
(* ------------------------------------------------------------------------- *)

let MOEBIUS_ADJ_SL2Z = prove
 (`!g z. g IN group_carrier modular_group /\ z IN upper_halfplane
         ==> fractional_linear g (fractional_linear (mat2_adj g) z) = z /\
             fractional_linear (mat2_adj g) (fractional_linear g z) = z`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[GSYM MOEBIUS_SL2Z_MUL; MAT2_ADJ_IN_SL2Z] THEN
  ASM_SIMP_TAC[MAT2_MUL_ADJ_RIGHT; MAT2_MUL_ADJ_LEFT; SL2Z_DET;
               FRACTIONAL_LINEAR_ID]);;

let GAMMA0_INVARIANT_REAL_PRIMITIVE = prove
 (`!N (fc:complex->complex) Pf.
        ~(N = 0) /\ cusp_form 2 (congruence_subgroup_0 N) fc /\
        (!w. w IN upper_halfplane ==> (Pf has_complex_derivative fc w) (at w))
            /\
        (!A z. A IN congruence_subgroup_0 N /\ z IN upper_halfplane
         ==> Re(Pf(fractional_linear A z)) = Re(Pf z))
        ==> !z. z IN upper_halfplane ==> fc z = Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `X = group_cosets modular_group (congruence_subgroup_0 N)` THEN
  SUBGOAL_THEN `FINITE(X:(mat2->bool)->bool) /\ ~(X = {})`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN EXPAND_TAC "X" THENL
     [MATCH_MP_TAC FINITE_GROUP_COSETS_CONGRUENCE_SUBGROUP_0 THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; group_cosets; IN_ELIM_THM] THEN
      EXISTS_TAC `right_coset modular_group (congruence_subgroup_0 N)
          (ring_matrix_1 integer_ring)` THEN
      EXISTS_TAC `(ring_matrix_1 integer_ring:mat2)` THEN
      REWRITE_TAC[MAT2_ID_IN_SL2Z]];
    ALL_TAC] THEN
  ABBREV_TAC `rep = \x. sl2z_coset_rep (congruence_subgroup_0 N) x` THEN
  SUBGOAL_THEN
   `!x. x IN X ==> (rep:(mat2->bool)->mat2) x IN group_carrier modular_group /\
                   x =
                   right_coset modular_group (congruence_subgroup_0 N) (rep x)`
  ASSUME_TAC THENL
   [EXPAND_TAC "X" THEN EXPAND_TAC "rep" THEN
    REWRITE_TAC[] THEN MESON_TAC[SL2Z_COSET_REP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN X
        ==> ?H. H holomorphic_on ball(Cx(&0),&1) /\
                !w. w IN upper_halfplane
                    ==> (Pf:complex->complex)
                          (fractional_linear ((rep:(mat2->bool)->mat2) x) w) =
                        H(nome (&N) w)`
  MP_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC SLASH_PRIMITIVE_DISC THEN
    EXISTS_TAC `fc:complex->complex` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[RIGHT_IMP_EXISTS_THM; SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_TAC `H:(mat2->bool)->complex->complex`) THEN
  ABBREV_TAC `rho = exp(--(pi / &N))` THEN
  SUBGOAL_THEN `&0 < rho /\ rho < &1` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "rho" THEN REWRITE_TAC[REAL_EXP_POS_LT] THEN
    REWRITE_TAC[GSYM REAL_EXP_0; REAL_EXP_MONO_LT; REAL_NEG_LT0] THEN
    ASM_SIMP_TAC[REAL_LT_DIV; PI_POS; REAL_OF_NUM_LT; LT_NZ];
    ALL_TAC] THEN
  SUBGOAL_THEN `!w. w IN modular_fundamental_domain
      ==> norm(nome (&N) w) <= rho`
  ASSUME_TAC THENL
   [X_GEN_TAC `w:complex` THEN
    DISCH_THEN(MP_TAC o MATCH_MP MODULAR_FUNDAMENTAL_DOMAIN_IM_HALF) THEN
    EXPAND_TAC "rho" THEN REWRITE_TAC[NORM_NOME; REAL_EXP_MONO_LE] THEN
    REWRITE_TAC[REAL_LE_NEG2] THEN DISCH_TAC THEN
    SUBGOAL_THEN `&0 < &N` ASSUME_TAC THENL
     [ASM_SIMP_TAC[REAL_OF_NUM_LT; LT_NZ]; ALL_TAC] THEN
    SUBGOAL_THEN `&2 * pi * Im w / &N = (&2 * Im w) * (pi / &N)`
    SUBST1_TAC THENL [REWRITE_TAC[real_div] THEN REAL_ARITH_TAC; ALL_TAC] THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_DIV THEN MP_TAC PI_POS THEN
      UNDISCH_TAC `&0 < &N` THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `cball(Cx(&0),rho) SUBSET ball(Cx(&0),&1)` ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; IN_CBALL; IN_BALL] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN X
        ==> ?q. q IN cball(Cx(&0),rho) /\
                !t. t IN cball(Cx(&0),rho)
                    ==> norm(cexp((H:(mat2->bool)->complex->complex) x t)) <=
                        norm(cexp(H x q))`
  MP_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`\t. norm(cexp((H:(mat2->bool)->complex->complex) x t))`;
      `cball(Cx(&0),rho)`] CONTINUOUS_ATTAINS_SUP) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[COMPACT_CBALL; CBALL_EQ_EMPTY] THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[o_DEF] THEN MATCH_MP_TAC CONTINUOUS_ON_LIFT_NORM_COMPOSE THEN
    MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
    EXISTS_TAC `ball(Cx(&0),&1)` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_IMP_CONTINUOUS_ON THEN
    SUBGOAL_THEN
     `(\t. cexp((H:(mat2->bool)->complex->complex) x t)) = cexp o H x`
    SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_COMPOSE THEN
    ASM_SIMP_TAC[HOLOMORPHIC_ON_CEXP];
    ALL_TAC] THEN
  REWRITE_TAC[RIGHT_IMP_EXISTS_THM; SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_TAC `q:(mat2->bool)->complex`) THEN
  MP_TAC(ISPEC
   `IMAGE (\x. norm(cexp((H:(mat2->bool)->complex->complex) x
                          ((q:(mat2->bool)->complex) x)))) X` SUP_FINITE) THEN
  ASM_SIMP_TAC[FINITE_IMAGE; IMAGE_EQ_EMPTY; FORALL_IN_IMAGE] THEN
  REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `x0:mat2->bool`
    STRIP_ASSUME_TAC) ASSUME_TAC) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_eq o concl)) THEN
  ABBREV_TAC `g = (rep:(mat2->bool)->mat2) x0` THEN
  SUBGOAL_THEN `(g:mat2) IN group_carrier modular_group` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. t IN ball(Cx(&0),&1)
        ==> norm(cexp((H:(mat2->bool)->complex->complex) x0 t)) <=
            norm(cexp(H x0 ((q:(mat2->bool)->complex) x0)))`
  ASSUME_TAC THENL
   [X_GEN_TAC `t:complex` THEN DISCH_TAC THEN
    ASM_CASES_TAC `t = Cx(&0)` THENL
     [ASM_SIMP_TAC[CENTRE_IN_CBALL; REAL_LT_IMP_LE]; ALL_TAC] THEN
    SUBGOAL_THEN
     `mf_qlog (&N) t IN upper_halfplane /\ nome (&N) (mf_qlog (&N) t) = t`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[QLOG_UHP; QNOME_QLOG; REAL_OF_NUM_LT; LT_NZ]; ALL_TAC] THEN
    ABBREV_TAC `w = mf_qlog (&N) t` THEN
    ABBREV_TAC `z = fractional_linear g w` THEN
    SUBGOAL_THEN `z IN upper_halfplane` ASSUME_TAC THENL
     [EXPAND_TAC "z" THEN
      ASM_SIMP_TAC[FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE; SL2Z_DET_POS];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `norm(cexp((H:(mat2->bool)->complex->complex) x0 t)) =
      norm(cexp((Pf:complex->complex) z))`
    SUBST1_TAC THENL
     [MAP_EVERY EXPAND_TAC ["z"; "g"] THEN
      FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o
        RAND_CONV o RAND_CONV) [SYM th]) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(SPEC `z:complex` MODULAR_FUNDAMENTAL_DOMAIN_EXISTS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `A:mat2` STRIP_ASSUME_TAC) THEN
    ABBREV_TAC `y =
        right_coset modular_group (congruence_subgroup_0 N) (mat2_adj A)` THEN
    SUBGOAL_THEN `(y:mat2->bool) IN X` ASSUME_TAC THENL
     [MAP_EVERY EXPAND_TAC ["y"; "X"] THEN
      REWRITE_TAC[group_cosets; IN_ELIM_THM] THEN
      ASM_SMT_TAC[MAT2_ADJ_IN_SL2Z];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_matrix_mul integer_ring (mat2_adj A)
         (mat2_adj((rep:(mat2->bool)->mat2) y)) IN
      congruence_subgroup_0 N`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`congruence_subgroup_0 N`; `mat2_adj A`;
                     `(rep:(mat2->bool)->mat2) y`] SL2Z_COSET_EQ) THEN
      ASM_SIMP_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_0; MAT2_ADJ_IN_SL2Z] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_MESON_TAC[];
      ALL_TAC] THEN
    ABBREV_TAC `w' = fractional_linear A z` THEN
    SUBGOAL_THEN
     `z = fractional_linear (ring_matrix_mul integer_ring (mat2_adj A)
                            (mat2_adj((rep:(mat2->bool)->mat2) y)))
                  (fractional_linear (rep y) w')`
    SUBST1_TAC THENL
     [SUBGOAL_THEN `(rep:(mat2->bool)->mat2) y IN
      group_carrier modular_group` ASSUME_TAC THENL
       [ASM_SMT_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `w' IN upper_halfplane` ASSUME_TAC THENL
       [ASM_SMT_TAC[MODULAR_FUNDAMENTAL_DOMAIN_SUBSET_UPPER_HALFPLANE; SUBSET];
        ALL_TAC] THEN
      ASM_SIMP_TAC[GSYM MOEBIUS_SL2Z_MUL; MAT2_MUL_IN_SL2Z; MAT2_ADJ_IN_SL2Z;
                   FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE; SL2Z_DET_POS] THEN
      REWRITE_TAC[GSYM INTEGER_MATRIX_MUL_ASSOC] THEN
      ASM_SIMP_TAC[MAT2_MUL_ADJ_LEFT; SL2Z_DET; INTEGER_MATRIX_MUL_RID] THEN
      EXPAND_TAC "w'" THEN ASM_SMT_TAC[MOEBIUS_ADJ_SL2Z];
      ALL_TAC] THEN
    SUBGOAL_THEN `w' IN upper_halfplane /\
        (rep:(mat2->bool)->mat2) y IN group_carrier modular_group`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[MODULAR_FUNDAMENTAL_DOMAIN_SUBSET_UPPER_HALFPLANE; SUBSET];
      ALL_TAC] THEN
    REWRITE_TAC[NORM_CEXP] THEN
    ASM_SIMP_TAC[FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE; SL2Z_DET_POS] THEN
    REWRITE_TAC[GSYM NORM_CEXP] THEN
    TRANS_TAC REAL_LE_TRANS
     `norm(cexp((H:(mat2->bool)->complex->complex) y
                 ((q:(mat2->bool)->complex) y)))` THEN
    ASM_SIMP_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `y:mat2->bool` o check
     (fun th -> is_forall(concl th) &&
                can (find_term (fun t -> is_const t &&
                                         fst(dest_const t) = "cball"))
                    (concl th))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
    REWRITE_TAC[IN_CBALL; GSYM COMPLEX_VEC_0; DIST_0] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\t. cexp((H:(mat2->bool)->complex->complex) x0 t)`;
                 `ball(Cx(&0),&1)`; `ball(Cx(&0),&1)`;
                 `(q:(mat2->bool)->complex) x0`]
                MAXIMUM_MODULUS_PRINCIPLE) THEN
  REWRITE_TAC[OPEN_BALL; CONNECTED_BALL; SUBSET_REFL] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[] THEN CONJ_TAC THENL
     [SUBGOAL_THEN
       `(\t. cexp((H:(mat2->bool)->complex->complex) x0 t)) = cexp o H x0`
      SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
      MATCH_MP_TAC HOLOMORPHIC_ON_COMPOSE THEN
      ASM_SIMP_TAC[HOLOMORPHIC_ON_CEXP];
      ASM_SMT_TAC[SUBSET]];
    DISCH_THEN(X_CHOOSE_TAC `c:complex`)] THEN
  SUBGOAL_THEN `!w. w IN upper_halfplane
      ==> modular_slash (&2) g fc w = Cx(&0)` ASSUME_TAC THENL
   [X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `((\w. cexp((Pf:complex->complex)(fractional_linear g w)))
       has_complex_derivative
       cexp(Pf(fractional_linear g w)) * modular_slash (&2) g fc w) (at w) /\
      ((\w. cexp((Pf:complex->complex)(fractional_linear g w)))
       has_complex_derivative
       Cx(&0)) (at w)`
    MP_TAC THENL
     [CONJ_TAC THENL
       [SUBGOAL_THEN
         `(\w. cexp((Pf:complex->complex)(fractional_linear g w))) =
          cexp o (\w. Pf(fractional_linear g w))`
        SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
        MATCH_MP_TAC COMPLEX_DIFF_CHAIN_AT THEN
        REWRITE_TAC[HAS_COMPLEX_DERIVATIVE_CEXP] THEN
        MATCH_MP_TAC PRIMITIVE_SLASH_HAS_DERIVATIVE THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_TRANSFORM_AT THEN
        MAP_EVERY EXISTS_TAC [`\w:complex. c:complex`; `Im w`] THEN
        REWRITE_TAC[HAS_COMPLEX_DERIVATIVE_CONST] THEN
        CONJ_TAC THENL [ASM_SMT_TAC[IN_UPPER_HALFPLANE]; ALL_TAC] THEN
        X_GEN_TAC `w':complex` THEN DISCH_TAC THEN
        SUBGOAL_THEN `w' IN upper_halfplane` ASSUME_TAC THENL
         [REWRITE_TAC[IN_UPPER_HALFPLANE] THEN
          UNDISCH_TAC `dist(w':complex,w) < Im w` THEN
          MP_TAC(SPEC `w' - w:complex` COMPLEX_NORM_GE_RE_IM) THEN
          REWRITE_TAC[dist; IM_SUB] THEN REAL_ARITH_TAC;
          ALL_TAC] THEN
        UNDISCH_TAC `(rep:(mat2->bool)->mat2) x0 = g` THEN
        DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[] THEN
        CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
        ASM_SIMP_TAC[QNOME_IN_BALL; REAL_OF_NUM_LT; LT_NZ]];
      DISCH_THEN(MP_TAC o MATCH_MP COMPLEX_DERIVATIVE_UNIQUE_AT) THEN
      REWRITE_TAC[COMPLEX_ENTIRE; CEXP_NZ]];
    ALL_TAC] THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `fractional_linear (mat2_adj g) z`) THEN
  ASM_SIMP_TAC[FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE; SL2Z_DET_POS;
               MAT2_ADJ_IN_SL2Z; SLASH_APPLY;
               MOEBIUS_ADJ_SL2Z] THEN
  REWRITE_TAC[COMPLEX_ENTIRE; COMPLEX_INV_EQ_0; COMPLEX_POW_EQ_0] THEN
  ASM_SIMP_TAC[JFAC_NONZERO_UHP; FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE;
               SL2Z_DET_POS;
               MAT2_ADJ_IN_SL2Z]);;

(* ------------------------------------------------------------------------- *)
(* The injectivity of S_2 + conj S_2 -> parabolic homomorphisms (the         *)
(* harmonic half of Eichler-Shimura).                                        *)
(* ------------------------------------------------------------------------- *)

let EICHLER_SHIMURA_INJECTIVE = prove
 (`!N (f:complex->complex) (g:complex->complex).
        ~(N = 0) /\ cusp_form 2 (congruence_subgroup_0 N) f /\
            cusp_form 2 (congruence_subgroup_0 N) g /\
        (!A. A IN congruence_subgroup_0 N
         ==> eperiod f A + cnj(eperiod g A) = Cx(&0))
        ==> (!z. z IN upper_halfplane ==> f z = Cx(&0)) /\
            (!z. z IN upper_halfplane ==> g z = Cx(&0))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "rel")))) THEN
  SUBGOAL_THEN `(f:complex->complex) holomorphic_on upper_halfplane /\
                (g:complex->complex) holomorphic_on upper_halfplane`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[CUSP_FORM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!A z. A IN congruence_subgroup_0 N /\ z IN upper_halfplane
          ==> cprim f (fractional_linear A z) = cprim f z + eperiod f A /\
              cprim g (fractional_linear A z) = cprim g z + eperiod g A`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(COMPLEX_RING `e:complex = p' - p ==> p' = p + e`) THEN
    MATCH_MP_TAC EPERIOD_PRIMITIVE THEN ASM_SIMP_TAC[CPRIM_AT] THEN
    ASM_SMT_TAC[CUSP_FORM_GAMMA0_PARTS];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`N:num`; `\z. (f:complex->complex) z + g z`;
                 `\z. cprim (f:complex->complex) z + cprim g z`]
         GAMMA0_INVARIANT_REAL_PRIMITIVE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[CUSP_FORM_ADD] THEN CONJ_TAC THENL
     [X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
      MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_ADD THEN REWRITE_TAC[ETA_AX] THEN
      ASM_SIMP_TAC[CPRIM_AT];
      MAP_EVERY X_GEN_TAC [`A:mat2`; `z:complex`] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[] THEN
      USE_THEN "rel"
      (MP_TAC o C MATCH_MP (ASSUME `(A:mat2) IN congruence_subgroup_0 N`)) THEN
      REWRITE_TAC[COMPLEX_EQ; RE_ADD; IM_ADD; RE_CNJ; IM_CNJ; RE_CX;
                  IM_CX] THEN
      REAL_ARITH_TAC];
    DISCH_THEN(ASSUME_TAC o BETA_RULE)] THEN
  MP_TAC(ISPECL [`N:num`;
                 `\z. (ii:complex) * (f:complex->complex) z + --ii * g z`;
                 `\z. (ii:complex) * cprim (f:complex->complex) z +
                      --ii * cprim g z`]
         GAMMA0_INVARIANT_REAL_PRIMITIVE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[CUSP_FORM_GAMMA0_LINEAR] THEN CONJ_TAC THENL
     [X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
      MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_ADD THEN CONJ_TAC THEN
      MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_LMUL_AT THEN REWRITE_TAC[ETA_AX] THEN
      ASM_SIMP_TAC[CPRIM_AT];
      MAP_EVERY X_GEN_TAC [`A:mat2`; `z:complex`] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[] THEN
      USE_THEN "rel"
      (MP_TAC o C MATCH_MP (ASSUME `(A:mat2) IN congruence_subgroup_0 N`)) THEN
      REWRITE_TAC[COMPLEX_EQ; RE_ADD; IM_ADD; RE_CNJ; IM_CNJ; RE_CX;
                  IM_CX; COMPLEX_MUL_LNEG; RE_NEG; RE_MUL_II] THEN
      REAL_ARITH_TAC];
    DISCH_THEN(ASSUME_TAC o BETA_RULE)] THEN
  REWRITE_TAC[AND_FORALL_THM] THEN X_GEN_TAC `z:complex` THEN
  REWRITE_TAC[TAUT `(p ==> q) /\ (p ==> r) <=> p ==> q /\ r`] THEN
  DISCH_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o C MATCH_MP (ASSUME `z IN upper_halfplane`)))
  THEN
  MP_TAC COMPLEX_POW_II_2 THEN CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* The period family of an independent family of cusp forms, and the genus   *)
(* bound.                                                                    *)
(* ------------------------------------------------------------------------- *)

let VSUM_UNIV_BOOL = prove
 (`!(g:bool->real^N). vsum (:bool) g = g T + g F`,
  GEN_TAC THEN
  SUBGOAL_THEN `(:bool) = {T,F}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_UNIV; IN_INSERT; NOT_IN_EMPTY] THEN
    CONV_TAC TAUT;
    SIMP_TAC[VSUM_CLAUSES; FINITE_INSERT; FINITE_EMPTY] THEN
    REWRITE_TAC[IN_SING; NOT_IN_EMPTY; VECTOR_ADD_RID]]);;

let EPERIOD_VSUM = prove
 (`!N (B:A->bool) (fs:A->complex->complex) c A.
        FINITE B /\
            (!j. j IN B ==> cusp_form 2 (congruence_subgroup_0 N) (fs j)) /\
        A IN congruence_subgroup_0 N
        ==> eperiod (\z. vsum B (\j. c j * fs j z)) A =
            vsum B (\j. c j * eperiod (fs j) A)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!j. j IN B
      ==> (fs:A->complex->complex) j holomorphic_on upper_halfplane`
  ASSUME_TAC THENL [ASM_MESON_TAC[CUSP_FORM]; ALL_TAC] THEN
  MP_TAC(ISPECL [`\z. vsum B (\j. c j * (fs:A->complex->complex) j z)`;
                 `\z. vsum B (\j. c j * cprim ((fs:A->complex->complex) j) z)`;
                 `A:mat2`; `ii:complex`] EPERIOD_PRIMITIVE) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[II_IN_UPPER_HALFPLANE] THEN
    MP_TAC(ISPECL [`N:num`;
                   `\z. vsum B (\j. c j * (fs:A->complex->complex) j z)`;
                   `A:mat2`] CUSP_FORM_GAMMA0_PARTS) THEN
    ASM_SIMP_TAC[CUSP_FORM_VSUM] THEN DISCH_THEN(K ALL_TAC) THEN
    X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
    MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_VSUM THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `j:A` THEN DISCH_TAC THEN
    MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_LMUL_AT THEN REWRITE_TAC[ETA_AX] THEN
    MATCH_MP_TAC CPRIM_AT THEN ASM_SIMP_TAC[];
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[eperiod] THEN
    ASM_SIMP_TAC[COMPLEX_SUB_LDISTRIB; VSUM_SUB]]);;

let eichler_shimura_period = new_definition
 `eichler_shimura_period (j:(complex->complex)#bool) (A:mat2) =
    if SND j then eperiod (FST j) A else cnj(eperiod (FST j) A)`;;

let EICHLER_SHIMURA_PERIOD_PARABOLIC_HOM = prove
 (`!N (f:complex->complex) b.
        ~(N = 0) /\ cusp_form 2 (congruence_subgroup_0 N) f
        ==> sl2z_parabolic_hom (congruence_subgroup_0 N)
            (eichler_shimura_period (f,b))`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP EPERIOD_PARABOLIC_HOM) THEN
  SUBGOAL_THEN
   `eichler_shimura_period ((f:complex->complex),b) =
    if b then eperiod f else (\A. cnj(eperiod f A))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; eichler_shimura_period; FST; SND] THEN
    BOOL_CASES_TAC `b:bool` THEN REWRITE_TAC[];
    BOOL_CASES_TAC `b:bool` THEN SIMP_TAC[]]);;

let GAMMA0_EICHLER_SHIMURA_PERIODS_INDEPENDENT = prove
 (`!N (B:(complex->complex)->bool).
        ~(N = 0) /\ FINITE B /\
        (!f. f IN B ==> cusp_form 2 (congruence_subgroup_0 N) f) /\
        (!c. (!z. z IN upper_halfplane ==> vsum B (\f. c f * f z) = Cx(&0))
             ==> !f. f IN B ==> c f = Cx(&0))
        ==> FINITE(B CROSS (:bool)) /\
            CARD(B CROSS (:bool)) = 2 * CARD B /\
            (!j. j IN B CROSS (:bool)
                 ==> sl2z_parabolic_hom (congruence_subgroup_0 N)
                                        (eichler_shimura_period j)) /\
            (!c. (!A. A IN congruence_subgroup_0 N
                      ==> vsum (B CROSS (:bool))
                               (\j. c j * eichler_shimura_period j A) =
                          Cx(&0))
                 ==> !j. j IN B CROSS (:bool) ==> c j = Cx(&0))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "indep")))) THEN
  ASM_SIMP_TAC[FINITE_CROSS; FINITE_BOOL; CARD_CROSS; CARD_BOOL] THEN
  REPEAT CONJ_TAC THENL
   [ARITH_TAC;
    REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; IN_UNIV] THEN
    ASM_SIMP_TAC[EICHLER_SHIMURA_PERIOD_PARABOLIC_HOM];
    ALL_TAC] THEN
  X_GEN_TAC `c:(complex->complex)#bool->complex` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!A. A IN congruence_subgroup_0 N
        ==> eperiod (\z. vsum B (\f. c(f,T) * (f:complex->complex) z)) A +
            cnj(eperiod (\z. vsum B (\f. cnj(c(f,F)) *
                                         (f:complex->complex) z)) A) =
            Cx(&0)`
  ASSUME_TAC THENL
   [X_GEN_TAC `A:mat2` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o C MATCH_MP
                  (ASSUME `(A:mat2) IN congruence_subgroup_0 N`)) THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`B:(complex->complex)->bool`; `(:bool)`;
                   `\(f:complex->complex) (b:bool).
                       (c:(complex->complex)#bool->complex)(f,b) *
                       eichler_shimura_period (f,b) A`]
           VSUM_CROSS_FST_SND) THEN
    ASM_REWRITE_TAC[FINITE_BOOL; PAIR] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    MP_TAC(ISPECL [`N:num`; `B:(complex->complex)->bool`;
                   `\f:complex->complex. f`;
                   `\f:complex->complex.
                      (c:(complex->complex)#bool->complex)(f,T)`;
                   `A:mat2`] EPERIOD_VSUM) THEN
    MP_TAC(ISPECL [`N:num`; `B:(complex->complex)->bool`;
                   `\f:complex->complex. f`;
                   `\f:complex->complex.
                      cnj((c:(complex->complex)#bool->complex)(f,F))`;
                   `A:mat2`] EPERIOD_VSUM) THEN
    ASM_REWRITE_TAC[] THEN
    REPEAT(DISCH_THEN(fun th -> REWRITE_TAC[th])) THEN
    ASM_SIMP_TAC[CNJ_VSUM; CNJ_MUL; CNJ_CNJ; GSYM VSUM_ADD] THEN
    MATCH_MP_TAC VSUM_EQ THEN
    REWRITE_TAC[VSUM_UNIV_BOOL; eichler_shimura_period; FST; SND];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`N:num`;
                 `\z. vsum B (\f. c(f,T) * (f:complex->complex) z)`;
                 `\z. vsum B (\f. cnj(c(f,F)) * (f:complex->complex) z)`]
         EICHLER_SHIMURA_INJECTIVE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`2`; `congruence_subgroup_0 N`; `\f:complex->complex. f`;
                     `\f:complex->complex.
                        (c:(complex->complex)#bool->complex)(f,T)`;
                     `B:(complex->complex)->bool`] CUSP_FORM_VSUM);
      MP_TAC(ISPECL [`2`; `congruence_subgroup_0 N`; `\f:complex->complex. f`;
                     `\f:complex->complex.
                        cnj((c:(complex->complex)#bool->complex)(f,F))`;
                     `B:(complex->complex)->bool`] CUSP_FORM_VSUM)] THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[] THEN STRIP_TAC] THEN
  REMOVE_THEN "indep" (fun th ->
    MP_TAC(SPEC `\f:complex->complex.
                   (c:(complex->complex)#bool->complex)(f,T)` th) THEN
    MP_TAC(SPEC `\f:complex->complex.
                   cnj((c:(complex->complex)#bool->complex)(f,F))` th)) THEN
  ASM_REWRITE_TAC[CNJ_EQ_0] THEN REPEAT DISCH_TAC THEN
  REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; IN_UNIV] THEN
  MAP_EVERY X_GEN_TAC [`f:complex->complex`; `b:bool`] THEN DISCH_TAC THEN
  BOOL_CASES_TAC `b:bool` THEN ASM_SIMP_TAC[]);;

let GAMMA0_WEIGHT_TWO_INDEPENDENT_LE_GENUS_FORMULA = prove
 (`!N (B:(complex->complex)->bool).
        ~(N = 0) /\ FINITE B /\
        (!f. f IN B ==> cusp_form 2 (congruence_subgroup_0 N) f) /\
        (!c. (!z. z IN upper_halfplane ==> vsum B (\f. c f * f z) = Cx(&0))
             ==> !f. f IN B ==> c f = Cx(&0))
        ==> &(CARD B) <= gamma0_genus_formula N`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP GAMMA0_EICHLER_SHIMURA_PERIODS_INDEPENDENT) THEN
  MP_TAC(ISPECL [`N:num`; `(B:(complex->complex)->bool) CROSS (:bool)`;
                 `eichler_shimura_period`] GAMMA0_PARABOLIC_HOMS_BOUND) THEN
  ASM_REWRITE_TAC[GSYM REAL_OF_NUM_MUL] THEN REAL_ARITH_TAC);;
the_interface := mf_esinj_saved_interface;;
