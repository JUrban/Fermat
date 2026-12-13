(* ========================================================================= *)
(* The minimality of the modular polynomial. The functions j(M z), M a       *)
(* Hermite normal form of determinant n, are pairwise distinct, so j(n z)    *)
(* satisfies no nonzero relation over C[j] of degree less than psi(n) in j(n *)
(* z), while Phi_n is monic of degree psi(n) with root j(n z):               *)
(*                                                                           *)
(*   m < dedekind_psi n /\                                                   *)
(*   (!z. z IN upper_halfplane                                               *)
(*        ==> vsum (0..m) (\k. vsum (0..L) (\i. c k i * klein_j z pow i) *   *)
(*                             klein_j(Cx(&n) * z) pow k) = Cx(&0))          *)
(*   ==> !k i. k <= m /\ i <= L ==> c k i = Cx(&0),                          *)
(*                                                                           *)
(* that is [C(j, j(n z)) : C(j)] = psi(n).                                   *)
(*                                                                           *)
(*   QJ_LIMIT_GEN, JINV_GROWTH, JINV_DILATE_LE and JINV_AFFINE_INVARIANT.    *)
(*                                                                           *)
(*   JINV_HNF_EQ, HOLOMORPHIC_NONZERO_BALL and JINV_HNF_PRIM_GENERIC.        *)
(*                                                                           *)
(*   JINV_HNF_PRIM_RELATION, COMPLEX_POLYFUN_ROOTS_INJ_EQ_0,                 *)
(*   MODULAR_POLYNOMIAL_MINIMAL and JINV_MUL_DEGREE.                         *)
(*                                                                           *)
(* Proofs. |j(w)| grows like e^(2 pi Im w), so j(l w + b) = j(w) forces      *)
(* l = 1, and q(w + b) j(w + b) = e^(2 pi i b) q(w) j(w) -> 1 forces b to be *)
(* an integer; for HNFs this gives M = M'. The product of the differences    *)
(* j(M z) - j(M' z) is holomorphic and not identically zero, hence nonzero   *)
(* on a ball. A relation of degree m < psi(n) passes from j(n z) to every    *)
(* j(M z) (M = hnfrep(diag(n,1) g)), so on the ball its coefficients vanish  *)
(* at j(z), then everywhere by analytic continuation, and they are zero by   *)
(* JINV_POLY_UNIQUE.                                                         *)
(* ========================================================================= *)

needs "FLT/mf_dedpsi.ml";;
let mf_modpolymin_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* q(w) j(w) -> 1 as Im w -> infinity, so |j(w)| lies between                *)
(* e^(2 pi Im w) / 2 and 3 e^(2 pi Im w) / 2 for Im w large. Hence           *)
(* j(l w + b) = j(w) on the upper half plane (l > 0, b real) forces l = 1    *)
(* (growth) and then e^(2 pi i b) = 1, b an integer.                         *)
(* ------------------------------------------------------------------------- *)

let QJ_LIMIT_GEN = prove
 (`!e. &0 < e
       ==> ?c. &0 < c /\
               !z. c <= Im z ==> norm(nome (&1) z * klein_j z - Cx(&1)) < e`,
  GEN_TAC THEN DISCH_TAC THEN
  X_CHOOSE_THEN `a:num->real` STRIP_ASSUME_TAC JINV_QEXPANSION THEN
  MP_TAC(ISPECL [`&1:real`; `\z. nome (&1) z * klein_j z`;
                 `\n. Cx((a:num->real) n)`] QEXPANSION_LIMIT) THEN
  ASM_REWRITE_TAC[REAL_LT_01] THEN
  DISCH_THEN(MP_TAC o SPEC `e:real`) THEN ASM_REWRITE_TAC[]);;

let JINV_GROWTH = prove
 (`?c. &0 < c /\
       !z. c <= Im z
           ==> exp(&2 * pi * Im z) / &2 < norm(klein_j z) /\
               norm(klein_j z) < &3 * exp(&2 * pi * Im z) / &2`,
  X_CHOOSE_THEN `c:real` STRIP_ASSUME_TAC QJ_LIMIT THEN
  EXISTS_TAC `c:real` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP (NORM_ARITH
   `norm(x - y:real^2) < &1 / &2
    ==> norm y = &1 ==> &1 / &2 < norm x /\ norm x < &3 / &2`)) THEN
  REWRITE_TAC[COMPLEX_NORM_CX; REAL_ABS_NUM] THEN
  SUBGOAL_THEN
   `norm(klein_j z) = exp(&2 * pi * Im z) * norm(nome (&1) z * klein_j z)`
  SUBST1_TAC THENL
   [REWRITE_TAC[COMPLEX_NORM_MUL; NORM_NOME; REAL_DIV_1; REAL_MUL_ASSOC;
                GSYM REAL_EXP_ADD; REAL_ADD_RINV; REAL_EXP_0; REAL_MUL_LID];
    ALL_TAC] THEN
  MP_TAC(SPEC `&2 * pi * Im z` REAL_EXP_POS_LT) THEN
  SPEC_TAC(`norm(nome (&1) z * klein_j z)`,`t:real`) THEN
  SPEC_TAC(`exp(&2 * pi * Im z)`,`E:real`) THEN
  REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
  ONCE_REWRITE_TAC[REAL_ARITH
   `E / &2 = E * (&1 / &2) /\ &3 * E / &2 = E * (&3 / &2)`] THEN
  ASM_SIMP_TAC[REAL_LT_LMUL_EQ]);;

let JINV_DILATE_LE = prove
 (`!l b. &0 < l /\
  (!w. w IN upper_halfplane ==> klein_j(Cx l * w + Cx b) = klein_j w)
         ==> l <= &1`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "eq")) THEN
  REWRITE_TAC[GSYM REAL_NOT_LT] THEN DISCH_TAC THEN
  X_CHOOSE_THEN `c:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "gr"))
    JINV_GROWTH THEN
  ABBREV_TAC `y = max c (inv(pi * (l - &1)))` THEN
  SUBGOAL_THEN `c <= y /\ inv(pi * (l - &1)) <= y` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "y" THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < pi * (l - &1)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN REWRITE_TAC[PI_POS] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < (y:real)` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&1 <= (pi * (l - &1)) * y` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `(pi * (l - &1)) * inv(pi * (l - &1))` THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[REAL_MUL_RINV; REAL_LT_IMP_NZ; REAL_LE_REFL];
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(y:real) <= l * y` ASSUME_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REMOVE_THEN "eq" (MP_TAC o SPEC `ii * Cx y`) THEN
  ASM_REWRITE_TAC[IN_UPPER_HALFPLANE; IM_MUL_II; RE_CX] THEN DISCH_TAC THEN
  USE_THEN "gr" (MP_TAC o SPEC `ii * Cx y`) THEN
  REMOVE_THEN "gr" (MP_TAC o SPEC `Cx l * ii * Cx y + Cx b`) THEN
  ASM_REWRITE_TAC[IM_ADD; IM_MUL_CX; IM_MUL_II; IM_CX; RE_CX;
    REAL_ADD_RID] THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&3 * exp(&2 * pi * y) <= exp(&2 * pi * l * y)` MP_TAC THENL
   [SUBGOAL_THEN
     `&2 * pi * l * y = &2 * pi * y + &2 * ((pi * (l - &1)) * y)`
    SUBST1_TAC THENL [CONV_TAC REAL_RING; ALL_TAC] THEN
    REWRITE_TAC[REAL_EXP_ADD] THEN
    GEN_REWRITE_TAC LAND_CONV [REAL_MUL_SYM] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `&1 + &2 * ((pi * (l - &1)) * y)` THEN
    REWRITE_TAC[REAL_EXP_LE_X] THEN ASM_REAL_ARITH_TAC;
    REAL_ARITH_TAC]);;

let JINV_AFFINE_INVARIANT = prove
 (`!l b. &0 < l /\
  (!w. w IN upper_halfplane ==> klein_j(Cx l * w + Cx b) = klein_j w)
         ==> l = &1 /\ integer b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(l:real) = &1` SUBST_ALL_TAC THENL
   [REWRITE_TAC[GSYM REAL_LE_ANTISYM] THEN CONJ_TAC THENL
     [MATCH_MP_TAC JINV_DILATE_LE THEN EXISTS_TAC `b:real` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`inv l:real`; `--(b:real) / l`] JINV_DILATE_LE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[REAL_LT_INV_EQ] THEN X_GEN_TAC `w:complex` THEN
      DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `Cx(inv l) * w + Cx(--b / l)`) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[IN_UPPER_HALFPLANE; IM_ADD; IM_MUL_CX; IM_CX; REAL_ADD_RID]
        THEN
        MATCH_MP_TAC REAL_LT_MUL THEN
        ASM_REWRITE_TAC[REAL_LT_INV_EQ; GSYM IN_UPPER_HALFPLANE];
        ALL_TAC] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN AP_TERM_TAC THEN
      REWRITE_TAC[CX_INV; CX_DIV; CX_NEG] THEN
      SUBGOAL_THEN `~(Cx l = Cx(&0))` MP_TAC THENL
       [REWRITE_TAC[CX_INJ] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      CONV_TAC COMPLEX_FIELD;
      ALL_TAC] THEN
    REWRITE_TAC[GSYM REAL_NOT_LT] THEN DISCH_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`l:real`; `&1:real`] REAL_LT_INV2) THEN
    ASM_REWRITE_TAC[REAL_INV_1] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[] THEN
  FIRST_X_ASSUM(LABEL_TAC "eq" o REWRITE_RULE[COMPLEX_MUL_LID] o
    check (is_forall o concl)) THEN
  SUBGOAL_THEN `norm(nome (&1) (Cx b)) = &1` ASSUME_TAC THENL
   [REWRITE_TAC[NORM_NOME; IM_CX; REAL_MUL_RZERO; REAL_DIV_1;
                REAL_NEG_0; REAL_EXP_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!e. &0 < e ==> norm(nome (&1) (Cx b) - Cx(&1)) < &2 * e`
  ASSUME_TAC THENL
   [X_GEN_TAC `e:real` THEN DISCH_TAC THEN
    MP_TAC(SPEC `e:real` QJ_LIMIT_GEN) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:real`
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "lim"))) THEN
    USE_THEN "lim" (MP_TAC o SPEC `ii * Cx c`) THEN
    REMOVE_THEN "lim" (MP_TAC o SPEC `ii * Cx c + Cx b`) THEN
    REWRITE_TAC[IM_ADD; IM_MUL_II; RE_CX; IM_CX; REAL_ADD_RID;
      REAL_LE_REFL] THEN
    REMOVE_THEN "eq" (MP_TAC o SPEC `ii * Cx c`) THEN
    ASM_REWRITE_TAC[IN_UPPER_HALFPLANE; IM_MUL_II; RE_CX] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[NOME_ADD] THEN
    ABBREV_TAC `X = nome (&1) (ii * Cx c) * klein_j(ii * Cx c)` THEN
    ABBREV_TAC `Q = nome (&1) (Cx b)` THEN
    SUBGOAL_THEN
     `(nome (&1) (ii * Cx c) * Q) * klein_j(ii * Cx c) = Q * X`
    SUBST1_TAC THENL
     [EXPAND_TAC "X" THEN CONV_TAC COMPLEX_RING; ALL_TAC] THEN
    REPEAT DISCH_TAC THEN
    SUBGOAL_THEN `Q - Cx(&1) = Q * (Cx(&1) - X) + (Q * X - Cx(&1))`
    SUBST1_TAC THENL [CONV_TAC COMPLEX_RING; ALL_TAC] THEN
    MATCH_MP_TAC(NORM_ARITH
     `norm(a:real^2) < e /\ norm(b) < e ==> norm(a + b) < &2 * e`) THEN
    ASM_REWRITE_TAC[COMPLEX_NORM_MUL; REAL_MUL_LID] THEN
    ONCE_REWRITE_TAC[NORM_SUB] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `nome (&1) (Cx b) = Cx(&1)` MP_TAC THENL
   [ONCE_REWRITE_TAC[GSYM COMPLEX_SUB_0] THEN
    REWRITE_TAC[GSYM COMPLEX_NORM_ZERO] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `norm(nome (&1) (Cx b) - Cx(&1)) / &4`) THEN
    MP_TAC(ISPEC `nome (&1) (Cx b) - Cx(&1)` NORM_POS_LE) THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[nome] THEN
  SUBGOAL_THEN `Cx(&2) * Cx pi * ii * Cx b / Cx(&1) = ii * Cx(&2 * pi * b)`
  SUBST1_TAC THENL [REWRITE_TAC[CX_MUL] THEN CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  REWRITE_TAC[CEXP_EQ_1; RE_MUL_II; IM_MUL_II; RE_CX; IM_CX] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:real` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN `b:real = m` (fun th -> ASM_REWRITE_TAC[th]) THEN
  MP_TAC PI_NZ THEN UNDISCH_TAC `&2 * pi * b = &2 * m * pi` THEN
  CONV_TAC REAL_FIELD);;

(* ------------------------------------------------------------------------- *)
(* For Hermite normal forms M, M' of determinant n, j(M z) = j(M' z) on the  *)
(* upper half plane only if M = M': with w = M z it is j(l w + c) = j(w) for *)
(* l = a' d / (a d') and c = (a b' - a' b) / (a d').                         *)
(* ------------------------------------------------------------------------- *)

let JINV_HNF_EQ = prove
 (`!n M M'. ~(n = 0) /\ M IN hecke_matrices n /\ M' IN hecke_matrices n
            ==> ((!z. z IN upper_halfplane
                      ==> klein_j(fractional_linear M z) =
                          klein_j(fractional_linear M' z)) <=>
                 M = M')`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN EQ_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  UNDISCH_TAC `(M:mat2) IN hecke_matrices n` THEN
  UNDISCH_TAC `(M':mat2) IN hecke_matrices n` THEN
  REWRITE_TAC[IN_HECKE_MATRICES] THEN
  DISCH_THEN(X_CHOOSE_THEN `a':num` (X_CHOOSE_THEN `b':num`
    (X_CHOOSE_THEN `d':num` STRIP_ASSUME_TAC))) THEN
  DISCH_THEN(X_CHOOSE_THEN `a:num` (X_CHOOSE_THEN `b:num`
    (X_CHOOSE_THEN `d:num` STRIP_ASSUME_TAC))) THEN
  ASM_REWRITE_TAC[MOEBIUS_HNF] THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(a = 0) /\ ~(d = 0) /\ ~(a' = 0) /\ ~(d' = 0)`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `~(a * d = 0) /\ ~(a' * d' = 0)` MP_TAC THENL
     [ASM_REWRITE_TAC[]; REWRITE_TAC[MULT_EQ_0; DE_MORGAN_THM] THEN
       SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(Cx(&a) = Cx(&0)) /\ ~(Cx(&d) = Cx(&0)) /\ ~(Cx(&d') = Cx(&0))`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ]; ALL_TAC] THEN
  MP_TAC(ISPECL [`(&a' * &d) / (&a * &d'):real`;
                 `(&a * &b' - &a' * &b) / (&a * &d'):real`]
    JINV_AFFINE_INVARIANT) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_DIV THEN CONJ_TAC THEN
      MATCH_MP_TAC REAL_LT_MUL THEN
      ASM_REWRITE_TAC[REAL_OF_NUM_LT; LT_NZ];
      ALL_TAC] THEN
    X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `(Cx(&d) * w - Cx(&b)) / Cx(&a)`) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[IN_UPPER_HALFPLANE; IM_DIV_CX; IM_SUB; IM_MUL_CX; IM_CX;
                  REAL_SUB_RZERO] THEN
      MATCH_MP_TAC REAL_LT_DIV THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LT_MUL THEN
        ASM_REWRITE_TAC[REAL_OF_NUM_LT; LT_NZ; GSYM IN_UPPER_HALFPLANE];
        ASM_REWRITE_TAC[REAL_OF_NUM_LT; LT_NZ]];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SYM) THEN
    MATCH_MP_TAC(MESON[]
     `x = x' /\ y = y' ==> klein_j x = klein_j y ==> klein_j x' = klein_j y'`)
     THEN
    REWRITE_TAC[CX_DIV; CX_MUL; CX_SUB] THEN
    UNDISCH_TAC `~(Cx(&a) = Cx(&0))` THEN UNDISCH_TAC `~(Cx(&d) = Cx(&0))` THEN
    UNDISCH_TAC `~(Cx(&d') = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN DISCH_TAC THEN
  SUBGOAL_THEN `a' * d = a * d':num` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM REAL_OF_NUM_EQ; GSYM REAL_OF_NUM_MUL] THEN
    UNDISCH_TAC `(&a' * &d) / (&a * &d') = &1` THEN
    UNDISCH_TAC `~(a = 0)` THEN UNDISCH_TAC `~(d' = 0)` THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_EQ] THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN `d' = d:num` SUBST_ALL_TAC THENL
   [SUBGOAL_THEN
     `(&d - &d':real) * ((&d + &d') * (&a * &a')) = &0`
    MP_TAC THENL
     [UNDISCH_TAC `a' * d = a * d':num` THEN
      UNDISCH_TAC `a * d = n:num` THEN UNDISCH_TAC `a' * d' = n:num` THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_EQ; GSYM REAL_OF_NUM_MUL] THEN
      CONV_TAC REAL_RING;
      ALL_TAC] THEN
    REWRITE_TAC[REAL_ENTIRE; REAL_SUB_0; REAL_OF_NUM_EQ; REAL_OF_NUM_ADD;
                REAL_OF_NUM_MUL; MULT_EQ_0; ADD_EQ_0] THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `a' = a:num` SUBST_ALL_TAC THENL
   [UNDISCH_TAC `a' * d = a * d:num` THEN ASM_REWRITE_TAC[EQ_MULT_RCANCEL];
    ALL_TAC] THEN
  SUBGOAL_THEN `b':num = b` (fun th -> REWRITE_TAC[th]) THEN
  UNDISCH_TAC `integer((&a * &b' - &a * &b) / (&a * &d))` THEN
  SUBGOAL_THEN `(&a * &b' - &a * &b) / (&a * &d) = (&b' - &b) / &d`
  SUBST1_TAC THENL
   [UNDISCH_TAC `~(a = 0)` THEN UNDISCH_TAC `~(d = 0)` THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_EQ] THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  DISCH_TAC THEN REWRITE_TAC[GSYM REAL_OF_NUM_EQ] THEN
  ONCE_REWRITE_TAC[GSYM REAL_SUB_0] THEN
  SUBGOAL_THEN `&0 < (&d:real)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_OF_NUM_LT; LT_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN `(&b' - &b) / &d = &0` MP_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH
     `(~(x = &0) ==> &1 <= abs x) /\ abs x < &1 ==> (x:real) = &0`) THEN
    CONJ_TAC THENL
     [DISCH_TAC THEN MATCH_MP_TAC REAL_ABS_INTEGER_LEMMA THEN
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[REAL_ABS_DIV; REAL_LT_LDIV_EQ;
                   REAL_ARITH `&0 < x ==> abs x = (x:real)`] THEN
      MP_TAC(SPEC `b:num` REAL_POS) THEN MP_TAC(SPEC `b':num` REAL_POS) THEN
      UNDISCH_TAC `b < d:num` THEN UNDISCH_TAC `b' < d:num` THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_LT] THEN REAL_ARITH_TAC];
    ASM_SIMP_TAC[REAL_DIV_EQ_0; REAL_LT_IMP_NZ]]);;

(* ------------------------------------------------------------------------- *)
(* Finitely many holomorphic functions on a connected open set, none         *)
(* identically zero, are all nonzero on some ball (analytic continuation and *)
(* continuity); so on some ball the values j(M z), M in hnf_prim n, are      *)
(* pairwise distinct.                                                        *)
(* ------------------------------------------------------------------------- *)

let HOLOMORPHIC_NONZERO_BALL = prove
 (`!U. open U /\ connected U /\ ~(U = {})
       ==> !S:A->bool.
             FINITE S
             ==> !f. (!x. x IN S
                          ==> f x holomorphic_on U /\
                              ?z. z IN U /\ ~(f x z = Cx(&0)))
                     ==> ?z r. &0 < r /\ ball(z,r) SUBSET U /\
                               !w x. w IN ball(z,r) /\ x IN S
                                     ==> ~(f x w = Cx(&0))`,
  GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  CONJ_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN
    UNDISCH_TAC `~(U:complex->bool = {})` THEN
    REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
    DISCH_THEN(X_CHOOSE_TAC `z:complex`) THEN
    UNDISCH_TAC `open(U:complex->bool)` THEN
      REWRITE_TAC[OPEN_CONTAINS_BALL] THEN
    DISCH_THEN(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `r:real` STRIP_ASSUME_TAC) THEN
    MAP_EVERY EXISTS_TAC [`z:complex`; `r:real`] THEN
    ASM_REWRITE_TAC[NOT_IN_EMPTY];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:A`; `S:A->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
  X_GEN_TAC `f:A->complex->complex` THEN REWRITE_TAC[FORALL_IN_INSERT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `z1:complex` STRIP_ASSUME_TAC)) ASSUME_TAC) THEN
  REMOVE_THEN "ih" (MP_TAC o SPEC `f:A->complex->complex`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `z0:complex` (X_CHOOSE_THEN `r0:real`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `(z0:complex) IN U` ASSUME_TAC THENL
   [UNDISCH_TAC `ball(z0:complex,r0) SUBSET U` THEN REWRITE_TAC[SUBSET] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[CENTRE_IN_BALL];
    ALL_TAC] THEN
  SUBGOAL_THEN `?w. w IN ball(z0:complex,r0) /\ ~(f (a:A) w = Cx(&0))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[TAUT `p /\ ~q <=> ~(p ==> q)`; GSYM NOT_FORALL_THM] THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`f (a:A):complex->complex`; `U:complex->bool`;
                   `ball(z0:complex,r0)`; `z0:complex`]
      ANALYTIC_CONTINUATION) THEN
    ASM_SIMP_TAC[LIMPT_BALL; CENTRE_IN_CBALL; REAL_LT_IMP_LE] THEN
    DISCH_THEN(MP_TAC o SPEC `z1:complex`) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(w:complex) IN U` ASSUME_TAC THENL
   [UNDISCH_TAC `ball(z0:complex,r0) SUBSET U` THEN REWRITE_TAC[SUBSET] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f (a:A):complex->complex`; `w:complex`; `U:complex->bool`;
                 `Cx(&0)`] CONTINUOUS_ON_OPEN_AVOID) THEN
  ASM_SIMP_TAC[HOLOMORPHIC_ON_IMP_CONTINUOUS_ON] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:real` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`w:complex`; `min e (r0 - dist(z0:complex,w))`] THEN
  UNDISCH_TAC `(w:complex) IN ball(z0,r0)` THEN REWRITE_TAC[IN_BALL] THEN
  DISCH_TAC THEN REPEAT CONJ_TAC THENL
   [ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC SUBSET_TRANS THEN EXISTS_TAC `ball(z0:complex,r0)` THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[SUBSET; IN_BALL] THEN
    UNDISCH_TAC `dist(z0:complex,w) < r0` THEN CONV_TAC NORM_ARITH;
    MAP_EVERY X_GEN_TAC [`v:complex`; `x:A`] THEN
    REWRITE_TAC[IN_INSERT; IN_BALL; REAL_LT_MIN] THEN STRIP_TAC THENL
     [ASM_SIMP_TAC[];
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[IN_BALL] THEN
      UNDISCH_TAC `dist(z0:complex,w) < r0` THEN
      UNDISCH_TAC `dist(w:complex,v) < r0 - dist(z0,w)` THEN
      CONV_TAC NORM_ARITH]]);;

let JINV_HNF_PRIM_GENERIC = prove
 (`!n. ~(n = 0)
       ==> ?z r. &0 < r /\ ball(z,r) SUBSET upper_halfplane /\
                 !w M M'. w IN ball(z,r) /\ M IN hnf_prim n /\
                          M' IN hnf_prim n /\ ~(M = M')
                          ==>
                          ~(klein_j(fractional_linear M w) =
                            klein_j(fractional_linear M' w))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `upper_halfplane`
   (INST_TYPE [`:mat2#mat2`,`:A`] HOLOMORPHIC_NONZERO_BALL)) THEN
  REWRITE_TAC[OPEN_UPPER_HALFPLANE; CONNECTED_UPPER_HALFPLANE] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN EXISTS_TAC `ii:complex` THEN
    REWRITE_TAC[IN_UPPER_HALFPLANE; IM_II] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC
   `{p:mat2#mat2 | FST p IN hnf_prim n /\ SND p IN hnf_prim n /\
                   ~(FST p = SND p)}`) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `(hnf_prim n) CROSS (hnf_prim n)` THEN
    ASM_SIMP_TAC[FINITE_CROSS; FINITE_HNF_PRIM] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM; FORALL_PAIR_THM; IN_CROSS] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC
   `\p:mat2#mat2. \z. klein_j(fractional_linear (FST p) z) -
       klein_j(fractional_linear (SND p) z)`) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN ANTS_TAC THENL
   [X_GEN_TAC `p:mat2#mat2` THEN STRIP_TAC THEN
    SUBGOAL_THEN `FST(p:mat2#mat2) IN hecke_matrices n /\
        SND p IN hecke_matrices n`
    STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[HNF_PRIM_SUBSET; SUBSET]; ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC HOLOMORPHIC_ON_SUB THEN REWRITE_TAC[ETA_AX] THEN
      CONJ_TAC THEN MATCH_MP_TAC HOLOMORPHIC_ON_JINV_MOEBIUS THEN
      MATCH_MP_TAC HNF_DET_POS THEN EXISTS_TAC `n:num` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`n:num`; `FST(p:mat2#mat2)`; `SND(p:mat2#mat2)`]
      JINV_HNF_EQ) THEN
    ASM_REWRITE_TAC[NOT_FORALL_THM; NOT_IMP; COMPLEX_SUB_0];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:complex` (X_CHOOSE_THEN `r:real`
    STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`z:complex`; `r:real`] THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`w:complex`; `M:mat2`; `M':mat2`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`w:complex`; `(M:mat2,M':mat2)`]) THEN
  ASM_REWRITE_TAC[COMPLEX_SUB_0; FST; SND]);;

(* ------------------------------------------------------------------------- *)
(* A relation between j(z) and j(n z) passes to j(z) and j(M z) for every M  *)
(* in hnf_prim n (M = hnfrep(diag(n,1) g), g in SL2(Z)). A polynomial of     *)
(* degree m vanishing at more than m distinct points has zero coefficients.  *)
(* ------------------------------------------------------------------------- *)

let JINV_HNF_PRIM_RELATION = prove
 (`!n (P:complex->complex->complex) M z.
        ~(n = 0) /\
        (!z. z IN upper_halfplane
         ==> P (klein_j z) (klein_j(Cx(&n) * z)) = Cx(&0))
            /\
        M IN hnf_prim n /\ z IN upper_halfplane
        ==> P (klein_j z) (klein_j(fractional_linear M z)) = Cx(&0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`n:num`; `M:mat2`] DIAG_HNFREP_SURJ) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:mat2` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL
         [`n:num`; `ring_matrix_mul integer_ring
          (ring_mat2 (&n) (&0) (&0) (&1):mat2) (g:mat2)`] HNFREP) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[INTEGER_MATRIX_DET_MUL; INTEGER_MATRIX_DET_MAT2] THEN
    UNDISCH_TAC `(g:mat2) IN group_carrier modular_group` THEN
    SIMP_TAC[MODULAR_GROUP_CARRIER; IN_ELIM_THM] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `h:mat2` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN
   `&0 < ring_matrix_det integer_ring (g:mat2) /\
       &0 < ring_matrix_det integer_ring (M:mat2) /\
           ~(ring_matrix_det integer_ring (h:mat2) = &0) /\
    ~(ring_matrix_det integer_ring (ring_mat2 (&n) (&0) (&0) (&1):mat2) = &0)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[SL2Z_DET_POS] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC HNF_DET_POS THEN EXISTS_TAC `n:num` THEN
      ASM_MESON_TAC[HNF_PRIM_SUBSET; SUBSET];
      UNDISCH_TAC `(h:mat2) IN group_carrier modular_group` THEN
      SIMP_TAC[MODULAR_GROUP_CARRIER; IN_ELIM_THM] THEN
      INT_ARITH_TAC;
      REWRITE_TAC[INTEGER_MATRIX_DET_MAT2] THEN UNDISCH_TAC `~(n = 0)` THEN
      REWRITE_TAC[GSYM INT_OF_NUM_EQ] THEN INT_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `(fractional_linear g z) IN upper_halfplane /\
      (fractional_linear M z) IN upper_halfplane`
  STRIP_ASSUME_TAC THENL
  [ASM_SIMP_TAC[FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `fractional_linear g z`) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(MESON[]
   `x = x' /\ y = y' ==> (P:complex->complex->complex) x y = c
                         ==> P x' y' = c`) THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[KLEIN_J_FRACTIONAL_LINEAR]; ALL_TAC] THEN
  SUBGOAL_THEN `Cx(&n) * fractional_linear g z =
      fractional_linear h (fractional_linear M z)`
  SUBST1_TAC THENL
   [TRANS_TAC EQ_TRANS
     `fractional_linear
         (ring_matrix_mul integer_ring (ring_mat2 (&n) (&0) (&0) (&1):mat2) g)
             z`
         THEN
    CONJ_TAC THENL
     [TRANS_TAC EQ_TRANS
       `fractional_linear (ring_mat2 (&n) (&0) (&0) (&1):mat2)
           (fractional_linear g z)` THEN
      CONJ_TAC THENL
       [REWRITE_TAC[MOEBIUS_HNF] THEN CONV_TAC COMPLEX_FIELD;
        CONV_TAC SYM_CONV THEN MATCH_MP_TAC FRACTIONAL_LINEAR_MUL_POS THEN
        ASM_REWRITE_TAC[]];
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC FRACTIONAL_LINEAR_MUL_POS THEN
      ASM_REWRITE_TAC[]];
    MATCH_MP_TAC KLEIN_J_FRACTIONAL_LINEAR THEN ASM_REWRITE_TAC[]]);;

let COMPLEX_POLYFUN_ROOTS_INJ_EQ_0 = prove
 (`!m c (s:A->bool) f.
        FINITE s /\ m < CARD s /\
        (!x y. x IN s /\ y IN s /\ f x = f y ==> x = y) /\
        (!x. x IN s ==> vsum(0..m) (\i. c i * f x pow i) = Cx(&0))
        ==> !i. i <= m ==> c i = Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `!i. i IN 0..m ==> (c:num->complex) i = Cx(&0)` THENL
   [FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[IN_NUMSEG; LE_0]) THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`m:num`; `c:num->complex`] COMPLEX_POLYFUN_ROOTBOUND) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`IMAGE (f:A->complex) s`;
                 `{z | vsum(0..m) (\i. c i * z pow i) = Cx(&0)}`]
    CARD_SUBSET) THEN
  ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
  MP_TAC(ISPECL [`f:A->complex`; `s:A->bool`] CARD_IMAGE_INJ) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN ASM_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Phi_n is the minimal relation of j(n z) over C[j]: a relation of degree   *)
(* m < psi(n) in j(n z) has all coefficients zero (on the ball the psi(n)    *)
(* values j(M z) are roots, then analytic continuation and                   *)
(* JINV_POLY_UNIQUE), so [C(j, j(n z)) : C(j)] = psi(n).                     *)
(* ------------------------------------------------------------------------- *)

let MODULAR_POLYNOMIAL_MINIMAL = prove
 (`!n m L (c:num->num->complex).
        ~(n = 0) /\ m < dedekind_psi n /\
        (!z. z IN upper_halfplane
             ==> vsum (0..m)
                  (\k. vsum (0..L) (\i. c k i * klein_j z pow i) *
                       klein_j(Cx(&n) * z) pow k) = Cx(&0))
        ==> !k i. k <= m /\ i <= L ==> c k i = Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!M z. M IN hnf_prim n /\ z IN upper_halfplane
          ==> vsum (0..m) (\k. vsum (0..L) (\i. c k i * klein_j z pow i) *
                               klein_j(fractional_linear M z) pow k) = Cx(&0)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`n:num`;
      `\x y. vsum (0..m) (\k. vsum (0..L)
               (\i. (c:num->num->complex) k i * x pow i) * y pow k)`;
      `M:mat2`; `z:complex`] JINV_HNF_PRIM_RELATION) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPEC `n:num` JINV_HNF_PRIM_GENERIC) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `z0:complex` (X_CHOOSE_THEN `r:real`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `!k z. k <= (m:num) /\ z IN ball(z0,r)
          ==> vsum (0..L) (\i. (c:num->num->complex) k i * klein_j z pow i) =
              Cx(&0)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `(z:complex) IN upper_halfplane` ASSUME_TAC THENL
     [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`m:num`; `\k. vsum (0..L) (\i. (c:num->num->complex) k i *
       klein_j z pow i)`;
      `hnf_prim n`; `\M. klein_j(fractional_linear M z)`]
        COMPLEX_POLYFUN_ROOTS_INJ_EQ_0) THEN
    ASM_SIMP_TAC[FINITE_HNF_PRIM; CARD_HNF_PRIM_DEDEKIND_PSI] THEN
    ANTS_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MATCH_MP_TAC o SPEC `k:num`) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `k:num` THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\z. vsum (0..L) (\i. (c:num->num->complex) k i * klein_j z pow i))
    holomorphic_on upper_halfplane`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
           [`\i z. (c:num->num->complex) k i *
            klein_j z pow i`; `upper_halfplane`;
                   `0..L`] HOLOMORPHIC_ON_VSUM) THEN
    REWRITE_TAC[FINITE_NUMSEG] THEN DISCH_THEN MATCH_MP_TAC THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN
    REWRITE_TAC[HOLOMORPHIC_ON_CONST] THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_POW THEN
    REWRITE_TAC[ETA_AX; HOLOMORPHIC_ON_KLEIN_J];
    ALL_TAC] THEN
  SUBGOAL_THEN `(z0:complex) IN upper_halfplane` ASSUME_TAC THENL
   [UNDISCH_TAC `ball(z0:complex,r) SUBSET upper_halfplane` THEN
    REWRITE_TAC[SUBSET] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[CENTRE_IN_BALL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN upper_halfplane
        ==> vsum (0..L) (\i. (c:num->num->complex) k i * klein_j z pow i) =
            Cx(&0)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`\z. vsum (0..L) (\i. (c:num->num->complex) k i * klein_j z pow i)`;
      `upper_halfplane`; `ball(z0:complex,r)`; `z0:complex`]
      ANALYTIC_CONTINUATION) THEN
    REWRITE_TAC[OPEN_UPPER_HALFPLANE; CONNECTED_UPPER_HALFPLANE] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[LIMPT_BALL; CENTRE_IN_CBALL; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`L:num`; `(c:num->num->complex) k`; `\i:num. Cx(&0)`]
    JINV_POLY_UNIQUE) THEN
  REWRITE_TAC[COMPLEX_MUL_LZERO] THEN
  REWRITE_TAC[GSYM COMPLEX_VEC_0; VSUM_0] THEN REWRITE_TAC[COMPLEX_VEC_0] THEN
  ASM_SIMP_TAC[]);;

let JINV_MUL_DEGREE = prove
 (`!n. ~(n = 0)
       ==> (!i. modular_polynomial n (dedekind_psi n) i =
                if i = 0 then Cx(&1) else Cx(&0)) /\
           (!z. z IN upper_halfplane
                ==> vsum (0..dedekind_psi n)
                     (\k. vsum (0..n * dedekind_psi n)
                            (\i. modular_polynomial n k i * klein_j z pow i) *
                          klein_j(Cx(&n) * z) pow k) = Cx(&0)) /\
           (!m L c.
                m < dedekind_psi n /\
                (!z. z IN upper_halfplane
                     ==> vsum (0..m)
                          (\k. vsum (0..L) (\i. c k i * klein_j z pow i) *
                               klein_j(Cx(&n) * z) pow k) = Cx(&0))
                ==> !k i. k <= m /\ i <= L ==> c k i = Cx(&0))`,
  GEN_TAC THEN DISCH_TAC THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[MODULAR_POLYNOMIAL_DEGREE];
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`n:num`; `z:complex`] MODULAR_POLYNOMIAL_ROOT) THEN
    ASM_SIMP_TAC[CARD_HNF_PRIM_DEDEKIND_PSI];
    REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC
      MODULAR_POLYNOMIAL_MINIMAL THEN
    EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[]]);;
the_interface := mf_modpolymin_saved_interface;;
