(* ========================================================================= *)
(* The modular polynomial. For n /= 0 the primitive Hermite normal forms M = *)
(* [a b; 0 d] (a d = n, 0 <= b < d, gcd(a, b, d) = 1) represent the cosets   *)
(* of Gamma0(n), and                                                         *)
(*   Phi_n(x, j(z)) = prod_(M in hnf_prim n) (x - j(M z)).                   *)
(*                                                                           *)
(*   hnf_prim n, mat2_primitive: right multiplication by SL2(Z) permutes     *)
(*   hnf_prim n (HACT_PERMUTES_PRIM); for p prime there are p + 1 of them    *)
(*   (CARD_HNF_PRIM_PRIME).                                                  *)
(*                                                                           *)
(*   MODULAR_POLYNOMIAL_GEN: for any finite S of hecke_matrices n            *)
(*   permuted by SL2(Z),                                                     *)
(*   prod_(M in S) (x - j(M z)) = sum_k (sum_i c_(k,i) j(z)^i) x^k           *)
(*   on the upper half-plane,                                                *)
(*   monic of degree |S| in x and of degree at most n |S| in j.              *)
(*                                                                           *)
(*   modular_polynomial n: the coefficient array for S = hnf_prim n, which   *)
(*   the product determines (MODULAR_POLYNOMIAL_EQ, JINV_POLY2_UNIQUE);      *)
(*   MODULAR_POLYNOMIAL: monic, and the product formula;                     *)
(*   MODULAR_POLYNOMIAL_ROOT: x = j(n z) is a root.                          *)
(*                                                                           *)
(* Proofs. Primitivity (every common divisor of the entries divides 1) is    *)
(* unchanged by multiplication by SL2(Z) (MAT2_PRIMITIVE_MUL_SL2Z), so       *)
(* hact n A maps hnf_prim n into itself injectively (HACT_PRIM, HACT_INJ).   *)
(* The product expands as a polynomial in x whose coefficients a_k are       *)
(* holomorphic on the upper half-plane                                       *)
(* with q^(n |S|) a_k bounded at infinity                                    *)
(* (CPRODUCT_SUB_EXPANSION, by induction over S, with                        *)
(* VSUM_MUL_LINEAR_FACTOR), since q^n j(M z) is bounded                      *)
(* (BOUNDED_AT_INFINITY_JINV_HNF: |q(z)|^n <= |q(M z)| and q j is bounded).  *)
(* For A in SL2(Z), j(M A z) = j(hact n A M z) (JINV_MOEBIUS_HACT), so the   *)
(* product, and hence every a_k (COMPLEX_POLYFUN_EQ_0), is invariant, and    *)
(* LEVEL_ONE_MODULAR_FUNCTION_POLY_J makes each a_k a polynomial in j. The   *)
(* root comes from diag(n, 1) in hnf_prim n (HNF_PRIM_DIAG).                 *)
(* ========================================================================= *)

needs "FLT/mf_jpoly.ml";;
let mf_modpoly_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* Primitive integer matrices: every common divisor of the entries divides   *)
(* 1. Multiplication by SL2(Z) on either side keeps primitivity.             *)
(* ------------------------------------------------------------------------- *)

let mat2_primitive = new_definition
 `mat2_primitive (A:mat2) <=>
    !e:int. e divides A$1$1 /\ e divides A$1$2 /\
            e divides A$2$1 /\ e divides A$2$2
            ==> e divides &1`;;

let MAT2_DIVIDES_MUL_LEFT = prove
 (`!e:int (A:mat2) (B:mat2).
        e divides A$1$1 /\ e divides A$1$2 /\
        e divides A$2$1 /\ e divides A$2$2
        ==> e divides (ring_matrix_mul integer_ring A B)$1$1 /\
            e divides (ring_matrix_mul integer_ring A B)$1$2 /\
            e divides (ring_matrix_mul integer_ring A B)$2$1 /\
            e divides (ring_matrix_mul integer_ring A B)$2$2`,
  GEN_TAC THEN REWRITE_TAC[FORALL_MAT2] THEN
  REWRITE_TAC[INTEGER_MATRIX_MUL_MAT2; RING_MAT2_COMPONENT] THEN
  CONV_TAC INTEGER_RULE);;

let MAT2_DIVIDES_MUL_RIGHT = prove
 (`!e:int (A:mat2) (B:mat2).
        e divides B$1$1 /\ e divides B$1$2 /\
        e divides B$2$1 /\ e divides B$2$2
        ==> e divides (ring_matrix_mul integer_ring A B)$1$1 /\
            e divides (ring_matrix_mul integer_ring A B)$1$2 /\
            e divides (ring_matrix_mul integer_ring A B)$2$1 /\
            e divides (ring_matrix_mul integer_ring A B)$2$2`,
  GEN_TAC THEN REWRITE_TAC[FORALL_MAT2] THEN
  REWRITE_TAC[INTEGER_MATRIX_MUL_MAT2; RING_MAT2_COMPONENT] THEN
  CONV_TAC INTEGER_RULE);;

let MAT2_PRIMITIVE_MUL_SL2Z = prove
 (`!A M B. A IN group_carrier modular_group /\ B IN group_carrier modular_group
           ==>
           (mat2_primitive
            (ring_matrix_mul integer_ring A (ring_matrix_mul integer_ring M B))
                <=>
                mat2_primitive M)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[mat2_primitive] THEN EQ_TAC THEN
  DISCH_TAC THEN X_GEN_TAC `e:int` THEN STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THENL
   [MATCH_MP_TAC MAT2_DIVIDES_MUL_RIGHT THEN
    MATCH_MP_TAC MAT2_DIVIDES_MUL_LEFT THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `M =
       ring_matrix_mul integer_ring (mat2_adj A)
           (ring_matrix_mul integer_ring
            (ring_matrix_mul integer_ring A (ring_matrix_mul integer_ring M B))
                                         (mat2_adj B))`
  SUBST1_TAC THENL
   [SUBGOAL_THEN `ring_matrix_det integer_ring (A:mat2) = &1 /\
    ring_matrix_det integer_ring (B:mat2) = &1` STRIP_ASSUME_TAC THENL
     [RULE_ASSUM_TAC(REWRITE_RULE[MODULAR_GROUP_CARRIER; IN_ELIM_THM]) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[INTEGER_MATRIX_MUL_ASSOC; MAT2_MUL_ADJ_LEFT;
                 INTEGER_MATRIX_MUL_LID] THEN
    ASM_SIMP_TAC[GSYM INTEGER_MATRIX_MUL_ASSOC; MAT2_MUL_ADJ_RIGHT;
                 INTEGER_MATRIX_MUL_RID];
    MATCH_MP_TAC MAT2_DIVIDES_MUL_RIGHT THEN
    MATCH_MP_TAC MAT2_DIVIDES_MUL_LEFT THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The primitive Hermite normal forms of determinant n, permuted by SL2(Z).  *)
(* ------------------------------------------------------------------------- *)

let hnf_prim = new_definition
 `hnf_prim n = {M | M IN hecke_matrices n /\ mat2_primitive M}`;;

let HNF_PRIM_SUBSET = prove
 (`!n. hnf_prim n SUBSET hecke_matrices n`,
  SIMP_TAC[hnf_prim; SUBSET; IN_ELIM_THM]);;

let FINITE_HNF_PRIM = prove
 (`!n. ~(n = 0) ==> FINITE(hnf_prim n)`,
  MESON_TAC[FINITE_SUBSET; FINITE_HECKE_MATRICES; HNF_PRIM_SUBSET]);;

let HACT_PRIM = prove
 (`!n A M. ~(n = 0) /\ A IN group_carrier modular_group /\ M IN hnf_prim n
           ==> hact n A M IN hnf_prim n`,
  REWRITE_TAC[hnf_prim; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`n:num`; `A:mat2`; `M:mat2`] HACT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `h:mat2` STRIP_ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `hact n A M =
      ring_matrix_mul integer_ring (mat2_adj h)
          (ring_matrix_mul integer_ring M A)`
  SUBST1_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(h:mat2) IN group_carrier modular_group` THEN
    SIMP_TAC[MODULAR_GROUP_CARRIER; IN_ELIM_THM; INTEGER_MATRIX_MUL_ASSOC;
             MAT2_MUL_ADJ_LEFT;
             INTEGER_MATRIX_MUL_LID];
    ASM_SIMP_TAC[MAT2_PRIMITIVE_MUL_SL2Z; MAT2_ADJ_IN_SL2Z]]);;

let HACT_PERMUTES_PRIM = prove
 (`!n A. ~(n = 0) /\ A IN group_carrier modular_group
         ==> IMAGE (hact n A) (hnf_prim n) = hnf_prim n`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CARD_SUBSET_EQ THEN
  ASM_SIMP_TAC[FINITE_HNF_PRIM] THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_MESON_TAC[HACT_PRIM];
    MATCH_MP_TAC CARD_IMAGE_INJ THEN ASM_SIMP_TAC[FINITE_HNF_PRIM] THEN
    ASM_MESON_TAC[HACT_INJ; HNF_PRIM_SUBSET; SUBSET]]);;

let HNF_PRIM_DIAG = prove
 (`!n. ~(n = 0) ==> ring_mat2 (&n) (&0) (&0) (&1) IN hnf_prim n`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[hnf_prim; IN_ELIM_THM; IN_HECKE_MATRICES] THEN
  CONJ_TAC THENL
   [MAP_EVERY EXISTS_TAC [`n:num`; `0`; `1`] THEN
    REWRITE_TAC[MULT_CLAUSES] THEN ARITH_TAC;
    REWRITE_TAC[mat2_primitive; RING_MAT2_COMPONENT] THEN
    MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* For p prime every HNF of determinant p is primitive (HNF_PRIME of         *)
(* mf_petersson.ml lists them), and there are p + 1.                         *)
(* ------------------------------------------------------------------------- *)

let HNF_PRIM_PRIME = prove
 (`!p. prime p ==> hnf_prim p = hecke_matrices p`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[EXTENSION; hnf_prim; IN_ELIM_THM] THEN X_GEN_TAC `M:mat2` THEN
  ASM_CASES_TAC `(M:mat2) IN hecke_matrices p` THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `(M:mat2) IN hecke_matrices p` THEN ASM_SIMP_TAC[HNF_PRIME] THEN
  REWRITE_TAC[IN_INSERT; IN_UPMATS] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[mat2_primitive; RING_MAT2_COMPONENT] THEN
  MESON_TAC[]);;

let CARD_HNF_PRIM_PRIME = prove
 (`!p. prime p ==> CARD(hnf_prim p) = p + 1`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[HNF_PRIM_PRIME; HNF_PRIME; upmats] THEN
  SUBGOAL_THEN `~(p = 1)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_1]; ALL_TAC] THEN
  SIMP_TAC[CARD_CLAUSES; FINITE_IMAGE; FINITE_NUMSEG_LT] THEN
  REWRITE_TAC[IN_IMAGE; IN_ELIM_THM; MAT2_EQ; INT_OF_NUM_EQ] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`\b. (ring_mat2 (&1) (&b) (&0) (&p):mat2)`; `{b:num | b < p}`]
    CARD_IMAGE_INJ) THEN
  REWRITE_TAC[FINITE_NUMSEG_LT; MAT2_EQ; INT_OF_NUM_EQ; CARD_NUMSEG_LT] THEN
  ANTS_TAC THENL [MESON_TAC[]; SIMP_TAC[ADD1]]);;

(* ------------------------------------------------------------------------- *)
(* Expanding prod_(s in S) (x - w_s(z)) as a polynomial in x whose           *)
(* coefficients are holomorphic on the upper half-plane                      *)
(* with a pole of bounded order at the                                       *)
(* cusp, when the w_s are.                                                   *)
(* ------------------------------------------------------------------------- *)

let VSUM_MUL_LINEAR_FACTOR = prove
 (`!n (a:num->complex) w x.
        a(SUC n) = Cx(&0)
        ==> (x - w) * vsum (0..n) (\k. a k * x pow k) =
            vsum (0..SUC n)
             (\k. ((if k = 0 then Cx(&0) else a(k - 1)) - w * a k) *
                  x pow k)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!m. vsum (0..m) (\k. (if k = 0 then Cx(&0) else a(k - 1)) * x pow k) +
        a m * x pow (SUC m) =
        x * vsum (0..m) (\k. a k * x pow k)`
  ASSUME_TAC THENL
   [INDUCT_TAC THEN
    REWRITE_TAC[NUMSEG_SING; VSUM_SING; VSUM_CLAUSES_NUMSEG; LE_0] THENL
     [REWRITE_TAC[complex_pow] THEN CONV_TAC COMPLEX_RING;
      REWRITE_TAC[NOT_SUC; SUC_SUB1] THEN
      FIRST_X_ASSUM(MP_TAC o SYM) THEN REWRITE_TAC[complex_pow] THEN
      CONV_TAC COMPLEX_RING];
    ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_SUB_RDISTRIB] THEN
  SIMP_TAC[VSUM_SUB; FINITE_NUMSEG] THEN
  GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [VSUM_CLAUSES_NUMSEG] THEN
  GEN_REWRITE_TAC (RAND_CONV o LAND_CONV) [VSUM_CLAUSES_NUMSEG] THEN
  REWRITE_TAC[LE_0; NOT_SUC; SUC_SUB1] THEN
  FIRST_X_ASSUM(fun th -> REWRITE_TAC[GSYM th]) THEN
  ASM_REWRITE_TAC[COMPLEX_MUL_RZERO; COMPLEX_MUL_LZERO; COMPLEX_ADD_RID] THEN
  SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; FINITE_NUMSEG; COMPLEX_MUL_ASSOC]);;

let CPRODUCT_SUB_EXPANSION = prove
 (`!m (w:A->complex->complex) S.
        FINITE S /\
        (!s. s IN S
             ==> w s holomorphic_on upper_halfplane /\
                 bounded_at_infinity (\z. nome (&1) z pow m * w s z))
        ==> ?a. a (CARD S) = (\z. Cx(&1)) /\
                (!k. CARD S < k ==> a k = (\z. Cx(&0))) /\
                (!k. a k holomorphic_on upper_halfplane /\
                     bounded_at_infinity
                       (\z. nome (&1) z pow (m * CARD S) * a k z)) /\
                (!x z. cproduct S (\s. x - w s z) =
                       vsum (0..CARD S) (\k. a k z * x pow k))`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [DISCH_TAC THEN
    EXISTS_TAC `\k:num z:complex. if k = 0 then Cx(&1) else Cx(&0)` THEN
    REWRITE_TAC[CARD_CLAUSES; CPRODUCT_CLAUSES; MULT_CLAUSES] THEN
    REWRITE_TAC[complex_pow; COMPLEX_MUL_LID; HOLOMORPHIC_ON_CONST;
                BOUNDED_AT_INFINITY_CONST; NUMSEG_SING; VSUM_SING] THEN
    REWRITE_TAC[COMPLEX_MUL_RID] THEN
    SIMP_TAC[ARITH_RULE `0 < k ==> ~(k = 0)`];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`t:A`; `S:A->bool`] THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
  DISCH_THEN(fun ih -> DISCH_THEN(fun th ->
    MP_TAC(MATCH_MP ih (CONJUNCT2 th)) THEN
    STRIP_ASSUME_TAC(CONJUNCT1 th))) THEN
  ASM_SIMP_TAC[CARD_CLAUSES] THEN
  ABBREV_TAC `n = CARD(S:A->bool)` THEN
  DISCH_THEN(X_CHOOSE_THEN `a:num->complex->complex` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(a:num->complex->complex) (SUC n) = (\z. Cx(&0))`
  ASSUME_TAC THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN ARITH_TAC; ALL_TAC] THEN
  EXISTS_TAC
   `\k z. (if k = 0 then Cx(&0) else (a:num->complex->complex) (k - 1) z) -
          w (t:A) z * a k z` THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[NOT_SUC; SUC_SUB1] THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[COMPLEX_MUL_RZERO; COMPLEX_SUB_RZERO];
    X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `~(k = 0) /\ n < k - 1 /\ n < k` STRIP_ASSUME_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[COMPLEX_MUL_RZERO; COMPLEX_SUB_REFL];
    X_GEN_TAC `k:num` THEN
    SUBGOAL_THEN
     `(\z. if k = 0 then Cx(&0) else (a:num->complex->complex) (k - 1) z)
      holomorphic_on upper_halfplane /\
      bounded_at_infinity
       (\z. nome (&1) z pow (m * n) *
            (if k = 0 then Cx(&0) else a (k - 1) z))`
    STRIP_ASSUME_TAC THENL
     [ASM_CASES_TAC `k = 0` THEN
      ASM_REWRITE_TAC[COMPLEX_MUL_RZERO; HOLOMORPHIC_ON_CONST;
                      BOUNDED_AT_INFINITY_CONST; ETA_AX];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC HOLOMORPHIC_ON_SUB THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN ASM_REWRITE_TAC[ETA_AX];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(\z. nome (&1) z pow (m * SUC n) *
           ((if k = 0 then Cx(&0) else (a:num->complex->complex) (k - 1) z) -
            w (t:A) z * a k z)) =
      (\z. nome (&1) z pow m *
           (nome (&1) z pow (m * n) *
            (if k = 0 then Cx(&0) else a (k - 1) z)) -
           (nome (&1) z pow m * w t z) * (nome (&1) z pow (m * n) * a k z))`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; MULT_SUC; COMPLEX_POW_ADD] THEN
      X_GEN_TAC `z:complex` THEN
      SPEC_TAC(`if k = 0 then Cx(&0) else (a:num->complex->complex) (k - 1) z`,
               `u:complex`) THEN
      SPEC_TAC(`nome (&1) z pow m`,`p:complex`) THEN
      SPEC_TAC(`nome (&1) z pow (m * n)`,`r:complex`) THEN
      CONV_TAC COMPLEX_RING;
      ALL_TAC] THEN
    MATCH_MP_TAC BOUNDED_AT_INFINITY_SUB THEN CONJ_TAC THEN
    MATCH_MP_TAC BOUNDED_AT_INFINITY_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC BOUNDED_AT_INFINITY_POW THEN
    REWRITE_TAC[ETA_AX; BOUNDED_AT_INFINITY_QNOME_1];
    MAP_EVERY X_GEN_TAC [`x:complex`; `z:complex`] THEN
    ASM_SIMP_TAC[CPRODUCT_CLAUSES] THEN
    MP_TAC(ISPECL [`n:num`; `\k. (a:num->complex->complex) k z`;
                   `(w:A->complex->complex) t z`; `x:complex`]
           VSUM_MUL_LINEAR_FACTOR) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The functions j(M z) for M in hecke_matrices n: holomorphic on the        *)
(* upper half-plane, q^n j(M z) is                                           *)
(* bounded at infinity, and SL2(Z) permutes them through hact.               *)
(* ------------------------------------------------------------------------- *)

let HOLOMORPHIC_ON_JINV_MOEBIUS = prove
 (`!M. &0 < ring_matrix_det integer_ring M
  ==> (\z. klein_j(fractional_linear M z)) holomorphic_on upper_halfplane`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\z. klein_j(fractional_linear M z)) =
      klein_j o (\z. fractional_linear M z)`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC HOLOMORPHIC_ON_COMPOSE THEN
  ASM_SIMP_TAC[HOLOMORPHIC_ON_MOEBIUS] THEN
  MATCH_MP_TAC HOLOMORPHIC_ON_SUBSET THEN EXISTS_TAC `upper_halfplane` THEN
  REWRITE_TAC[HOLOMORPHIC_ON_KLEIN_J; SUBSET; FORALL_IN_IMAGE] THEN
  ASM_SIMP_TAC[FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE]);;

let BOUNDED_AT_INFINITY_QNOME_HNF_RATIO = prove
 (`!n a b d. a * d = n /\ b < d
             ==> bounded_at_infinity
                  (\z. nome (&1) z pow n /
                       nome (&1) ((Cx(&a) * z + Cx(&b)) / Cx(&d)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[BOUNDED_AT_INFINITY_ALT] THEN
  MAP_EVERY EXISTS_TAC [`&1:real`; `&0:real`] THEN X_GEN_TAC `z:complex` THEN
  DISCH_TAC THEN
  REWRITE_TAC[COMPLEX_NORM_DIV; COMPLEX_NORM_POW; NORM_NOME; REAL_DIV_1;
              IM_HNF_MOEBIUS; GSYM REAL_EXP_N; GSYM REAL_EXP_SUB] THEN
  ONCE_REWRITE_TAC[GSYM REAL_EXP_0] THEN REWRITE_TAC[REAL_EXP_MONO_LE] THEN
  SUBGOAL_THEN `(&a * Im z) / &d <= &n * Im z` ASSUME_TAC THENL
   [SUBGOAL_THEN `1 <= d /\ a <= (n:num)` STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `a * d = n:num` THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      GEN_REWRITE_TAC LAND_CONV [ARITH_RULE `a:num = a * 1`] THEN
      REWRITE_TAC[LE_MULT_LCANCEL] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 < (&d:real)` ASSUME_TAC THENL
     [REWRITE_TAC[REAL_OF_NUM_LT] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&n * Im z` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[REAL_OF_NUM_LE];
      GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN
      ASM_SIMP_TAC[REAL_LE_MUL; REAL_POS; REAL_OF_NUM_LE]];
    ALL_TAC] THEN
  SUBGOAL_THEN `pi * (&a * Im z) / &d <= pi * &n * Im z` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[PI_POS_LE];
    REAL_ARITH_TAC]);;

let MOEBIUS_HNF = prove
 (`!a b d z. fractional_linear (ring_mat2 (&a) (&b) (&0) (&d)) z =
             (Cx(&a) * z + Cx(&b)) / Cx(&d)`,
  REWRITE_TAC[FRACTIONAL_LINEAR_MAT2; int_of_num_th; COMPLEX_MUL_LZERO;
              COMPLEX_ADD_LID]);;

let BOUNDED_AT_INFINITY_JINV_HNF = prove
 (`!n M. ~(n = 0) /\ M IN hecke_matrices n
         ==> bounded_at_infinity
              (\z. nome (&1) z pow n * klein_j(fractional_linear M z))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `bounded_at_infinity
     (\z. nome (&1) (fractional_linear M z) * klein_j(fractional_linear M z))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`n:num`; `0`; `M:mat2`; `\w. nome (&1) w * klein_j w`]
           BOUNDED_VANISHING_SLASH_HNF) THEN
    ASM_REWRITE_TAC[QJ_BOUNDED] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    REWRITE_TAC[MODULAR_SLASH_NUM; complex_pow; COMPLEX_INV_1;
                COMPLEX_MUL_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\z. nome (&1) z pow n * klein_j(fractional_linear M z)) =
    (\z. (nome (&1) z pow n / nome (&1) (fractional_linear M z)) *
         (nome (&1) (fractional_linear M z) * klein_j(fractional_linear M z)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `z:complex` THEN
    MP_TAC(SPECL [`&1`; `fractional_linear M z`] NOME_NZ) THEN
    SPEC_TAC(`nome (&1) z pow n`,`u:complex`) THEN
    SPEC_TAC(`nome (&1) (fractional_linear M z)`,`v:complex`) THEN
    SPEC_TAC(`klein_j(fractional_linear M z)`,`w:complex`) THEN
    CONV_TAC COMPLEX_FIELD;
    MATCH_MP_TAC BOUNDED_AT_INFINITY_MUL THEN ASM_REWRITE_TAC[]] THEN
  UNDISCH_TAC `(M:mat2) IN hecke_matrices n` THEN
  REWRITE_TAC[IN_HECKE_MATRICES] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:num` (X_CHOOSE_THEN `b:num`
    (X_CHOOSE_THEN `d:num` STRIP_ASSUME_TAC))) THEN
  ASM_REWRITE_TAC[MOEBIUS_HNF] THEN
  MATCH_MP_TAC BOUNDED_AT_INFINITY_QNOME_HNF_RATIO THEN ASM_REWRITE_TAC[]);;

let JINV_MOEBIUS_HACT = prove
 (`!n A M z. ~(n = 0) /\ A IN group_carrier modular_group /\
  M IN hecke_matrices n /\ z IN upper_halfplane
             ==> klein_j(fractional_linear M (fractional_linear A z)) =
                 klein_j(fractional_linear (hact n A M) z)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`n:num`; `A:mat2`; `M:mat2`] HACT) THEN ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`hact n A M`,`R:mat2`) THEN GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `h:mat2` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `&0 < ring_matrix_det integer_ring (A:mat2) /\
       &0 < ring_matrix_det integer_ring (M:mat2) /\
           &0 < ring_matrix_det integer_ring (h:mat2) /\
        &0 < ring_matrix_det integer_ring (R:mat2)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SL2Z_DET_POS; HNF_DET_POS]; ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_matrix_det integer_ring (M:mat2) = &0) /\
      ~(ring_matrix_det integer_ring (h:mat2) = &0)` STRIP_ASSUME_TAC
  THENL [ASM_INT_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `fractional_linear M (fractional_linear A z) =
      fractional_linear h (fractional_linear R z)`
  SUBST1_TAC THENL
   [MP_TAC(SPECL [`M:mat2`; `A:mat2`; `z:complex`] FRACTIONAL_LINEAR_MUL_POS)
    THEN
    MP_TAC(SPECL [`h:mat2`; `R:mat2`; `z:complex`] FRACTIONAL_LINEAR_MUL_POS)
    THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    MATCH_MP_TAC KLEIN_J_FRACTIONAL_LINEAR THEN
    ASM_SIMP_TAC[FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE]]);;

(* ------------------------------------------------------------------------- *)
(* Polynomials in x and j(z): the coefficient arrays are unique.             *)
(* ------------------------------------------------------------------------- *)

let VSUM_POLY_CONST_ONE = prove
 (`!m w. vsum (0..m) (\i. (if i = 0 then Cx(&1) else Cx(&0)) * w pow i) =
         Cx(&1)`,
  REPEAT GEN_TAC THEN SIMP_TAC[VSUM_CLAUSES_LEFT; LE_0] THEN
  REWRITE_TAC[complex_pow; COMPLEX_MUL_LID] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM COMPLEX_ADD_RID] THEN AP_TERM_TAC THEN
  REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN MATCH_MP_TAC VSUM_EQ_0 THEN
  REWRITE_TAC[IN_NUMSEG] THEN
  SIMP_TAC[ARITH_RULE `0 + 1 <= i ==> ~(i = 0)`; COMPLEX_MUL_LZERO;
           COMPLEX_VEC_0]);;

let JINV_POLY2_UNIQUE = prove
 (`!K D (c:num->num->complex) d.
     (!x z. z IN upper_halfplane
            ==> vsum (0..K) (\k. vsum (0..D) (\i. c k i * klein_j z pow i) *
                                 x pow k) =
                vsum (0..K) (\k. vsum (0..D) (\i. d k i * klein_j z pow i) *
                                 x pow k))
     ==> !k i. k <= K /\ i <= D ==> c k i = d k i`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!k. k <= K
        ==> !z. z IN upper_halfplane
                ==> vsum (0..D) (\i. (c:num->num->complex) k i *
                                     klein_j z pow i) =
                    vsum (0..D) (\i. d k i * klein_j z pow i)`
  ASSUME_TAC THENL
   [X_GEN_TAC `k:num` THEN DISCH_TAC THEN X_GEN_TAC `z:complex` THEN
    DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o GEN `x:complex` o
      SPECL [`x:complex`; `z:complex`]) THEN
    ASM_REWRITE_TAC[] THEN ONCE_REWRITE_TAC[GSYM COMPLEX_SUB_0] THEN
    SIMP_TAC[GSYM VSUM_SUB; FINITE_NUMSEG; GSYM COMPLEX_SUB_RDISTRIB] THEN
    REWRITE_TAC[COMPLEX_POLYFUN_EQ_0; IN_NUMSEG; LE_0] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`D:num`; `(c:num->num->complex) k`;
                   `(d:num->num->complex) k`] JINV_POLY_UNIQUE) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[]; DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* For a finite set S of HNFs of determinant n permuted by SL2(Z), the       *)
(* product of x - j(M z) over S is a polynomial in x and j(z), monic in x.   *)
(* ------------------------------------------------------------------------- *)

let MODULAR_POLYNOMIAL_GEN = prove
 (`!n S. ~(n = 0) /\ S SUBSET hecke_matrices n /\
         (!A. A IN group_carrier modular_group ==> IMAGE (hact n A) S = S)
         ==> ?c. (!i. c (CARD S) i = if i = 0 then Cx(&1) else Cx(&0)) /\
                 (!k i. CARD S < k \/ n * CARD S < i ==> c k i = Cx(&0)) /\
                 !x z. z IN upper_halfplane
                       ==> cproduct S (\M. x - klein_j(fractional_linear M z))
                           =
                           vsum (0..CARD S)
                            (\k. vsum (0..n * CARD S)
                                   (\i. c k i * klein_j z pow i) * x pow k)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!M. M IN S ==> (M:mat2) IN hecke_matrices n` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(S:mat2->bool)` ASSUME_TAC THENL
   [ASM_MESON_TAC[FINITE_SUBSET; FINITE_HECKE_MATRICES]; ALL_TAC] THEN
  MP_TAC(ISPECL
         [`n:num`; `\M z. klein_j(fractional_linear M z)`; `S:mat2->bool`]
    CPRODUCT_SUB_EXPANSION) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `M:mat2` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(M:mat2) IN hecke_matrices n /\
        &0 < ring_matrix_det integer_ring M` STRIP_ASSUME_TAC
    THENL [ASM_MESON_TAC[HNF_DET_POS]; ALL_TAC] THEN
    ASM_SIMP_TAC[HOLOMORPHIC_ON_JINV_MOEBIUS; BOUNDED_AT_INFINITY_JINV_HNF];
    ALL_TAC] THEN
  REWRITE_TAC[] THEN ABBREV_TAC `K = CARD(S:mat2->bool)` THEN
  DISCH_THEN(X_CHOOSE_THEN `a:num->complex->complex` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!k A z. k <= K /\ A IN group_carrier modular_group /\ z IN upper_halfplane
            ==> (a:num->complex->complex) k (fractional_linear A z) = a k z`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `fractional_linear A z IN upper_halfplane` ASSUME_TAC THENL
     [MATCH_MP_TAC FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE THEN
      ASM_SIMP_TAC[SL2Z_DET_POS]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!x. cproduct S
         (\M. x - klein_j(fractional_linear M (fractional_linear A z))) =
          cproduct S (\M. x - klein_j(fractional_linear M z))`
    MP_TAC THENL
     [X_GEN_TAC `x:complex` THEN
      TRANS_TAC EQ_TRANS `cproduct S
          (\M. x - klein_j(fractional_linear (hact n A M) z))`
      THEN CONJ_TAC THENL
       [MATCH_MP_TAC CPRODUCT_EQ THEN X_GEN_TAC `M:mat2` THEN DISCH_TAC THEN
        REWRITE_TAC[] THEN AP_TERM_TAC THEN MATCH_MP_TAC JINV_MOEBIUS_HACT THEN
        ASM_SIMP_TAC[];
        MP_TAC(ISPECL [`hact n A`; `\M. x - klein_j(fractional_linear M z)`;
                       `S:mat2->bool`] CPRODUCT_IMAGE) THEN
        ANTS_TAC THENL
         [REPEAT STRIP_TAC THEN MATCH_MP_TAC HACT_INJ THEN
          MAP_EVERY EXISTS_TAC [`n:num`; `A:mat2`] THEN ASM_SIMP_TAC[];
          ASM_SIMP_TAC[o_DEF]]];
      ASM_REWRITE_TAC[]] THEN
    ONCE_REWRITE_TAC[GSYM COMPLEX_SUB_0] THEN
    SIMP_TAC[GSYM VSUM_SUB; FINITE_NUMSEG; GSYM COMPLEX_SUB_RDISTRIB] THEN
    REWRITE_TAC[COMPLEX_POLYFUN_EQ_0; IN_NUMSEG; LE_0] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!k. k <= K
        ==> ?c. !z. z IN upper_halfplane
                    ==> (a:num->complex->complex) k z =
                        vsum (0..n * K) (\i. c i * klein_j z pow i)`
  (X_CHOOSE_TAC `c:num->num->complex` o
   REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THENL
   [X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    REWRITE_TAC[GSYM LEVEL_ONE_MODULAR_FUNCTION_POLY_J] THEN
    ASM_SIMP_TAC[ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i <= n * K
        ==> (c:num->num->complex) K i = if i = 0 then Cx(&1) else Cx(&0)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC JINV_POLY_UNIQUE THEN X_GEN_TAC `z:complex` THEN
    DISCH_TAC THEN REWRITE_TAC[VSUM_POLY_CONST_ONE] THEN
    FIRST_ASSUM(MP_TAC o SPEC `K:num`) THEN REWRITE_TAC[LE_REFL] THEN
    DISCH_THEN(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `\k i. if k <= K /\ i <= n * K
                    then (c:num->num->complex) k i else Cx(&0)` THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `i:num` THEN REWRITE_TAC[LE_REFL] THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN `~(i = 0)` (fun th -> REWRITE_TAC[th]) THEN ASM_ARITH_TAC;
    REPEAT GEN_TAC THEN REWRITE_TAC[GSYM NOT_LE; GSYM DE_MORGAN_THM] THEN
    SIMP_TAC[];
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC VSUM_EQ_NUMSEG THEN X_GEN_TAC `k:num` THEN STRIP_TAC THEN
    REWRITE_TAC[] THEN AP_THM_TAC THEN AP_TERM_TAC THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC VSUM_EQ_NUMSEG THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The modular polynomial: the coefficient array of                          *)
(*   prod_(M in hnf_prim n) (x - j(M z)) = Phi_n(x, j(z)).                   *)
(* ------------------------------------------------------------------------- *)

let modular_polynomial = new_definition
 `modular_polynomial n =
    @c. (!k i. CARD(hnf_prim n) < k \/ n * CARD(hnf_prim n) < i
               ==> c k i = Cx(&0)) /\
        (!x z. z IN upper_halfplane
               ==> cproduct (hnf_prim n)
                   (\M. x - klein_j(fractional_linear M z))
                   =
                   vsum (0..CARD(hnf_prim n))
                    (\k. vsum (0..n * CARD(hnf_prim n))
                           (\i. c k i * klein_j z pow i) * x pow k))`;;

let MODULAR_POLYNOMIAL_EQ = prove
 (`!n (c:num->num->complex).
        ~(n = 0) /\
        (!k i. CARD(hnf_prim n) < k \/ n * CARD(hnf_prim n) < i
               ==> c k i = Cx(&0)) /\
        (!x z. z IN upper_halfplane
               ==> cproduct (hnf_prim n)
                   (\M. x - klein_j(fractional_linear M z))
                   =
                   vsum (0..CARD(hnf_prim n))
                    (\k. vsum (0..n * CARD(hnf_prim n))
                           (\i. c k i * klein_j z pow i) * x pow k))
        ==> modular_polynomial n = c`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(!k i. CARD(hnf_prim n) < k \/ n * CARD(hnf_prim n) < i
           ==> modular_polynomial n k i = Cx(&0)) /\
    (!x z. z IN upper_halfplane
           ==> cproduct (hnf_prim n) (\M. x - klein_j(fractional_linear M z)) =
               vsum (0..CARD(hnf_prim n))
                (\k. vsum (0..n * CARD(hnf_prim n))
                       (\i. modular_polynomial n k i * klein_j z pow i) *
                     x pow k))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[modular_polynomial] THEN CONV_TAC SELECT_CONV THEN
    EXISTS_TAC `c:num->num->complex` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[FUN_EQ_THM] THEN MAP_EVERY X_GEN_TAC [`k:num`; `i:num`] THEN
  ASM_CASES_TAC `k <= CARD(hnf_prim n) /\ i <= n * CARD(hnf_prim n)` THENL
   [MP_TAC(ISPECL [`CARD(hnf_prim n)`; `n * CARD(hnf_prim n)`;
                   `modular_polynomial n`; `c:num->num->complex`]
          JINV_POLY2_UNIQUE) THEN
    ANTS_TAC THENL
     [REPEAT STRIP_TAC THEN ASM_MESON_TAC[];
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    FIRST_X_ASSUM(ASSUME_TAC o REWRITE_RULE[DE_MORGAN_THM; NOT_LE]) THEN
    ASM_SIMP_TAC[]]);;

let MODULAR_POLYNOMIAL = prove
 (`!n. ~(n = 0)
       ==> (!i. modular_polynomial n (CARD(hnf_prim n)) i =
                if i = 0 then Cx(&1) else Cx(&0)) /\
           (!k i. CARD(hnf_prim n) < k \/ n * CARD(hnf_prim n) < i
                  ==> modular_polynomial n k i = Cx(&0)) /\
           (!x z. z IN upper_halfplane
                  ==> cproduct (hnf_prim n)
                      (\M. x - klein_j(fractional_linear M z)) =
                      vsum (0..CARD(hnf_prim n))
                       (\k. vsum (0..n * CARD(hnf_prim n))
                              (\i. modular_polynomial n k i * klein_j z pow i)
                                  *
                            x pow k))`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`n:num`; `hnf_prim n`] MODULAR_POLYNOMIAL_GEN) THEN
  ASM_SIMP_TAC[HNF_PRIM_SUBSET; HACT_PERMUTES_PRIM] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num->num->complex` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `modular_polynomial n = c` SUBST1_TAC THENL
   [MATCH_MP_TAC MODULAR_POLYNOMIAL_EQ THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[]]);;

let MODULAR_POLYNOMIAL_ROOT = prove
 (`!n z. ~(n = 0) /\ z IN upper_halfplane
         ==> vsum (0..CARD(hnf_prim n))
              (\k. vsum (0..n * CARD(hnf_prim n))
                     (\i. modular_polynomial n k i * klein_j z pow i) *
                   klein_j(Cx(&n) * z) pow k) = Cx(&0)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP MODULAR_POLYNOMIAL) THEN
  DISCH_THEN(MP_TAC o SPECL [`klein_j(Cx(&n) * z)`; `z:complex`] o
    CONJUNCT2 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[CPRODUCT_EQ_0; FINITE_HNF_PRIM] THEN
  EXISTS_TAC `(ring_mat2 (&n) (&0) (&0) (&1):mat2)` THEN
  ASM_SIMP_TAC[HNF_PRIM_DIAG; MOEBIUS_HNF; COMPLEX_ADD_RID; COMPLEX_DIV_1;
               COMPLEX_SUB_REFL]);;
the_interface := mf_modpoly_saved_interface;;
