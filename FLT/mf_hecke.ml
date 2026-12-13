(* ========================================================================= *)
(* Hecke operators at level one, and Ramanujan's tau function.               *)
(*                                                                           *)
(* hecke_matrices n is the set of Hermite normal forms [a b; 0 d] with ad =  *)
(* n and 0 <= b < d. Every integer matrix of determinant n > 0 is h M with h *)
(* in SL2(Z) and a unique M in hecke_matrices n (HNF_EXISTS, HNF_UNIQUE), so *)
(* right multiplication by A in SL2(Z) permutes hecke_matrices n             *)
(* (HACT_PERMUTES). Hence                                                    *)
(*   T_n f = n^(k-1) sum_{M in hecke_matrices n} f|_k M      (hecke n k f)   *)
(* preserves M_k and S_k for SL2(Z) (HECKE_MODULAR_FORM, HECKE_CUSP_FORM).   *)
(* Summing the q-expansions over b with roots of unity (ROOT_UNITY_SUM) and  *)
(* reindexing (SUMS_DILATE) gives the q-expansion (HECKE_QEXPANSION)         *)
(*   a_N(T_n f) = sum_{e | (n,N)} e^(k-1) a_{nN/e^2}(f).                     *)
(* Since S_12 = C Delta, Delta is an eigenform with T_n Delta = tau(n)       *)
(* Delta, and comparing coefficients gives Mordell's theorem: tau(mn) =      *)
(* tau(m) tau(n) for coprime m, n, and tau(p^(r+1)) = tau(p) tau(p^r) - p^11 *)
(* tau(p^(r-1)) (RTAU_MULTIPLICATIVE, RTAU_PRIME_POWER). The function is     *)
(* called rtau since HOL already has a constant tau.                         *)
(* ========================================================================= *)
(* Pruned for this repository: 25 of the 37 theorems of this file are kept.  *)

needs "FLT/mf_gamma0.ml";;
let mf_hecke_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* Hermite normal forms of integer matrices of positive determinant.         *)
(* ------------------------------------------------------------------------- *)

let HNF_REDUCE = prove
 (`!x y z w n.
        x * w - y * z = &n /\ ~(n = 0)
        ==> ?g M. g IN group_carrier modular_group /\ M IN hecke_matrices n /\
            ring_matrix_mul integer_ring g (ring_mat2 x y z w) = M`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`x:int`; `z:int`] INT_GCD_EXISTS_POS) THEN
  REWRITE_TAC[int_divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:int` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (X_CHOOSE_TAC `x1:int`)
      (CONJUNCTS_THEN2 (X_CHOOSE_TAC `z1:int`)
        (X_CHOOSE_THEN `u:int` (X_CHOOSE_THEN `v:int`
          (ASSUME_TAC o SYM))))))) THEN
  SUBGOAL_THEN `&0 < (e:int)` ASSUME_TAC THENL
   [ASM_CASES_TAC `e:int = &0` THENL [ALL_TAC; ASM_INT_ARITH_TAC] THEN
    SUBGOAL_THEN `&n:int = &0` MP_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`x * w - y * z = &n:int`; `x = e * x1:int`; `z = e * z1:int`;
        `e:int = &0`] THEN
      CONV_TAC INT_RING;
      REWRITE_TAC[INT_OF_NUM_EQ] THEN UNDISCH_TAC `~(n = 0)` THEN
      CONV_TAC TAUT];
    ALL_TAC] THEN
  SUBGOAL_THEN `x1 * u + z1 * v = &1:int` ASSUME_TAC THENL
   [SUBGOAL_THEN `(e:int) * (x1 * u + z1 * v) = e * &1` MP_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`x * u + z * v = e:int`; `x = e * x1:int`; `z = e * z1:int`] THEN
      CONV_TAC INT_RING;
      REWRITE_TAC[INT_EQ_MUL_LCANCEL] THEN ASM_INT_ARITH_TAC];
    ALL_TAC] THEN
  UNDISCH_TAC `x * u + z * v = e:int` THEN DISCH_THEN(K ALL_TAC) THEN
  ABBREV_TAC `d = x1 * w - z1 * y:int` THEN
  ABBREV_TAC `b1 = u * y + v * w:int` THEN
  SUBGOAL_THEN `(e:int) * d = &n` ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`x * w - y * z = &n:int`; `x = e * x1:int`; `z = e * z1:int`;
      `x1 * w - z1 * y = d:int`] THEN
    CONV_TAC INT_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < (d:int)` ASSUME_TAC THENL
   [MP_TAC(SPECL [`e:int`; `d:int`] (CONJUNCT1 INT_LT_MUL_EQ)) THEN
    ASM_REWRITE_TAC[INT_OF_NUM_LT] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`b1:int`; `d:int`] INT_DIVISION) THEN
  ASM_SIMP_TAC[INT_ARITH `&0 < d ==> ~(d:int = &0) /\ abs d = d`] THEN
  STRIP_TAC THEN
  EXISTS_TAC `ring_mat2 (u + b1 div d * z1) (v - b1 div d * x1) (--z1) x1` THEN
  EXISTS_TAC
   `(ring_mat2 (&(num_of_int e)) (&(num_of_int(b1 rem d))) (&0)
     (&(num_of_int d)):mat2)` THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[IN_MODULAR_GROUP_MAT2] THEN
    UNDISCH_TAC `x1 * u + z1 * v = &1:int` THEN
    CONV_TAC INT_RING;
    REWRITE_TAC[IN_HECKE_MATRICES] THEN
    MAP_EVERY EXISTS_TAC
     [`num_of_int e`; `num_of_int(b1 rem d)`; `num_of_int d`] THEN
    REWRITE_TAC[GSYM INT_OF_NUM_EQ; GSYM INT_OF_NUM_MUL;
                GSYM INT_OF_NUM_LT] THEN
    ASM_SIMP_TAC[INT_OF_NUM_OF_INT; INT_LT_IMP_LE];
    ASM_SIMP_TAC[INT_OF_NUM_OF_INT; INT_LT_IMP_LE] THEN
    REWRITE_TAC[INTEGER_MATRIX_MUL_MAT2; MAT2_EQ] THEN
    MAP_EVERY UNDISCH_TAC
     [`x = e * x1:int`; `z = e * z1:int`; `x1 * u + z1 * v = &1:int`;
      `x1 * w - z1 * y = d:int`; `u * y + v * w = b1:int`;
      `b1 = b1 div d * d + b1 rem d`] THEN
    CONV_TAC INT_RING]);;

let HNF_EXISTS = prove
 (`!X n. ring_matrix_det integer_ring X = &n /\ ~(n = 0)
         ==> ?h M. h IN group_carrier modular_group /\ M IN hecke_matrices n /\
             X = ring_matrix_mul integer_ring h M`,
  REWRITE_TAC[FORALL_MAT2; INTEGER_MATRIX_DET_MAT2] THEN REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`a:int`; `b:int`; `c:int`; `d:int`; `n:num`] HNF_REDUCE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:mat2` (X_CHOOSE_THEN `M:mat2`
    STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`mat2_adj g`; `M:mat2`] THEN
  ASM_REWRITE_TAC[MAT2_ADJ_IN_SL2Z] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[INTEGER_MATRIX_MUL_ASSOC] THEN
  UNDISCH_TAC `(g:mat2) IN group_carrier modular_group` THEN
  SIMP_TAC[MODULAR_GROUP_CARRIER; IN_ELIM_THM; MAT2_MUL_ADJ_LEFT;
           INTEGER_MATRIX_MUL_LID]);;

let HNF_UNIQUE = prove
 (`!n h M M'. ~(n = 0) /\ h IN group_carrier modular_group /\
  M IN hecke_matrices n /\ M' IN hecke_matrices n /\
              ring_matrix_mul integer_ring h M = M'
              ==> M = M'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_HECKE_MATRICES] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 MP_TAC
    (CONJUNCTS_THEN2
      (X_CHOOSE_THEN `a:num` (X_CHOOSE_THEN `b:num`
        (X_CHOOSE_THEN `d:num` STRIP_ASSUME_TAC)))
      (CONJUNCTS_THEN2
        (X_CHOOSE_THEN `a':num` (X_CHOOSE_THEN `b':num`
          (X_CHOOSE_THEN `d':num` STRIP_ASSUME_TAC)))
        MP_TAC)))) THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`h:mat2`,`h:mat2`) THEN
  REWRITE_TAC[FORALL_MAT2; IN_MODULAR_GROUP_MAT2; INTEGER_MATRIX_MUL_MAT2;
              MAT2_EQ] THEN
  MAP_EVERY X_GEN_TAC [`p:int`; `q:int`; `r:int`; `s:int`] THEN
  REWRITE_TAC[INT_MUL_RZERO; INT_ADD_RID; INT_OF_NUM_EQ] THEN
  DISCH_THEN STRIP_ASSUME_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(a = 0) /\ ~(d = 0)` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `~(n = 0)` THEN UNDISCH_TAC `a * d = n:num` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[MULT_EQ_0; DE_MORGAN_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `r:int = &0` ASSUME_TAC THENL
   [UNDISCH_TAC `r * &a:int = &0` THEN
    ASM_REWRITE_TAC[INT_ENTIRE; INT_OF_NUM_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `p:int = &1 /\ s:int = &1` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `p * s:int = &1` MP_TAC THENL
     [UNDISCH_TAC `p * s - q * r:int = &1` THEN ASM_REWRITE_TAC[] THEN
      INT_ARITH_TAC;
      REWRITE_TAC[INT_MUL_EQ_1] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `p * &a:int = &a'` THEN UNDISCH_TAC `~(a = 0)` THEN
      ASM_REWRITE_TAC[GSYM INT_OF_NUM_EQ] THEN INT_ARITH_TAC];
    ALL_TAC] THEN
  UNDISCH_TAC `p * &a:int = &a'` THEN
  UNDISCH_TAC `p * &b + q * &d:int = &b'` THEN
  UNDISCH_TAC `r * &b + s * &d:int = &d'` THEN
  ASM_REWRITE_TAC[INT_MUL_LID; INT_MUL_LZERO; INT_ADD_LID; INT_OF_NUM_EQ] THEN
  DISCH_THEN SUBST_ALL_TAC THEN DISCH_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN `q:int = &0` ASSUME_TAC THENL
   [MATCH_MP_TAC(INT_ARITH `~(&1 <= q) /\ ~(q <= -- &1) ==> q:int = &0`) THEN
    CONJ_TAC THEN DISCH_TAC THENL
     [SUBGOAL_THEN `&0 <= (q - &1) * &d':int` MP_TAC THENL
       [MATCH_MP_TAC INT_LE_MUL THEN REWRITE_TAC[INT_POS] THEN
        ASM_INT_ARITH_TAC;
        UNDISCH_TAC `&b + q * &d':int = &b'` THEN
        UNDISCH_TAC `b' < d':num` THEN REWRITE_TAC[GSYM INT_OF_NUM_LT] THEN
        INT_ARITH_TAC];
      SUBGOAL_THEN `&0 <= (--q - &1) * &d':int` MP_TAC THENL
       [MATCH_MP_TAC INT_LE_MUL THEN REWRITE_TAC[INT_POS] THEN
        ASM_INT_ARITH_TAC;
        UNDISCH_TAC `&b + q * &d':int = &b'` THEN
        UNDISCH_TAC `b < d':num` THEN REWRITE_TAC[GSYM INT_OF_NUM_LT] THEN
        INT_ARITH_TAC]];
    UNDISCH_TAC `&b + q * &d':int = &b'` THEN
    ASM_REWRITE_TAC[INT_MUL_LZERO; INT_ADD_RID; INT_OF_NUM_EQ]]);;

(* ------------------------------------------------------------------------- *)
(* The right action of SL2(Z) on Hermite normal forms.                       *)
(* ------------------------------------------------------------------------- *)

let HNF_DET_POS = prove
 (`!n M. ~(n = 0) /\ M IN hecke_matrices n
  ==> &0 < ring_matrix_det integer_ring M`,
  SIMP_TAC[HECKE_MATRICES_DET; INT_OF_NUM_LT] THEN ARITH_TAC);;

let SL2Z_DET_POS = prove
 (`!A. A IN group_carrier modular_group
  ==> &0 < ring_matrix_det integer_ring A`,
  SIMP_TAC[MODULAR_GROUP_CARRIER; IN_ELIM_THM; INT_LT_01]);;

let hnfrep = new_definition
 `hnfrep n X = @M. M IN hecke_matrices n /\
     ?h. h IN group_carrier modular_group /\
         X = ring_matrix_mul integer_ring h M`;;

let HNFREP = prove
 (`!n X. ring_matrix_det integer_ring X = &n /\ ~(n = 0)
         ==> hnfrep n X IN hecke_matrices n /\
             ?h. h IN group_carrier modular_group /\
                 X = ring_matrix_mul integer_ring h (hnfrep n X)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[hnfrep] THEN
  CONV_TAC SELECT_CONV THEN ASM_MESON_TAC[HNF_EXISTS]);;

let HNFREP_UNIQUE = prove
 (`!n X h M. ~(n = 0) /\ h IN group_carrier modular_group /\
  M IN hecke_matrices n /\ X = ring_matrix_mul integer_ring h M
             ==> hnfrep n X = M`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_matrix_det integer_ring (h:mat2) = &1` ASSUME_TAC THENL
   [UNDISCH_TAC `(h:mat2) IN group_carrier modular_group` THEN
    REWRITE_TAC[MODULAR_GROUP_CARRIER; IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(SPECL [`n:num`; `X:mat2`] HNFREP) THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[INTEGER_MATRIX_DET_MUL; HECKE_MATRICES_DET; INT_MUL_LID];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `h':mat2` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `ring_matrix_det integer_ring (h':mat2) = &1` ASSUME_TAC THENL
   [UNDISCH_TAC `(h':mat2) IN group_carrier modular_group` THEN
    REWRITE_TAC[MODULAR_GROUP_CARRIER; IN_ELIM_THM];
    ALL_TAC] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC HNF_UNIQUE THEN
  MAP_EVERY EXISTS_TAC
  [`n:num`; `ring_matrix_mul integer_ring (mat2_adj h') (h:mat2)`] THEN
  ASM_SIMP_TAC[MAT2_MUL_IN_SL2Z; MAT2_ADJ_IN_SL2Z] THEN
  REWRITE_TAC[GSYM INTEGER_MATRIX_MUL_ASSOC] THEN
  UNDISCH_TAC `(X:mat2) = ring_matrix_mul integer_ring h (M:mat2)` THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
   [ASSUME `X = ring_matrix_mul integer_ring h' (hnfrep n X)`] THEN
  ASM_SIMP_TAC[INTEGER_MATRIX_MUL_ASSOC; MAT2_MUL_ADJ_LEFT;
               INTEGER_MATRIX_MUL_LID]);;

let hact = new_definition
 `hact n (A:mat2) M = hnfrep n (ring_matrix_mul integer_ring M A)`;;

let HACT = prove
 (`!n A M. ~(n = 0) /\ A IN group_carrier modular_group /\
  M IN hecke_matrices n
           ==> hact n A M IN hecke_matrices n /\
               ?h. h IN group_carrier modular_group /\
                   ring_matrix_mul integer_ring M A =
                       ring_matrix_mul integer_ring h (hact n A M)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[hact] THEN
  MATCH_MP_TAC HNFREP THEN ASM_REWRITE_TAC[INTEGER_MATRIX_DET_MUL] THEN
  UNDISCH_TAC `(A:mat2) IN group_carrier modular_group` THEN
  ASM_SIMP_TAC[MODULAR_GROUP_CARRIER; IN_ELIM_THM; HECKE_MATRICES_DET;
               INT_MUL_RID]);;

let HACT_INJ = prove
 (`!n A M1 M2. ~(n = 0) /\ A IN group_carrier modular_group /\
  M1 IN hecke_matrices n /\ M2 IN hecke_matrices n /\
               hact n A M1 = hact n A M2
               ==> M1 = M2`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`n:num`; `A:mat2`; `M1:mat2`] HACT) THEN
  MP_TAC(SPECL [`n:num`; `A:mat2`; `M2:mat2`] HACT) THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`hact n A M2`,`R:mat2`) THEN GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `h2:mat2` STRIP_ASSUME_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `h1:mat2` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `ring_matrix_det integer_ring (A:mat2) = &1 /\
       ring_matrix_det integer_ring (h1:mat2) = &1 /\
           ring_matrix_det integer_ring (h2:mat2) = &1`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[MODULAR_GROUP_CARRIER; IN_ELIM_THM]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC HNF_UNIQUE THEN
  MAP_EVERY EXISTS_TAC
  [`n:num`; `ring_matrix_mul integer_ring (h1:mat2) (mat2_adj h2)`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[MODULAR_GROUP_CARRIER; IN_ELIM_THM; INTEGER_MATRIX_DET_MUL;
                MAT2_DET_ADJ] THEN
    ASM_REWRITE_TAC[INT_MUL_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN `!Y:mat2. ring_matrix_mul integer_ring
      (ring_matrix_mul integer_ring Y (mat2_adj h2)) h2 = Y`
  ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[GSYM INTEGER_MATRIX_MUL_ASSOC] THEN
    ASM_SIMP_TAC[MAT2_MUL_ADJ_LEFT; INTEGER_MATRIX_MUL_RID];
    ALL_TAC] THEN
  SUBGOAL_THEN `!X:mat2. X =
      ring_matrix_mul integer_ring (ring_matrix_mul integer_ring X A)
          (mat2_adj A)`
  ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[GSYM INTEGER_MATRIX_MUL_ASSOC] THEN
    ASM_SIMP_TAC[MAT2_MUL_ADJ_RIGHT; INTEGER_MATRIX_MUL_RID];
    ALL_TAC] THEN
  FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV [th] THEN
                          GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[INTEGER_MATRIX_MUL_ASSOC] THEN
  ASM_REWRITE_TAC[]);;

let HACT_PERMUTES = prove
 (`!n A. ~(n = 0) /\ A IN group_carrier modular_group
  ==> IMAGE (hact n A) (hecke_matrices n) = hecke_matrices n`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CARD_SUBSET_EQ THEN
  ASM_SIMP_TAC[FINITE_HECKE_MATRICES] THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[HACT];
    MATCH_MP_TAC CARD_IMAGE_INJ THEN ASM_SIMP_TAC[FINITE_HECKE_MATRICES] THEN
    ASM_MESON_TAC[HACT_INJ]]);;

(* ------------------------------------------------------------------------- *)
(* Behaviour at infinity of f|M for M upper triangular.                      *)
(* ------------------------------------------------------------------------- *)

let SLASH_HNF_APPLY = prove
 (`!k a b d f z.
        modular_slash (&k) (ring_mat2 (&a) (&b) (&0) (&d)) f z =
        inv(Cx(&d) pow k) * f((Cx(&a) * z + Cx(&b)) / Cx(&d))`,
  REWRITE_TAC[SLASH_APPLY; AUTOMORPHY_FACTOR_MAT2; FRACTIONAL_LINEAR_MAT2;
              int_of_num_th] THEN
  REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_ADD_LID]);;

let IM_HNF_MOEBIUS = prove
 (`!a b d z. Im((Cx(&a) * z + Cx(&b)) / Cx(&d)) = (&a * Im z) / &d`,
  REWRITE_TAC[IM_DIV_CX; IM_ADD; IM_MUL_CX; IM_CX; REAL_ADD_RID]);;

let BOUNDED_VANISHING_SLASH_HNF = prove
 (`!n k M f. ~(n = 0) /\ M IN hecke_matrices n
             ==> (bounded_at_infinity f
                  ==> bounded_at_infinity (modular_slash (&k) M f)) /\
                 ((f --> Cx(&0)) at_im_posinfinity
                  ==> ((modular_slash (&k) M f) --> Cx(&0))
                      at_im_posinfinity)`,
  REWRITE_TAC[IN_HECKE_MATRICES] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `a:num` (X_CHOOSE_THEN `b:num`
      (X_CHOOSE_THEN `d:num` STRIP_ASSUME_TAC)))) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `&0 < &a /\ &1 <= &d` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `~(n = 0)` THEN UNDISCH_TAC `a * d = n:num` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[MULT_EQ_0; DE_MORGAN_THM; REAL_OF_NUM_LT; REAL_OF_NUM_LE] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. norm(modular_slash (&k) (ring_mat2 (&a) (&b) (&0) (&d):mat2) f z) <=
          norm((f:complex->complex)((Cx(&a) * z + Cx(&b)) / Cx(&d)))`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[SLASH_HNF_APPLY; COMPLEX_NORM_MUL] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[NORM_POS_LE] THEN
    REWRITE_TAC[COMPLEX_NORM_INV; COMPLEX_NORM_POW; COMPLEX_NORM_CX;
                REAL_ABS_NUM] THEN
    MATCH_MP_TAC REAL_INV_LE_1 THEN MATCH_MP_TAC REAL_POW_LE_1 THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c z. (c * &d) / &a <= Im z
          ==> c <= Im((Cx(&a) * z + Cx(&b)) / Cx(&d))`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[IM_HNF_MOEBIUS] THEN
    ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_LE_RDIV_EQ;
                 REAL_ARITH `&1 <= d ==> &0 < d`] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[BOUNDED_AT_INFINITY_ALT] THEN
    DISCH_THEN(X_CHOOSE_THEN `B:real` (X_CHOOSE_TAC `c:real`)) THEN
    MAP_EVERY EXISTS_TAC [`B:real`; `(c * &d) / &a`] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `norm((f:complex->complex)((Cx(&a) * z + Cx(&b)) /
      Cx(&d)))` THEN
    ASM_SIMP_TAC[];
    REWRITE_TAC[LIM_NULL_AT_IM_POSINFINITY] THEN DISCH_TAC THEN
    X_GEN_TAC `e:real` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `e:real`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_TAC `c:real`) THEN EXISTS_TAC `(c * &d) / &a` THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `norm((f:complex->complex)((Cx(&a) * z + Cx(&b)) /
      Cx(&d)))` THEN
    ASM_SIMP_TAC[]]);;

let BOUNDED_AT_INFINITY_VSUM = prove
 (`!(f:C->complex->complex) s.
        FINITE s /\ (!i. i IN s ==> bounded_at_infinity (f i))
        ==> bounded_at_infinity (\z. vsum s (\i. f i z))`,
  GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[VSUM_CLAUSES; BOUNDED_AT_INFINITY_CONST; FORALL_IN_INSERT] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC BOUNDED_AT_INFINITY_ADD THEN
  ASM_SIMP_TAC[ETA_AX]);;

let VANISHING_AT_INFINITY_VSUM = prove
 (`!(f:C->complex->complex) s.
        FINITE s /\ (!i. i IN s ==> ((f i) --> Cx(&0)) at_im_posinfinity)
        ==> ((\z. vsum s (\i. f i z)) --> Cx(&0)) at_im_posinfinity`,
  GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[VSUM_CLAUSES; FORALL_IN_INSERT] THEN CONJ_TAC THENL
   [REWRITE_TAC[LIM_NULL_AT_IM_POSINFINITY; NORM_0] THEN
    MESON_TAC[REAL_LT_IMP_LE];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC VANISHING_AT_INFINITY_ADD THEN
    ASM_SIMP_TAC[ETA_AX]]);;

(* ------------------------------------------------------------------------- *)
(* Hecke operators at level one.                                             *)
(* ------------------------------------------------------------------------- *)

let hecke = new_definition
 `hecke n k f z =
     Cx(&n) pow (k - 1) *
         vsum (hecke_matrices n) (\M. modular_slash (&k) M f z)`;;

let HECKE_ALT = prove
 (`!n k f. hecke n k f =
           \z. Cx(&n) pow (k - 1) *
               vsum (hecke_matrices n) (\M. modular_slash (&k) M f z)`,
  REWRITE_TAC[FUN_EQ_THM; hecke]);;

let HOLOMORPHIC_ON_HECKE = prove
 (`!n k f. ~(n = 0) /\ f holomorphic_on upper_halfplane
           ==> hecke n k f holomorphic_on upper_halfplane`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[HECKE_ALT] THEN
  MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN REWRITE_TAC[HOLOMORPHIC_ON_CONST] THEN
  MATCH_MP_TAC HOLOMORPHIC_ON_VSUM THEN
  ASM_SIMP_TAC[FINITE_HECKE_MATRICES] THEN
  X_GEN_TAC `M:mat2` THEN DISCH_TAC THEN REWRITE_TAC[ETA_AX] THEN
  MATCH_MP_TAC HOLOMORPHIC_ON_SLASH THEN ASM_MESON_TAC[HNF_DET_POS]);;

(* ------------------------------------------------------------------------- *)
(* Sums of roots of unity.                                                   *)
(* ------------------------------------------------------------------------- *)

let CEXP_2PI_RATIONAL_EQ_1 = prove
 (`!m d. ~(d = 0)
         ==> (cexp(Cx(&2) * Cx pi * ii * Cx(&m) / Cx(&d)) = Cx(&1) <=>
              d divides m)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `Cx(&2) * Cx pi * ii * Cx(&m) / Cx(&d) = ii * Cx(&2 * pi * &m / &d)`
  SUBST1_TAC THENL
   [REWRITE_TAC[CX_MUL; CX_DIV] THEN CONV_TAC COMPLEX_RING; ALL_TAC] THEN
  REWRITE_TAC[CEXP_EQ_1; RE_MUL_II; IM_MUL_II; RE_CX; IM_CX; REAL_NEG_0] THEN
  SUBGOAL_THEN `&0 < &d` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_OF_NUM_LT; LT_NZ]; ALL_TAC] THEN
  EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `x:real` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `&m / &d = x` ASSUME_TAC THENL
     [MP_TAC PI_NZ THEN UNDISCH_TAC `&2 * pi * &m / &d = &2 * x * pi` THEN
      CONV_TAC REAL_FIELD;
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 <= x` ASSUME_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN SIMP_TAC[REAL_LE_DIV; REAL_POS];
      ALL_TAC] THEN
    UNDISCH_TAC `integer x` THEN REWRITE_TAC[integer] THEN
    ASM_SIMP_TAC[REAL_ARITH `&0 <= x ==> abs x = x`] THEN
    DISCH_THEN(X_CHOOSE_TAC `j:num`) THEN
    REWRITE_TAC[divides] THEN EXISTS_TAC `j:num` THEN
    UNDISCH_TAC `&m / &d = x` THEN ASM_SIMP_TAC[REAL_EQ_LDIV_EQ] THEN
    REWRITE_TAC[REAL_OF_NUM_MUL; REAL_OF_NUM_EQ] THEN ARITH_TAC;
    REWRITE_TAC[divides] THEN DISCH_THEN(X_CHOOSE_THEN `j:num` SUBST1_TAC) THEN
    EXISTS_TAC `&j:real` THEN REWRITE_TAC[INTEGER_CLOSED] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_MUL] THEN
    SUBGOAL_THEN `~(&d = &0)` MP_TAC THENL
     [ASM_REAL_ARITH_TAC; CONV_TAC REAL_FIELD]]);;

let ROOT_UNITY_SUM = prove
 (`!d m. ~(d = 0)
         ==> vsum {b | b < d}
                  (\b. cexp(Cx(&2) * Cx pi * ii * Cx(&m) / Cx(&d)) pow b) =
             if d divides m then Cx(&d) else Cx(&0)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `cexp(Cx(&2) * Cx pi * ii * Cx(&m) / Cx(&d)) pow d = Cx(&1)`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM CEXP_N] THEN
    SUBGOAL_THEN
     `Cx(&d) * Cx(&2) * Cx pi * ii * Cx(&m) / Cx(&d) =
      Cx(&2 * &m * pi) * ii`
    SUBST1_TAC THENL
     [REWRITE_TAC[CX_MUL] THEN UNDISCH_TAC `~(d = 0)` THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_EQ; GSYM CX_INJ] THEN
      CONV_TAC COMPLEX_FIELD;
      MATCH_MP_TAC CEXP_INTEGER_2PI THEN REWRITE_TAC[INTEGER_CLOSED]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[NUMSEG_LT; VSUM_GP; CEXP_2PI_RATIONAL_EQ_1; LT] THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THENL
   [AP_TERM_TAC THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
    SUBGOAL_THEN `SUC(d - 1) = d` SUBST1_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[complex_pow; COMPLEX_SUB_REFL; complex_div;
                    COMPLEX_MUL_LZERO]]);;

(* ------------------------------------------------------------------------- *)
(* Finite sums of series, and dilation of a series.                          *)
(* ------------------------------------------------------------------------- *)

let SUMS_VSUM_FAMILY = prove
 (`!(x:A->num->real^N) l s k.
        FINITE s /\ (!i. i IN s ==> (x i sums l i) k)
        ==> ((\n. vsum s (\i. x i n)) sums vsum s l) k`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[VSUM_CLAUSES; SERIES_0; FORALL_IN_INSERT] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SERIES_ADD THEN ASM_SIMP_TAC[ETA_AX]);;

let SUMS_DILATE = prove
 (`!(g:num->real^N) l d.
        ~(d = 0)
        ==> (((\m. if d divides m then g(m DIV d) else vec 0) sums l)
             (from 0) <=>
             (g sums l) (from 0))`,
  (* Multivariate/topology.ml *)
  ACCEPT_TAC SERIES_DILATION);;

(* ------------------------------------------------------------------------- *)
(* The q-expansion of T_n f.                                                 *)
(* ------------------------------------------------------------------------- *)

let heckecoeff = new_definition
 `heckecoeff n k (c:num->complex) N =
    vsum {a | a divides n /\ a divides N}
         (\a. Cx(&a) pow (k - 1) * c((n DIV a) * (N DIV a)))`;;

let HECKE_QEXPANSION_SERIES = prove
 (`!n k f c.
        ~(n = 0) /\ 1 <= k /\
        (!w. w IN upper_halfplane
         ==> ((\m. c m * nome (&1) w pow m) sums f w) (from 0))
        ==> !z. z IN upper_halfplane
                ==> ((\N. heckecoeff n k c N * nome (&1) z pow N)
                     sums hecke n k f z) (from 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  REWRITE_TAC[hecke] THEN ASM_SIMP_TAC[VSUM_HECKE_MATRICES] THEN
  SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; FINITE_DIVISORS; ASSUME `~(n = 0)`] THEN
  SUBGOAL_THEN
   `!N. heckecoeff n k c N * nome (&1) z pow N =
        vsum {a | a divides n}
             (\a. if a divides N
                  then Cx(&a) pow (k - 1) * c((n DIV a) * (N DIV a)) *
                       nome (&1) z pow N
                  else vec 0)`
  (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN
    SUBGOAL_THEN `FINITE {a | a divides n /\ a divides N}` ASSUME_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{a | a divides n}` THEN
      ASM_SIMP_TAC[FINITE_DIVISORS] THEN SET_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[heckecoeff; GSYM VSUM_RESTRICT_SET; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[GSYM VSUM_COMPLEX_RMUL] THEN REWRITE_TAC[COMPLEX_MUL_ASSOC];
    ALL_TAC] THEN
  MATCH_MP_TAC SUMS_VSUM_FAMILY THEN ASM_SIMP_TAC[FINITE_DIVISORS] THEN
  X_GEN_TAC `a:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(a = 0) /\ ~(n DIV a = 0) /\ a * n DIV a = n`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `a divides n` THEN REWRITE_TAC[DIVIDES_DIV_MULT] THEN
    UNDISCH_TAC `~(n = 0)` THEN
    ASM_CASES_TAC `a = 0` THEN ASM_REWRITE_TAC[MULT_CLAUSES] THENL
     [ARITH_TAC; ALL_TAC] THEN
    ASM_CASES_TAC `n DIV a = 0` THEN ASM_REWRITE_TAC[MULT_CLAUSES] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`a:num`; `n DIV a`; `f:complex->complex`; `c:num->complex`;
                 `z:complex`] QSERIES_HECKE_ROW) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `Cx(&n) pow (k - 1) * inv(Cx(&(n DIV a)) pow k)` o
             MATCH_MP SERIES_COMPLEX_LMUL) THEN
  REWRITE_TAC[GSYM COMPLEX_MUL_ASSOC] THEN
  SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; FINITE_NUMSEG_LT] THEN
  REWRITE_TAC[GSYM SLASH_HNF_APPLY] THEN
  SIMP_TAC[VSUM_COMPLEX_LMUL; FINITE_NUMSEG_LT] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`\j. Cx(&a) pow (k - 1) * c(n DIV a * j) * nome (&1) z pow (a * j)`;
    `Cx(&n) pow (k - 1) *
     vsum {b | b < n DIV a}
          (\b. modular_slash (&k) (ring_mat2 (&a) (&b) (&0) (&(n DIV a)):mat2)
           f
           z)`;
    `a:num`] SUMS_DILATE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o snd o EQ_IMP_RULE) THEN
  ANTS_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP
      (REWRITE_RULE[IMP_CONJ_ALT] SUMS_EQ)) THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `Cx(&n) pow (k - 1) * inv(Cx(&(n DIV a)) pow k) * Cx(&(n DIV a)) =
      Cx(&a) pow (k - 1)`
    MP_TAC THENL
     [SUBGOAL_THEN `Cx(&n) = Cx(&a) * Cx(&(n DIV a))` SUBST1_TAC THENL
       [REWRITE_TAC[GSYM CX_MUL; REAL_OF_NUM_MUL; CX_INJ; REAL_OF_NUM_EQ] THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `k = (k - 1) + 1` SUBST1_TAC THENL
       [ASM_ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[ADD_SUB; COMPLEX_POW_ADD; COMPLEX_POW_1;
        COMPLEX_POW_MUL] THEN
      SUBGOAL_THEN
       `~(Cx(&(n DIV a)) = Cx(&0)) /\
        ~(Cx(&(n DIV a)) pow (k - 1) = Cx(&0))`
      MP_TAC THENL
       [ASM_REWRITE_TAC[COMPLEX_POW_EQ_0; CX_INJ; REAL_OF_NUM_EQ];
         ALL_TAC] THEN
      CONV_TAC COMPLEX_FIELD;
      CONV_TAC COMPLEX_RING];
    DISCH_THEN(MATCH_MP_TAC o MATCH_MP
      (REWRITE_RULE[IMP_CONJ_ALT] SUMS_EQ)) THEN
    X_GEN_TAC `N:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[DIVIDES_DIV_MULT]) THEN
    DISCH_THEN(SUBST1_TAC o ONCE_REWRITE_RULE[MULT_SYM]) THEN
    REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Coefficients of T_n f, and Ramanujan's tau function.                      *)
(* ------------------------------------------------------------------------- *)

let HECKECOEFF_1 = prove
 (`!n k c. heckecoeff n k c 1 = c n`,
  REPEAT GEN_TAC THEN REWRITE_TAC[heckecoeff] THEN
  SUBGOAL_THEN `{a | a divides n /\ a divides 1} = {1}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING; DIVIDES_ONE] THEN
    MESON_TAC[DIVIDES_1];
    REWRITE_TAC[VSUM_SING; DIV_1; MULT_CLAUSES; COMPLEX_POW_ONE;
                COMPLEX_MUL_LID]]);;

let rtau = new_definition
 `rtau n = qcoefficient (&1) modular_discriminant n`;;

let RTAU_0_1 = prove
 (`rtau 0 = Cx(&0) /\ rtau 1 = Cx(&1)`,
  REWRITE_TAC[rtau; QCOEFF_DELTA_0_1]);;

let MODULAR_FORM_DELTA = prove
 (`modular_form 12 (group_carrier modular_group) modular_discriminant`,
  SIMP_TAC[CUSP_FORM_IMP_MODULAR_FORM; DELTA_CUSP_FORM]);;
the_interface := mf_hecke_saved_interface;;
