(* ========================================================================= *)
(* Hecke operators on modular forms of level one.                            *)
(*                                                                           *)
(* For a positive integer n, an integer weight k and f:complex->complex,     *)
(*                                                                           *)
(*   hecke_operator n k f =                                                  *)
(*     \z. n^(k-1) * (sum over g in hecke_matrices n                         *)
(*                     of modular_slash k g f z)                             *)
(*                                                                           *)
(* where hecke_matrices n is the set of the matrices ring_mat2 a b 0 d with  *)
(* natural numbers a, b, d such that a d = n and b < d (the Hermite normal   *)
(* forms of the integer matrices of determinant n), so that                  *)
(* (HECKE_OPERATOR_EXPLICIT)                                                 *)
(*                                                                           *)
(*   (T_n f)(z) = n^(k-1) sum over a d = n, 0 <= b < d of                    *)
(*                d^-k f((a z + b) / d).                                     *)
(*                                                                           *)
(* The powers are complex_zpow, so the weight k is any integer. The operator *)
(* on coefficient sequences is                                               *)
(*                                                                           *)
(*   hecke_coefficient n k c m =                                             *)
(*     sum over the common divisors d of n and m of                          *)
(*     d^(k-1) c((n DIV d) * (m DIV d)).                                     *)
(*                                                                           *)
(* Main results:                                                             *)
(*   HECKE_MATRICES_EXISTS, HECKE_MATRICES_UNIQUE: every integer matrix of   *)
(*     determinant n > 0 is h m with h in the modular group and m in         *)
(*     hecke_matrices n, and h and m are unique. HECKE_MATRICES_PERMUTES:    *)
(*     for h in the modular group there is a permutation p of                *)
(*     hecke_matrices n such that m h is in the coset of p m under the       *)
(*     modular group.                                                        *)
(*     VSUM_HECKE_MATRICES: a sum over hecke_matrices n is an iterated sum   *)
(*     over the divisors a of n and the b < n DIV a.                         *)
(*   HECKE_OPERATOR_MODULAR_FORMS, HECKE_OPERATOR_CUSP_FORMS: T_n maps the   *)
(*     modular forms and the cusp forms of weight k and level one to         *)
(*     themselves (the slash by h permutes the terms of T_n f, and the slash *)
(*     by an upper triangular matrix keeps the behaviour at +i oo). Also     *)
(*     HECKE_OPERATOR_ADD, _CMUL, _NEG, _SUB, _VSUM (linearity),             *)
(*     HECKE_OPERATOR_1 (T_1 f = f), HECKE_OPERATOR_EQ and                   *)
(*     HECKE_OPERATOR_RESTRICTION (on the upper half-plane T_n f depends     *)
(*     only on the values of f there).                                       *)
(*   HECKE_OPERATOR_QSERIES: if f(z) is the sum of c(m) q^m on the upper     *)
(*     half-plane, q = nome (&1) z, then (T_n f)(z) is the sum of            *)
(*     hecke_coefficient n k c m q^m (in the sum over b of the q-series of   *)
(*     f((a z + b) / d) only the terms with d dividing m remain, by          *)
(*     VSUM_COMPLEX_ROOT_UNITY). QCOEFFICIENT_HECKE_OPERATOR is this for     *)
(*     forms of level one; HECKE_COEFFICIENT_AT_1, HECKE_COEFFICIENT_AT_0    *)
(*     and HECKE_COEFFICIENT_PRIME are the cases m = 1, m = 0 and n prime.   *)
(*   Relations, first for the operators hecke_coefficient n k on sequences   *)
(*   (HECKE_COEFFICIENT_MUL_COPRIME, _PRIME_POWER_RECURSION, _COMMUTE, _MUL) *)
(*   and then, since a series has only one sum, for hecke_operator n k on    *)
(*   functions with a q-series on the upper half-plane (the theorems named   *)
(*   _QSERIES) and on modular forms of level one:                            *)
(*     HECKE_OPERATOR_MUL_COPRIME: T_m T_n = T_(m n) for coprime m and n;    *)
(*     HECKE_OPERATOR_PRIME_POWER: T_p T_(p^r) = T_(p^(r+1)) +               *)
(*       p^(k-1) T_(p^(r-1)) for a prime p and r >= 1;                       *)
(*     HECKE_OPERATOR_COMMUTE: T_m T_n = T_n T_m;                            *)
(*     HECKE_OPERATOR_MUL: T_m T_n is the sum over the common divisors d of  *)
(*       m and n of d^(k-1) T_((m DIV d) * (n DIV d)).                       *)
(*   The product formula follows from commutativity and the symmetry of      *)
(*   hecke_coefficient n k c m in n and m. At the index 0 it is              *)
(*   VSUM_DIVISORS_ZPOW_MUL, the product formula for the sums of the powers  *)
(*   d^i of the divisors d of a number, for any integer i.                   *)
(*   HECKE_EIGENFORM_QCOEFFICIENT: for a form of level one that is an        *)
(*     eigenfunction of all T_n, with q-coefficient 1 at the index 1, the    *)
(*     eigenvalues are the q-coefficients, and these are multiplicative and  *)
(*     satisfy the recursion for prime powers.                               *)
(*   HECKE_MATRICES_NUM_OF_INT: the upper left entry of a matrix of          *)
(*     hecke_matrices m is a natural number.                                 *)
(*                                                                           *)
(* The proofs follow FLT/mf_hecke.ml and FLT/mf_heckealg.ml,                 *)
(* restated for integer weights and for the matrices of                      *)
(* Library/matrix_groups.ml.                                                 *)
(* ========================================================================= *)

needs "Modular/modular_forms.ml";;

prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* The set of the matrices ring_mat2 a b 0 d with natural numbers a, b, d    *)
(* such that a d = n and b < d.                                              *)
(* ------------------------------------------------------------------------- *)

let hecke_matrices = new_definition
 `hecke_matrices n =
        {ring_mat2 (&a) (&b) (&0) (&d):int^2^2 | a * d = n /\ b < d}`;;

let IN_HECKE_MATRICES = prove
 (`!n g. g IN hecke_matrices n <=>
         ?a b d. a * d = n /\ b < d /\
                 g = ring_mat2 (&a) (&b) (&0) (&d)`,
  REWRITE_TAC[hecke_matrices; IN_ELIM_THM] THEN MESON_TAC[]);;

let IN_HECKE_MATRICES_MAT2 = prove
 (`!n a b c d:int.
        ~(n = 0)
        ==> (ring_mat2 a b c d IN hecke_matrices n <=>
             &0 < a /\ &0 <= b /\ b < d /\ c = &0 /\ a * d = &n)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[IN_HECKE_MATRICES; RING_MAT2_EQ] THEN
  EQ_TAC THEN STRIP_TAC THENL
   [ASM_REWRITE_TAC[INT_POS; INT_OF_NUM_LT; INT_OF_NUM_MUL; LT_NZ] THEN
    DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `~(n = 0)` THEN EXPAND_TAC "n" THEN
    REWRITE_TAC[MULT_CLAUSES];
    MAP_EVERY EXISTS_TAC
     [`num_of_int a`; `num_of_int b`; `num_of_int d`] THEN
    REWRITE_TAC[GSYM INT_OF_NUM_EQ; GSYM INT_OF_NUM_MUL;
                GSYM INT_OF_NUM_LT] THEN
    SUBGOAL_THEN `&0 <= (a:int) /\ &0 <= (d:int)` STRIP_ASSUME_TAC THENL
     [ASM_INT_ARITH_TAC; ASM_SIMP_TAC[INT_OF_NUM_OF_INT]]]);;

let HECKE_MATRICES_ALT = prove
 (`!n. ~(n = 0)
       ==> hecke_matrices n =
           {ring_mat2 (&a) (&b) (&0) (&(n DIV a)):int^2^2 | a,b |
            a divides n /\ b < n DIV a}`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[EXTENSION; IN_HECKE_MATRICES; IN_ELIM_THM] THEN
  X_GEN_TAC `g:int^2^2` THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `a:num` (X_CHOOSE_THEN `b:num`
      (X_CHOOSE_THEN `d:num` STRIP_ASSUME_TAC))) THEN
    MAP_EVERY EXISTS_TAC [`a:num`; `b:num`] THEN
    SUBGOAL_THEN `~(a = 0) /\ n DIV a = d` STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `~(n = 0)` THEN UNDISCH_TAC `a * d = n:num` THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      SIMP_TAC[MULT_EQ_0; DE_MORGAN_THM; DIV_MULT];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[divides] THEN EXISTS_TAC `d:num` THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `a:num` (X_CHOOSE_THEN `b:num`
      STRIP_ASSUME_TAC)) THEN
    MAP_EVERY EXISTS_TAC [`a:num`; `b:num`; `n DIV a`] THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `a divides n` THEN REWRITE_TAC[DIVIDES_DIV_MULT] THEN
    ARITH_TAC]);;

let FINITE_HECKE_MATRICES = prove
 (`!n. ~(n = 0) ==> FINITE(hecke_matrices n)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[HECKE_MATRICES_ALT] THEN
  MP_TAC(ISPECL
   [`\a b. ring_mat2 (&a) (&b) (&0) (&(n DIV a)):int^2^2`;
    `{a | a divides n}`; `\a. {b | b < n DIV a}`]
   FINITE_PRODUCT_DEPENDENT) THEN
  ASM_SIMP_TAC[FINITE_DIVISORS; FINITE_NUMSEG_LT; IN_ELIM_THM]);;

let VSUM_HECKE_MATRICES = prove
 (`!n (f:int^2^2->real^N).
        ~(n = 0)
        ==> vsum (hecke_matrices n) f =
            vsum {a | a divides n}
                 (\a. vsum {b | b < n DIV a}
                           (\b. f(ring_mat2 (&a) (&b) (&0) (&(n DIV a)))))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `hecke_matrices n =
    IMAGE (\(a,b). ring_mat2 (&a) (&b) (&0) (&(n DIV a)):int^2^2)
          {a,b | a IN {a | a divides n} /\ b IN {b | b < n DIV a}}`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[HECKE_MATRICES_ALT] THEN
    REWRITE_TAC[EXTENSION; IN_IMAGE; EXISTS_PAIR_THM; IN_ELIM_PAIR_THM;
                IN_ELIM_THM] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhs o rand) VSUM_IMAGE o lhs o snd) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_PRODUCT_DEPENDENT THEN
      ASM_SIMP_TAC[FINITE_DIVISORS; FINITE_NUMSEG_LT];
      REWRITE_TAC[FORALL_PAIR_THM; IN_ELIM_PAIR_THM; RING_MAT2_EQ;
                  INT_OF_NUM_EQ; PAIR_EQ] THEN
      MESON_TAC[]];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[VSUM_VSUM_PRODUCT; FINITE_DIVISORS; FINITE_NUMSEG_LT] THEN
  MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC[FORALL_PAIR_THM; o_THM]);;

let HECKE_MATRICES_DET = prove
 (`!n g. g IN hecke_matrices n ==> ring_matrix_det integer_ring g = &n`,
  REWRITE_TAC[IN_HECKE_MATRICES] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[INTEGER_MATRIX_DET_MAT2; INT_OF_NUM_MUL; MULT_CLAUSES;
                  INT_SUB_RZERO]);;

let HECKE_MATRICES_1 = prove
 (`hecke_matrices 1 = {ring_matrix_1 integer_ring}`,
  REWRITE_TAC[EXTENSION; IN_SING; FORALL_RING_MAT2] THEN
  SIMP_TAC[IN_HECKE_MATRICES_MAT2; ARITH_EQ] THEN
  REWRITE_TAC[INTEGER_MATRIX_1_MAT2; RING_MAT2_EQ; INT_MUL_EQ_1] THEN
  INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Every integer matrix g of determinant n > 0 is h m with h in the modular  *)
(* group and m in hecke_matrices n (by the Euclidean algorithm on the first  *)
(* column and a division with remainder), and h and m are unique.            *)
(* ------------------------------------------------------------------------- *)

let HECKE_MATRICES_EXISTS = prove
 (`!n g. ~(n = 0) /\ ring_matrix_det integer_ring g = &n
         ==> ?h m. h IN group_carrier modular_group /\
                   m IN hecke_matrices n /\
                   g = ring_matrix_mul integer_ring h m`,
  GEN_TAC THEN REWRITE_TAC[FORALL_RING_MAT2; INTEGER_MATRIX_DET_MAT2] THEN
  MAP_EVERY X_GEN_TAC [`x:int`; `y:int`; `z:int`; `w:int`] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`x:int`; `z:int`] INT_GCD_EXISTS_POS) THEN
  REWRITE_TAC[int_divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:int` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (X_CHOOSE_TAC `x1:int`)
      (CONJUNCTS_THEN2 (X_CHOOSE_TAC `z1:int`)
        (X_CHOOSE_THEN `u:int` (X_CHOOSE_THEN `v:int`
          (ASSUME_TAC o SYM))))))) THEN
  SUBGOAL_THEN `~(&n:int = &0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[INT_OF_NUM_EQ]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < (e:int)` ASSUME_TAC THENL
   [ASM_CASES_TAC `e:int = &0` THENL [ALL_TAC; ASM_INT_ARITH_TAC] THEN
    UNDISCH_TAC `~(&n:int = &0)` THEN
    MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN
    MAP_EVERY UNDISCH_TAC
     [`x * w - y * z = &n:int`; `x = e * x1:int`; `z = e * z1:int`;
      `e:int = &0`] THEN
    CONV_TAC INT_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN `x1 * u + z1 * v = &1:int` ASSUME_TAC THENL
   [SUBGOAL_THEN `(e:int) * (x1 * u + z1 * v) = e * &1` MP_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`x * u + z * v = e:int`; `x = e * x1:int`; `z = e * z1:int`] THEN
      CONV_TAC INT_RING;
      REWRITE_TAC[INT_EQ_MUL_LCANCEL] THEN ASM_INT_ARITH_TAC];
    ALL_TAC] THEN
  ABBREV_TAC `d = x1 * w - z1 * y:int` THEN
  ABBREV_TAC `b = u * y + v * w:int` THEN
  SUBGOAL_THEN `(e:int) * d = &n` ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`x * w - y * z = &n:int`; `x = e * x1:int`; `z = e * z1:int`;
      `x1 * w - z1 * y = d:int`] THEN
    CONV_TAC INT_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < (d:int)` ASSUME_TAC THENL
   [MP_TAC(SPECL [`e:int`; `d:int`] (CONJUNCT1 INT_LT_MUL_EQ)) THEN
    ASM_REWRITE_TAC[INT_OF_NUM_LT; LT_NZ];
    ALL_TAC] THEN
  MP_TAC(SPECL [`b:int`; `d:int`] INT_DIVISION) THEN
  ASM_SIMP_TAC[INT_ARITH `&0 < d ==> ~(d:int = &0) /\ abs d = d`] THEN
  STRIP_TAC THEN
  EXISTS_TAC
   `ring_mat2 x1 (b div d * x1 - v) z1 (u + b div d * z1):int^2^2` THEN
  EXISTS_TAC `ring_mat2 e (b rem d) (&0) d:int^2^2` THEN
  ASM_SIMP_TAC[IN_MODULAR_GROUP_MAT2; IN_HECKE_MATRICES_MAT2;
               INTEGER_MATRIX_MUL_MAT2; RING_MAT2_EQ] THEN
  MAP_EVERY UNDISCH_TAC
   [`x1 * u + z1 * v = &1:int`; `x1 * w - z1 * y = d:int`;
    `u * y + v * w = b:int`; `b = b div d * d + b rem d`] THEN
  CONV_TAC INT_RING);;

let HECKE_MATRICES_UNIQUE = prove
 (`!n h h' m m'.
        ~(n = 0) /\
        h IN group_carrier modular_group /\
        h' IN group_carrier modular_group /\
        m IN hecke_matrices n /\ m' IN hecke_matrices n /\
        ring_matrix_mul integer_ring h m = ring_matrix_mul integer_ring h' m'
        ==> h = h' /\ m = m'`,
  let lemma = prove
   (`!n h m m'.
          ~(n = 0) /\ h IN group_carrier modular_group /\
          m IN hecke_matrices n /\ m' IN hecke_matrices n /\
          ring_matrix_mul integer_ring h m = m'
          ==> m = m'`,
    GEN_TAC THEN ASM_CASES_TAC `n = 0` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[FORALL_RING_MAT2] THEN
    ASM_SIMP_TAC[IN_MODULAR_GROUP_MAT2; IN_HECKE_MATRICES_MAT2;
                 INTEGER_MATRIX_MUL_MAT2; RING_MAT2_EQ] THEN
    MAP_EVERY X_GEN_TAC
     [`p:int`; `q:int`; `r:int`; `s:int`; `a:int`; `b:int`; `c:int`;
      `d:int`; `a':int`; `b':int`; `c':int`; `d':int`] THEN
    STRIP_TAC THEN
    UNDISCH_THEN `c:int = &0` SUBST_ALL_TAC THEN
    UNDISCH_THEN `c':int = &0` SUBST_ALL_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[INT_MUL_RZERO; INT_ADD_RID]) THEN
    SUBGOAL_THEN `r:int = &0` SUBST_ALL_TAC THENL
     [UNDISCH_TAC `r * a:int = &0` THEN REWRITE_TAC[INT_ENTIRE] THEN
      ASM_INT_ARITH_TAC;
      ALL_TAC] THEN
    RULE_ASSUM_TAC(REWRITE_RULE
     [INT_MUL_LZERO; INT_MUL_RZERO; INT_ADD_LID; INT_SUB_RZERO]) THEN
    UNDISCH_TAC `p * s:int = &1` THEN REWRITE_TAC[INT_MUL_EQ_1] THEN
    DISCH_THEN(DISJ_CASES_THEN(CONJUNCTS_THEN SUBST_ALL_TAC)) THENL
     [ALL_TAC; ASM_INT_ARITH_TAC] THEN
    SUBGOAL_THEN `q:int = &0` SUBST_ALL_TAC THENL
     [MATCH_MP_TAC(INT_ARITH
       `~(&1 <= q) /\ ~(q <= -- &1) ==> q:int = &0`) THEN
      CONJ_TAC THEN DISCH_TAC THENL
       [SUBGOAL_THEN `&0 <= (q - &1) * d:int` MP_TAC THENL
         [MATCH_MP_TAC INT_LE_MUL THEN ASM_INT_ARITH_TAC;
          ASM_INT_ARITH_TAC];
        SUBGOAL_THEN `&0 <= (--q - &1) * d:int` MP_TAC THENL
         [MATCH_MP_TAC INT_LE_MUL THEN ASM_INT_ARITH_TAC;
          ASM_INT_ARITH_TAC]];
      ASM_INT_ARITH_TAC]) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `q /\ (q ==> p) ==> p /\ q`) THEN CONJ_TAC THENL
   [MATCH_MP_TAC lemma THEN
    MAP_EVERY EXISTS_TAC
     [`n:num`; `group_mul modular_group (group_inv modular_group h') h`] THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN
    MP_TAC(ISPECL
     [`ring_matrix_mul integer_ring
        (group_mul modular_group (group_inv modular_group h') h)
        (m:int^2^2)`;
      `m':int^2^2`; `h':int^2^2`] INTEGER_MATRIX_MUL_LCANCEL) THEN
    ANTS_TAC THENL
     [UNDISCH_TAC `h' IN group_carrier modular_group` THEN
      SIMP_TAC[IN_MODULAR_GROUP] THEN DISCH_TAC THEN
      CONV_TAC INT_REDUCE_CONV;
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    UNDISCH_THEN
     `ring_matrix_mul integer_ring (h:int^2^2) (m:int^2^2) =
      ring_matrix_mul integer_ring (h':int^2^2) (m':int^2^2)`
     (SUBST1_TAC o SYM) THEN
    REWRITE_TAC[INTEGER_MATRIX_MUL_ASSOC] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[GSYM MODULAR_GROUP_MUL] THEN
    ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV;
                 GROUP_MUL_LID];
    DISCH_THEN SUBST_ALL_TAC THEN
    MP_TAC(ISPECL [`h:int^2^2`; `h':int^2^2`; `m':int^2^2`]
      INTEGER_MATRIX_MUL_RCANCEL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    FIRST_ASSUM(SUBST1_TAC o MATCH_MP HECKE_MATRICES_DET) THEN
    ASM_REWRITE_TAC[INT_OF_NUM_EQ]]);;

let HECKE_MATRICES_DECOMPOSITION = prove
 (`!n g. ~(n = 0) /\ ring_matrix_det integer_ring g = &n
         ==> ?!m. m IN hecke_matrices n /\
                  ?h. h IN group_carrier modular_group /\
                      g = ring_matrix_mul integer_ring h m`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[EXISTS_UNIQUE_THM] THEN CONJ_TAC THENL
   [MP_TAC(SPECL [`n:num`; `g:int^2^2`] HECKE_MATRICES_EXISTS) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    MAP_EVERY X_GEN_TAC [`m:int^2^2`; `m':int^2^2`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `h:int^2^2` STRIP_ASSUME_TAC))
     (CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `h':int^2^2` STRIP_ASSUME_TAC))) THEN
    MP_TAC(SPECL
     [`n:num`; `h:int^2^2`; `h':int^2^2`; `m:int^2^2`; `m':int^2^2`]
     HECKE_MATRICES_UNIQUE) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_MESON_TAC[]; SIMP_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* Right multiplication by an element h of the modular group permutes the    *)
(* matrices of hecke_matrices n, up to left multiplication by elements of    *)
(* the modular group.                                                        *)
(* ------------------------------------------------------------------------- *)

let HECKE_MATRICES_PERMUTES = prove
 (`!n h. ~(n = 0) /\ h IN group_carrier modular_group
         ==> ?p. p permutes hecke_matrices n /\
                 !m. m IN hecke_matrices n
                     ==> ?h'. h' IN group_carrier modular_group /\
                              ring_matrix_mul integer_ring m h =
                              ring_matrix_mul integer_ring h' (p m)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!m. ?m'. m IN hecke_matrices n
             ==> m' IN hecke_matrices n /\
                 ?h'. h' IN group_carrier modular_group /\
                      ring_matrix_mul integer_ring m h =
                      ring_matrix_mul integer_ring h' m'`
  MP_TAC THENL
   [X_GEN_TAC `m:int^2^2` THEN REWRITE_TAC[RIGHT_EXISTS_IMP_THM] THEN
    DISCH_TAC THEN
    MP_TAC(SPECL
     [`n:num`; `ring_matrix_mul integer_ring (m:int^2^2) (h:int^2^2)`]
     HECKE_MATRICES_EXISTS) THEN
    ANTS_TAC THENL [ALL_TAC; MESON_TAC[]] THEN
    ASM_REWRITE_TAC[INTEGER_MATRIX_DET_MUL] THEN
    FIRST_ASSUM(SUBST1_TAC o MATCH_MP HECKE_MATRICES_DET) THEN
    UNDISCH_TAC `h IN group_carrier modular_group` THEN
    SIMP_TAC[IN_MODULAR_GROUP; INT_MUL_RID];
    ALL_TAC] THEN
  REWRITE_TAC[SKOLEM_THM; LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `p:int^2^2->int^2^2` THEN DISCH_TAC THEN
  EXISTS_TAC
   `\m. if m IN hecke_matrices n then (p:int^2^2->int^2^2) m else m` THEN
  ASM_SIMP_TAC[PERMUTES_FINITE_INJECTIVE; FINITE_HECKE_MATRICES] THEN
  MAP_EVERY X_GEN_TAC [`x:int^2^2`; `y:int^2^2`] THEN
  ASM_CASES_TAC `x IN hecke_matrices n` THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `y IN hecke_matrices n` THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  FIRST_X_ASSUM(fun th ->
    MP_TAC(SPEC `y:int^2^2` th) THEN MP_TAC(SPEC `x:int^2^2` th)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `h1:int^2^2` STRIP_ASSUME_TAC)) THEN
  DISCH_THEN(X_CHOOSE_THEN `h2:int^2^2` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(SPECL
   [`n:num`; `group_mul modular_group h2 (group_inv modular_group h1)`;
    `ring_matrix_1 integer_ring:int^2^2`; `x:int^2^2`; `y:int^2^2`]
   HECKE_MATRICES_UNIQUE) THEN
  ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GSYM MODULAR_GROUP_ID; GROUP_ID] THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  REWRITE_TAC[MODULAR_GROUP_ID; INTEGER_MATRIX_MUL_LID] THEN
  MP_TAC(ISPECL
   [`ring_matrix_mul integer_ring
      (group_mul modular_group h2 (group_inv modular_group h1))
      (x:int^2^2)`;
    `y:int^2^2`; `h:int^2^2`] INTEGER_MATRIX_MUL_RCANCEL) THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `h IN group_carrier modular_group` THEN
    SIMP_TAC[IN_MODULAR_GROUP] THEN DISCH_TAC THEN
    CONV_TAC INT_REDUCE_CONV;
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  ASM_REWRITE_TAC[GSYM INTEGER_MATRIX_MUL_ASSOC] THEN
  REWRITE_TAC[INTEGER_MATRIX_MUL_ASSOC] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[GSYM MODULAR_GROUP_MUL] THEN
  ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV;
               GROUP_MUL_RID]);;

(* ------------------------------------------------------------------------- *)
(* The operator T_n of weight k: n^(k-1) times the sum of the slashes by the *)
(* matrices of hecke_matrices n. It is linear, T_1 is the identity, and      *)
(* T_n f depends only on the values of f on the upper half-plane.            *)
(* ------------------------------------------------------------------------- *)

let hecke_operator = new_definition
 `hecke_operator n (k:int) (f:complex->complex) =
        \z. complex_zpow (Cx(&n)) (k - &1) *
            vsum (hecke_matrices n) (\g. modular_slash k g f z)`;;

let HECKE_OPERATOR = prove
 (`!n k f z.
        hecke_operator n k f z =
        complex_zpow (Cx(&n)) (k - &1) *
        vsum (hecke_matrices n) (\g. modular_slash k g f z)`,
  REWRITE_TAC[hecke_operator]);;

let HECKE_OPERATOR_EXPLICIT = prove
 (`!n k f z.
        ~(n = 0)
        ==> hecke_operator n k f z =
            complex_zpow (Cx(&n)) (k - &1) *
            vsum {a | a divides n}
                 (\a. vsum {b | b < n DIV a}
                           (\b. f((Cx(&a) * z + Cx(&b)) / Cx(&(n DIV a)))) /
                      complex_zpow (Cx(&(n DIV a))) k)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[hecke_operator; VSUM_HECKE_MATRICES] THEN
  REWRITE_TAC[MODULAR_SLASH_UPPER_TRIANGULAR; int_of_num_th; complex_div] THEN
  SIMP_TAC[VSUM_COMPLEX_RMUL; FINITE_NUMSEG_LT]);;

let HECKE_OPERATOR_1 = prove
 (`!k f. hecke_operator 1 k f = f`,
  REWRITE_TAC[hecke_operator; HECKE_MATRICES_1; VSUM_SING; MODULAR_SLASH_ID;
              COMPLEX_ZPOW_ONE; COMPLEX_MUL_LID; ETA_AX]);;

let HECKE_OPERATOR_0 = prove
 (`!n k. hecke_operator n k (\z. Cx(&0)) = \z. Cx(&0)`,
  REWRITE_TAC[hecke_operator; MODULAR_SLASH_0; GSYM COMPLEX_VEC_0; VSUM_0] THEN
  REWRITE_TAC[COMPLEX_VEC_0; COMPLEX_MUL_RZERO]);;

let HECKE_OPERATOR_ADD = prove
 (`!n k f1 f2.
        ~(n = 0)
        ==> hecke_operator n k (\z. f1 z + f2 z) =
            \z. hecke_operator n k f1 z + hecke_operator n k f2 z`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[hecke_operator; MODULAR_SLASH_ADD; FUN_EQ_THM] THEN
  ASM_SIMP_TAC[VSUM_ADD; FINITE_HECKE_MATRICES; COMPLEX_ADD_LDISTRIB]);;

let HECKE_OPERATOR_CMUL = prove
 (`!n k c f.
        ~(n = 0)
        ==> hecke_operator n k (\z. c * f z) =
            \z. c * hecke_operator n k f z`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[hecke_operator; MODULAR_SLASH_CMUL; FUN_EQ_THM] THEN
  ASM_SIMP_TAC[VSUM_COMPLEX_LMUL; FINITE_HECKE_MATRICES] THEN
  REWRITE_TAC[COMPLEX_MUL_AC]);;

let HECKE_OPERATOR_NEG = prove
 (`!n k f. hecke_operator n k (\z. --(f z)) =
           \z. --(hecke_operator n k f z)`,
  REWRITE_TAC[hecke_operator; MODULAR_SLASH_NEGATION; FUN_EQ_THM] THEN
  REWRITE_TAC[VSUM_NEG; COMPLEX_MUL_RNEG]);;

let HECKE_OPERATOR_SUB = prove
 (`!n k f1 f2.
        ~(n = 0)
        ==> hecke_operator n k (\z. f1 z - f2 z) =
            \z. hecke_operator n k f1 z - hecke_operator n k f2 z`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[hecke_operator; MODULAR_SLASH_SUB; FUN_EQ_THM] THEN
  ASM_SIMP_TAC[VSUM_SUB; FINITE_HECKE_MATRICES; COMPLEX_SUB_LDISTRIB]);;

let HECKE_OPERATOR_VSUM = prove
 (`!n k (f:A->complex->complex) s.
        ~(n = 0) /\ FINITE s
        ==> hecke_operator n k (\z. vsum s (\i. f i z)) =
            \z. vsum s (\i. hecke_operator n k (f i) z)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[hecke_operator; MODULAR_SLASH_VSUM; FUN_EQ_THM] THEN
  X_GEN_TAC `z:complex` THEN
  ASM_SIMP_TAC[VSUM_COMPLEX_LMUL] THEN AP_TERM_TAC THEN
  W(MP_TAC o PART_MATCH (lhs o rand) VSUM_SWAP o lhs o snd) THEN
  ASM_SIMP_TAC[FINITE_HECKE_MATRICES]);;

let HECKE_OPERATOR_EQ = prove
 (`!n k f f' z.
        ~(n = 0) /\ (!w. w IN upper_halfplane ==> f' w = f w) /\
        z IN upper_halfplane
        ==> hecke_operator n k f' z = hecke_operator n k f z`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[hecke_operator] THEN AP_TERM_TAC THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `g:int^2^2` THEN DISCH_TAC THEN
  REWRITE_TAC[modular_slash] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  MATCH_MP_TAC FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP HECKE_MATRICES_DET) THEN
  ASM_REWRITE_TAC[INT_OF_NUM_LT; LT_NZ]);;

let HOLOMORPHIC_ON_HECKE_OPERATOR = prove
 (`!n k f. ~(n = 0) /\ f holomorphic_on upper_halfplane
           ==> hecke_operator n k f holomorphic_on upper_halfplane`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[hecke_operator] THEN
  MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN REWRITE_TAC[HOLOMORPHIC_ON_CONST] THEN
  MATCH_MP_TAC HOLOMORPHIC_ON_VSUM THEN
  ASM_SIMP_TAC[FINITE_HECKE_MATRICES] THEN
  X_GEN_TAC `g:int^2^2` THEN DISCH_TAC THEN REWRITE_TAC[ETA_AX] THEN
  MATCH_MP_TAC HOLOMORPHIC_ON_MODULAR_SLASH THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP HECKE_MATRICES_DET) THEN
  ASM_REWRITE_TAC[INT_OF_NUM_LT; LT_NZ]);;

(* ------------------------------------------------------------------------- *)
(* T_n preserves invariance under the modular group, boundedness at +i oo    *)
(* and vanishing at +i oo, hence the modular forms and the cusp forms of     *)
(* weight k and level one.                                                   *)
(* ------------------------------------------------------------------------- *)

let MODULAR_SLASH_HECKE_OPERATOR = prove
 (`!n k f h z.
        ~(n = 0) /\
        (!g w. g IN group_carrier modular_group /\ w IN upper_halfplane
               ==> modular_slash k g f w = f w) /\
        h IN group_carrier modular_group /\ z IN upper_halfplane
        ==> modular_slash k h (hecke_operator n k f) z =
            hecke_operator n k f z`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `modular_slash k h (hecke_operator n k f) z =
    complex_zpow (Cx(&n)) (k - &1) *
    vsum (hecke_matrices n)
         (\m. modular_slash k h (modular_slash k m f) z)`
  SUBST1_TAC THENL
   [REWRITE_TAC[hecke_operator; MODULAR_SLASH; complex_div] THEN
    ASM_SIMP_TAC[VSUM_COMPLEX_RMUL; FINITE_HECKE_MATRICES] THEN
    REWRITE_TAC[COMPLEX_MUL_ASSOC];
    ALL_TAC] THEN
  REWRITE_TAC[hecke_operator] THEN AP_TERM_TAC THEN
  MP_TAC(SPECL [`n:num`; `h:int^2^2`] HECKE_MATRICES_PERMUTES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:int^2^2->int^2^2` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC
   `vsum (hecke_matrices n)
         ((\m. modular_slash k m f z) o (p:int^2^2->int^2^2))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `m:int^2^2` THEN DISCH_TAC THEN
    REWRITE_TAC[o_THM] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `m:int^2^2`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `h':int^2^2` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `(p:int^2^2->int^2^2) m IN hecke_matrices n` ASSUME_TAC THENL
     [ASM_MESON_TAC[PERMUTES_IN_IMAGE]; ALL_TAC] THEN
    SUBGOAL_THEN
     `&0 < ring_matrix_det integer_ring (m:int^2^2) /\
      &0 < ring_matrix_det integer_ring ((p:int^2^2->int^2^2) m) /\
      &0 < ring_matrix_det integer_ring (h:int^2^2)`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [UNDISCH_TAC `m IN hecke_matrices n`;
        UNDISCH_TAC `(p:int^2^2->int^2^2) m IN hecke_matrices n`;
        UNDISCH_TAC `h IN group_carrier modular_group` THEN
        SIMP_TAC[IN_MODULAR_GROUP; INT_LT_01]] THEN
      DISCH_THEN(SUBST1_TAC o MATCH_MP HECKE_MATRICES_DET) THEN
      ASM_REWRITE_TAC[INT_OF_NUM_LT; LT_NZ];
      ALL_TAC] THEN
    MP_TAC(SPECL
     [`k:int`; `m:int^2^2`; `h:int^2^2`; `f:complex->complex`; `z:complex`]
     MODULAR_SLASH_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC MODULAR_SLASH_MUL_INVARIANT THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC VSUM_INJECTION THEN
    UNDISCH_TAC `(p:int^2^2->int^2^2) permutes hecke_matrices n` THEN
    ASM_SIMP_TAC[PERMUTES_FINITE_INJECTIVE; FINITE_HECKE_MATRICES] THEN
    MESON_TAC[]]);;

let EVENTUALLY_BOUNDED_HECKE_OPERATOR = prove
 (`!n k f.
        ~(n = 0) /\
        (?B. eventually (\z. norm(f z) <= B) at_im_posinfinity)
        ==> ?B. eventually (\z. norm(hecke_operator n k f z) <= B)
                           at_im_posinfinity`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[hecke_operator] THEN
  MATCH_MP_TAC EVENTUALLY_BOUNDED_COMPLEX_MUL THEN
  REWRITE_TAC[EVENTUALLY_BOUNDED_CONST] THEN
  MATCH_MP_TAC EVENTUALLY_BOUNDED_VSUM THEN
  ASM_SIMP_TAC[FINITE_HECKE_MATRICES] THEN
  REWRITE_TAC[FORALL_RING_MAT2] THEN ASM_SIMP_TAC[IN_HECKE_MATRICES_MAT2] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC EVENTUALLY_BOUNDED_MODULAR_SLASH_UPPER_TRIANGULAR THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_INT_ARITH_TAC; ASM_MESON_TAC[]]);;

let LIM_NULL_HECKE_OPERATOR = prove
 (`!n k f.
        ~(n = 0) /\ (f --> Cx(&0)) at_im_posinfinity
        ==> (hecke_operator n k f --> Cx(&0)) at_im_posinfinity`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[hecke_operator] THEN
  MATCH_MP_TAC LIM_NULL_COMPLEX_LMUL THEN
  SUBGOAL_THEN
   `Cx(&0) = vsum (hecke_matrices n) (\g:int^2^2. Cx(&0))`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM COMPLEX_VEC_0; VSUM_0]; ALL_TAC] THEN
  MATCH_MP_TAC LIM_VSUM THEN ASM_SIMP_TAC[FINITE_HECKE_MATRICES] THEN
  REWRITE_TAC[FORALL_RING_MAT2] THEN ASM_SIMP_TAC[IN_HECKE_MATRICES_MAT2] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`k:int`; `a:int`; `b:int`; `d:int`; `f:complex->complex`; `Cx(&0)`]
   LIM_MODULAR_SLASH_UPPER_TRIANGULAR) THEN
  ASM_REWRITE_TAC[complex_div; COMPLEX_MUL_LZERO; ETA_AX] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_INT_ARITH_TAC);;

let HECKE_OPERATOR_MODULAR_FORMS = prove
 (`!n k f. ~(n = 0) /\
           f IN modular_forms k (group_carrier modular_group)
           ==> hecke_operator n k f IN
               modular_forms k (group_carrier modular_group)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[MODULAR_FORMS_LEVEL_ONE] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[HOLOMORPHIC_ON_HECKE_OPERATOR];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC MODULAR_SLASH_HECKE_OPERATOR THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC EVENTUALLY_BOUNDED_HECKE_OPERATOR THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]]);;

let HECKE_OPERATOR_CUSP_FORMS = prove
 (`!n k f. ~(n = 0) /\
           f IN cusp_forms k (group_carrier modular_group)
           ==> hecke_operator n k f IN
               cusp_forms k (group_carrier modular_group)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[CUSP_FORMS_LEVEL_ONE] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[HOLOMORPHIC_ON_HECKE_OPERATOR];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC MODULAR_SLASH_HECKE_OPERATOR THEN
    ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[LIM_NULL_HECKE_OPERATOR]]);;

(* ------------------------------------------------------------------------- *)
(* The operator T_n of weight k on coefficient sequences:                    *)
(* hecke_coefficient n k c m is the sum over the common divisors d of n and  *)
(* m of d^(k-1) c((n DIV d) * (m DIV d)). HECKE_COEFFICIENT_1 and            *)
(* HECKE_COEFFICIENT_0 are about the operator T_1 and about the zero         *)
(* sequence, while HECKE_COEFFICIENT_AT_1 and HECKE_COEFFICIENT_AT_0 give    *)
(* the terms of index m = 1 and m = 0.                                       *)
(* ------------------------------------------------------------------------- *)

let hecke_coefficient = new_definition
 `hecke_coefficient n (k:int) (c:num->complex) m =
        vsum {d | d divides n /\ d divides m}
             (\d. complex_zpow (Cx(&d)) (k - &1) *
                  c((n DIV d) * (m DIV d)))`;;

let HECKE_COEFFICIENT_SYM = prove
 (`!n k c m. hecke_coefficient n k c m = hecke_coefficient m k c n`,
  REPEAT GEN_TAC THEN REWRITE_TAC[hecke_coefficient] THEN
  GEN_REWRITE_TAC (RAND_CONV o ONCE_DEPTH_CONV) [CONJ_SYM] THEN
  GEN_REWRITE_TAC (RAND_CONV o ONCE_DEPTH_CONV) [MULT_SYM] THEN
  REFL_TAC);;

let HECKE_COEFFICIENT_1 = prove
 (`!k c. hecke_coefficient 1 k c = c`,
  REWRITE_TAC[FUN_EQ_THM; hecke_coefficient] THEN
  SUBGOAL_THEN `!m. {d | d divides 1 /\ d divides m} = {1}`
   (fun th -> REWRITE_TAC[th])
  THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING; DIVIDES_ONE] THEN
    MESON_TAC[DIVIDES_1];
    REWRITE_TAC[VSUM_SING; DIV_1; MULT_CLAUSES; COMPLEX_ZPOW_ONE;
                COMPLEX_MUL_LID]]);;

let HECKE_COEFFICIENT_AT_1 = prove
 (`!n k c. hecke_coefficient n k c 1 = c n`,
  ONCE_REWRITE_TAC[HECKE_COEFFICIENT_SYM] THEN
  REWRITE_TAC[HECKE_COEFFICIENT_1]);;

let HECKE_COEFFICIENT_AT_0 = prove
 (`!n k c. ~(n = 0)
           ==> hecke_coefficient n k c 0 =
               vsum {d | d divides n} (\d. complex_zpow (Cx(&d)) (k - &1)) *
               c 0`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[hecke_coefficient; DIVIDES_0; DIV_0; MULT_CLAUSES] THEN
  ASM_SIMP_TAC[VSUM_COMPLEX_RMUL; FINITE_DIVISORS]);;

let HECKE_COEFFICIENT_0 = prove
 (`!n k m. hecke_coefficient n k (\i. Cx(&0)) m = Cx(&0)`,
  REWRITE_TAC[hecke_coefficient; COMPLEX_MUL_RZERO] THEN
  REWRITE_TAC[GSYM COMPLEX_VEC_0; VSUM_0]);;

let HECKE_COEFFICIENT_ADD = prove
 (`!n k c1 c2 m.
        ~(n = 0)
        ==> hecke_coefficient n k (\i. c1 i + c2 i) m =
            hecke_coefficient n k c1 m + hecke_coefficient n k c2 m`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[hecke_coefficient] THEN
  ASM_SIMP_TAC[GSYM VSUM_ADD; FINITE_COMMON_DIVISORS_EQ] THEN
  REWRITE_TAC[COMPLEX_ADD_LDISTRIB]);;

let HECKE_COEFFICIENT_CMUL = prove
 (`!n k a c m.
        ~(n = 0)
        ==> hecke_coefficient n k (\i. a * c i) m =
            a * hecke_coefficient n k c m`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[hecke_coefficient] THEN
  ASM_SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; FINITE_COMMON_DIVISORS_EQ] THEN
  REWRITE_TAC[COMPLEX_MUL_AC]);;

let HECKE_COEFFICIENT_NEG = prove
 (`!n k c m.
        hecke_coefficient n k (\i. --(c i)) m =
        --(hecke_coefficient n k c m)`,
  REWRITE_TAC[hecke_coefficient; COMPLEX_MUL_RNEG; VSUM_NEG]);;

let HECKE_COEFFICIENT_SUB = prove
 (`!n k c1 c2 m.
        ~(n = 0)
        ==> hecke_coefficient n k (\i. c1 i - c2 i) m =
            hecke_coefficient n k c1 m - hecke_coefficient n k c2 m`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[hecke_coefficient] THEN
  ASM_SIMP_TAC[GSYM VSUM_SUB; FINITE_COMMON_DIVISORS_EQ] THEN
  REWRITE_TAC[COMPLEX_SUB_LDISTRIB]);;

let HECKE_COEFFICIENT_VSUM = prove
 (`!n k (c:A->num->complex) s m.
        ~(n = 0) /\ FINITE s
        ==> hecke_coefficient n k (\i. vsum s (\j. c j i)) m =
            vsum s (\j. hecke_coefficient n k (c j) m)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[hecke_coefficient] THEN
  ASM_SIMP_TAC[GSYM VSUM_COMPLEX_LMUL] THEN
  W(MP_TAC o PART_MATCH (lhs o rand) VSUM_SWAP o lhs o snd) THEN
  ASM_SIMP_TAC[FINITE_COMMON_DIVISORS_EQ]);;

let HECKE_COEFFICIENT_PRIME_POWER = prove
 (`!p j k c m.
        prime p /\ ~(j = 0)
        ==> hecke_coefficient (p EXP j) k c m =
            c(p EXP j * m) +
            (if p divides m
             then complex_zpow (Cx(&p)) (k - &1) *
                  hecke_coefficient (p EXP (j - 1)) k c (m DIV p)
             else Cx(&0))`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  MP_TAC(SPEC `j:num` num_CASES) THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST1_TAC
    (X_CHOOSE_THEN `i:num` SUBST1_TAC)) THEN
  REWRITE_TAC[NOT_SUC; SUC_SUB1] THEN
  SUBGOAL_THEN `~(p = 0) /\ 2 <= p` STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[hecke_coefficient] THEN COND_CASES_TAC THENL
   [ALL_TAC;
    SUBGOAL_THEN `{d | d divides p EXP SUC i /\ d divides m} = {1}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING] THEN X_GEN_TAC `d:num` THEN
      EQ_TAC THENL [ALL_TAC; SIMP_TAC[DIVIDES_1]] THEN
      ASM_SIMP_TAC[DIVIDES_PRIMEPOW] THEN
      DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `e:num` STRIP_ASSUME_TAC)
        MP_TAC) THEN
      ASM_REWRITE_TAC[] THEN ASM_CASES_TAC `e = 0` THEN
      ASM_REWRITE_TAC[EXP] THEN DISCH_TAC THEN
      UNDISCH_TAC `~(p divides m)` THEN
      MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN
      MATCH_MP_TAC DIVIDES_TRANS THEN EXISTS_TAC `p EXP e` THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `p EXP e = p * p EXP (e - 1)` SUBST1_TAC THENL
       [REWRITE_TAC[GSYM(CONJUNCT2 EXP)] THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
        REWRITE_TAC[NUMBER_RULE `!p x:num. p divides p * x`]];
      REWRITE_TAC[VSUM_SING; DIV_1; COMPLEX_ZPOW_ONE; COMPLEX_MUL_LID;
                  COMPLEX_ADD_RID]]] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `q:num` SUBST_ALL_TAC o
    REWRITE_RULE[divides]) THEN
  ASM_SIMP_TAC[DIV_MULT] THEN
  SUBGOAL_THEN
   `{d | d divides p EXP SUC i /\ d divides p * q} =
    1 INSERT IMAGE (\b. p * b) {b | b divides p EXP i /\ b divides q}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INSERT; IN_IMAGE] THEN
    X_GEN_TAC `d:num` THEN EQ_TAC THENL
     [ASM_SIMP_TAC[DIVIDES_PRIMEPOW] THEN
      DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `e:num` STRIP_ASSUME_TAC)
        MP_TAC) THEN
      ASM_REWRITE_TAC[] THEN ASM_CASES_TAC `e = 0` THEN
      ASM_REWRITE_TAC[EXP] THEN
      SUBGOAL_THEN `p EXP e = p * p EXP (e - 1)` SUBST1_TAC THENL
       [REWRITE_TAC[GSYM(CONJUNCT2 EXP)] THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
        ALL_TAC] THEN
      ASM_SIMP_TAC[DIVIDES_LMUL2_EQ] THEN DISCH_TAC THEN DISJ2_TAC THEN
      EXISTS_TAC `p EXP (e - 1)` THEN ASM_REWRITE_TAC[] THEN
      EXISTS_TAC `e - 1` THEN ASM_ARITH_TAC;
      STRIP_TAC THEN ASM_REWRITE_TAC[DIVIDES_1; EXP] THEN
      ASM_SIMP_TAC[DIVIDES_LMUL2_EQ]];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE {b | b divides p EXP i /\ b divides q}`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[FINITE_COMMON_DIVISORS_EQ; EXP_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN
   `~(1 IN IMAGE (\b. p * b) {b | b divides p EXP i /\ b divides q})`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_IMAGE; NOT_EXISTS_THM] THEN ONCE_REWRITE_TAC[EQ_SYM_EQ] THEN
    REWRITE_TAC[MULT_EQ_1] THEN GEN_TAC THEN
    MATCH_MP_TAC(TAUT `~a ==> ~(a /\ b)`) THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[VSUM_CLAUSES; FINITE_IMAGE] THEN
  REWRITE_TAC[DIV_1; COMPLEX_ZPOW_ONE; COMPLEX_MUL_LID] THEN
  AP_TERM_TAC THEN
  W(MP_TAC o PART_MATCH (lhs o rand) VSUM_IMAGE o lhs o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[EQ_MULT_LCANCEL] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[GSYM VSUM_COMPLEX_LMUL] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `b:num` THEN
  REWRITE_TAC[IN_ELIM_THM; o_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(b = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `0 divides p EXP i` THEN
    ASM_REWRITE_TAC[DIVIDES_ZERO; EXP_EQ_0];
    ALL_TAC] THEN
  ASM_SIMP_TAC[EXP; DIV_MULT2] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_MUL; CX_MUL; COMPLEX_ZPOW_MUL] THEN
  REWRITE_TAC[COMPLEX_MUL_AC]);;

let HECKE_COEFFICIENT_PRIME = prove
 (`!p k c m.
        prime p
        ==> hecke_coefficient p k c m =
            c(p * m) +
            (if p divides m
             then complex_zpow (Cx(&p)) (k - &1) * c(m DIV p)
             else Cx(&0))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`p:num`; `1`; `k:int`; `c:num->complex`; `m:num`]
    HECKE_COEFFICIENT_PRIME_POWER) THEN
  ASM_REWRITE_TAC[ARITH_EQ; EXP_1; SUB_REFL; EXP; HECKE_COEFFICIENT_1]);;

(* ------------------------------------------------------------------------- *)
(* The q-expansion of T_n f for a function f with a q-series on the upper    *)
(* half-plane. For a d = n, the sum over b < d of f((a z + b) / d) is d      *)
(* times the sum of c(d j) q^(a j).                                          *)
(* ------------------------------------------------------------------------- *)

let QSERIES_HECKE_ROW = prove
 (`!a d f c z.
        ~(a = 0) /\ ~(d = 0) /\
        (!w. w IN upper_halfplane
             ==> ((\m. c m * nome (&1) w pow m) sums f w) (from 0)) /\
        z IN upper_halfplane
        ==> ((\j. Cx(&d) * c(d * j) * nome (&1) z pow (a * j)) sums
             vsum {b | b < d} (\b. f((Cx(&a) * z + Cx(&b)) / Cx(&d))))
            (from 0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\b m. (c:num->complex) m *
           nome (&1) ((Cx(&a) * z + Cx(&b)) / Cx(&d)) pow m`;
    `\b. (f:complex->complex)((Cx(&a) * z + Cx(&b)) / Cx(&d))`;
    `from 0`; `{b | b < d:num}`] SERIES_VSUM_FINITE) THEN
  REWRITE_TAC[FINITE_NUMSEG_LT] THEN ANTS_TAC THENL
   [X_GEN_TAC `b:num` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC[IN_UPPER_HALFPLANE; IM_DIV_CX; IM_ADD; IM_MUL_CX; IM_CX;
                REAL_ADD_RID] THEN
    MATCH_MP_TAC REAL_LT_DIV THEN
    ASM_SIMP_TAC[REAL_LT_MUL; REAL_OF_NUM_LT; LT_NZ;
                 GSYM IN_UPPER_HALFPLANE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!b m. nome (&1) ((Cx(&a) * z + Cx(&b)) / Cx(&d)) pow m =
          nome (&1) (Cx(&a) * z / Cx(&d)) pow m *
          cexp(Cx(&2) * Cx pi * ii * Cx(&m / &d)) pow b`
   (fun th -> REWRITE_TAC[th])
  THENL
   [REPEAT GEN_TAC THEN
    REWRITE_TAC[nome; COMPLEX_DIV_1; GSYM CEXP_N; GSYM CEXP_ADD] THEN
    AP_TERM_TAC THEN REWRITE_TAC[CX_DIV; complex_div] THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  SIMP_TAC[VSUM_COMPLEX_LMUL; FINITE_NUMSEG_LT] THEN
  ASM_SIMP_TAC[VSUM_COMPLEX_ROOT_UNITY] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`\j. Cx(&d) * (c:num->complex)(d * j) *
         nome (&1) (Cx(&a) * z / Cx(&d)) pow (d * j)`;
    `vsum {b | b < d}
          (\b. (f:complex->complex)((Cx(&a) * z + Cx(&b)) / Cx(&d)))`;
    `d:num`] SERIES_DILATION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o fst o EQ_IMP_RULE) THEN
  ANTS_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP
      (REWRITE_RULE[IMP_CONJ_ALT] SUMS_EQ)) THEN
    X_GEN_TAC `m:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    COND_CASES_TAC THEN REWRITE_TAC[COMPLEX_MUL_RZERO; COMPLEX_VEC_0] THEN
    UNDISCH_TAC `(d:num) divides m` THEN REWRITE_TAC[DIVIDES_DIV_MULT] THEN
    DISCH_THEN(SUBST1_TAC o ONCE_REWRITE_RULE[MULT_SYM]) THEN
    CONV_TAC COMPLEX_RING;
    DISCH_THEN(MATCH_MP_TAC o MATCH_MP
      (REWRITE_RULE[IMP_CONJ_ALT] SUMS_EQ)) THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[nome; COMPLEX_DIV_1; GSYM CEXP_N] THEN AP_TERM_TAC THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_MUL; CX_MUL] THEN UNDISCH_TAC `~(d = 0)` THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_EQ; GSYM CX_INJ] THEN
    CONV_TAC COMPLEX_FIELD]);;

let HECKE_OPERATOR_QSERIES = prove
 (`!n k f c.
        ~(n = 0) /\
        (!w. w IN upper_halfplane
             ==> ((\m. c m * nome (&1) w pow m) sums f w) (from 0))
        ==> !z. z IN upper_halfplane
                ==> ((\m. hecke_coefficient n k c m * nome (&1) z pow m) sums
                     hecke_operator n k f z) (from 0)`,
  let lemma = prove
   (`!a d k. ~(d = 0)
             ==> complex_zpow (Cx(&(a * d))) (k - &1) *
                 inv(complex_zpow (Cx(&d)) k) * Cx(&d) =
                 complex_zpow (Cx(&a)) (k - &1)`,
    REPEAT STRIP_TAC THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_MUL; CX_MUL; COMPLEX_ZPOW_MUL] THEN
    SUBGOAL_THEN
     `complex_zpow (Cx(&d)) k = complex_zpow (Cx(&d)) (k - &1) * Cx(&d)`
    SUBST1_TAC THENL
     [GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
       [INT_ARITH `k:int = (k - &1) + &1`] THEN
      ASM_SIMP_TAC[COMPLEX_ZPOW_ADD; CX_INJ; REAL_OF_NUM_EQ;
                   COMPLEX_ZPOW_1];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `~(Cx(&d) = Cx(&0)) /\
      ~(complex_zpow (Cx(&d)) (k - &1) = Cx(&0))`
    MP_TAC THENL
     [ASM_REWRITE_TAC[COMPLEX_ZPOW_EQ_0; CX_INJ; REAL_OF_NUM_EQ];
      CONV_TAC COMPLEX_FIELD]) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[HECKE_OPERATOR_EXPLICIT; GSYM VSUM_COMPLEX_LMUL;
               FINITE_DIVISORS] THEN
  SUBGOAL_THEN
   `!m. hecke_coefficient n k c m * nome (&1) z pow m =
        vsum {a | a divides n}
             (\a. if a divides m
                  then complex_zpow (Cx(&a)) (k - &1) *
                       c((n DIV a) * (m DIV a)) * nome (&1) z pow m
                  else vec 0)`
  (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN
    REWRITE_TAC[hecke_coefficient; GSYM VSUM_RESTRICT_SET; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[GSYM VSUM_COMPLEX_RMUL; FINITE_COMMON_DIVISORS_EQ] THEN
    REWRITE_TAC[COMPLEX_MUL_ASSOC];
    ALL_TAC] THEN
  MATCH_MP_TAC SERIES_VSUM_FINITE THEN ASM_SIMP_TAC[FINITE_DIVISORS] THEN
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
  MATCH_MP_TAC SUMS_EQ THEN
  EXISTS_TAC
   `\m. if a divides m
        then (\j. complex_zpow (Cx(&a)) (k - &1) *
                  (c:num->complex)(n DIV a * j) *
                  nome (&1) z pow (a * j)) (m DIV a)
        else vec 0` THEN
  CONJ_TAC THENL
   [X_GEN_TAC `m:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN
    UNDISCH_TAC `(a:num) divides m` THEN REWRITE_TAC[DIVIDES_DIV_MULT] THEN
    DISCH_THEN(SUBST1_TAC o ONCE_REWRITE_RULE[MULT_SYM]) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  GEN_REWRITE_TAC I [MATCH_MP SERIES_DILATION (ASSUME `~(a = 0)`)] THEN
  MP_TAC(ISPECL [`a:num`; `n DIV a`; `f:complex->complex`; `c:num->complex`;
                 `z:complex`] QSERIES_HECKE_ROW) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC
   `complex_zpow (Cx(&n)) (k - &1) *
    inv(complex_zpow (Cx(&(n DIV a))) k)` o
   MATCH_MP SERIES_COMPLEX_LMUL) THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN BINOP_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `j:num` THEN
    MP_TAC(SPECL [`a:num`; `n DIV a`; `k:int`] lemma) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[COMPLEX_MUL_AC];
    REWRITE_TAC[complex_div; COMPLEX_MUL_AC]]);;

let QCOEFFICIENT_HECKE_OPERATOR_QSERIES = prove
 (`!n k f c.
        ~(n = 0) /\
        (!w. w IN upper_halfplane
             ==> ((\m. c m * nome (&1) w pow m) sums f w) (from 0))
        ==> qcoefficient (&1) (hecke_operator n k f) =
            hecke_coefficient n k c`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC QCOEFFICIENT_UNIQUE THEN
  EXISTS_TAC `&0` THEN REWRITE_TAC[REAL_LT_01; GSYM IN_UPPER_HALFPLANE] THEN
  MATCH_MP_TAC HECKE_OPERATOR_QSERIES THEN ASM_REWRITE_TAC[]);;

let QCOEFFICIENT_HECKE_OPERATOR = prove
 (`!n k f. ~(n = 0) /\
           f IN modular_forms k (group_carrier modular_group)
           ==> qcoefficient (&1) (hecke_operator n k f) =
               hecke_coefficient n k (qcoefficient (&1) f)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC QCOEFFICIENT_HECKE_OPERATOR_QSERIES THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MODULAR_FORMS_QSERIES THEN
  MAP_EVERY EXISTS_TAC [`k:int`; `group_carrier modular_group`] THEN
  ASM_REWRITE_TAC[MODULAR_GROUP_GENERATORS]);;

(* ------------------------------------------------------------------------- *)
(* On coefficient sequences: T_p T_(p^r) = T_(p^(r+1)) + p^(k-1) T_(p^(r-1)) *)
(* for a prime p and r >= 1; T_m T_n = T_(m n) for coprime m and n (by the   *)
(* bijection (a,b) |-> a b between pairs of divisors); and T_m T_n = T_n T_m *)
(* (first for powers of one prime, by the recursion, then by induction on    *)
(* m, splitting off the powers of a prime factor).                           *)
(* ------------------------------------------------------------------------- *)

let HECKE_COEFFICIENT_PRIME_POWER_RECURSION = prove
 (`!p r k c m.
        prime p /\ 1 <= r
        ==> hecke_coefficient p k (hecke_coefficient (p EXP r) k c) m =
            hecke_coefficient (p EXP (r + 1)) k c m +
            complex_zpow (Cx(&p)) (k - &1) *
            hecke_coefficient (p EXP (r - 1)) k c m`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  MP_TAC(SPECL
   [`p:num`; `k:int`; `hecke_coefficient (p EXP r) k c`; `m:num`]
   HECKE_COEFFICIENT_PRIME) THEN
  MP_TAC(SPECL [`p:num`; `r + 1`; `k:int`; `c:num->complex`; `m:num`]
    HECKE_COEFFICIENT_PRIME_POWER) THEN
  MP_TAC(SPECL [`p:num`; `r:num`; `k:int`; `c:num->complex`; `p * m:num`]
    HECKE_COEFFICIENT_PRIME_POWER) THEN
  ASM_SIMP_TAC[ADD_SUB; ARITH_RULE `1 <= r ==> ~(r = 0)`; ADD_EQ_0; ARITH_EQ;
               DIVIDES_RMUL; DIVIDES_REFL; DIV_MULT] THEN
  REPEAT(DISCH_THEN SUBST1_TAC) THEN
  REWRITE_TAC[GSYM ADD1; EXP; MULT_AC] THEN
  COND_CASES_TAC THEN CONV_TAC COMPLEX_RING);;

let HECKE_COEFFICIENT_MUL_COPRIME = prove
 (`!m n k c.
        coprime(m,n)
        ==> hecke_coefficient m k (hecke_coefficient n k c) =
            hecke_coefficient (m * n) k c`,
  let lemma0 = prove
   (`!x d q. ~(d = 0) /\ x = d * q ==> x DIV d = q`,
    SIMP_TAC[DIV_MULT]) in
  let lemma1 = prove
   (`!m n j a b k (c:num->complex).
          ~(m = 0) /\ ~(n = 0) /\ coprime(m,n) /\
          (a divides m /\ a divides j) /\
          (b divides n /\ b divides (m DIV a) * (j DIV a))
          ==> (a * b divides m * n /\ a * b divides j) /\
              gcd(a * b,m) = a /\ (a * b) DIV gcd(a * b,m) = b /\
              complex_zpow (Cx(&(a * b))) (k - &1) *
              c((m * n) DIV (a * b) * j DIV (a * b)) =
              complex_zpow (Cx(&a)) (k - &1) *
              complex_zpow (Cx(&b)) (k - &1) *
              c(n DIV b * ((m DIV a) * (j DIV a)) DIV b)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    UNDISCH_TAC `(a:num) divides m` THEN
    DISCH_THEN(X_CHOOSE_THEN `m1:num` SUBST_ALL_TAC o
      REWRITE_RULE[divides]) THEN
    UNDISCH_TAC `(b:num) divides n` THEN
    DISCH_THEN(X_CHOOSE_THEN `n1:num` SUBST_ALL_TAC o
      REWRITE_RULE[divides]) THEN
    UNDISCH_TAC `(a:num) divides j` THEN
    DISCH_THEN(X_CHOOSE_THEN `j1:num` SUBST_ALL_TAC o
      REWRITE_RULE[divides]) THEN
    SUBGOAL_THEN `~(a = 0) /\ ~(m1 = 0) /\ ~(b = 0) /\ ~(n1 = 0)`
    STRIP_ASSUME_TAC THENL
     [RULE_ASSUM_TAC(REWRITE_RULE[MULT_EQ_0; DE_MORGAN_THM]) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    UNDISCH_TAC `b divides ((a * m1) DIV a) * ((a * j1) DIV a)` THEN
    ASM_SIMP_TAC[DIV_MULT] THEN DISCH_TAC THEN
    SUBGOAL_THEN `b divides j1` MP_TAC THENL
     [MATCH_MP_TAC(NUMBER_RULE
       `!a m1 b n1 j1:num. coprime(a * m1,b * n1) /\ b divides m1 * j1
                           ==> b divides j1`) THEN
      MAP_EVERY EXISTS_TAC [`a:num`; `m1:num`; `n1:num`] THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `j2:num` SUBST_ALL_TAC o
        REWRITE_RULE[divides])] THEN
    SUBGOAL_THEN `gcd(a * b,a * m1) = a` SUBST1_TAC THENL
     [REWRITE_TAC[GCD_LMUL] THEN
      SUBGOAL_THEN `coprime(b:num,m1)` MP_TAC THENL
       [UNDISCH_TAC `coprime(a * m1:num,b * n1)` THEN
        CONV_TAC NUMBER_RULE;
        SIMP_TAC[COPRIME_GCD; MULT_CLAUSES]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `((a * m1) * (b * n1)) DIV (a * b) = m1 * n1 /\
      (a * b * j2) DIV (a * b) = j2 /\
      (a * b) DIV a = b /\ (b * n1) DIV b = n1 /\ (a * m1) DIV a = m1 /\
      (a * b * j2) DIV a = b * j2 /\
      (m1 * (b * j2)) DIV b = m1 * j2`
    (fun th -> REWRITE_TAC[th]) THENL
     [REPEAT CONJ_TAC THEN MATCH_MP_TAC lemma0 THEN
      ASM_REWRITE_TAC[MULT_EQ_0] THEN REWRITE_TAC[MULT_AC];
      ALL_TAC] THEN
    REWRITE_TAC[NUMBER_RULE
                 `!a b m1 n1:num. a * b divides (a * m1) * (b * n1)`;
                NUMBER_RULE `!a b j2:num. a * b divides a * b * j2`] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_MUL; CX_MUL; COMPLEX_ZPOW_MUL] THEN
    REWRITE_TAC[MULT_AC] THEN REWRITE_TAC[COMPLEX_MUL_ASSOC]) in
  let lemma3 = prove
   (`!x y. ~(y = 0)
           ==> ?x1 y1. ~(gcd(x,y) = 0) /\ x = gcd(x,y) * x1 /\
                       y = gcd(x,y) * y1 /\ coprime(x1,y1)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`x:num`; `y:num`] GCD_COPRIME_EXISTS) THEN
    REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN
    ASM_REWRITE_TAC[GCD_ZERO] THEN MESON_TAC[MULT_SYM]) in
  let lemma2 = prove
   (`!m n j e.
          ~(m = 0) /\ ~(n = 0) /\ coprime(m,n) /\
          e divides m * n /\ e divides j
          ==> ((gcd(e,m) divides m /\ gcd(e,m) divides j) /\
               e DIV gcd(e,m) divides n /\
               e DIV gcd(e,m) divides (m DIV gcd(e,m)) * (j DIV gcd(e,m))) /\
              gcd(e,m) * e DIV gcd(e,m) = e`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPECL [`e:num`; `m:num`] lemma3) THEN
    ASM_REWRITE_TAC[] THEN
    ABBREV_TAC `g = gcd(e:num,m)` THEN
    DISCH_THEN(X_CHOOSE_THEN `e1:num` (X_CHOOSE_THEN `m1:num`
      STRIP_ASSUME_TAC)) THEN
    UNDISCH_TAC `(e:num) divides j` THEN
    DISCH_THEN(X_CHOOSE_THEN `j3:num` SUBST_ALL_TAC o
      REWRITE_RULE[divides]) THEN
    SUBGOAL_THEN `e DIV g = e1 /\ m DIV g = m1 /\ (e * j3) DIV g = e1 * j3`
    (fun th -> REWRITE_TAC[th]) THENL
     [REPEAT CONJ_TAC THEN MATCH_MP_TAC lemma0 THEN
      ASM_REWRITE_TAC[] THEN REWRITE_TAC[MULT_AC];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[NUMBER_RULE `!g m1:num. g divides g * m1`;
                NUMBER_RULE `!g e1 j3:num. g divides (g * e1) * j3`;
                NUMBER_RULE `!m1 e1 j3:num. e1 divides m1 * e1 * j3`] THEN
    UNDISCH_TAC `(e:num) divides m * n` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GSYM MULT_ASSOC] THEN ASM_SIMP_TAC[DIVIDES_LMUL2_EQ] THEN
    UNDISCH_TAC `coprime(e1:num,m1)` THEN CONV_TAC NUMBER_RULE) in
  REPEAT GEN_TAC THEN
  ASM_CASES_TAC `m = 0` THENL
   [ASM_REWRITE_TAC[COPRIME_0] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[HECKE_COEFFICIENT_1; MULT_CLAUSES];
    ALL_TAC] THEN
  ASM_CASES_TAC `n = 0` THENL
   [ASM_REWRITE_TAC[COPRIME_0] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[HECKE_COEFFICIENT_1; MULT_CLAUSES];
    ALL_TAC] THEN
  DISCH_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `j:num` THEN
  REWRITE_TAC[hecke_coefficient] THEN
  ASM_SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; FINITE_COMMON_DIVISORS_EQ] THEN
  W(MP_TAC o PART_MATCH (lhs o rand) VSUM_VSUM_PRODUCT o lhs o snd) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FINITE_COMMON_DIVISORS_EQ; IN_ELIM_THM];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC VSUM_EQ_GENERAL_INVERSES THEN
  EXISTS_TAC `\(a:num,b:num). a * b` THEN
  EXISTS_TAC `\e:num. gcd(e,m),e DIV gcd(e,m)` THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN REWRITE_TAC[IN_ELIM_PAIR_THM] THEN
  REWRITE_TAC[IN_ELIM_THM; PAIR_EQ] THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC lemma2 THEN
    ASM_REWRITE_TAC[];
    REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[GSYM CONJ_ASSOC] THEN
    MATCH_MP_TAC(REWRITE_RULE[GSYM CONJ_ASSOC] lemma1) THEN
    ASM_REWRITE_TAC[]]);;

let HECKE_COEFFICIENT_COMMUTE = prove
 (`!m n k c.
        ~(m = 0) /\ ~(n = 0)
        ==> hecke_coefficient m k (hecke_coefficient n k c) =
            hecke_coefficient n k (hecke_coefficient m k c)`,
  let lemma1 = prove
   (`!p r k c.
          prime p
          ==> hecke_coefficient (p EXP (r + 2)) k c =
              \j. hecke_coefficient p k
                    (hecke_coefficient (p EXP (r + 1)) k c) j -
                  complex_zpow (Cx(&p)) (k - &1) *
                  hecke_coefficient (p EXP r) k c j`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `j:num` THEN
    MP_TAC(SPECL [`p:num`; `r + 1`; `k:int`; `c:num->complex`; `j:num`]
      HECKE_COEFFICIENT_PRIME_POWER_RECURSION) THEN
    ASM_REWRITE_TAC[ARITH_RULE `1 <= r + 1`; ADD_SUB;
                    ARITH_RULE `(r + 1) + 1 = r + 2`] THEN
    CONV_TAC COMPLEX_RING) in
  let lemma2 = prove
   (`!n k a x y j.
          ~(n = 0)
          ==> hecke_coefficient n k (\i. x i - a * y i) j =
              hecke_coefficient n k x j - a * hecke_coefficient n k y j`,
    SIMP_TAC[HECKE_COEFFICIENT_SUB; HECKE_COEFFICIENT_CMUL; ETA_AX]) in
  let lemma3 = prove
   (`!p k. prime p
           ==> !r c. hecke_coefficient p k
                       (hecke_coefficient (p EXP r) k c) =
                     hecke_coefficient (p EXP r) k
                       (hecke_coefficient p k c)`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
     [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!r. (!c. hecke_coefficient p k (hecke_coefficient (p EXP r) k c) =
               hecke_coefficient (p EXP r) k (hecke_coefficient p k c)) /\
          (!c. hecke_coefficient p k
                 (hecke_coefficient (p EXP (r + 1)) k c) =
               hecke_coefficient (p EXP (r + 1)) k
                 (hecke_coefficient p k c))`
     (fun th -> REWRITE_TAC[th]) THEN
    INDUCT_TAC THENL
     [REWRITE_TAC[EXP; ADD_CLAUSES; EXP_1; HECKE_COEFFICIENT_1];
      ALL_TAC] THEN
    FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC) THEN
    ASM_REWRITE_TAC[ADD1] THEN
    REWRITE_TAC[ARITH_RULE `(r + 1) + 1 = r + 2`] THEN
    ASM_SIMP_TAC[lemma1] THEN
    X_GEN_TAC `c:num->complex` THEN REWRITE_TAC[FUN_EQ_THM] THEN
    X_GEN_TAC `j:num` THEN
    ASM_SIMP_TAC[lemma2; ETA_AX]) in
  let lemma4 = prove
   (`!p k a b c.
          prime p
          ==> hecke_coefficient (p EXP a) k
                (hecke_coefficient (p EXP b) k c) =
              hecke_coefficient (p EXP b) k
                (hecke_coefficient (p EXP a) k c)`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `~(p = 0) /\ ~(p EXP a = 0)` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[PRIME_0; EXP_EQ_0]; ALL_TAC] THEN
    SPEC_TAC(`c:num->complex`,`c:num->complex`) THEN
    SUBGOAL_THEN
     `!b. (!c. hecke_coefficient (p EXP a) k
                 (hecke_coefficient (p EXP b) k c) =
               hecke_coefficient (p EXP b) k
                 (hecke_coefficient (p EXP a) k c)) /\
          (!c. hecke_coefficient (p EXP a) k
                 (hecke_coefficient (p EXP (b + 1)) k c) =
               hecke_coefficient (p EXP (b + 1)) k
                 (hecke_coefficient (p EXP a) k c))`
     (fun th -> REWRITE_TAC[th]) THEN
    INDUCT_TAC THENL
     [REWRITE_TAC[EXP; ADD_CLAUSES; EXP_1; HECKE_COEFFICIENT_1] THEN
      ASM_SIMP_TAC[lemma3];
      ALL_TAC] THEN
    FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC) THEN
    ASM_REWRITE_TAC[ADD1] THEN
    REWRITE_TAC[ARITH_RULE `(b + 1) + 1 = b + 2`] THEN
    ASM_SIMP_TAC[lemma1] THEN
    X_GEN_TAC `c:num->complex` THEN REWRITE_TAC[FUN_EQ_THM] THEN
    X_GEN_TAC `j:num` THEN
    ASM_SIMP_TAC[lemma2; ETA_AX] THEN
    ASM_SIMP_TAC[GSYM lemma3]) in
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `m:num` THEN DISCH_TAC THEN DISCH_TAC THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN X_GEN_TAC `k:int` THEN
  ASM_CASES_TAC `m = 1` THENL
   [ASM_REWRITE_TAC[HECKE_COEFFICIENT_1]; ALL_TAC] THEN
  FIRST_ASSUM(X_CHOOSE_THEN `p:num` STRIP_ASSUME_TAC o
    MATCH_MP PRIME_FACTOR) THEN
  ABBREV_TAC `a = index p m` THEN ABBREV_TAC `b = index p n` THEN
  MP_TAC(SPECL [`m:num`; `p:num`] INDEX_DECOMPOSITION_PRIME) THEN
  MP_TAC(SPECL [`n:num`; `p:num`] INDEX_DECOMPOSITION_PRIME) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `n':num`
    (CONJUNCTS_THEN2 (SUBST_ALL_TAC o SYM) ASSUME_TAC)) THEN
  DISCH_THEN(X_CHOOSE_THEN `m':num`
    (CONJUNCTS_THEN2 (SUBST_ALL_TAC o SYM) ASSUME_TAC)) THEN
  SUBGOAL_THEN `~(p = 0) /\ ~(p EXP a = 0) /\ ~(p EXP b = 0) /\ 1 < p`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[EXP_EQ_0] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(m' = 0) /\ ~(n' = 0)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[MULT_CLAUSES]; ALL_TAC] THEN
  SUBGOAL_THEN `~(a = 0)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `p divides p EXP a * m'` THEN
    ASM_REWRITE_TAC[EXP; MULT_CLAUSES] THEN DISCH_TAC THEN
    SUBGOAL_THEN `p = 1` SUBST_ALL_TAC THENL
     [MATCH_MP_TAC(NUMBER_RULE
       `!p m:num. coprime(p,m) /\ p divides m ==> p = 1`) THEN
      EXISTS_TAC `m':num` THEN ASM_REWRITE_TAC[];
      UNDISCH_TAC `prime 1` THEN REWRITE_TAC[PRIME_1]];
    ALL_TAC] THEN
  SUBGOAL_THEN `m' < p EXP a * m'` ASSUME_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [ARITH_RULE `m' = 1 * m'`] THEN
    ASM_REWRITE_TAC[LT_MULT_RCANCEL] THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM(SPEC `a:num` EXP_ONE)] THEN
    ASM_REWRITE_TAC[EXP_MONO_LT];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `m':num`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `n':num`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o SPEC `k:int`) THEN
  SUBGOAL_THEN
   `coprime(m',p EXP b) /\ coprime(p EXP a,n') /\
    coprime(p EXP a,m') /\ coprime(p EXP b,n') /\
    coprime(p EXP b,m') /\ coprime(n',p EXP a)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[COPRIME_LEXP; COPRIME_REXP] THEN
    ASM_MESON_TAC[COPRIME_SYM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!c. hecke_coefficient (p EXP a * m') k c =
         hecke_coefficient (p EXP a) k (hecke_coefficient m' k c)) /\
    (!c. hecke_coefficient (p EXP b * n') k c =
         hecke_coefficient (p EXP b) k (hecke_coefficient n' k c))`
   (fun th -> REWRITE_TAC[th])
  THENL [ASM_SIMP_TAC[HECKE_COEFFICIENT_MUL_COPRIME]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x. hecke_coefficient m' k (hecke_coefficient (p EXP b) k x) =
         hecke_coefficient (p EXP b) k (hecke_coefficient m' k x)) /\
    (!x. hecke_coefficient (p EXP a) k (hecke_coefficient n' k x) =
         hecke_coefficient n' k (hecke_coefficient (p EXP a) k x))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[HECKE_COEFFICIENT_MUL_COPRIME] THEN REWRITE_TAC[MULT_AC];
    ALL_TAC] THEN
  MP_TAC(SPECL [`p:num`; `k:int`; `a:num`; `b:num`] lemma4) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The product formula: T_m T_n is the sum over the common divisors d of m   *)
(* and n of d^(k-1) T_((m DIV d) * (n DIV d)). At an index j > 0 both sides  *)
(* are the term of index 1 of T_j T_m T_n c, by commutativity and the        *)
(* symmetry of hecke_coefficient n k c m in n and m. At the index 0 the      *)
(* formula is the product formula for the sums of the powers of the          *)
(* divisors, which is its case for the constant sequence 1 at the index      *)
(* m n.                                                                      *)
(* ------------------------------------------------------------------------- *)

let HECKE_COEFFICIENT_MUL = prove
 (`!m n k c j.
        ~(m = 0) /\ ~(n = 0)
        ==> hecke_coefficient m k (hecke_coefficient n k c) j =
            vsum {d | d divides m /\ d divides n}
                 (\d. complex_zpow (Cx(&d)) (k - &1) *
                      hecke_coefficient ((m DIV d) * (n DIV d)) k c j)`,
  let lemma1 = prove
   (`!m n k c j.
          ~(m = 0) /\ ~(n = 0) /\ ~(j = 0)
          ==> hecke_coefficient m k (hecke_coefficient n k c) j =
              vsum {d | d divides m /\ d divides n}
                   (\d. complex_zpow (Cx(&d)) (k - &1) *
                        hecke_coefficient ((m DIV d) * (n DIV d)) k c j)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`j:num`; `k:int`; `hecke_coefficient m k (hecke_coefficient n k c)`]
     HECKE_COEFFICIENT_AT_1) THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(SPECL [`m:num`; `n:num`; `k:int`; `c:num->complex`]
      HECKE_COEFFICIENT_COMMUTE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(SPECL [`j:num`; `n:num`; `k:int`; `hecke_coefficient m k c`]
      HECKE_COEFFICIENT_COMMUTE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(SPECL [`j:num`; `m:num`; `k:int`; `c:num->complex`]
      HECKE_COEFFICIENT_COMMUTE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[HECKE_COEFFICIENT_AT_1] THEN
    GEN_REWRITE_TAC LAND_CONV [hecke_coefficient] THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `d:num` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN AP_TERM_TAC THEN
    MATCH_ACCEPT_TAC HECKE_COEFFICIENT_SYM) in
  let lemma2 = prove
   (`!x y k. x divides y
             ==> hecke_coefficient x k (\i. Cx(&1)) y =
                 vsum {d | d divides x}
                      (\d. complex_zpow (Cx(&d)) (k - &1))`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[hecke_coefficient; COMPLEX_MUL_RID] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
    ASM_MESON_TAC[DIVIDES_TRANS]) in
  let lemma3 = prove
   (`!m n k.
          ~(m = 0) /\ ~(n = 0)
          ==> vsum {d | d divides m} (\d. complex_zpow (Cx(&d)) (k - &1)) *
              vsum {d | d divides n} (\d. complex_zpow (Cx(&d)) (k - &1)) =
              vsum {d | d divides m /\ d divides n}
                   (\d. complex_zpow (Cx(&d)) (k - &1) *
                        vsum {e | e divides (m DIV d) * (n DIV d)}
                             (\e. complex_zpow (Cx(&e)) (k - &1)))`,
    REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`m:num`; `n:num`; `k:int`; `\i:num. Cx(&1)`; `m * n:num`]
      lemma1) THEN
    ASM_REWRITE_TAC[MULT_EQ_0] THEN
    MATCH_MP_TAC EQ_IMP THEN BINOP_TAC THENL
     [GEN_REWRITE_TAC LAND_CONV [hecke_coefficient] THEN
      ASM_SIMP_TAC[GSYM VSUM_COMPLEX_RMUL; FINITE_DIVISORS] THEN
      SUBGOAL_THEN
       `{d | d divides m /\ d divides m * n} = {d | d divides m}`
      SUBST1_TAC THENL
       [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN MESON_TAC[DIVIDES_RMUL];
        ALL_TAC] THEN
      MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `d:num` THEN
      REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      AP_TERM_TAC THEN MATCH_MP_TAC lemma2 THEN
      UNDISCH_TAC `(d:num) divides m` THEN
      DISCH_THEN(X_CHOOSE_THEN `q:num` SUBST_ALL_TAC o
        REWRITE_RULE[divides]) THEN
      SUBGOAL_THEN `~(d = 0)` ASSUME_TAC THENL
       [ASM_MESON_TAC[MULT_CLAUSES]; ALL_TAC] THEN
      ASM_SIMP_TAC[GSYM MULT_ASSOC; DIV_MULT] THEN
      CONV_TAC NUMBER_RULE;
      MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `d:num` THEN
      REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN REWRITE_TAC[] THEN
      AP_TERM_TAC THEN MATCH_MP_TAC lemma2 THEN
      UNDISCH_TAC `(d:num) divides m` THEN
      DISCH_THEN(X_CHOOSE_THEN `q:num` SUBST_ALL_TAC o
        REWRITE_RULE[divides]) THEN
      UNDISCH_TAC `(d:num) divides n` THEN
      DISCH_THEN(X_CHOOSE_THEN `r:num` SUBST_ALL_TAC o
        REWRITE_RULE[divides]) THEN
      SUBGOAL_THEN `~(d = 0)` ASSUME_TAC THENL
       [ASM_MESON_TAC[MULT_CLAUSES]; ALL_TAC] THEN
      ASM_SIMP_TAC[DIV_MULT] THEN CONV_TAC NUMBER_RULE]) in
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `j = 0` THENL
   [ALL_TAC; ASM_SIMP_TAC[lemma1]] THEN
  FIRST_X_ASSUM SUBST1_TAC THEN
  ASM_SIMP_TAC[HECKE_COEFFICIENT_AT_0; COMPLEX_MUL_ASSOC; lemma3] THEN
  ASM_SIMP_TAC[GSYM VSUM_COMPLEX_RMUL; FINITE_COMMON_DIVISORS_EQ] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `d:num` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM COMPLEX_MUL_ASSOC] THEN AP_TERM_TAC THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC HECKE_COEFFICIENT_AT_0 THEN
  UNDISCH_TAC `(d:num) divides m` THEN
  DISCH_THEN(X_CHOOSE_THEN `q:num` SUBST_ALL_TAC o
    REWRITE_RULE[divides]) THEN
  UNDISCH_TAC `(d:num) divides n` THEN
  DISCH_THEN(X_CHOOSE_THEN `r:num` SUBST_ALL_TAC o
    REWRITE_RULE[divides]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[MULT_EQ_0; DE_MORGAN_THM]) THEN
  ASM_SIMP_TAC[DIV_MULT; MULT_EQ_0]);;

let VSUM_DIVISORS_ZPOW_MUL = prove
 (`!m n i.
        ~(m = 0) /\ ~(n = 0)
        ==> vsum {d | d divides m} (\d. complex_zpow (Cx(&d)) i) *
            vsum {d | d divides n} (\d. complex_zpow (Cx(&d)) i) =
            vsum {d | d divides m /\ d divides n}
                 (\d. complex_zpow (Cx(&d)) i *
                      vsum {e | e divides (m DIV d) * (n DIV d)}
                           (\e. complex_zpow (Cx(&e)) i))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL
   [`m:num`; `n:num`; `i + &1:int`; `\j:num. Cx(&1)`; `0`]
   HECKE_COEFFICIENT_MUL) THEN
  ASM_SIMP_TAC[HECKE_COEFFICIENT_AT_0; INT_ARITH `(i + &1) - &1:int = i`;
               COMPLEX_MUL_RID] THEN
  DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `d:num` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN REWRITE_TAC[] THEN
  AP_TERM_TAC THEN
  MP_TAC(ISPECL [`m DIV d * n DIV d`; `i + &1:int`; `\j:num. Cx(&1)`]
    HECKE_COEFFICIENT_AT_0) THEN
  REWRITE_TAC[INT_ARITH `(i + &1) - &1:int = i`; COMPLEX_MUL_RID] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  UNDISCH_TAC `(d:num) divides m` THEN
  DISCH_THEN(X_CHOOSE_THEN `q:num` SUBST_ALL_TAC o REWRITE_RULE[divides]) THEN
  UNDISCH_TAC `(d:num) divides n` THEN
  DISCH_THEN(X_CHOOSE_THEN `r:num` SUBST_ALL_TAC o REWRITE_RULE[divides]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[MULT_EQ_0; DE_MORGAN_THM]) THEN
  ASM_SIMP_TAC[DIV_MULT; MULT_EQ_0]);;

(* ------------------------------------------------------------------------- *)
(* The same relations for the Hecke operators on functions with a q-series   *)
(* on the upper half-plane, since a series has only one sum, and so on       *)
(* modular forms of level one.                                               *)
(* ------------------------------------------------------------------------- *)

let HECKE_OPERATOR_QSERIES_COMPOSE = prove
 (`!m n k f c.
        ~(m = 0) /\ ~(n = 0) /\
        (!w. w IN upper_halfplane
             ==> ((\j. c j * nome (&1) w pow j) sums f w) (from 0))
        ==> !z. z IN upper_halfplane
                ==> ((\j. hecke_coefficient m k (hecke_coefficient n k c) j *
                          nome (&1) z pow j) sums
                     hecke_operator m k (hecke_operator n k f) z) (from 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC HECKE_OPERATOR_QSERIES THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC HECKE_OPERATOR_QSERIES THEN ASM_REWRITE_TAC[]);;

let HECKE_OPERATOR_MUL_COPRIME_QSERIES = prove
 (`!m n k f c z.
        coprime(m,n) /\
        (!w. w IN upper_halfplane
             ==> ((\j. c j * nome (&1) w pow j) sums f w) (from 0)) /\
        z IN upper_halfplane
        ==> hecke_operator m k (hecke_operator n k f) z =
            hecke_operator (m * n) k f z`,
  REPEAT GEN_TAC THEN
  ASM_CASES_TAC `m = 0` THENL
   [ASM_REWRITE_TAC[COPRIME_0] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
    REWRITE_TAC[HECKE_OPERATOR_1; MULT_CLAUSES];
    ALL_TAC] THEN
  ASM_CASES_TAC `n = 0` THENL
   [ASM_REWRITE_TAC[COPRIME_0] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
    REWRITE_TAC[HECKE_OPERATOR_1; MULT_CLAUSES];
    ALL_TAC] THEN
  STRIP_TAC THEN MATCH_MP_TAC SERIES_UNIQUE THEN
  EXISTS_TAC
   `\j. hecke_coefficient m k (hecke_coefficient n k c) j *
        nome (&1) z pow j` THEN
  EXISTS_TAC `from 0` THEN CONJ_TAC THENL
   [MP_TAC(SPECL [`m:num`; `n:num`; `k:int`; `f:complex->complex`;
                  `c:num->complex`] HECKE_OPERATOR_QSERIES_COMPOSE) THEN
    ASM_SIMP_TAC[];
    ASM_SIMP_TAC[HECKE_COEFFICIENT_MUL_COPRIME] THEN
    MP_TAC(SPECL [`m * n:num`; `k:int`; `f:complex->complex`;
                  `c:num->complex`] HECKE_OPERATOR_QSERIES) THEN
    ASM_SIMP_TAC[MULT_EQ_0]]);;

let HECKE_OPERATOR_PRIME_POWER_QSERIES = prove
 (`!p r k f c z.
        prime p /\ 1 <= r /\
        (!w. w IN upper_halfplane
             ==> ((\j. c j * nome (&1) w pow j) sums f w) (from 0)) /\
        z IN upper_halfplane
        ==> hecke_operator p k (hecke_operator (p EXP r) k f) z =
            hecke_operator (p EXP (r + 1)) k f z +
            complex_zpow (Cx(&p)) (k - &1) *
            hecke_operator (p EXP (r - 1)) k f z`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  MATCH_MP_TAC SERIES_UNIQUE THEN
  EXISTS_TAC
   `\j. hecke_coefficient p k (hecke_coefficient (p EXP r) k c) j *
        nome (&1) z pow j` THEN
  EXISTS_TAC `from 0` THEN CONJ_TAC THENL
   [MP_TAC(SPECL [`p:num`; `p EXP r`; `k:int`; `f:complex->complex`;
                  `c:num->complex`] HECKE_OPERATOR_QSERIES_COMPOSE) THEN
    ASM_SIMP_TAC[EXP_EQ_0];
    ASM_SIMP_TAC[HECKE_COEFFICIENT_PRIME_POWER_RECURSION] THEN
    REWRITE_TAC[COMPLEX_ADD_RDISTRIB; GSYM COMPLEX_MUL_ASSOC] THEN
    MATCH_MP_TAC SERIES_ADD THEN CONJ_TAC THENL
     [ALL_TAC; MATCH_MP_TAC SERIES_COMPLEX_LMUL] THEN
    MATCH_MP_TAC(REWRITE_RULE[RIGHT_IMP_FORALL_THM; IMP_IMP]
      HECKE_OPERATOR_QSERIES) THEN
    ASM_REWRITE_TAC[EXP_EQ_0]]);;

let HECKE_OPERATOR_COMMUTE_QSERIES = prove
 (`!m n k f c z.
        ~(m = 0) /\ ~(n = 0) /\
        (!w. w IN upper_halfplane
             ==> ((\j. c j * nome (&1) w pow j) sums f w) (from 0)) /\
        z IN upper_halfplane
        ==> hecke_operator m k (hecke_operator n k f) z =
            hecke_operator n k (hecke_operator m k f) z`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SERIES_UNIQUE THEN
  EXISTS_TAC
   `\j. hecke_coefficient m k (hecke_coefficient n k c) j *
        nome (&1) z pow j` THEN
  EXISTS_TAC `from 0` THEN CONJ_TAC THENL
   [MP_TAC(SPECL [`m:num`; `n:num`; `k:int`; `f:complex->complex`;
                  `c:num->complex`] HECKE_OPERATOR_QSERIES_COMPOSE) THEN
    ASM_SIMP_TAC[];
    MP_TAC(SPECL [`m:num`; `n:num`; `k:int`; `c:num->complex`]
      HECKE_COEFFICIENT_COMMUTE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(SPECL [`n:num`; `m:num`; `k:int`; `f:complex->complex`;
                  `c:num->complex`] HECKE_OPERATOR_QSERIES_COMPOSE) THEN
    ASM_SIMP_TAC[]]);;

let HECKE_OPERATOR_MUL_QSERIES = prove
 (`!m n k f c z.
        ~(m = 0) /\ ~(n = 0) /\
        (!w. w IN upper_halfplane
             ==> ((\j. c j * nome (&1) w pow j) sums f w) (from 0)) /\
        z IN upper_halfplane
        ==> hecke_operator m k (hecke_operator n k f) z =
            vsum {d | d divides m /\ d divides n}
                 (\d. complex_zpow (Cx(&d)) (k - &1) *
                      hecke_operator ((m DIV d) * (n DIV d)) k f z)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SERIES_UNIQUE THEN
  EXISTS_TAC
   `\j. hecke_coefficient m k (hecke_coefficient n k c) j *
        nome (&1) z pow j` THEN
  EXISTS_TAC `from 0` THEN CONJ_TAC THENL
   [MP_TAC(SPECL [`m:num`; `n:num`; `k:int`; `f:complex->complex`;
                  `c:num->complex`] HECKE_OPERATOR_QSERIES_COMPOSE) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[HECKE_COEFFICIENT_MUL] THEN
  ASM_SIMP_TAC[GSYM VSUM_COMPLEX_RMUL; FINITE_COMMON_DIVISORS_EQ] THEN
  MATCH_MP_TAC SERIES_VSUM_FINITE THEN
  ASM_REWRITE_TAC[FINITE_COMMON_DIVISORS_EQ; IN_ELIM_THM] THEN
  X_GEN_TAC `d:num` THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM COMPLEX_MUL_ASSOC] THEN
  MATCH_MP_TAC SERIES_COMPLEX_LMUL THEN
  MATCH_MP_TAC(REWRITE_RULE[RIGHT_IMP_FORALL_THM; IMP_IMP]
    HECKE_OPERATOR_QSERIES) THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `(d:num) divides m` THEN
  DISCH_THEN(X_CHOOSE_THEN `q:num` SUBST_ALL_TAC o REWRITE_RULE[divides]) THEN
  UNDISCH_TAC `(d:num) divides n` THEN
  DISCH_THEN(X_CHOOSE_THEN `r:num` SUBST_ALL_TAC o REWRITE_RULE[divides]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[MULT_EQ_0; DE_MORGAN_THM]) THEN
  ASM_SIMP_TAC[DIV_MULT; MULT_EQ_0]);;

let HECKE_OPERATOR_MUL_COPRIME = prove
 (`!m n k f z.
        coprime(m,n) /\
        f IN modular_forms k (group_carrier modular_group) /\
        z IN upper_halfplane
        ==> hecke_operator m k (hecke_operator n k f) z =
            hecke_operator (m * n) k f z`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC HECKE_OPERATOR_MUL_COPRIME_QSERIES THEN
  EXISTS_TAC `qcoefficient (&1) f` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MODULAR_FORMS_QSERIES THEN
  MAP_EVERY EXISTS_TAC [`k:int`; `group_carrier modular_group`] THEN
  ASM_REWRITE_TAC[MODULAR_GROUP_GENERATORS]);;

let HECKE_OPERATOR_PRIME_POWER = prove
 (`!p r k f z.
        prime p /\ 1 <= r /\
        f IN modular_forms k (group_carrier modular_group) /\
        z IN upper_halfplane
        ==> hecke_operator p k (hecke_operator (p EXP r) k f) z =
            hecke_operator (p EXP (r + 1)) k f z +
            complex_zpow (Cx(&p)) (k - &1) *
            hecke_operator (p EXP (r - 1)) k f z`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC HECKE_OPERATOR_PRIME_POWER_QSERIES THEN
  EXISTS_TAC `qcoefficient (&1) f` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MODULAR_FORMS_QSERIES THEN
  MAP_EVERY EXISTS_TAC [`k:int`; `group_carrier modular_group`] THEN
  ASM_REWRITE_TAC[MODULAR_GROUP_GENERATORS]);;

let HECKE_OPERATOR_COMMUTE = prove
 (`!m n k f z.
        ~(m = 0) /\ ~(n = 0) /\
        f IN modular_forms k (group_carrier modular_group) /\
        z IN upper_halfplane
        ==> hecke_operator m k (hecke_operator n k f) z =
            hecke_operator n k (hecke_operator m k f) z`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC HECKE_OPERATOR_COMMUTE_QSERIES THEN
  EXISTS_TAC `qcoefficient (&1) f` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MODULAR_FORMS_QSERIES THEN
  MAP_EVERY EXISTS_TAC [`k:int`; `group_carrier modular_group`] THEN
  ASM_REWRITE_TAC[MODULAR_GROUP_GENERATORS]);;

let HECKE_OPERATOR_MUL = prove
 (`!m n k f z.
        ~(m = 0) /\ ~(n = 0) /\
        f IN modular_forms k (group_carrier modular_group) /\
        z IN upper_halfplane
        ==> hecke_operator m k (hecke_operator n k f) z =
            vsum {d | d divides m /\ d divides n}
                 (\d. complex_zpow (Cx(&d)) (k - &1) *
                      hecke_operator ((m DIV d) * (n DIV d)) k f z)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC HECKE_OPERATOR_MUL_QSERIES THEN
  EXISTS_TAC `qcoefficient (&1) f` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MODULAR_FORMS_QSERIES THEN
  MAP_EVERY EXISTS_TAC [`k:int`; `group_carrier modular_group`] THEN
  ASM_REWRITE_TAC[MODULAR_GROUP_GENERATORS]);;

(* ------------------------------------------------------------------------- *)
(* If T_n f = lam f for a modular form f of level one, then T_n multiplies   *)
(* the sequence of the q-coefficients of f by lam. For a form that is an     *)
(* eigenfunction of all T_n and has the coefficient 1 at the index 1, the    *)
(* eigenvalues are the coefficients, which are multiplicative and satisfy    *)
(* the recursion for prime powers.                                           *)
(* ------------------------------------------------------------------------- *)

let HECKE_OPERATOR_EIGENFUNCTION_QCOEFFICIENT = prove
 (`!n k f lam.
        ~(n = 0) /\
        f IN modular_forms k (group_carrier modular_group) /\
        (!z. z IN upper_halfplane ==> hecke_operator n k f z = lam * f z)
        ==> !m. hecke_coefficient n k (qcoefficient (&1) f) m =
                lam * qcoefficient (&1) f m`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`n:num`; `k:int`; `f:complex->complex`]
    QCOEFFICIENT_HECKE_OPERATOR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN
   `qcoefficient (&1) (hecke_operator n k f) =
    qcoefficient (&1) (\z. lam * f z)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC QCOEFFICIENT_EVENTUALLY THEN
    MP_TAC EVENTUALLY_AT_IM_POSINFINITY_UPPER_HALFPLANE THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
    ASM_SIMP_TAC[];
    MATCH_MP_TAC QCOEFFICIENT_MODULAR_FORMS_CMUL THEN
    MAP_EVERY EXISTS_TAC [`k:int`; `group_carrier modular_group`] THEN
    ASM_REWRITE_TAC[MODULAR_GROUP_GENERATORS]]);;

let HECKE_COEFFICIENT_EIGEN_MUL_COPRIME = prove
 (`!k c. (!n m. ~(n = 0) ==> hecke_coefficient n k c m = c n * c m)
         ==> !m n. coprime(m,n) ==> c(m * n) = c m * c n`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `!m. (c:num->complex) m = c 1 * c m` ASSUME_TAC THENL
   [GEN_TAC THEN FIRST_X_ASSUM(MP_TAC o SPECL [`1`; `m:num`]) THEN
    REWRITE_TAC[ARITH_EQ; HECKE_COEFFICIENT_1];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  ASM_CASES_TAC `m = 0` THENL
   [ASM_REWRITE_TAC[COPRIME_0] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[MULT_CLAUSES] THEN
    FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC LAND_CONV [th]) THEN
    REWRITE_TAC[COMPLEX_MUL_SYM];
    ALL_TAC] THEN
  ASM_CASES_TAC `n = 0` THENL
   [ASM_REWRITE_TAC[COPRIME_0] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[MULT_CLAUSES] THEN
    FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC LAND_CONV [th]) THEN
    REFL_TAC;
    ALL_TAC] THEN
  DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`m:num`; `n:num`] o
    check (is_imp o snd o strip_forall o concl)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[hecke_coefficient] THEN
  SUBGOAL_THEN `{d | d divides m /\ d divides n} = {1}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING] THEN
    UNDISCH_TAC `coprime(m,n)` THEN REWRITE_TAC[coprime] THEN
    MESON_TAC[DIVIDES_1];
    REWRITE_TAC[VSUM_SING; DIV_1; COMPLEX_ZPOW_ONE; COMPLEX_MUL_LID]]);;

let HECKE_COEFFICIENT_EIGEN_PRIME_POWER = prove
 (`!k c. (!n m. ~(n = 0) ==> hecke_coefficient n k c m = c n * c m)
         ==> !p r. prime p /\ 1 <= r
                   ==> c(p EXP (r + 1)) =
                       c p * c(p EXP r) -
                       complex_zpow (Cx(&p)) (k - &1) * c(p EXP (r - 1))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`p:num`; `p EXP r`]) THEN
  ASM_SIMP_TAC[HECKE_COEFFICIENT_PRIME] THEN
  SUBGOAL_THEN `p EXP r = p * p EXP (r - 1)` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM(CONJUNCT2 EXP)] THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `p divides p EXP r /\ p EXP r DIV p = p EXP (r - 1) /\
    p * p EXP r = p EXP (r + 1)`
  (fun th -> REWRITE_TAC[th]) THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_X_ASSUM SUBST1_TAC THEN CONV_TAC NUMBER_RULE;
      FIRST_X_ASSUM(fun th ->
        GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [th]) THEN
      ASM_SIMP_TAC[DIV_MULT];
      REWRITE_TAC[GSYM ADD1; EXP]];
    CONV_TAC COMPLEX_RING]);;

let HECKE_EIGENFORM_QCOEFFICIENT = prove
 (`!k f lam.
        f IN modular_forms k (group_carrier modular_group) /\
        qcoefficient (&1) f 1 = Cx(&1) /\
        (!n z. ~(n = 0) /\ z IN upper_halfplane
               ==> hecke_operator n k f z = lam n * f z)
        ==> (!n. ~(n = 0) ==> lam n = qcoefficient (&1) f n) /\
            (!m n. coprime(m,n)
                   ==> qcoefficient (&1) f (m * n) =
                       qcoefficient (&1) f m * qcoefficient (&1) f n) /\
            (!p r. prime p /\ 1 <= r
                   ==> qcoefficient (&1) f (p EXP (r + 1)) =
                       qcoefficient (&1) f p * qcoefficient (&1) f (p EXP r) -
                       complex_zpow (Cx(&p)) (k - &1) *
                       qcoefficient (&1) f (p EXP (r - 1)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!n m. ~(n = 0)
          ==> hecke_coefficient n k (qcoefficient (&1) f) m =
              lam n * qcoefficient (&1) f m`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN SPEC_TAC(`m:num`,`m:num`) THEN
    MATCH_MP_TAC HECKE_OPERATOR_EIGENFUNCTION_QCOEFFICIENT THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!n. ~(n = 0) ==> lam n = qcoefficient (&1) f n`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`n:num`; `1`]) THEN
    ASM_REWRITE_TAC[HECKE_COEFFICIENT_AT_1; COMPLEX_MUL_RID] THEN
    DISCH_THEN(ACCEPT_TAC o SYM);
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!n m. ~(n = 0)
          ==> hecke_coefficient n k (qcoefficient (&1) f) m =
              qcoefficient (&1) f n * qcoefficient (&1) f m`
  ASSUME_TAC THENL [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC HECKE_COEFFICIENT_EIGEN_MUL_COPRIME THEN
    EXISTS_TAC `k:int` THEN ASM_REWRITE_TAC[ETA_AX];
    MATCH_MP_TAC HECKE_COEFFICIENT_EIGEN_PRIME_POWER THEN
    ASM_REWRITE_TAC[ETA_AX]]);;

(* ------------------------------------------------------------------------- *)
(* The value of T_n f on the upper half-plane depends only on the values of  *)
(* f there (HECKE_OPERATOR_EQ), so it is the same for f and for the function *)
(* RESTRICTION upper_halfplane f.                                            *)
(* ------------------------------------------------------------------------- *)

let HECKE_OPERATOR_RESTRICTION = prove
 (`!n k f z.
        ~(n = 0) /\ z IN upper_halfplane
        ==> hecke_operator n k (RESTRICTION upper_halfplane f) z =
            hecke_operator n k f z`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC HECKE_OPERATOR_EQ THEN
  ASM_SIMP_TAC[RESTRICTION]);;

(* ------------------------------------------------------------------------- *)
(* The upper left entry of a matrix of hecke_matrices m is a natural number. *)
(* ------------------------------------------------------------------------- *)

let HECKE_MATRICES_NUM_OF_INT = prove
 (`!m g. g IN hecke_matrices m
         ==> &(num_of_int(g$1$1)) = g$1$1 /\
             (!n. coprime(num_of_int(g$1$1),n) <=> coprime(g$1$1,&n))`,
  REWRITE_TAC[IN_HECKE_MATRICES] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[RING_MAT2_COMPONENT; NUM_OF_INT_OF_NUM; num_coprime]);;
