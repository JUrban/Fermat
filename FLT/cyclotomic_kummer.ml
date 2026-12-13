(* ========================================================================= *)
(* Arithmetic of Q(z), z of prime order p, for Kummer's proof of Fermat's    *)
(* Last Theorem: congruences modulo the prime (1 - z) and modulo p, the      *)
(* basis lemma, complex conjugation, the roots of unity and Kummer's lemma   *)
(* on units. No new constant.                                                *)
(*                                                                           *)
(* For k = Q(z) and O = Z[z] (CYCLOTOMIC_FIELD_RING_OF_INTEGERS): every      *)
(* element of O is an integer mod (1 - z) and its p-th power an integer mod  *)
(* p (CYCLOTOMIC_FIELD_CONGRUENT_INTEGER_MOD_LAMBDA,                         *)
(* CYCLOTOMIC_FIELD_POW_CONGRUENT_INTEGER); the integers in (1 - z) are the  *)
(* multiples of p (CYCLOTOMIC_FIELD_INTEGER_IN_LAMBDA); an integer n divides *)
(* sum_{i<p} c_i z^i in O only if all the c_i are congruent mod n            *)
(* (CYCLOTOMIC_FIELD_BASIS_CONGRUENT). With c the automorphism z |-> z^(-1)  *)
(* (complex conjugation under every embedding,                               *)
(* CYCLOTOMIC_FIELD_INVERSION_CNJ), for p odd the roots of unity of k are    *)
(* the +-z^j (CYCLOTOMIC_FIELD_ROOTS_OF_UNITY) and every unit of O is z^j v  *)
(* with v a unit and c v = v (CYCLOTOMIC_FIELD_UNIT_ROOT_TIMES_REAL,         *)
(* Kummer's lemma on units).                                                 *)
(*                                                                           *)
(* Routes. The basis lemma is FREE_BASIS_UNIQUE for the integral basis 1, z, *)
(* ..., z^(p-2) (CYCLOTOMIC_FIELD_INTEGRAL_BASIS), after subtracting c_(p-1) *)
(* times the vanishing sum of all the powers. The roots of unity form a      *)
(* cyclic group of order w (NUMBER_FIELD_ROOTS_OF_UNITY_CYCLIC) with 2 p     *)
(* dividing w and phi(w) dividing [k:Q] = p - 1                              *)
(* (NUMBER_FIELD_ROOT_OF_UNITY_PHI_DIVIDES), so w = 2 p                      *)
(* (PHI_DIVIDES_PRED_PRIME_MULTIPLE). For a unit u, u / c(u) has all         *)
(* conjugates of modulus 1, so it is a root of unity                         *)
(* (RING_OF_INTEGERS_ROOT_OF_UNITY), +-z^i; with 2 b = i mod p, v = z^(-b) u *)
(* has c v = +-v, and c v = -v is impossible since c fixes (1 - z) and 2 is  *)
(* not in (1 - z) (CYCLOTOMIC_FIELD_UNIT_NOT_ANTI_INVARIANT).                *)
(*                                                                           *)
(* Uses: FLT/cyclotomic_class.ml (CYCLOTOMIC_ROOT_IN_RING_OF_INTEGERS,       *)
(* CYCLOTOMIC_FIELD_SUM_POWERS), ANT/cyclotomic_integers.ml,                 *)
(* ANT/cyclotomic_split.ml (CYCLOTOMIC_FIELD_PRIME_POWER_RAMIFIED),          *)
(* ANT/cyclotomic_subfields.ml (CYCLOTOMIC_FIELD_INVERSION_EXISTS),          *)
(* ANT/roots_of_unity.ml, ANT/unit_theorem.ml, ANT/complex_embeddings.ml,    *)
(* ANT/nf_decomposition.ml (GALOIS_GROUP_RING_OF_INTEGERS),                  *)
(* ANT/cyclotomic_poly.ml, Library/ring_det.ml (FREE_BASIS_UNIQUE).          *)
(*                                                                           *)
(* Use: Case I in FLT/flt_regular_case_i.ml, then Kummer's lemma and         *)
(* Case II.                                                                  *)
(* ========================================================================= *)

needs "ANT/cyclotomic_integers.ml";;
needs "ANT/cyclotomic_split.ml";;
needs "ANT/cyclotomic_subfields.ml";;
needs "ANT/roots_of_unity.ml";;
needs "ANT/unit_theorem.ml";;
needs "ANT/complex_embeddings.ml";;
needs "ANT/nf_decomposition.ml";;
needs "ANT/cyclotomic_poly.ml";;
needs "Library/ring_det.ml";;
needs "FLT/cyclotomic_class.ml";;

(* ------------------------------------------------------------------------- *)
(* General lemmas.                                                           *)
(* ------------------------------------------------------------------------- *)

(* If 2 p divides w for an odd prime p and phi(w) divides p - 1 then        *)
(* w = 2 p.                                                                  *)
let PHI_DIVIDES_PRED_PRIME_MULTIPLE = prove
 (`!p w. prime p /\ ~(p = 2) /\ (2 * p) divides w /\ phi w divides p - 1
         ==> w = 2 * p`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `3 <= p` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `~(w = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `phi 0 divides p - 1` THEN REWRITE_TAC[PHI_0; DIVIDES_ZERO] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`w:num`; `2`] INDEX_DECOMPOSITION_PRIME) THEN
  ASM_REWRITE_TAC[PRIME_2] THEN SPEC_TAC(`index 2 w`,`a:num`) THEN
  X_GEN_TAC `a:num` THEN
  DISCH_THEN(X_CHOOSE_THEN `w1:num`
   (CONJUNCTS_THEN2 (SUBST_ALL_TAC o SYM) ASSUME_TAC)) THEN
  SUBGOAL_THEN `~(w1 = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[MULT_CLAUSES]; ALL_TAC] THEN
  MP_TAC(SPECL [`w1:num`; `p:num`] INDEX_DECOMPOSITION_PRIME) THEN
  ASM_REWRITE_TAC[] THEN SPEC_TAC(`index p w1`,`b:num`) THEN
  X_GEN_TAC `b:num` THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num`
   (CONJUNCTS_THEN2 (SUBST_ALL_TAC o SYM) ASSUME_TAC)) THEN
  SUBGOAL_THEN `~(m = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[MULT_CLAUSES]; ALL_TAC] THEN
  SUBGOAL_THEN `~(a = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    SUBGOAL_THEN `(2:num) divides 1` MP_TAC THENL
     [MATCH_MP_TAC(NUMBER_RULE
       `!a n:num. coprime(a,n) /\ a divides n ==> a divides 1`) THEN
      EXISTS_TAC `p EXP b * m` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC DIVIDES_RMUL2 THEN EXISTS_TAC `p:num` THEN
      UNDISCH_TAC `2 * p divides 2 EXP 0 * p EXP b * m` THEN
      REWRITE_TAC[EXP; MULT_CLAUSES];
      REWRITE_TAC[DIVIDES_ONE] THEN ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(b = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    SUBGOAL_THEN `p divides 2 EXP a * m` MP_TAC THENL
     [MATCH_MP_TAC DIVIDES_LMUL2 THEN EXISTS_TAC `2` THEN
      UNDISCH_TAC `2 * p divides 2 EXP a * p EXP 0 * m` THEN
      REWRITE_TAC[EXP; MULT_CLAUSES];
      ASM_SIMP_TAC[PRIME_DIVPROD_EQ; PRIME_DIVEXP_EQ; DIVIDES_PRIME_PRIME;
                   PRIME_2; DE_MORGAN_THM] THEN
      ASM_SIMP_TAC[GSYM PRIME_COPRIME_EQ]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `phi(2 EXP a * p EXP b * m) =
    2 EXP (a - 1) * (p EXP (b - 1) * (p - 1)) * phi m`
  SUBST_ALL_TAC THENL
   [ASM_SIMP_TAC[PHI_MULTIPLICATIVE; COPRIME_LEXP; PHI_PRIMEPOW_ALT;
                 PRIME_2] THEN
    CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[MULT_CLAUSES];
    ALL_TAC] THEN
  SUBGOAL_THEN `2 EXP (a - 1) * p EXP (b - 1) * phi m = 1` MP_TAC THENL
   [REWRITE_TAC[GSYM DIVIDES_ONE] THEN
    MP_TAC(SPECL [`2 EXP (a - 1) * p EXP (b - 1) * phi m`; `1`; `p - 1`]
      DIVIDES_RMUL2_EQ) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    UNDISCH_TAC
     `2 EXP (a - 1) * (p EXP (b - 1) * (p - 1)) * phi m divides p - 1` THEN
    REWRITE_TAC[MULT_CLAUSES; MULT_AC];
    ALL_TAC] THEN
  REWRITE_TAC[MULT_EQ_1; EXP_EQ_1; ARITH_EQ] THEN
  SUBGOAL_THEN `~(p = 1)` (fun th -> REWRITE_TAC[th]) THENL
   [ASM_ARITH_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN `a = 1 /\ b = 1` (CONJUNCTS_THEN SUBST_ALL_TAC) THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `m = 1` SUBST1_TAC THENL
   [SUBGOAL_THEN `m <= 2` MP_TAC THENL
     [REWRITE_TAC[GSYM NOT_LT] THEN DISCH_TAC THEN
      MP_TAC(SPEC `m:num` PHI_LOWERBOUND_2) THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `~(m = 2)` MP_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `coprime(2,p EXP 1 * 2)` THEN
      REWRITE_TAC[COPRIME_RMUL; COPRIME_REFL; ARITH_EQ];
      ASM_ARITH_TAC];
    REWRITE_TAC[EXP_1; MULT_CLAUSES]]);;

(* For n odd and z of order n, x^n + y^n is the product of the x + z^j y,   *)
(* from X^n - 1 = prod (X - z^j) at X = -x/y.                               *)
let RING_PRODUCT_ADD_ROOTS_OF_UNITY = prove
 (`!(r:A ring) z n x y.
        field r /\ z IN ring_carrier r /\ ring_order r z = n /\ ODD n /\
        x IN ring_carrier r /\ y IN ring_carrier r
        ==> ring_product r {j | j < n}
              (\j. ring_add r x (ring_mul r (ring_pow r z j) y)) =
            ring_add r (ring_pow r x n) (ring_pow r y n)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(n = 0) /\ ~EVEN n` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[NOT_EVEN; ODD]; ALL_TAC] THEN
  ASM_CASES_TAC `y = ring_0 (r:A ring)` THENL
   [ASM_SIMP_TAC[RING_MUL_RZERO; RING_POW; RING_ADD_RZERO; RING_PRODUCT_CONST;
                 FINITE_NUMSEG_LT; CARD_NUMSEG_LT; RING_POW_ZERO; RING_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_unit r (y:A)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_UNIT]; ALL_TAC] THEN
  ABBREV_TAC `t = ring_neg r (ring_mul r x (ring_inv r (y:A)))` THEN
  SUBGOAL_THEN `(t:A) IN ring_carrier r` ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN ASM_SIMP_TAC[RING_NEG; RING_MUL; RING_INV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. ring_add r x (ring_mul r (ring_pow r z j) y) =
        ring_mul r (ring_neg r y) (ring_sub r t (ring_pow r (z:A) j))`
  (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `y:A`] RING_MUL_RINV) THEN
    MP_TAC(ISPECL [`r:A ring`; `y:A`] RING_INV) THEN
    MP_TAC(ISPECL [`r:A ring`; `z:A`; `j:num`] RING_POW) THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "t" THEN
    SPEC_TAC(`ring_pow r (z:A) j`,`w:A`) THEN
    SPEC_TAC(`ring_inv r (y:A)`,`v:A`) THEN
    UNDISCH_TAC `(x:A) IN ring_carrier r` THEN
    UNDISCH_TAC `(y:A) IN ring_carrier r` THEN
    CONV_TAC RING_RULE;
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_PRODUCT_MUL; RING_NEG; RING_SUB; RING_POW;
               FINITE_NUMSEG_LT; RING_PRODUCT_CONST; CARD_NUMSEG_LT] THEN
  MP_TAC(ISPECL [`r:A ring`; `z:A`; `n:num`; `t:A`]
    RING_PRODUCT_SUB_ROOTS_OF_UNITY) THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `ring_mul r (ring_pow r y n) (ring_pow r (ring_inv r y) n) =
    ring_1 (r:A ring)`
  MP_TAC THENL
   [ASM_SIMP_TAC[GSYM RING_MUL_POW; RING_INV; RING_MUL_RINV; RING_POW_ONE];
    ALL_TAC] THEN
  EXPAND_TAC "t" THEN
  SIMP_TAC[RING_POW_NEG; RING_MUL_POW; RING_INV; RING_MUL;
           ASSUME `~EVEN n`; ASSUME `(x:A) IN ring_carrier r`;
           ASSUME `(y:A) IN ring_carrier r`] THEN
  MP_TAC(ISPECL [`r:A ring`; `x:A`; `n:num`] RING_POW) THEN
  MP_TAC(ISPECL [`r:A ring`; `y:A`; `n:num`] RING_POW) THEN
  MP_TAC(ISPECL [`r:A ring`; `ring_inv r (y:A)`; `n:num`] RING_POW) THEN
  ASM_SIMP_TAC[RING_INV] THEN
  SPEC_TAC(`ring_pow r (ring_inv r (y:A)) n`,`c:A`) THEN
  SPEC_TAC(`ring_pow r (y:A) n`,`b:A`) THEN
  SPEC_TAC(`ring_pow r (x:A) n`,`a:A`) THEN
  CONV_TAC RING_RULE);;

(* sum_{i<n} c [i = a] z^i = c z^a.                                         *)
let RING_SUM_POWERS_DELTA = prove
 (`!(k:A ring) z n a c.
        z IN ring_carrier k /\ a < n
        ==> ring_sum k (0..n-1)
              (\i. ring_mul k (ring_of_int k (if i = a then c else &0))
                              (ring_pow k z i)) =
            ring_mul k (ring_of_int k c) (ring_pow k z a)`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `ring_sum k (0..n-1)
      (\i. if i = a then ring_mul k (ring_of_int k c) (ring_pow k (z:A) a)
           else ring_0 k)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[RING_OF_INT_0; RING_MUL_LZERO; RING_POW];
    REWRITE_TAC[RING_SUM_DELTA; IN_NUMSEG; LE_0] THEN
    ASM_SIMP_TAC[RING_MUL; RING_OF_INT; RING_POW;
                 ARITH_RULE `(a:num) < n ==> a <= n - 1`]]);;

(* A Galois automorphism maps the ideal (n) of the ring of integers into   *)
(* itself.                                                                   *)
let GALOIS_GROUP_IDEAL_INTEGER = prove
 (`!(k:A ring) f n x.
        f IN group_carrier
              (galois_group (subfield_generated k {},k) I) /\
        x IN ideal_generated (ring_of_integers k) {ring_of_int k n}
        ==> f x IN ideal_generated (ring_of_integers k) {ring_of_int k n}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_GROUP_RING_HOMOMORPHISM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_GROUP_RING_OF_INTEGERS) THEN
  SUBGOAL_THEN `(ring_of_int k n:A) IN ring_carrier(ring_of_integers k)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ring_of_integers k:A ring`; `n:int`] RING_OF_INT) THEN
    REWRITE_TAC[RING_OF_INTEGERS];
    ALL_TAC] THEN
  UNDISCH_TAC
   `(x:A) IN ideal_generated (ring_of_integers k) {ring_of_int k n}` THEN
  ASM_SIMP_TAC[IN_IDEAL_GENERATED_SING_EQ; ring_divides] THEN
  REWRITE_TAC[RING_OF_INTEGERS] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `t:A` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `(t:A) IN ring_carrier k /\
    (f:A->A) t IN ring_carrier(ring_of_integers k)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_MESON_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; ASM SET_TAC[]];
    ALL_TAC] THEN
  CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  EXISTS_TAC `(f:A->A) t` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `f:A->A`] RING_HOMOMORPHISM_MUL) THEN
  MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `f:A->A`]
    RING_HOMOMORPHISM_RING_OF_INT) THEN
  ASM_SIMP_TAC[RING_OF_INT]);;

(* ------------------------------------------------------------------------- *)
(* The prime 1 - z and congruences.                                          *)
(* ------------------------------------------------------------------------- *)

(* The elements of Z[z] are the integer combinations of 1, z, ..., z^(p-2), *)
(* and that ring is the ring of integers.                                    *)
let CYCLOTOMIC_FIELD_RING_OF_INTEGERS_LINCOMB = prove
 (`!(k:A ring) (z:A) p x.
        number_field k /\ z IN ring_carrier k /\ ring_order k z = p /\
        subfield_generated k {z} = k /\ ~(p = 0) /\
        x IN ring_carrier(ring_of_integers k)
        ==> ?c. x = ring_sum k {i | i < phi p}
                      (\i. ring_mul k (ring_of_int k (c i)) (ring_pow k z i))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `z:A`; `p:num`]
    CYCLOTOMIC_FIELD_RING_OF_INTEGERS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THEN
  MP_TAC(ISPECL [`k:A ring`; `z:A`; `p:num`]
    SUBRING_GENERATED_ROOT_OF_UNITY_LINCOMB) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD; FIELD_IMP_INTEGRAL_DOMAIN] THEN
  DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[IN_ELIM_THM; IN_UNIV]) THEN ASM_MESON_TAC[]);;

(* z^i - 1 is a multiple of 1 - z in Z[z].                                  *)
let CYCLOTOMIC_FIELD_POW_SUB_1_IN_LAMBDA = prove
 (`!(k:A ring) (z:A) p i.
        number_field k /\ z IN ring_carrier k /\ ring_order k z = p /\
        ~(p = 0)
        ==> ring_sub k (ring_pow k z i) (ring_1 k) IN
            ideal_generated (ring_of_integers k) {ring_sub k (ring_1 k) z}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(z:A) IN ring_carrier(ring_of_integers k)` ASSUME_TAC THENL
   [ASM_MESON_TAC[CYCLOTOMIC_ROOT_IN_RING_OF_INTEGERS]; ALL_TAC] THEN
  ABBREV_TAC
   `J = ideal_generated (ring_of_integers k) {ring_sub k (ring_1 k) (z:A)}` THEN
  SUBGOAL_THEN `ring_ideal (ring_of_integers k) (J:A->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "J" THEN REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_sub k (ring_1 k) (z:A) IN ring_carrier(ring_of_integers k)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_sub (ring_of_integers k) (ring_1 (ring_of_integers k)) (z:A) IN
      ring_carrier(ring_of_integers k)`
    MP_TAC THENL
     [MATCH_MP_TAC RING_SUB THEN ASM_REWRITE_TAC[RING_1];
      REWRITE_TAC[RING_OF_INTEGERS]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_sub k (ring_1 k) (z:A) IN J` ASSUME_TAC THENL
   [EXPAND_TAC "J" THEN ASM_REWRITE_TAC[IN_IDEAL_GENERATED_SELF]; ALL_TAC] THEN
  SPEC_TAC(`i:num`,`i:num`) THEN INDUCT_TAC THENL
   [REWRITE_TAC[ring_pow] THEN
    SUBGOAL_THEN
     `ring_sub k (ring_1 k) (ring_1 k) = ring_0 (ring_of_integers k):A`
    SUBST1_TAC THENL
     [SIMP_TAC[RING_OF_INTEGERS; RING_SUB_REFL; RING_1];
      ASM_SIMP_TAC[IN_RING_IDEAL_0]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub k (ring_pow k z (SUC i)) (ring_1 k) =
    ring_sub (ring_of_integers k)
     (ring_mul (ring_of_integers k) (z:A)
        (ring_sub k (ring_pow k z i) (ring_1 k)))
     (ring_sub k (ring_1 k) z)`
  SUBST1_TAC THENL
   [REWRITE_TAC[RING_OF_INTEGERS; ring_pow] THEN
    UNDISCH_TAC `(z:A) IN ring_carrier k` THEN RING_TAC;
    MATCH_MP_TAC IN_RING_IDEAL_SUB THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC IN_RING_IDEAL_LMUL THEN ASM_REWRITE_TAC[]]);;

(* Every element of Z[z] is congruent to an integer modulo 1 - z.           *)
let CYCLOTOMIC_FIELD_CONGRUENT_INTEGER_MOD_LAMBDA = prove
 (`!(k:A ring) (z:A) p x.
        number_field k /\ z IN ring_carrier k /\ ring_order k z = p /\
        subfield_generated k {z} = k /\ ~(p = 0) /\
        x IN ring_carrier(ring_of_integers k)
        ==> ?a. ring_sub k x (ring_of_int k a) IN
                ideal_generated (ring_of_integers k) {ring_sub k (ring_1 k) z}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `z:A`; `p:num`; `x:A`]
    CYCLOTOMIC_FIELD_RING_OF_INTEGERS_LINCOMB) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `c:num->int` SUBST1_TAC) THEN
  EXISTS_TAC `isum {i | i < phi p} (c:num->int)` THEN
  ABBREV_TAC
   `J = ideal_generated (ring_of_integers k) {ring_sub k (ring_1 k) (z:A)}` THEN
  SUBGOAL_THEN `ring_ideal (ring_of_integers k) (J:A->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "J" THEN REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. ring_mul k (ring_of_int k ((c:num->int) i))
                   (ring_sub k (ring_pow k (z:A) i) (ring_1 k)) IN J`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:num` THEN
    SUBGOAL_THEN
     `ring_mul k (ring_of_int k ((c:num->int) i))
        (ring_sub k (ring_pow k (z:A) i) (ring_1 k)) =
      ring_mul (ring_of_integers k) (ring_of_int k (c i))
        (ring_sub k (ring_pow k z i) (ring_1 k))`
    SUBST1_TAC THENL [REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
    MATCH_MP_TAC IN_RING_IDEAL_LMUL THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`ring_of_integers k:A ring`; `(c:num->int) i`]
        RING_OF_INT) THEN REWRITE_TAC[RING_OF_INTEGERS];
      EXPAND_TAC "J" THEN
      MATCH_MP_TAC CYCLOTOMIC_FIELD_POW_SUB_1_IN_LAMBDA THEN
      EXISTS_TAC `p:num` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub k
      (ring_sum k {i | i < phi p}
         (\i. ring_mul k (ring_of_int k ((c:num->int) i)) (ring_pow k (z:A) i)))
      (ring_of_int k (isum {i | i < phi p} c)) =
    ring_sum (ring_of_integers k) {i | i < phi p}
      (\i. ring_mul k (ring_of_int k (c i))
                      (ring_sub k (ring_pow k z i) (ring_1 k)))`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `{i:num | i < phi p}`;
                   `\i. ring_mul k (ring_of_int k ((c:num->int) i))
                          (ring_sub k (ring_pow k (z:A) i) (ring_1 k))`]
      RING_SUM_RING_OF_INTEGERS) THEN
    ANTS_TAC THENL
     [ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]; DISCH_THEN SUBST1_TAC] THEN
    SIMP_TAC[RING_OF_INT_ISUM; FINITE_NUMSEG_LT] THEN
    W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_SUB o lhand o snd) THEN
    ASM_SIMP_TAC[FINITE_NUMSEG_LT; RING_MUL; RING_OF_INT; RING_POW] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN MATCH_MP_TAC RING_SUM_EQ THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    ASM_SIMP_TAC[RING_SUB_LDISTRIB; RING_OF_INT; RING_POW; RING_1;
                 RING_MUL_RID];
    MATCH_MP_TAC IN_RING_IDEAL_SUM THEN ASM_REWRITE_TAC[]]);;

(* The rational integers in the prime 1 - z are the multiples of p.         *)
let CYCLOTOMIC_FIELD_INTEGER_IN_LAMBDA = prove
 (`!(k:A ring) (z:A) p a.
        number_field k /\ z IN ring_carrier k /\ ring_order k z = p /\
        subfield_generated k {z} = k /\ prime p
        ==> (ring_of_int k a IN
             ideal_generated (ring_of_integers k) {ring_sub k (ring_1 k) z} <=>
             &p divides a)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `z:A`; `p:num`; `0`]
    CYCLOTOMIC_FIELD_PRIME_POWER_RAMIFIED) THEN
  ASM_REWRITE_TAC[ADD_CLAUSES; EXP_1] THEN STRIP_TAC THEN
  ABBREV_TAC
   `J = ideal_generated (ring_of_integers k) {ring_sub k (ring_1 k) (z:A)}` THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_RING_IDEAL) THEN
  SUBGOAL_THEN `ring_of_num k p IN (J:A->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC(SET_RULE `!x:A s t. x IN s /\ s SUBSET t ==> x IN t`) THEN
    EXISTS_TAC `ideal_generated (ring_of_integers k) {ring_of_num k p:A}` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[IN_IDEAL_GENERATED_SELF] THEN
      MP_TAC(ISPECL [`ring_of_integers k:A ring`; `p:num`] RING_OF_NUM) THEN
      REWRITE_TAC[RING_OF_INTEGERS];
      FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
        is_eq(concl th) && is_comb(rand(concl th)) &&
        fst(strip_comb(rand(concl th))) =
        `ideal_pow:A ring->(A->bool)->num->A->bool`)) THEN
      MP_TAC(ISPECL [`ring_of_integers k:A ring`; `J:A->bool`; `J:A->bool`;
                     `phi p`] IDEAL_POW_SUBSET_PRIME_IDEAL) THEN
      ASM_SIMP_TAC[RING_IDEAL_IMP_SUBSET; SUBSET_REFL; PHI_EQ_0;
                   PRIME_IMP_NZ]];
    ALL_TAC] THEN
  EQ_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(SPECL [`a:int`; `&p:int`] INT_PRIME_COPRIME) THEN
    ASM_REWRITE_TAC[INT_PRIME] THEN
    MATCH_MP_TAC(TAUT `~q ==> p \/ q ==> p`) THEN
    REWRITE_TAC[INT_COPRIME_BEZOUT; NOT_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`u:int`; `v:int`] THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_IMP_PROPER_IDEAL) THEN
    REWRITE_TAC[PROPER_IDEAL; RING_OF_INTEGERS] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2) THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `ring_1 k:A =
      ring_add (ring_of_integers k)
        (ring_mul (ring_of_integers k) (ring_of_num k p) (ring_of_int k u))
        (ring_mul (ring_of_integers k) (ring_of_int k a) (ring_of_int k v))`
    SUBST1_TAC THENL
     [REWRITE_TAC[RING_OF_INTEGERS; GSYM RING_OF_INT_OF_NUM;
                  GSYM RING_OF_INT_MUL; GSYM RING_OF_INT_ADD] THEN
      ASM_REWRITE_TAC[RING_OF_INT_1];
      ALL_TAC] THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC IN_RING_IDEAL_ADD THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
    MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`ring_of_integers k:A ring`] RING_OF_INT) THEN
    REWRITE_TAC[RING_OF_INTEGERS] THEN SIMP_TAC[];
    REWRITE_TAC[int_divides] THEN
    DISCH_THEN(X_CHOOSE_THEN `m:int` SUBST1_TAC) THEN
    SUBGOAL_THEN
     `ring_of_int k (&p * m):A =
      ring_mul (ring_of_integers k) (ring_of_num k p) (ring_of_int k m)`
    SUBST1_TAC THENL
     [REWRITE_TAC[RING_OF_INTEGERS; RING_OF_INT_MUL; RING_OF_INT_OF_NUM];
      MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`ring_of_integers k:A ring`; `m:int`] RING_OF_INT) THEN
      REWRITE_TAC[RING_OF_INTEGERS]]]);;

(* (p) is a proper ideal of Z[z], inside (1 - z).                           *)
let CYCLOTOMIC_FIELD_P_IDEAL_SUBSET_LAMBDA = prove
 (`!(k:A ring) (z:A) p.
        number_field k /\ z IN ring_carrier k /\ ring_order k z = p /\
        subfield_generated k {z} = k /\ prime p
        ==> ideal_generated (ring_of_integers k) {ring_of_num k p} SUBSET
            ideal_generated (ring_of_integers k) {ring_sub k (ring_1 k) z} /\
            ~(ring_1 k IN
              ideal_generated (ring_of_integers k) {ring_of_num k p})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `z:A`; `p:num`; `0`]
    CYCLOTOMIC_FIELD_PRIME_POWER_RAMIFIED) THEN
  ASM_REWRITE_TAC[ADD_CLAUSES; EXP_1] THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN
    ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL; SING_SUBSET] THEN
    MP_TAC(ISPECL [`k:A ring`; `z:A`; `p:num`; `&p:int`]
      CYCLOTOMIC_FIELD_INTEGER_IN_LAMBDA) THEN
    ASM_REWRITE_TAC[RING_OF_INT_OF_NUM; INT_DIVIDES_REFL];
    DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o MATCH_MP PRIME_IMP_PROPER_IDEAL o check (fun th ->
      fst(strip_comb(concl th)) = `prime_ideal:A ring->(A->bool)->bool`)) THEN
    REWRITE_TAC[PROPER_IDEAL; RING_OF_INTEGERS] THEN ASM SET_TAC[]]);;

(* Every element of Z[z] has its p-th power congruent to an integer mod p: *)
(* the Frobenius map of the ring Z[z]/(p), of characteristic p, sends z to  *)
(* 1, so sum_i c_i z^i maps to sum_i c_i.                                   *)
let CYCLOTOMIC_FIELD_POW_CONGRUENT_INTEGER = prove
 (`!(k:A ring) (z:A) p x.
        number_field k /\ z IN ring_carrier k /\ ring_order k z = p /\
        subfield_generated k {z} = k /\ prime p /\
        x IN ring_carrier(ring_of_integers k)
        ==> ?a. ring_sub k (ring_pow k x p) (ring_of_int k a) IN
                ideal_generated (ring_of_integers k) {ring_of_num k p}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN `(z:A) IN ring_carrier(ring_of_integers k)` ASSUME_TAC THENL
   [ASM_MESON_TAC[CYCLOTOMIC_ROOT_IN_RING_OF_INTEGERS]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `z:A`; `p:num`]
    CYCLOTOMIC_FIELD_P_IDEAL_SUBSET_LAMBDA) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `z:A`; `p:num`; `x:A`]
    CYCLOTOMIC_FIELD_RING_OF_INTEGERS_LINCOMB) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `c:num->int` ASSUME_TAC) THEN
  EXISTS_TAC `isum {i | i < phi p} (c:num->int)` THEN
  ABBREV_TAC
   `I0 = ideal_generated (ring_of_integers k) {ring_of_num k p:A}` THEN
  SUBGOAL_THEN `ring_ideal (ring_of_integers k) (I0:A->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "I0" THEN REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED]; ALL_TAC] THEN
  ABBREV_TAC `Q = quotient_ring (ring_of_integers k) (I0:A->bool)` THEN
  ABBREV_TAC `qm = ring_coset (ring_of_integers k) (I0:A->bool)` THEN
  SUBGOAL_THEN `ring_homomorphism(ring_of_integers k,Q) (qm:A->A->bool)`
  ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["Q"; "qm"] THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_char(Q:(A->bool) ring) = p` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ring_of_integers k:A ring`; `I0:A->bool`]
      RING_CHAR_QUOTIENT_RING_DIVIDES) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `ring_char(Q:(A->bool) ring) divides p` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[] THEN REWRITE_TAC[RING_OF_INTEGERS] THEN
      EXPAND_TAC "I0" THEN REWRITE_TAC[IN_IDEAL_GENERATED_SELF] THEN
      MP_TAC(ISPECL [`ring_of_integers k:A ring`; `p:num`] RING_OF_NUM) THEN
      REWRITE_TAC[RING_OF_INTEGERS];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(ring_char(Q:(A->bool) ring) divides 1)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[RING_OF_INTEGERS; RING_OF_NUM_1]; ALL_TAC] THEN
    ASM_SMT_TAC[prime; DIVIDES_ONE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_endomorphism Q (\t:A->bool. ring_pow Q t p)`
  ASSUME_TAC THENL
   [MP_TAC(ISPEC `Q:(A->bool) ring` RING_ENDOMORPHISM_FROBENIUS) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `G = \t:A. ring_pow Q ((qm:A->A->bool) t) p` THEN
  SUBGOAL_THEN `ring_homomorphism(ring_of_integers k,Q) (G:A->A->bool)`
  ASSUME_TAC THENL
   [EXPAND_TAC "G" THEN
    SUBGOAL_THEN `(\t:A. ring_pow Q ((qm:A->A->bool) t) p) =
                  (\t:A->bool. ring_pow Q t p) o qm`
    SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `Q:(A->bool) ring` THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[ring_endomorphism];
    ALL_TAC] THEN
  SUBGOAL_THEN `(qm:A->A->bool) (ring_pow k x p) =
                qm (ring_of_int k (isum {i | i < phi p} c))`
  MP_TAC THENL
   [SUBGOAL_THEN `(qm:A->A->bool) (ring_pow k x p) = G x` SUBST1_TAC THENL
     [EXPAND_TAC "G" THEN REWRITE_TAC[] THEN
      SUBGOAL_THEN `ring_pow k x p = ring_pow (ring_of_integers k) (x:A) p`
      SUBST1_TAC THENL [REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_POW];
      ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
      is_eq(concl th) && lhs(concl th) = `x:A`)) THEN
    SUBGOAL_THEN
     `ring_sum k {i | i < phi p}
        (\i. ring_mul k (ring_of_int k ((c:num->int) i)) (ring_pow k (z:A) i)) =
      ring_sum (ring_of_integers k) {i | i < phi p}
        (\i. ring_mul (ring_of_integers k)
               (ring_of_int (ring_of_integers k) (c i))
               (ring_pow (ring_of_integers k) z i))`
    SUBST1_TAC THENL
     [REWRITE_TAC[RING_OF_INTEGERS] THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC RING_SUM_RING_OF_INTEGERS THEN
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `ring_mul (ring_of_integers k)
          (ring_of_int (ring_of_integers k) ((c:num->int) i))
          (ring_pow (ring_of_integers k) (z:A) i) IN
        ring_carrier(ring_of_integers k)`
      MP_TAC THENL
       [MATCH_MP_TAC RING_MUL THEN REWRITE_TAC[RING_OF_INT] THEN
        MATCH_MP_TAC RING_POW THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[RING_OF_INTEGERS]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`ring_of_integers k:A ring`; `Q:(A->bool) ring`;
                   `G:A->A->bool`; `{i:num | i < phi p}`;
                   `\i. ring_of_int (ring_of_integers k) ((c:num->int) i):A`;
                   `\i. ring_pow (ring_of_integers k) (z:A) i`]
      RING_HOMOMORPHISM_SUM_MUL) THEN
    ASM_SIMP_TAC[FINITE_NUMSEG_LT; RING_OF_INT; RING_POW] THEN
    DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN `(G:A->A->bool) z = ring_1 Q` ASSUME_TAC THENL
     [EXPAND_TAC "G" THEN REWRITE_TAC[] THEN
      SUBGOAL_THEN `ring_pow Q ((qm:A->A->bool) z) p =
                    qm (ring_pow (ring_of_integers k) z p)`
      SUBST1_TAC THENL [ASM_SMT_TAC[RING_HOMOMORPHISM_POW]; ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_pow (ring_of_integers k) (z:A) p =
        ring_1 (ring_of_integers k)`
      SUBST1_TAC THENL
       [REWRITE_TAC[RING_OF_INTEGERS] THEN
        FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
          concl th = `ring_order k (z:A) = p`)) THEN
        ASM_SIMP_TAC[RING_POW_RING_ORDER];
        ASM_SMT_TAC[RING_HOMOMORPHISM_1]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!n. (G:A->A->bool) (ring_of_int (ring_of_integers k) n) = ring_of_int Q n`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_RING_OF_INT]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!n. (qm:A->A->bool) (ring_of_int (ring_of_integers k) n) =
          ring_of_int Q n`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_RING_OF_INT]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_of_int k (isum {i | i < phi p} c):A =
                  ring_of_int (ring_of_integers k) (isum {i | i < phi p} c)`
    SUBST1_TAC THENL [REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SIMP_TAC[RING_OF_INT_ISUM; FINITE_NUMSEG_LT] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(G:A->A->bool) (ring_pow (ring_of_integers k) z i) = ring_1 Q`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL [`ring_of_integers k:A ring`; `Q:(A->bool) ring`;
                     `G:A->A->bool`] RING_HOMOMORPHISM_POW) THEN
      ASM_SIMP_TAC[RING_POW_ONE];
      SIMP_TAC[RING_MUL_RID; RING_OF_INT]];
    ALL_TAC] THEN
  REWRITE_TAC[RING_OF_INTEGERS] THEN
  SUBGOAL_THEN `ring_pow k (x:A) p = ring_pow (ring_of_integers k) x p /\
                ring_of_int k (isum {i | i < phi p} c):A =
                ring_of_int (ring_of_integers k) (isum {i | i < phi p} c)`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
  EXPAND_TAC "qm" THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_COSET_EQ o lhand o snd) THEN
  ASM_SIMP_TAC[RING_POW; RING_OF_INT] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[RING_OF_INTEGERS]);;

(* 1 - z lies in (z^d - 1) for p not dividing d: z = (z^d)^e for d e = 1   *)
(* mod p.                                                                    *)
let CYCLOTOMIC_FIELD_LAMBDA_IN_POW_SUB_1 = prove
 (`!(k:A ring) (z:A) p d.
        number_field k /\ z IN ring_carrier k /\ ring_order k z = p /\
        prime p /\ ~(p divides d)
        ==> ring_sub k (ring_1 k) z IN
            ideal_generated (ring_of_integers k)
              {ring_sub k (ring_pow k z d) (ring_1 k)}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN `(z:A) IN ring_carrier(ring_of_integers k)` ASSUME_TAC THENL
   [ASM_MESON_TAC[CYCLOTOMIC_ROOT_IN_RING_OF_INTEGERS]; ALL_TAC] THEN
  MP_TAC(SPECL [`d:num`; `1`; `p:num`] CONG_SOLVE) THEN ANTS_TAC THENL
   [ONCE_REWRITE_TAC[COPRIME_SYM] THEN ASM_SIMP_TAC[PRIME_COPRIME_EQ];
    DISCH_THEN(X_CHOOSE_TAC `e:num`)] THEN
  SUBGOAL_THEN `ring_pow k (ring_pow k (z:A) d) e = z` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW_POW] THEN
    MP_TAC(ISPECL [`k:A ring`; `z:A`; `d * e:num`; `1`] RING_POW_EQ_GEN) THEN
    ASM_SIMP_TAC[RING_POW_1];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ring_of_integers k:A ring`; `ring_pow k (z:A) d`; `1`;
                 `e:num`] RING_DIVIDES_POW_SUB_1) THEN
  REWRITE_TAC[RING_OF_INTEGERS; DIVIDES_1] THEN ANTS_TAC THENL
   [MP_TAC(ISPECL [`ring_of_integers k:A ring`; `z:A`; `d:num`] RING_POW) THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_POW_1; RING_POW] THEN
  DISCH_THEN(MP_TAC o MATCH_MP IN_IDEAL_GENERATED_SING) THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_sub k (ring_1 k) (z:A) =
    ring_neg (ring_of_integers k) (ring_sub k z (ring_1 k))`
  SUBST1_TAC THENL
   [REWRITE_TAC[RING_OF_INTEGERS] THEN ASM_SIMP_TAC[RING_NEG_SUB; RING_1];
    MATCH_MP_TAC IN_RING_IDEAL_NEG THEN
    ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED]]);;

(* ------------------------------------------------------------------------- *)
(* The basis lemma.                                                          *)
(* ------------------------------------------------------------------------- *)

(* 1, z, ..., z^(p-2) is a Z-basis of Z[z] (CYCLOTOMIC_FIELD_INTEGRAL_BASIS) *)
(* so an integer n divides a combination of them in Z[z] only if it divides *)
(* every coefficient.                                                        *)
let CYCLOTOMIC_FIELD_BASIS_DIVIDES = prove
 (`!(k:A ring) (z:A) p n c.
        number_field k /\ z IN ring_carrier k /\ ring_order k z = p /\
        subfield_generated k {z} = k /\ prime p /\
        ring_sum k {i | i < p - 1}
          (\i. ring_mul k (ring_of_int k (c i)) (ring_pow k z i)) IN
        ideal_generated (ring_of_integers k) {ring_of_int k n}
        ==> !i. i < p - 1 ==> n divides c i`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 0) /\ phi p = p - 1` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[PRIME_IMP_NZ; PHI_PRIME]; ALL_TAC] THEN
  SUBGOAL_THEN `(z:A) IN ring_carrier(ring_of_integers k)` ASSUME_TAC THENL
   [ASM_MESON_TAC[CYCLOTOMIC_ROOT_IN_RING_OF_INTEGERS]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_of_int k n IN ring_carrier(ring_of_integers k):A->bool`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ring_of_integers k:A ring`; `n:int`] RING_OF_INT) THEN
    REWRITE_TAC[RING_OF_INTEGERS];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_comb(concl th) &&
    is_comb(rand(concl th)) &&
    fst(strip_comb(rand(concl th))) =
    `ideal_generated:A ring->(A->bool)->A->bool`)) THEN
  ASM_SIMP_TAC[IN_IDEAL_GENERATED_SING_EQ; ring_divides] THEN
  REWRITE_TAC[RING_OF_INTEGERS] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC o last o CONJUNCTS) THEN
  MP_TAC(ISPECL [`k:A ring`; `z:A`; `p:num`; `b:A`]
    CYCLOTOMIC_FIELD_RING_OF_INTEGERS_LINCOMB) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:num->int` SUBST_ALL_TAC) THEN
  MP_TAC(ISPECL [`ring_of_int k:int->A`; `integer_ring`;
                 `ring_of_integers k:A ring`; `p - 1`;
                 `\i. ring_pow k (z:A) i`; `c:num->int`;
                 `\i. n * (d:num->int) i`] FREE_BASIS_UNIQUE) THEN
  MP_TAC(ISPEC `ring_of_integers k:A ring`
    RING_HOMOMORPHISM_INTEGER_RING_OF_INT) THEN
  MP_TAC(ISPECL [`k:A ring`; `z:A`; `p:num`]
    CYCLOTOMIC_FIELD_INTEGRAL_BASIS) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS; INTEGER_RING; IN_UNIV] THEN
  REPEAT DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ANTS_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `i:num` THEN
    MATCH_MP_TAC MONO_IMP THEN REWRITE_TAC[] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[int_divides] THEN MESON_TAC[]] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!f:num->int.
      ring_sum (ring_of_integers k) {i | i < p - 1}
        (\i. ring_mul k (ring_of_int k (f i)) (ring_pow k (z:A) i)) =
      ring_sum k {i | i < p - 1}
        (\i. ring_mul k (ring_of_int k (f i)) (ring_pow k z i))`
  (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN MATCH_MP_TAC RING_SUM_RING_OF_INTEGERS THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `ring_mul (ring_of_integers k)
        (ring_of_int (ring_of_integers k) ((f:num->int) i))
        (ring_pow (ring_of_integers k) (z:A) i) IN
      ring_carrier (ring_of_integers k)`
    MP_TAC THENL
     [ASM_SIMP_TAC[RING_MUL; RING_OF_INT; RING_POW];
      REWRITE_TAC[RING_OF_INTEGERS]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[GSYM RING_SUM_LMUL; RING_OF_INT; RING_MUL; RING_POW;
               FINITE_NUMSEG_LT] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[RING_OF_INT_MUL] THEN
  ASM_SIMP_TAC[RING_MUL_ASSOC; RING_OF_INT; RING_POW]);;

(* An integer n divides a combination of 1, z, ..., z^(p-1) in Z[z] only if *)
(* all the coefficients are congruent mod n: subtracting c_(p-1) times the  *)
(* vanishing sum of all the powers leaves 1, z, ..., z^(p-2).               *)
let CYCLOTOMIC_FIELD_BASIS_CONGRUENT = prove
 (`!(k:A ring) (z:A) p n c.
        number_field k /\ z IN ring_carrier k /\ ring_order k z = p /\
        subfield_generated k {z} = k /\ prime p /\
        ring_sum k (0..p-1)
          (\i. ring_mul k (ring_of_int k (c i)) (ring_pow k z i)) IN
        ideal_generated (ring_of_integers k) {ring_of_int k n}
        ==> !i j. i < p /\ j < p ==> (c i == c j) (mod n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `2 <= p` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_GE_2]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i < p ==> n divides ((c:num->int) i - c (p - 1))`
  ASSUME_TAC THENL
   [ALL_TAC;
    MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(fun th ->
      MP_TAC(SPEC `i:num` th) THEN MP_TAC(SPEC `j:num` th)) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC INTEGER_RULE] THEN
  ABBREV_TAC `e = \i. (c:num->int) i - c (p - 1)` THEN
  MP_TAC(ISPECL [`k:A ring`; `z:A`; `p:num`; `n:int`; `e:num->int`]
    CYCLOTOMIC_FIELD_BASIS_DIVIDES) THEN
  ANTS_TAC THENL
   [ALL_TAC;
    DISCH_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    ASM_CASES_TAC `i = p - 1` THENL
     [ASM_REWRITE_TAC[INT_SUB_REFL; INT_DIVIDES_0];
      FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN EXPAND_TAC "e" THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_ARITH_TAC]] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `?m. p - 1 = SUC m` (X_CHOOSE_TAC `m:num`) THENL
   [EXISTS_TAC `p - 2` THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `{i:num | i < p - 1} = 0..m` SUBST1_TAC THENL
   [ASM_REWRITE_TAC[NUMSEG_LT; NOT_SUC; SUC_SUB1]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `z:A`; `p:num`] CYCLOTOMIC_FIELD_SUM_POWERS) THEN
  UNDISCH_TAC
   `ring_sum k (0..p - 1)
     (\i. ring_mul k (ring_of_int k ((c:num->int) i)) (ring_pow k (z:A) i)) IN
    ideal_generated (ring_of_integers k) {ring_of_int k n}` THEN
  EXPAND_TAC "e" THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[RING_SUM_CLAUSES_NUMSEG; LE_0; RING_MUL; RING_OF_INT;
               RING_POW] THEN
  REWRITE_TAC[RING_OF_INT_SUB] THEN
  ASM_SIMP_TAC[RING_SUB_RDISTRIB; RING_OF_INT; RING_POW; RING_SUM_SUB;
               FINITE_NUMSEG; RING_MUL; RING_SUM_LMUL] THEN
  MP_TAC(ISPECL [`k:A ring`; `0..m`;
     `\i. ring_mul k (ring_of_int k ((c:num->int) i)) (ring_pow k (z:A) i)`]
    RING_SUM) THEN
  MP_TAC(ISPECL [`k:A ring`; `0..m`; `\i. ring_pow k (z:A) i`] RING_SUM) THEN
  ABBREV_TAC
   `sa = ring_sum k (0..m)
          (\i. ring_mul k (ring_of_int k ((c:num->int) i))
                          (ring_pow k (z:A) i))` THEN
  ABBREV_TAC `sz = ring_sum k (0..m) (\i. ring_pow k (z:A) i)` THEN
  MP_TAC(ISPECL [`k:A ring`; `(c:num->int) (SUC m)`] RING_OF_INT) THEN
  MP_TAC(ISPECL [`k:A ring`; `z:A`; `SUC m`] RING_POW) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_comb(concl th) &&
    is_comb(rand(concl th)) &&
    fst(strip_comb(rand(concl th))) =
    `ideal_generated:A ring->(A->bool)->A->bool`)) THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  UNDISCH_TAC `ring_add k sz (ring_pow k (z:A) (SUC m)) = ring_0 k` THEN
  MAP_EVERY UNDISCH_TAC
   [`(sa:A) IN ring_carrier k`; `(sz:A) IN ring_carrier k`;
    `ring_of_int k ((c:num->int) (SUC m)):A IN ring_carrier k`;
    `ring_pow k (z:A) (SUC m) IN ring_carrier k`] THEN
  SPEC_TAC(`ring_pow k (z:A) (SUC m)`,`w:A`) THEN
  SPEC_TAC(`ring_of_int k ((c:num->int) (SUC m)):A`,`d:A`) THEN
  CONV_TAC RING_RULE);;

(* ------------------------------------------------------------------------- *)
(* Complex conjugation.                                                      *)
(* ------------------------------------------------------------------------- *)

(* The automorphism c of Q(z) with c z = z^(-1) is an involution and is     *)
(* complex conjugation under every complex embedding.                        *)
let CYCLOTOMIC_FIELD_INVERSION_CNJ = prove
 (`!(k:A ring) (z:A) n c.
        number_field k /\ z IN ring_carrier k /\ ring_order k z = n /\
        ~(n = 0) /\ subfield_generated k {z} = k /\
        c IN group_carrier
              (galois_group (subfield_generated k {},k) I) /\
        c z = ring_inv k z
        ==> (!x. x IN ring_carrier k ==> c (c x) = x) /\
            (!g x. g IN complex_embeddings k /\ x IN ring_carrier k
                   ==> g (c x) = cnj (g x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_GROUP_RING_HOMOMORPHISM) THEN
  SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_pow k (z:A) n = ring_1 k` ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      concl th = `ring_order k (z:A) = n`)) THEN
    ASM_SIMP_TAC[RING_POW_RING_ORDER];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_unit k (z:A)` ASSUME_TAC THENL
   [REWRITE_TAC[ring_unit] THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `ring_pow k (z:A) (n - 1)` THEN
    ASM_SIMP_TAC[RING_POW; GSYM(CONJUNCT2 ring_pow);
                 ARITH_RULE `~(n = 0) ==> SUC(n - 1) = n`];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`(c:A->A) o c`; `I:A->A`; `k:A ring`; `k:A ring`; `{z:A}`]
      RING_HOMOMORPHISMS_EQ_FROM_SUBFIELD_GENERATED) THEN
    ASM_REWRITE_TAC[RING_HOMOMORPHISM_I; IN_SING; NOT_IN_EMPTY; o_THM;
                    I_THM] THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
        EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[];
        X_GEN_TAC `w:A` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
        MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `c:A->A`]
          RING_HOMOMORPHISM_INV) THEN
        ASM_SIMP_TAC[RING_INV_INV]];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`g:A->complex`; `x:A`] THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[complex_embeddings; IN_ELIM_THM]) THEN
  MP_TAC(ISPECL [`(g:A->complex) o (c:A->A)`; `cnj o (g:A->complex)`;
                 `k:A ring`; `complex_ring`; `{z:A}`]
    RING_HOMOMORPHISMS_EQ_FROM_SUBFIELD_GENERATED) THEN
  ASM_REWRITE_TAC[IN_SING; NOT_IN_EMPTY; o_THM] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `complex_ring` THEN ASM_REWRITE_TAC[RING_HOMOMORPHISM_CNJ];
      X_GEN_TAC `w:A` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`k:A ring`; `complex_ring`; `g:A->complex`]
        RING_HOMOMORPHISM_INV) THEN
      ASM_SIMP_TAC[COMPLEX_RING_CLAUSES] THEN DISCH_THEN(K ALL_TAC) THEN
      MP_TAC(ISPECL [`k:A ring`; `g:A->complex`; `z:A`; `n:num`]
        COMPLEX_EMBEDDINGS_ROOT_OF_UNITY) THEN
      ASM_REWRITE_TAC[complex_embeddings; IN_ELIM_THM] THEN
      ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_TAC] THEN
      ASM_REWRITE_TAC[COMPLEX_RING_INV; COMPLEX_INV_CNJ; COMPLEX_POW_ONE;
                      COMPLEX_DIV_1]];
    DISCH_THEN(MP_TAC o SPEC `x:A`) THEN ASM_REWRITE_TAC[]]);;

(* The inversion z |-> z^(-1) maps the ideal (1 - z) into itself, since     *)
(* 1 - z^(-1) = (1 - z) (-z^(-1)).                                          *)
let CYCLOTOMIC_FIELD_INVERSION_LAMBDA = prove
 (`!(k:A ring) (z:A) n c x.
        number_field k /\ z IN ring_carrier k /\ ring_order k z = n /\
        ~(n = 0) /\
        c IN group_carrier
              (galois_group (subfield_generated k {},k) I) /\
        c z = ring_inv k z /\
        x IN ideal_generated (ring_of_integers k) {ring_sub k (ring_1 k) z}
        ==> c x IN ideal_generated (ring_of_integers k)
                     {ring_sub k (ring_1 k) z}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_GROUP_RING_HOMOMORPHISM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_GROUP_RING_OF_INTEGERS) THEN
  MAP_EVERY (fun t -> FIRST_ASSUM(ASSUME_TAC o MATCH_MP t))
   [RING_HOMOMORPHISM_MUL; RING_HOMOMORPHISM_SUB; RING_HOMOMORPHISM_1] THEN
  SUBGOAL_THEN `(z:A) IN ring_carrier(ring_of_integers k)` ASSUME_TAC THENL
   [ASM_MESON_TAC[CYCLOTOMIC_ROOT_IN_RING_OF_INTEGERS]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_inv k (z:A) IN ring_carrier(ring_of_integers k)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      concl th = `(c:A->A) z = ring_inv k z`)) THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub k (ring_1 k) (z:A) IN ring_carrier(ring_of_integers k)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_sub (ring_of_integers k) (ring_1 (ring_of_integers k)) (z:A) IN
      ring_carrier(ring_of_integers k)`
    MP_TAC THENL
     [MATCH_MP_TAC RING_SUB THEN ASM_REWRITE_TAC[RING_1];
      REWRITE_TAC[RING_OF_INTEGERS]];
    ALL_TAC] THEN
  UNDISCH_TAC
   `(x:A) IN
    ideal_generated (ring_of_integers k) {ring_sub k (ring_1 k) z}` THEN
  ASM_SIMP_TAC[IN_IDEAL_GENERATED_SING_EQ] THEN
  REWRITE_TAC[ring_divides; RING_OF_INTEGERS] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `t:A` STRIP_ASSUME_TAC))) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(t:A) IN ring_carrier k /\ ring_inv k (z:A) IN ring_carrier k /\
    (c:A->A) t IN ring_carrier(ring_of_integers k)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[RING_OF_INTEGERS_SUBSET; SUBSET];
      ASM_MESON_TAC[RING_OF_INTEGERS_SUBSET; SUBSET];
      ASM SET_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(c:A->A) t IN ring_carrier k` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_SUB; RING_1] THEN CONJ_TAC THENL
   [SUBGOAL_THEN
     `ring_mul (ring_of_integers k)
       (ring_sub (ring_of_integers k) (ring_1 (ring_of_integers k))
         (ring_inv k z)) ((c:A->A) t) IN ring_carrier(ring_of_integers k)`
    MP_TAC THENL
     [ASM_SIMP_TAC[RING_MUL; RING_SUB; RING_1]; REWRITE_TAC[RING_OF_INTEGERS]];
    EXISTS_TAC `ring_neg k (ring_mul k (ring_inv k z) ((c:A->A) t))` THEN
    CONJ_TAC THENL
     [SUBGOAL_THEN
       `ring_neg (ring_of_integers k)
         (ring_mul (ring_of_integers k) (ring_inv k z) ((c:A->A) t)) IN
        ring_carrier(ring_of_integers k)`
      MP_TAC THENL
       [ASM_SIMP_TAC[RING_MUL; RING_NEG]; REWRITE_TAC[RING_OF_INTEGERS]];
      MP_TAC(ISPECL [`k:A ring`; `z:A`] RING_ORDER_NONZERO_INV) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
      MP_TAC(ISPECL [`k:A ring`; `z:A`] RING_MUL_RINV) THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(RING_RULE
       `!r z w c:A. c IN ring_carrier r /\ w IN ring_carrier r /\
                    z IN ring_carrier r
                    ==> ring_mul r z w = ring_1 r
                    ==> ring_mul r (ring_sub r (ring_1 r) w) c =
                        ring_mul r (ring_sub r (ring_1 r) z)
                          (ring_neg r (ring_mul r w c))`) THEN
      ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* Roots of unity and Kummer's lemma on units.                               *)
(* ------------------------------------------------------------------------- *)

(* For an odd prime p the roots of unity of Q(z) are the +/- z^j: the roots *)
(* of unity form a cyclic group of an order w with 2 p dividing w (z, -1)    *)
(* and phi(w) dividing [k:Q] = p - 1, so w = 2 p, and x^p = 1 or (-x)^p = 1. *)
let CYCLOTOMIC_FIELD_ROOTS_OF_UNITY = prove
 (`!(k:A ring) (z:A) p x.
        number_field k /\ z IN ring_carrier k /\ ring_order k z = p /\
        subfield_generated k {z} = k /\ prime p /\ ~(p = 2) /\
        x IN ring_carrier k /\ (?n. 1 <= n /\ ring_pow k x n = ring_1 k)
        ==> ?j. x = ring_pow k z j \/ x = ring_neg k (ring_pow k z j)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `integral_domain(k:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD; FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(p = 0) /\ 3 <= p /\ ~EVEN p` STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_ODD) THEN
    ASM_REWRITE_TAC[GSYM NOT_EVEN] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_pow k (z:A) p = ring_1 k` ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      concl th = `ring_order k (z:A) = p`)) THEN
    ASM_SIMP_TAC[RING_POW_RING_ORDER];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NUMBER_FIELD_ROOTS_OF_UNITY_CYCLIC) THEN
  DISCH_THEN(X_CHOOSE_THEN `g:A` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC)
    (LABEL_TAC "gen")))) THEN
  ABBREV_TAC `w = ring_order k (g:A)` THEN
  SUBGOAL_THEN `~(w = 0)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `g:A`; `m:num`] RING_POW_EQ_1) THEN
    ASM_REWRITE_TAC[DIVIDES_ZERO] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y:A. y IN ring_carrier k /\ (?n. 1 <= n /\ ring_pow k y n = ring_1 k)
          ==> ring_pow k y w = ring_1 k`
  ASSUME_TAC THENL
   [X_GEN_TAC `y:A` THEN DISCH_TAC THEN
    USE_THEN "gen" (MP_TAC o SPEC `y:A`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `j:num` SUBST1_TAC) THEN
    ASM_SIMP_TAC[RING_POW_POW] THEN ONCE_REWRITE_TAC[MULT_SYM] THEN
    ASM_SIMP_TAC[GSYM RING_POW_POW] THEN EXPAND_TAC "w" THEN
    ASM_SIMP_TAC[RING_POW_RING_ORDER; RING_POW_ONE];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_neg k (ring_1 k) = ring_1 (k:A ring))` ASSUME_TAC THENL
   [DISCH_THEN(MP_TAC o MATCH_MP (RING_RULE
     `!r:A ring. ring_neg r (ring_1 r) = ring_1 r
                 ==> ring_of_num r 2 = ring_0 r`)) THEN
    ASM_SIMP_TAC[NUMBER_FIELD_RING_OF_NUM_EQ_0; ARITH_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `w = 2 * p` ASSUME_TAC THENL
   [MATCH_MP_TAC PHI_DIVIDES_PRED_PRIME_MULTIPLE THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC(NUMBER_RULE
       `!a b w:num. coprime(a,b) /\ a divides w /\ b divides w
                    ==> (a * b) divides w`) THEN
      REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC DISTINCT_PRIME_COPRIME THEN ASM_REWRITE_TAC[PRIME_2] THEN
        ASM_ARITH_TAC;
        REWRITE_TAC[DIVIDES_2] THEN
        SUBGOAL_THEN `ring_pow k (ring_neg k (ring_1 k)) w = ring_1 (k:A ring)`
        MP_TAC THENL
         [FIRST_ASSUM MATCH_MP_TAC THEN SIMP_TAC[RING_NEG; RING_1] THEN
          EXISTS_TAC `2` THEN
          SIMP_TAC[RING_POW_NEG; RING_1; RING_POW_ONE; ARITH];
          SIMP_TAC[RING_POW_NEG; RING_1; RING_POW_ONE] THEN
          ASM_CASES_TAC `EVEN w` THEN ASM_REWRITE_TAC[]];
        MP_TAC(ISPECL [`k:A ring`; `z:A`; `w:num`] RING_POW_EQ_1) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
        FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
        EXISTS_TAC `p:num` THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC];
      MP_TAC(ISPECL [`k:A ring`; `g:A`; `w:num`]
        NUMBER_FIELD_ROOT_OF_UNITY_PHI_DIVIDES) THEN
      MP_TAC(ISPECL [`k:A ring`; `z:A`; `p:num`] CYCLOTOMIC_FIELD_DEGREE) THEN
      ASM_SIMP_TAC[PHI_PRIME]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_pow k (ring_pow k x p) 2 = ring_1 (k:A ring)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW_POW] THEN ONCE_REWRITE_TAC[MULT_SYM] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      concl th = `w = 2 * p`)) THEN
    FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_pow k x p = ring_1 k \/
    ring_pow k x p = ring_neg k (ring_1 (k:A ring))`
  MP_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `ring_pow k x p:A`] (INTEGRAL_DOMAIN_RULE
     `!r x:A. integral_domain r /\ x IN ring_carrier r /\
              ring_pow r x 2 = ring_1 r
              ==> x = ring_1 r \/ x = ring_neg r (ring_1 r)`)) THEN
    ASM_SIMP_TAC[RING_POW];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `z:A`; `p:num`] ROOTS_OF_UNITY_RING_ORDER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o REWRITE_RULE[EXTENSION] o CONJUNCT1) THEN
  STRIP_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `x:A`) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; IN_IMAGE] THEN MESON_TAC[];
    FIRST_X_ASSUM(MP_TAC o SPEC `ring_neg k x:A`) THEN
    ASM_SIMP_TAC[IN_ELIM_THM; IN_IMAGE; RING_NEG; RING_POW_NEG; RING_NEG_NEG;
                 RING_1] THEN
    DISCH_THEN(X_CHOOSE_THEN `j:num` (ASSUME_TAC o CONJUNCT1)) THEN
    EXISTS_TAC `j:num` THEN DISJ2_TAC THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[RING_NEG_NEG]]);;

(* A unit u of Z[z] is +/- z^j times its complex conjugate: a = u / c(u) is *)
(* an algebraic integer with all conjugates of modulus 1, so a root of unity *)
(* (RING_OF_INTEGERS_ROOT_OF_UNITY), so +/- z^j.                            *)
let CYCLOTOMIC_FIELD_UNIT_CONJUGATE = prove
 (`!(k:A ring) (z:A) p c u.
        number_field k /\ z IN ring_carrier k /\ ring_order k z = p /\
        subfield_generated k {z} = k /\ prime p /\ ~(p = 2) /\
        c IN group_carrier
              (galois_group (subfield_generated k {},k) I) /\
        c z = ring_inv k z /\ ring_unit (ring_of_integers k) u
        ==> ?j. u = ring_mul k (ring_pow k z j) (c u) \/
                u = ring_neg k (ring_mul k (ring_pow k z j) (c u))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `z:A`; `p:num`; `c:A->A`]
    CYCLOTOMIC_FIELD_INVERSION_CNJ) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_GROUP_RING_HOMOMORPHISM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_GROUP_RING_OF_INTEGERS) THEN
  MAP_EVERY (fun t -> FIRST_ASSUM(ASSUME_TAC o MATCH_MP t))
   [RING_HOMOMORPHISM_MUL; RING_HOMOMORPHISM_1] THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_carrier(ring_of_integers k):A->bool`;
                 `u:A`] RING_UNIT_SUBRING_GENERATED) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS_SUBRING] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(u:A) IN ring_carrier k /\ ring_inv k u IN ring_carrier k /\
    (c:A->A) u IN ring_carrier(ring_of_integers k) /\
    c (ring_inv k u) IN ring_carrier(ring_of_integers k)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET; SUBSET];
      ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET; SUBSET];
      ASM SET_TAC[];
      ASM SET_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(c:A->A) u IN ring_carrier k /\ c (ring_inv k u) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; ALL_TAC] THEN
  ABBREV_TAC `a = ring_mul k u ((c:A->A) (ring_inv k u))` THEN
  SUBGOAL_THEN `ring_mul k a ((c:A->A) u) = u` ASSUME_TAC THENL
   [EXPAND_TAC "a" THEN
    SUBGOAL_THEN `ring_mul k ((c:A->A) (ring_inv k u)) (c u) = ring_1 k`
    MP_TAC THENL
     [SUBGOAL_THEN `ring_mul k (ring_inv k u) (u:A) = ring_1 k` MP_TAC THENL
       [ASM_SIMP_TAC[RING_MUL_LINV]; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o AP_TERM `c:A->A`) THEN ASM_SIMP_TAC[];
      UNDISCH_TAC `(u:A) IN ring_carrier k` THEN
      UNDISCH_TAC `(c:A->A) u IN ring_carrier k` THEN
      UNDISCH_TAC `(c:A->A) (ring_inv k u) IN ring_carrier k` THEN
      CONV_TAC RING_RULE];
    ALL_TAC] THEN
  SUBGOAL_THEN `(a:A) IN ring_carrier(ring_of_integers k)` ASSUME_TAC THENL
   [EXPAND_TAC "a" THEN
    SUBGOAL_THEN
     `ring_mul (ring_of_integers k) u ((c:A->A) (ring_inv k u)) IN
      ring_carrier(ring_of_integers k)`
    MP_TAC THENL
     [ASM_SIMP_TAC[RING_MUL]; REWRITE_TAC[RING_OF_INTEGERS]];
    ALL_TAC] THEN
  SUBGOAL_THEN `?n. 1 <= n /\ ring_pow k (a:A) n = ring_1 k` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `a:A`] RING_OF_INTEGERS_ROOT_OF_UNITY) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    X_GEN_TAC `g:A->complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN `ring_homomorphism(k,complex_ring) (g:A->complex)`
    ASSUME_TAC THENL
     [UNDISCH_TAC `(g:A->complex) IN complex_embeddings k` THEN
      SIMP_TAC[complex_embeddings; IN_ELIM_THM];
      ALL_TAC] THEN
    SUBGOAL_THEN `(g:A->complex) u * g (ring_inv k u) = Cx(&1)` ASSUME_TAC
    THENL
     [SUBGOAL_THEN
       `(g:A->complex) (ring_mul k u (ring_inv k u)) = g (ring_1 k)`
      MP_TAC THENL
       [AP_TERM_TAC THEN ASM_SIMP_TAC[RING_MUL_RINV]; ALL_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`; `complex_ring`; `g:A->complex`]
        RING_HOMOMORPHISM_MUL) THEN
      MP_TAC(ISPECL [`k:A ring`; `complex_ring`; `g:A->complex`]
        RING_HOMOMORPHISM_1) THEN
      ASM_SIMP_TAC[COMPLEX_RING_CLAUSES];
      ALL_TAC] THEN
    EXPAND_TAC "a" THEN
    MP_TAC(ISPECL [`k:A ring`; `complex_ring`; `g:A->complex`]
      RING_HOMOMORPHISM_MUL) THEN
    ASM_SIMP_TAC[COMPLEX_RING_CLAUSES] THEN DISCH_THEN(K ALL_TAC) THEN
    REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CNJ] THEN
    REWRITE_TAC[GSYM COMPLEX_NORM_MUL] THEN
    ASM_REWRITE_TAC[COMPLEX_NORM_CX; REAL_ABS_NUM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `z:A`; `p:num`; `a:A`]
    CYCLOTOMIC_FIELD_ROOTS_OF_UNITY) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET; SUBSET];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `j:num` THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `a:A`)) THENL
   [DISJ1_TAC; DISJ2_TAC] THEN
  FIRST_X_ASSUM(GEN_REWRITE_TAC LAND_CONV o (fun th -> [SYM th]) o
    check (fun th -> is_eq(concl th) && rhs(concl th) = `u:A`)) THEN
  ASM_SIMP_TAC[RING_MUL_LNEG; RING_POW]);;

(* No unit v of Z[z] has c v = -v: v = m mod (1 - z) for an integer m, and  *)
(* c fixes (1 - z), so -v = m too and 2 = (v - m - (-v - m)) / v would lie  *)
(* in (1 - z), while p does not divide 2.                                   *)
let CYCLOTOMIC_FIELD_UNIT_NOT_ANTI_INVARIANT = prove
 (`!(k:A ring) (z:A) p c v.
        number_field k /\ z IN ring_carrier k /\ ring_order k z = p /\
        subfield_generated k {z} = k /\ prime p /\ ~(p = 2) /\
        c IN group_carrier
              (galois_group (subfield_generated k {},k) I) /\
        c z = ring_inv k z /\ ring_unit (ring_of_integers k) v
        ==> ~(c v = ring_neg k v)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(p = 0) /\ 3 <= p` STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN ASM_ARITH_TAC; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_GROUP_RING_HOMOMORPHISM) THEN
  MAP_EVERY (fun t -> FIRST_ASSUM(ASSUME_TAC o MATCH_MP t))
   [RING_HOMOMORPHISM_SUB; RING_HOMOMORPHISM_RING_OF_INT] THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_carrier(ring_of_integers k):A->bool`;
                 `v:A`] RING_UNIT_SUBRING_GENERATED) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS_SUBRING] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(v:A) IN ring_carrier k /\ ring_inv k v IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `z:A`; `p:num`; `v:A`]
    CYCLOTOMIC_FIELD_CONGRUENT_INTEGER_MOD_LAMBDA) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `m:int`) THEN
  ABBREV_TAC
   `J = ideal_generated (ring_of_integers k) {ring_sub k (ring_1 k) (z:A)}` THEN
  SUBGOAL_THEN `ring_ideal (ring_of_integers k) (J:A->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "J" THEN REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_sub k (ring_neg k v) (ring_of_int k m) IN (J:A->bool)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_sub k (ring_neg k v) (ring_of_int k m) =
      (c:A->A) (ring_sub k v (ring_of_int k m))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[RING_OF_INT];
      EXPAND_TAC "J" THEN MATCH_MP_TAC CYCLOTOMIC_FIELD_INVERSION_LAMBDA THEN
      EXISTS_TAC `p:num` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_of_int k (&2):A IN J` MP_TAC THENL
   [SUBGOAL_THEN
     `ring_of_int k (&2):A =
      ring_mul (ring_of_integers k)
       (ring_sub (ring_of_integers k) (ring_sub k v (ring_of_int k m))
          (ring_sub k (ring_neg k v) (ring_of_int k m)))
       (ring_inv k v)`
    SUBST1_TAC THENL
     [REWRITE_TAC[RING_OF_INTEGERS] THEN
      MP_TAC(ISPECL [`k:A ring`; `v:A`] RING_MUL_RINV) THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `(v:A) IN ring_carrier k` THEN
      UNDISCH_TAC `ring_inv k (v:A) IN ring_carrier k` THEN
      CONV_TAC RING_RULE;
      MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC IN_RING_IDEAL_SUB THEN ASM_REWRITE_TAC[]];
    EXPAND_TAC "J" THEN
    MP_TAC(ISPECL [`k:A ring`; `z:A`; `p:num`; `&2:int`]
      CYCLOTOMIC_FIELD_INTEGER_IN_LAMBDA) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[GSYM num_divides] THEN
    DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN ASM_ARITH_TAC]);;

(* Kummer's unit lemma: every unit u of Z[z] is z^j v with v a real unit. *)
(* With u = +/- z^i c(u) and 2 b = i mod p, v = z^(-b) u has c v = +/- v, *)
(* and c v = -v is impossible for a unit                                 *)
(* (CYCLOTOMIC_FIELD_UNIT_NOT_ANTI_INVARIANT).                           *)
let CYCLOTOMIC_FIELD_UNIT_ROOT_TIMES_REAL = prove
 (`!(k:A ring) (z:A) p c u.
        number_field k /\ z IN ring_carrier k /\ ring_order k z = p /\
        subfield_generated k {z} = k /\ prime p /\ ~(p = 2) /\
        c IN group_carrier
              (galois_group (subfield_generated k {},k) I) /\
        c z = ring_inv k z /\ ring_unit (ring_of_integers k) u
        ==> ?j v. ring_unit (ring_of_integers k) v /\ c v = v /\
                  u = ring_mul k (ring_pow k z j) v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 0) /\ 3 <= p` STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `z:A`; `p:num`; `c:A->A`; `u:A`]
    CYCLOTOMIC_FIELD_UNIT_CONJUGATE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `j:num`) THEN
  MP_TAC(ISPECL [`k:A ring`; `z:A`; `p:num`; `c:A->A`]
    CYCLOTOMIC_FIELD_INVERSION_CNJ) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_GROUP_RING_HOMOMORPHISM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_GROUP_RING_OF_INTEGERS) THEN
  MAP_EVERY (fun t -> FIRST_ASSUM(ASSUME_TAC o MATCH_MP t))
   [RING_HOMOMORPHISM_MUL; RING_HOMOMORPHISM_SUB; RING_HOMOMORPHISM_NEG;
    RING_HOMOMORPHISM_POW; RING_HOMOMORPHISM_RING_OF_INT] THEN
  SUBGOAL_THEN `(z:A) IN ring_carrier(ring_of_integers k)` ASSUME_TAC THENL
   [ASM_SMT_TAC[CYCLOTOMIC_ROOT_IN_RING_OF_INTEGERS]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `z:A`] RING_ORDER_NONZERO_INV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  ABBREV_TAC `y = ring_inv k (z:A)` THEN
  SUBGOAL_THEN `(y:A) IN ring_carrier k /\ ring_mul k z y = ring_1 k`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "y" THEN ASM_SIMP_TAC[RING_INV; RING_MUL_RINV]; ALL_TAC] THEN
  SUBGOAL_THEN `(y:A) IN ring_carrier(ring_of_integers k) /\ (c:A->A) y = z`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      concl th = `(c:A->A) z = y`)) THEN
    ASM_SIMP_TAC[] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_carrier(ring_of_integers k):A->bool`;
                 `u:A`] RING_UNIT_SUBRING_GENERATED) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS_SUBRING] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(c:A->A) u IN ring_carrier(ring_of_integers k)`
  ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(u:A) IN ring_carrier k /\ ring_inv k u IN ring_carrier k /\
    (c:A->A) u IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; ALL_TAC] THEN
  MP_TAC(SPECL [`2`; `j:num`; `p:num`] CONG_SOLVE) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC DISTINCT_PRIME_COPRIME THEN ASM_REWRITE_TAC[PRIME_2] THEN
    ASM_ARITH_TAC;
    DISCH_THEN(X_CHOOSE_TAC `b:num`)] THEN
  ABBREV_TAC `w = ring_pow k (z:A) b` THEN
  SUBGOAL_THEN `ring_pow k (z:A) j = ring_mul k w w` ASSUME_TAC THENL
   [EXPAND_TAC "w" THEN ASM_SIMP_TAC[GSYM RING_POW_ADD] THEN
    MP_TAC(ISPECL [`k:A ring`; `z:A`; `j:num`; `b + b:num`]
      RING_POW_EQ_GEN) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    UNDISCH_TAC `(2 * b == j) (mod p)` THEN CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  ABBREV_TAC `t = ring_pow k (y:A) b` THEN
  SUBGOAL_THEN
   `(w:A) IN ring_carrier k /\ (t:A) IN ring_carrier k /\
    ring_mul k w t = ring_1 k /\ (c:A->A) t = w /\
    w IN ring_carrier(ring_of_integers k) /\
    t IN ring_carrier(ring_of_integers k)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["w"; "t"] THEN
    ASM_SIMP_TAC[RING_POW; GSYM RING_MUL_POW; RING_POW_ONE] THEN
    SUBGOAL_THEN
     `ring_pow (ring_of_integers k) (z:A) b IN
      ring_carrier(ring_of_integers k) /\
      ring_pow (ring_of_integers k) (y:A) b IN
      ring_carrier(ring_of_integers k)`
    MP_TAC THENL
     [ASM_SIMP_TAC[RING_POW]; ASM_REWRITE_TAC[RING_OF_INTEGERS]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul k t (w:A) = ring_1 k` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_MUL_SYM]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_unit (ring_of_integers k) (ring_mul k t (u:A))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `ring_unit (ring_of_integers k) (t:A)` ASSUME_TAC THENL
     [REWRITE_TAC[ring_unit; RING_OF_INTEGERS] THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_unit (ring_of_integers k) (ring_mul (ring_of_integers k) t (u:A))`
    MP_TAC THENL
     [MATCH_MP_TAC RING_UNIT_MUL THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[RING_OF_INTEGERS]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(c:A->A) (ring_mul k t u) = ring_mul k w (c u)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `z:A`; `p:num`; `c:A->A`; `ring_mul k t (u:A)`]
    CYCLOTOMIC_FIELD_UNIT_NOT_ANTI_INVARIANT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MAP_EVERY EXISTS_TAC [`b:num`; `ring_mul k t (u:A)`] THEN
  ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [FIRST_X_ASSUM(DISJ_CASES_THEN MP_TAC o check (is_disj o concl)) THEN
    ASM_REWRITE_TAC[] THENL
     [MAP_EVERY UNDISCH_TAC
       [`ring_mul k t (w:A) = ring_1 k`; `(u:A) IN ring_carrier k`;
        `(c:A->A) u IN ring_carrier k`; `(w:A) IN ring_carrier k`;
        `(t:A) IN ring_carrier k`] THEN
      CONV_TAC RING_RULE;
      DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o check (fun th ->
        concl th = `~(ring_mul k w ((c:A->A) u) =
                      ring_neg k (ring_mul k t u))`)) THEN
      MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN
      UNDISCH_TAC
       `u = ring_neg k (ring_mul k (ring_mul k w w) ((c:A->A) u))` THEN
      MAP_EVERY UNDISCH_TAC
       [`ring_mul k t (w:A) = ring_1 k`; `(u:A) IN ring_carrier k`;
        `(c:A->A) u IN ring_carrier k`; `(w:A) IN ring_carrier k`;
        `(t:A) IN ring_carrier k`] THEN
      CONV_TAC RING_RULE];
    MAP_EVERY UNDISCH_TAC
     [`ring_mul k w (t:A) = ring_1 k`; `(u:A) IN ring_carrier k`;
      `(w:A) IN ring_carrier k`; `(t:A) IN ring_carrier k`] THEN
    CONV_TAC RING_RULE]);;
