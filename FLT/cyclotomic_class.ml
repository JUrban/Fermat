(* ========================================================================= *)
(* Class number one of Q(z) for z of prime order p = 5, 7, 11, 13: the ring  *)
(* of integers Z[z] is a principal ideal domain (CYCLOTOMIC_FIELD_PID_5,     *)
(* CYCLOTOMIC_FIELD_PID_7, CYCLOTOMIC_FIELD_PID_11, CYCLOTOMIC_FIELD_PID_13). *)
(* So 5, 7, 11 and 13 are regular primes, as FLT for these exponents by      *)
(* Kummer needs.                                                             *)
(*                                                                           *)
(* General results, for k = Q(z), z of prime order p, O = Z[z]: the norm of *)
(* sum_i a_i z^i is the product over c = 1, ..., p - 1 of sum_i a_i z^(c i)  *)
(* (CYCLOTOMIC_FIELD_NORM_POWER_SUM); an element of norm +-l^f, f = order p *)
(* l (the residue degree of the primes above l), generates a prime above l, *)
(* so by Galois transitivity every prime above l is principal                *)
(* (CYCLOTOMIC_FIELD_PRIMES_ABOVE_PRINCIPAL); the unique prime above p is    *)
(* (1 - z) (CYCLOTOMIC_FIELD_PRIMES_ABOVE_RAMIFIED_PRINCIPAL); and O is a    *)
(* PID if the Hermite bound of FLT/hermite_class.ml forces N(P) <= B         *)
(* and the primes above every q <> p with q^(order p q) <= B are principal   *)
(* (CYCLOTOMIC_FIELD_PID_CRITERION).                                         *)
(*                                                                           *)
(* Routes. The bound B is 1, 5, 314 and 5950 for p = 5, 7, 11, 13           *)
(* (CYCLOTOMIC_HERMITE_BOUND_RULE, exact rational arithmetic). The primes    *)
(* q <= B are enumerated (CYCLOTOMIC_SMALL_PRIMES_RULE: q^2 > B forces       *)
(* order p q = 1, that is q = 1 mod p), and each is certified by an element  *)
(* of norm q^(order p q) found offline: its norm is the product of its p -   *)
(* 1 conjugates, a polynomial identity modulo                                *)
(* 1 + z + ... + z^(p-1) = 0 checked by RING_RULE                            *)
(* (CYCLOTOMIC_CERTIFICATE_RULE). Bounds: none needed for 5 and 7; 3, 23,    *)
(* 67, 89, 199 for 11; 2, 3, 5 and the 59 primes l = 1 mod 13 below 5950    *)
(* for 13.                                                                   *)
(* ========================================================================= *)

needs "ANT/cyclotomic_split.ml";;
needs "ANT/cyclotomic_galois.ml";;
needs "ANT/cyclotomic_subfields.ml";;
needs "ANT/decomposition.ml";;
needs "ANT/conjugate_ideals.ml";;
needs "ANT/power_basis.ml";;
needs "FLT/hermite_class.ml";;

(* ------------------------------------------------------------------------- *)
(* General results on Q(z), z of prime order p.                              *)
(* ------------------------------------------------------------------------- *)

(* In Q(z), z of prime order p, the norm of sum_i a_i z^i is the product    *)
(* over c = 1, ..., p - 1 of its conjugates sum_i a_i z^(c i)                *)
(* (ALGEBRA_TRACE_NORM_GALOIS, the automorphisms z |-> z^c).                 *)
let CYCLOTOMIC_FIELD_NORM_POWER_SUM = prove
 (`!(k:A ring) (z:A) p m (a:num->int).
        number_field k /\ z IN ring_carrier k /\ ring_order k z = p /\
        subfield_generated k {z} = k /\ prime p
        ==> algebra_norm (subfield_generated k {},k) I
              (ring_sum k (0..m)
                 (\i. ring_mul k (ring_of_int k (a i)) (ring_pow k z i))) =
            ring_product k (1..p-1)
              (\c. ring_sum k (0..m)
                     (\i. ring_mul k (ring_of_int k (a i))
                                     (ring_pow k z (c * i))))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `x = ring_sum k (0..m)
          (\i. ring_mul k (ring_of_int k ((a:num->int) i))
                          (ring_pow k (z:A) i))` THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier k` ASSUME_TAC THENL
   [EXPAND_TAC "x" THEN REWRITE_TAC[RING_SUM]; ALL_TAC] THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated k {}:A ring`;
                 `k:A ring`; `x:A`] ALGEBRA_TRACE_NORM_GALOIS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_MESON_TAC[number_field];
      MATCH_MP_TAC CYCLOTOMIC_FIELD_GALOIS_EXTENSION THEN
      MAP_EVERY EXISTS_TAC [`z:A`; `p:num`] THEN ASM_REWRITE_TAC[]];
    DISCH_THEN(SUBST1_TAC o REWRITE_RULE[I_THM] o CONJUNCT1)] THEN
  SUBGOAL_THEN
   `!c. ?s. 0 < c /\ c < p
            ==> s IN group_carrier
                      (galois_group (subfield_generated k {},k) I) /\
                s (z:A) = ring_pow k z c`
  MP_TAC THENL
   [X_GEN_TAC `c:num` THEN REWRITE_TAC[RIGHT_EXISTS_IMP_THM] THEN
    STRIP_TAC THEN MATCH_MP_TAC CYCLOTOMIC_FIELD_GALOIS_GROUP_EXISTS THEN
    EXISTS_TAC `p:num` THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[PRIME_COPRIME_LT];
    REWRITE_TAC[SKOLEM_THM; LEFT_IMP_EXISTS_THM]] THEN
  X_GEN_TAC `sg:num->A->A` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `group_carrier(galois_group (subfield_generated k {},k) I) =
    IMAGE (sg:num->A->A) (1..p-1)`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_NUMSEG] THEN
    X_GEN_TAC `s:A->A` THEN EQ_TAC THENL
     [DISCH_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `z:A`; `p:num`; `s:A->A`]
        CYCLOTOMIC_FIELD_GALOIS_GROUP_ROOT) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `c:num` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `c:num` THEN
      SUBGOAL_THEN `~(c = 0)` ASSUME_TAC THENL
       [DISCH_THEN SUBST_ALL_TAC THEN
        UNDISCH_TAC `coprime(0,p)` THEN REWRITE_TAC[COPRIME_0] THEN
        ASM_MESON_TAC[PRIME_1];
        ALL_TAC] THEN
      CONJ_TAC THENL [ALL_TAC; ASM_ARITH_TAC] THEN
      MATCH_MP_TAC CYCLOTOMIC_FIELD_GALOIS_GROUP_EQ THEN
      MAP_EVERY EXISTS_TAC [`k:A ring`; `z:A`] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `c:num`) THEN
      ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
      ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[NUMBER_FIELD_IMP_FIELD];
      DISCH_THEN(X_CHOOSE_THEN `c:num` STRIP_ASSUME_TAC) THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `c:num`) THEN
      ANTS_TAC THENL [ASM_ARITH_TAC; ASM_SIMP_TAC[]]];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_PRODUCT_IMAGE o lhand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[IN_NUMSEG] THEN MAP_EVERY X_GEN_TAC [`c:num`; `d:num`] THEN
    STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `c:num`) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `d:num`) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
    MATCH_MP_TAC(ISPECL [`k:A ring`; `z:A`] RING_POW_EQ_LT) THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    UNDISCH_TAC `(sg:num->A->A) c = sg d` THEN
    UNDISCH_TAC `(sg:num->A->A) c z = ring_pow k z c` THEN
    UNDISCH_TAC `(sg:num->A->A) d z = ring_pow k z d` THEN
    MESON_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC RING_PRODUCT_EQ THEN REWRITE_TAC[IN_NUMSEG; o_THM] THEN
  X_GEN_TAC `c:num` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `c:num`) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_GROUP_RING_HOMOMORPHISM) THEN
  EXPAND_TAC "x" THEN
  MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `(sg:num->A->A) c`; `0..m`;
                 `\i. ring_of_int k ((a:num->int) i):A`;
                 `\i. ring_pow k (z:A) i`] RING_HOMOMORPHISM_SUM_MUL) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG; RING_OF_INT; RING_POW] THEN
  DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC RING_SUM_EQ THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  BINOP_TAC THENL
   [FIRST_ASSUM(fun th ->
      REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_INT th]);
    MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `(sg:num->A->A) c`]
      RING_HOMOMORPHISM_POW) THEN
    ASM_SIMP_TAC[RING_POW_POW]]);;

(* An element of norm +-l^f, f = order p l the residue degree of the primes  *)
(* above l, generates a prime above l (its norm equals the norm of any prime *)
(* containing it), so by Galois transitivity every prime above l is          *)
(* principal.                                                                *)
let CYCLOTOMIC_FIELD_PRIMES_ABOVE_PRINCIPAL = prove
 (`!(k:A ring) (z:A) p l x.
        number_field k /\ z IN ring_carrier k /\ ring_order k z = p /\
        subfield_generated k {z} = k /\ prime p /\ prime l /\ ~(l = p) /\
        x IN ring_carrier(ring_of_integers k) /\
        (algebra_norm (subfield_generated k {},k) I x =
         ring_of_int k (&(l EXP order p l)) \/
         algebra_norm (subfield_generated k {},k) I x =
         ring_of_int k (-- &(l EXP order p l)))
        ==> !P. prime_ideal (ring_of_integers k) P /\ ring_of_num k l IN P
                ==> ?a. a IN ring_carrier(ring_of_integers k) /\
                        P = ideal_generated (ring_of_integers k) {a}`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  REPEAT DISCH_TAC THEN X_GEN_TAC `P:A->bool` THEN REPEAT DISCH_TAC THEN
  ABBREV_TAC `f = order p l` THEN
  SUBGOAL_THEN `1 <= f` ASSUME_TAC THENL
   [EXPAND_TAC "f" THEN
    REWRITE_TAC[ARITH_RULE `1 <= n <=> ~(n = 0)`; ORDER_EQ_0] THEN
    MATCH_MP_TAC DISTINCT_PRIME_COPRIME THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_char(k:A ring) = 0` ASSUME_TAC THENL
   [ASM_MESON_TAC[number_field]; ALL_TAC] THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `~(l EXP f = 0)` ASSUME_TAC THENL
   [REWRITE_TAC[EXP_EQ_0] THEN ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  SUBGOAL_THEN `~(x:A = ring_0 k)` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `~(algebra_norm (subfield_generated k {},k:A ring) I (x:A) =
        ring_0 k)`
    MP_TAC THENL
     [FIRST_ASSUM(DISJ_CASES_THEN SUBST1_TAC o check (is_disj o concl)) THEN
      ASM_REWRITE_TAC[RING_OF_INT_EQ_0; INT_DIVIDES_ZERO] THEN
      ASM_REWRITE_TAC[INT_NEG_EQ_0; INT_OF_NUM_EQ];
      ASM_SIMP_TAC[NUMBER_FIELD_NORM_EQ_0]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ideal_norm (ring_of_integers k)
      (ideal_generated (ring_of_integers k) {x:A}) = l EXP f`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `x:A`] NUMBER_FIELD_IDEAL_NORM_PRINCIPAL_Q) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `m:int` STRIP_ASSUME_TAC) THEN
    REWRITE_TAC[GSYM INT_OF_NUM_EQ] THEN FIRST_X_ASSUM SUBST1_TAC THEN
    FIRST_X_ASSUM(DISJ_CASES_TAC o check (is_disj o concl)) THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) && is_comb(lhs(concl th)) &&
      fst(strip_comb(lhs(concl th))) =
      `algebra_norm:(A ring#A ring)->(A->A)->A->A`)) THEN
    ASM_REWRITE_TAC[RING_OF_INT_EQ; INT_CONG_MOD_0] THEN
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[INT_ABS_NEG; INT_ABS_NUM];
    ALL_TAC] THEN
  ABBREV_TAC `J = ideal_generated (ring_of_integers k) {x:A}` THEN
  SUBGOAL_THEN `ring_ideal (ring_of_integers k) (J:A->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "J" THEN REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED]; ALL_TAC] THEN
  SUBGOAL_THEN `~(J = {ring_0 k:A})` ASSUME_TAC THENL
   [EXPAND_TAC "J" THEN
    MATCH_MP_TAC(SET_RULE `!x:A s z. x IN s /\ ~(x = z) ==> ~(s = {z})`) THEN
    EXISTS_TAC `x:A` THEN ASM_REWRITE_TAC[IN_IDEAL_GENERATED_SELF];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(ring_carrier(quotient_ring (ring_of_integers k)
                                     (J:A->bool)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_OF_INTEGERS_FINITE_QUOTIENT THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `proper_ideal (ring_of_integers k) (J:A->bool)` MP_TAC THENL
   [ASM_REWRITE_TAC[PROPER_IDEAL_ALT] THEN DISCH_TAC THEN
    MP_TAC(ISPEC `ring_of_integers k:A ring` IDEAL_NORM_CARRIER) THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(ARITH_RULE `!n. 2 <= n ==> ~(n = 1)`) THEN
    TRANS_TAC LE_TRANS `l:num` THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[PRIME_GE_2];
      GEN_REWRITE_TAC LAND_CONV [GSYM EXP_1] THEN REWRITE_TAC[LE_EXP] THEN
      ASM_REWRITE_TAC[] THEN MP_TAC(SPEC `l:num` PRIME_GE_2) THEN
      ASM_REWRITE_TAC[] THEN ARITH_TAC];
    DISCH_THEN(MP_TAC o MATCH_MP MAXIMAL_SUPERIDEAL_EXISTS)] THEN
  DISCH_THEN(X_CHOOSE_THEN `P0:A->bool` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_PRIME_IDEAL) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  SUBGOAL_THEN `~(P0 = {ring_0 k:A})` ASSUME_TAC THENL
   [MATCH_MP_TAC(SET_RULE `!x:A s z. x IN s /\ ~(x = z) ==> ~(s = {z})`) THEN
    EXISTS_TAC `x:A` THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(J:A->bool) SUBSET P0` THEN EXPAND_TAC "J" THEN
    MATCH_MP_TAC(SET_RULE `(x:A) IN s ==> s SUBSET t ==> x IN t`) THEN
    REWRITE_TAC[IN_IDEAL_GENERATED_SELF] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P0:A->bool`]
    RING_OF_INTEGERS_PRIME_IDEAL_ABOVE) THEN
  ASM_REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `q:num` STRIP_ASSUME_TAC)
    (K ALL_TAC)) THEN
  MP_TAC(ISPECL [`ring_of_integers k:A ring`; `J:A->bool`; `P0:A->bool`]
    IDEAL_NORM_SUBSET_DIVIDES) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `P0:A->bool`; `q:num`]
    RING_OF_INTEGERS_IDEAL_NORM_PRIME_Q) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P0:A->bool`]
    NUMBER_FIELD_PRIME_IDEAL_NORM_GE_2) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `P0:A->bool`; `q:num`]
    RING_OF_INTEGERS_IDEAL_NORM_PRIME_Q) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN STRIP_TAC THEN
  ABBREV_TAC
   `e = residue_degree (integer_ring,ring_of_integers k) (ring_of_int k)
          (P0:A->bool)` THEN
  SUBGOAL_THEN `q:num = l` SUBST_ALL_TAC THENL
   [SUBGOAL_THEN `(q:num) divides l` MP_TAC THENL
     [MATCH_MP_TAC PRIME_DIVEXP THEN EXISTS_TAC `f:num` THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC DIVIDES_TRANS THEN
      EXISTS_TAC `q EXP e` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC DIVIDES_REXP THEN REWRITE_TAC[DIVIDES_REFL] THEN
      DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `2 <= q EXP 0` THEN REWRITE_TAC[EXP] THEN ARITH_TAC;
      ASM_SMT_TAC[prime; PRIME_1]];
    ALL_TAC] THEN
  SUBGOAL_THEN `e = f:num` SUBST_ALL_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `z:A`; `p:num`; `l:num`; `0`; `p:num`]
      CYCLOTOMIC_FIELD_PRIME_DECOMPOSITION) THEN
    ASM_REWRITE_TAC[EXP; MULT_CLAUSES] THEN ANTS_TAC THENL
     [DISCH_TAC THEN
      SUBGOAL_THEN `l:num = p` (fun th -> ASM_SMT_TAC[th]) THEN
      ASM_SMT_TAC[prime; PRIME_1];
      DISCH_THEN(MP_TAC o SPEC `P0:A->bool` o CONJUNCT1) THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `J:A->bool = P0` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `P0:A->bool`; `l:num`]
      RING_OF_INTEGERS_IDEAL_NORM_PRIME_Q) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`ring_of_integers k:A ring`; `J:A->bool`; `P0:A->bool`]
      IDEAL_NORM_SUBSET_EQ) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated k {}:A ring`;
                 `k:A ring`;
                 `ideal_generated
                   (ring_of_integers (subfield_generated k {}))
                   {ring_of_num k l}:A->bool`;
                 `P0:A->bool`; `P:A->bool`]
    NUMBER_FIELD_GALOIS_GROUP_TRANSITIVE) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:num`]
    RING_OF_INTEGERS_PRIME_SUBFIELD_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC CYCLOTOMIC_FIELD_GALOIS_EXTENSION THEN
      MAP_EVERY EXISTS_TAC [`z:A`; `p:num`] THEN ASM_SMT_TAC[PRIME_0];
      ASM_REWRITE_TAC[CONJUNCT1(CONJUNCT2 SUBFIELD_GENERATED)]];
    DISCH_THEN(X_CHOOSE_THEN `g:A->A` STRIP_ASSUME_TAC)] THEN
  EXISTS_TAC `(g:A->A) x` THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`I:A->A`; `subfield_generated k {}:A ring`;
                   `k:A ring`; `g:A->A`]
      GALOIS_GROUP_RING_OF_INTEGERS_AUTOMORPHISM) THEN
    ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rand(concl th) = `P:A->bool`)) THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rand(concl th) = `P0:A->bool`)) THEN
    EXPAND_TAC "J" THEN
    MP_TAC(ISPECL [`I:A->A`; `subfield_generated k {}:A ring`;
                   `k:A ring`; `g:A->A`; `{x:A}`]
      GALOIS_GROUP_IMAGE_IDEAL_GENERATED) THEN
    ASM_REWRITE_TAC[SING_SUBSET; EMPTY_SUBSET; IMAGE_CLAUSES]]);;

(* Integer combinations of powers of a root of unity are integral.          *)
let CYCLOTOMIC_FIELD_POWER_SUM_INTEGRAL = prove
 (`!(k:A ring) (z:A) p m (a:num->int).
        z IN ring_carrier k /\ ring_order k z = p /\ ~(p = 0)
        ==> ring_sum k (0..m)
              (\i. ring_mul k (ring_of_int k (a i)) (ring_pow k z i))
            IN ring_carrier(ring_of_integers k)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(z:A) IN ring_carrier(ring_of_integers k)` ASSUME_TAC THENL
   [ASM_MESON_TAC[CYCLOTOMIC_ROOT_IN_RING_OF_INTEGERS]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `0..m`;
                 `\i. ring_mul k (ring_of_int k ((a:num->int) i))
                                 (ring_pow k (z:A) i)`]
    RING_SUM_RING_OF_INTEGERS) THEN
  ANTS_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `ring_mul (ring_of_integers k)
        (ring_of_int (ring_of_integers k) ((a:num->int) i))
        (ring_pow (ring_of_integers k) (z:A) i) IN
      ring_carrier(ring_of_integers k)`
    MP_TAC THENL
     [MATCH_MP_TAC RING_MUL THEN REWRITE_TAC[RING_OF_INT] THEN
      MATCH_MP_TAC RING_POW THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[RING_OF_INTEGERS]];
    DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[RING_SUM]]);;

(* The powers 1, z, ..., z^(p-1) of a root of unity of order p >= 2 sum to  *)
(* zero.                                                                     *)
let CYCLOTOMIC_FIELD_SUM_POWERS = prove
 (`!(k:A ring) (z:A) p.
        number_field k /\ z IN ring_carrier k /\ ring_order k z = p /\ 2 <= p
        ==> ring_sum k (0..p-1) (\i. ring_pow k z i) = ring_0 k`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `z:A`; `p:num`; `1`]
    RING_SUM_ROOT_OF_UNITY_POWERS) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD; FIELD_IMP_INTEGRAL_DOMAIN;
               ARITH_RULE `2 <= p ==> ~(p = 0)`; MULT_CLAUSES; NUMSEG_LT] THEN
  ASM_SIMP_TAC[DIVIDES_ONE; ARITH_RULE `2 <= p ==> ~(p = 1)`]);;

(* The unique prime above p is principal, generated by 1 - z.               *)
let CYCLOTOMIC_FIELD_PRIMES_ABOVE_RAMIFIED_PRINCIPAL = prove
 (`!(k:A ring) (z:A) p.
        number_field k /\ z IN ring_carrier k /\ ring_order k z = p /\
        subfield_generated k {z} = k /\ prime p
        ==> !P. prime_ideal (ring_of_integers k) P /\ ring_of_num k p IN P
                ==> ?a. a IN ring_carrier(ring_of_integers k) /\
                        P = ideal_generated (ring_of_integers k) {a}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(z:A) IN ring_carrier(ring_of_integers k)` ASSUME_TAC THENL
   [ASM_MESON_TAC[CYCLOTOMIC_ROOT_IN_RING_OF_INTEGERS; PRIME_IMP_NZ];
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
  MP_TAC(ISPECL [`k:A ring`; `z:A`; `p:num`; `0`]
    CYCLOTOMIC_FIELD_PRIME_POWER_RAMIFIED) THEN
  ASM_REWRITE_TAC[ADD_CLAUSES; EXP_1] THEN STRIP_TAC THEN
  ABBREV_TAC
   `L = ideal_generated (ring_of_integers k) {ring_sub k (ring_1 k) (z:A)}` THEN
  SUBGOAL_THEN `ring_of_num k p IN (L:A->bool)` ASSUME_TAC THENL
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
      MP_TAC(ISPECL [`ring_of_integers k:A ring`; `L:A->bool`; `L:A->bool`;
                     `phi p`] IDEAL_POW_SUBSET_PRIME_IDEAL) THEN
      ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL; RING_IDEAL_IMP_SUBSET; SUBSET_REFL;
                   PHI_EQ_0; PRIME_IMP_NZ]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `z:A`; `p:num`; `p:num`; `1`; `1`]
    CYCLOTOMIC_FIELD_PRIME_DECOMPOSITION) THEN
  ASM_REWRITE_TAC[EXP_1; MULT_CLAUSES; DIVIDES_ONE] THEN
  ANTS_TAC THENL [ASM_MESON_TAC[PRIME_1]; ALL_TAC] THEN
  SUBGOAL_THEN `order 1 p = 1` SUBST1_TAC THENL
   [REWRITE_TAC[ORDER_EQ_1; CONG_MOD_1]; ALL_TAC] THEN
  REWRITE_TAC[MULT_CLAUSES; PHI_1] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`] NUMBER_FIELD_PRIME_IDEALS_ABOVE_Q) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `{Q | prime_ideal (ring_of_integers k) Q /\ ring_of_num (k:A ring) p IN Q}
    HAS_SIZE 1`
  MP_TAC THENL [ASM_REWRITE_TAC[HAS_SIZE]; ALL_TAC] THEN
  REWRITE_TAC[HAS_SIZE_1_EXISTS; EXISTS_UNIQUE_THM; IN_ELIM_THM] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN DISCH_TAC THEN
  X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
  EXISTS_TAC `ring_sub k (ring_1 k) (z:A)` THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* Z[z] is a PID if the Hermite inequality bounds norms by B and, for every  *)
(* prime q <> p with q^(order p q) <= B (the norm of a prime above q), the   *)
(* primes above q are principal; the prime above p is principal anyway.      *)
let CYCLOTOMIC_FIELD_PID_CRITERION = prove
 (`!(k:A ring) (z:A) p B.
        number_field k /\ z IN ring_carrier k /\ ring_order k z = p /\
        subfield_generated k {z} = k /\ prime p /\
        (!N. &(extension_degree (subfield_generated k {},k) I) pow
             (2 * extension_degree (subfield_generated k {},k) I) *
             &N pow 4 <=
             (&4 / &3) pow
             (extension_degree (subfield_generated k {},k) I *
              (extension_degree (subfield_generated k {},k) I - 1)) *
             real_of_int(number_field_discriminant k) pow 2
             ==> N <= B) /\
        (!q. prime q /\ ~(q = p) /\ q EXP order p q <= B
             ==> !P. prime_ideal (ring_of_integers k) P /\
                     ring_of_num k q IN P
                     ==> ?a. a IN ring_carrier(ring_of_integers k) /\
                             P = ideal_generated (ring_of_integers k) {a})
        ==> PID(ring_of_integers k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC NUMBER_FIELD_PID_HERMITE THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `ideal_norm (ring_of_integers k) (P:A->bool)` o
    check (fun th -> is_forall(concl th) &&
                     is_imp(snd(dest_forall(concl th))) &&
                     not(is_conj(lhand(snd(dest_forall(concl th))))))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`]
    RING_OF_INTEGERS_PRIME_IDEAL_ABOVE) THEN
  ASM_REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:num` STRIP_ASSUME_TAC o CONJUNCT1) THEN
  ASM_CASES_TAC `q:num = p` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `z:A`; `p:num`]
      CYCLOTOMIC_FIELD_PRIMES_ABOVE_RAMIFIED_PRINCIPAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `q:num` o check (fun th ->
    is_forall(concl th) && is_conj(lhand(snd(dest_forall(concl th)))))) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `q:num`]
      RING_OF_INTEGERS_IDEAL_NORM_PRIME_Q) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST_ALL_TAC) THEN
    MP_TAC(ISPECL [`k:A ring`; `z:A`; `p:num`; `q:num`; `0`; `p:num`]
      CYCLOTOMIC_FIELD_PRIME_DECOMPOSITION) THEN
    ASM_REWRITE_TAC[EXP; MULT_CLAUSES] THEN ANTS_TAC THENL
     [DISCH_TAC THEN
      SUBGOAL_THEN `q:num = p` (fun th -> ASM_MESON_TAC[th]) THEN
      ASM_MESON_TAC[prime; PRIME_1];
      DISCH_THEN(MP_TAC o SPEC `P:A->bool` o CONJUNCT1) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST_ALL_TAC o CONJUNCT2) THEN
      ASM_REWRITE_TAC[]];
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;


(* ------------------------------------------------------------------------- *)
(* Proof tools: expansion of finite ring sums and products, orders, the      *)
(* certificates, the Hermite bound, the enumeration of small primes and the *)
(* assembly of the PID theorem.                                              *)
(* ------------------------------------------------------------------------- *)

let EXPAND_RING_SUM_PRODUCT_CONV =
  let [sth0; sth1; sth2] = (CONJUNCTS o prove)
   (`(!r m n (f:num->A). n < m ==> ring_sum r (m..n) f = ring_0 r) /\
     (!r m (f:num->A).
        f m IN ring_carrier r ==> ring_sum r (m..m) f = f m) /\
     (!r m n (f:num->A).
        m <= n /\ f m IN ring_carrier r
        ==> ring_sum r (m..n) f = ring_add r (f m) (ring_sum r (m + 1..n) f))`,
    REPEAT STRIP_TAC THENL
     [SUBGOAL_THEN `m..n = {}` SUBST1_TAC THENL
       [ASM_REWRITE_TAC[NUMSEG_EMPTY]; REWRITE_TAC[RING_SUM_CLAUSES]];
      ASM_REWRITE_TAC[NUMSEG_SING; RING_SUM_SING];
      ASM_SIMP_TAC[RING_SUM_CLAUSES_LEFT]])
  and [pth0; pth1; pth2] = (CONJUNCTS o prove)
   (`(!r m n (f:num->A). n < m ==> ring_product r (m..n) f = ring_1 r) /\
     (!r m (f:num->A).
        f m IN ring_carrier r ==> ring_product r (m..m) f = f m) /\
     (!r m n (f:num->A).
        m <= n /\ f m IN ring_carrier r
        ==> ring_product r (m..n) f =
            ring_mul r (f m) (ring_product r (m + 1..n) f))`,
    REPEAT STRIP_TAC THENL
     [SUBGOAL_THEN `m..n = {}` SUBST1_TAC THENL
       [ASM_REWRITE_TAC[NUMSEG_EMPTY]; REWRITE_TAC[RING_PRODUCT_CLAUSES]];
      ASM_REWRITE_TAC[NUMSEG_SING; RING_PRODUCT_SING];
      ASM_SIMP_TAC[RING_PRODUCT_CLAUSES_LEFT]])
  and ns_tm = `..` in
  let rec conv cin tm =
    let rf,ftm = dest_comb tm in
    let rs,seg = dest_comb rf in
    let op,r = dest_comb rs in
    let th0,th1,th2 =
      match fst(dest_const op) with
        "ring_sum" -> sth0,sth1,sth2
      | "ring_product" -> pth0,pth1,pth2
      | _ -> failwith "EXPAND_RING_SUM_PRODUCT_CONV" in
    let mtm,ntm = dest_binop ns_tm seg in
    let m = dest_numeral mtm and n = dest_numeral ntm in
    if n </ m then
      let th = PART_MATCH (lhs o rand) th0 tm in
      MP th (EQT_ELIM(NUM_LT_CONV(lhand(concl th))))
    else if n =/ m then
      let th = PART_MATCH (lhs o rand) th1 tm in
      CONV_RULE (RAND_CONV(TRY_CONV BETA_CONV)) (MP th (cin(lhand(concl th))))
    else
      let th = PART_MATCH (lhs o rand) th2 tm in
      let le,ct = dest_conj(lhand(concl th)) in
      let th' = MP th (CONJ (EQT_ELIM(NUM_LE_CONV le)) (cin ct)) in
      CONV_RULE (RAND_CONV
        (LAND_CONV(TRY_CONV BETA_CONV) THENC
         RAND_CONV(RATOR_CONV(RAND_CONV(LAND_CONV NUM_ADD_CONV)) THENC
                   conv cin))) th' in
  conv;;

(* Carrier prover for summands built from ring_add, ring_mul, ring_neg,     *)
(* ring_sub, ring_pow, ring_of_int, ring_sum and ring_product, given the     *)
(* carrier facts ths of the atoms.                                           *)
let CYCLOTOMIC_RING_CARRIER_RULE ths tm =
  EQT_ELIM((LAND_CONV(TRY_CONV BETA_CONV) THENC
            SIMP_CONV([RING_ADD; RING_MUL; RING_NEG; RING_SUB; RING_POW;
                       RING_OF_INT; RING_OF_NUM; RING_0; RING_1; RING_SUM;
                       RING_PRODUCT] @ ths)) tm);;

(* |- order n a = d for numerals n, a (coprime), computing d.               *)
let ORDER_EVAL_RULE =
  let rec ord n a d x =
    if x mod n = 1 mod n then d else ord n a (d + 1) (x * a mod n) in
  fun n a ->
    let d = ord n a 1 (a mod n) in
    let ntm = mk_small_numeral n and atm = mk_small_numeral a
    and dtm = mk_small_numeral d in
    let th = SPECL [ntm; atm; dtm] ORDER_UNIQUE in
    let ant = lhand(concl th) in
    let ath = prove(ant,
      REWRITE_TAC[TAUT `a /\ b ==> c <=> b ==> a ==> c`] THEN
      CONV_TAC(ONCE_DEPTH_CONV EXPAND_CASES_CONV) THEN
      REWRITE_TAC[CONG] THEN CONV_TAC NUM_REDUCE_CONV) in
    MP th ath;;

(* The coefficient function \i. if i = 0 then &c0 else ... else &0.         *)
let cyclotomic_coeff_fun cs =
  let itm = `i:num` in
  let lit c = if c >= 0 then mk_comb(`int_of_num`, mk_small_numeral c)
              else mk_comb(`int_neg`,
                           mk_comb(`int_of_num`, mk_small_numeral (-c))) in
  let rec build j cs = match cs with
      [] -> `&0:int`
    | c::rest -> if c = 0 then build (j + 1) rest
                 else mk_cond(mk_eq(itm, mk_small_numeral j), lit c,
                              build (j + 1) rest) in
  mk_abs(itm, build 0 cs);;

let is_ring_sum_product t =
  is_comb t &&
  (try let c = fst(dest_const(fst(strip_comb t))) in
       c = "ring_sum" || c = "ring_product" with Failure _ -> false);;

(* Expand all ring sums and products over numeral ranges in a term, then    *)
(* reduce numeral arithmetic and conditionals.                              *)
let CYCLOTOMIC_EXPAND_CONV zth =
  let cin = CYCLOTOMIC_RING_CARRIER_RULE [zth] in
  NUM_REDUCE_CONV THENC
  TOP_DEPTH_CONV (fun t -> if is_ring_sum_product t
                           then EXPAND_RING_SUM_PRODUCT_CONV cin t
                           else failwith "") THENC
  DEPTH_CONV BETA_CONV THENC NUM_REDUCE_CONV THENC REWRITE_CONV[] THENC
  NUM_REDUCE_CONV;;

(* From a certificate: |- !k z. number_field k /\ z IN ring_carrier k /\     *)
(* ring_order k z = p /\ subfield_generated k {z} = k ==> !P. ... principal *)
let CYCLOTOMIC_CERTIFICATE_RULE p q cs =
  let ptm = mk_small_numeral p and qtm = mk_small_numeral q in
  let m = length cs - 1 in
  let atm = cyclotomic_coeff_fun cs in
  let k = `k:A ring` and z = `z:A` in
  let hyps = [`number_field (k:A ring)`; `(z:A) IN ring_carrier k`;
              mk_eq(`ring_order (k:A ring) (z:A)`, ptm);
              `subfield_generated (k:A ring) {z:A} = k`] in
  let hths = map ASSUME hyps in
  let zth = el 1 hths in
  let pprime = EQT_ELIM(PRIME_CONV(mk_comb(`prime`, ptm))) in
  let qprime = EQT_ELIM(PRIME_CONV(mk_comb(`prime`, qtm))) in
  let pnz = EQT_ELIM(NUM_REDUCE_CONV(mk_neg(mk_eq(ptm, `0`)))) in
  let th_norm = MP (SPECL [k; z; ptm; mk_small_numeral m; atm]
                      CYCLOTOMIC_FIELD_NORM_POWER_SUM)
                   (end_itlist CONJ (hths @ [pprime])) in
  let th_norm' = CONV_RULE (RAND_CONV (CYCLOTOMIC_EXPAND_CONV zth)) th_norm in
  let th_phi = MP (SPECL [k; z; ptm] CYCLOTOMIC_FIELD_SUM_POWERS)
                  (end_itlist CONJ (fst(chop_list 3 hths) @
                    [EQT_ELIM(NUM_REDUCE_CONV(mk_binary "<=" (`2`, ptm)))])) in
  let th_phi' = CONV_RULE (LAND_CONV (CYCLOTOMIC_EXPAND_CONV zth)) th_phi in
  let oth = ORDER_EVAL_RULE p q in
  let f = dest_small_numeral(rand(concl oth)) in
  let rec ipow x e = if e = 0 then 1 else x * ipow x (e - 1) in
  let nn = ipow q f in
  let ntm = mk_comb(`ring_of_int (k:A ring)`,
                    mk_comb(`int_of_num`, mk_small_numeral nn)) in
  let goal = mk_imp(concl th_phi', mk_eq(rand(concl th_norm'), ntm)) in
  let rth = RING_RULE goal in
  let rth' = if is_imp(concl rth) && not(concl rth = goal)
             then MP rth zth else rth in
  let th_val = TRANS th_norm' (MP rth' th_phi') in
  let xin = MP (SPECL [k; z; ptm; mk_small_numeral m; atm]
                  CYCLOTOMIC_FIELD_POWER_SUM_INTEGRAL)
               (end_itlist CONJ [zth; el 2 hths; pnz]) in
  let qnp = EQT_ELIM(NUM_REDUCE_CONV(mk_neg(mk_eq(qtm, ptm)))) in
  let nth = prove(mk_eq(mk_comb(`int_of_num`, mk_small_numeral nn),
                        mk_comb(`int_of_num`,
                          mk_binary "EXP"
                            (qtm, mk_comb(mk_comb(`order`, ptm), qtm)))),
                  REWRITE_TAC[oth] THEN CONV_TAC NUM_REDUCE_CONV) in
  let th_val' = CONV_RULE (RAND_CONV (RAND_CONV (K nth))) th_val in
  let main = SPECL [k; z; ptm; qtm;
                    rand(lhand(concl th_val'))]
               CYCLOTOMIC_FIELD_PRIMES_ABOVE_PRINCIPAL in
  let res = MP main (end_itlist CONJ (hths @ [pprime; qprime; qnp; xin;
    DISJ1 th_val'
      (mk_eq(lhand(concl th_val'),
             mk_comb(`ring_of_int (k:A ring)`,
                     mk_comb(`int_neg`, rand(rand(concl th_val'))))))])) in
  GENL [k; z] (itlist DISCH hyps res);;

(* |- !k z. hyps(p) ==> !N. <Hermite inequality for N> ==> N <= B.         *)
let CYCLOTOMIC_HERMITE_BOUND_RULE p b =
  let ptm = mk_small_numeral p and btm = mk_small_numeral b in
  let n = p - 1 in
  let rec ipow x e = if e = 0 then 1 else x * ipow x (e - 1) in
  let d = ipow p (p - 2) in
  let sgn = if ((p - 1) / 2) mod 2 = 0 then "" else "-- " in
  let dtm = parse_term (sgn ^ "&" ^ string_of_int d ^ ":int") in
  let goal = subst [ptm,`p:num`; btm,`B:num`]
   `!(k:A ring) (z:A).
        number_field k /\ z IN ring_carrier k /\ ring_order k z = p /\
        subfield_generated k {z} = k
        ==> !N. &(extension_degree (subfield_generated k {},k) I) pow
                (2 * extension_degree (subfield_generated k {},k) I) *
                &N pow 4 <=
                (&4 / &3) pow
                (extension_degree (subfield_generated k {},k) I *
                 (extension_degree (subfield_generated k {},k) I - 1)) *
                real_of_int(number_field_discriminant k) pow 2
                ==> N <= B` in
  let ab = subst [mk_small_numeral n,`n:num`; mk_small_numeral (2 * n),`m:num`;
                  mk_small_numeral (b + 1),`b:num`]
    `(&n:real) pow m * &b pow 4` in
  prove(goal,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPECL [`k:A ring`; `z:A`; ptm]
      CYCLOTOMIC_FIELD_DEGREE_DISCRIMINANT_PRIME) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC(ONCE_DEPTH_CONV PRIME_CONV) THEN
    REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC MP_TAC) THEN
    CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN CONV_TAC INT_REDUCE_CONV THEN
    DISCH_TAC THEN
    SUBGOAL_THEN (mk_eq(`number_field_discriminant (k:A ring)`, dtm))
    SUBST1_TAC THENL
     [POP_ASSUM MP_TAC THEN INT_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[int_neg_th; int_of_num_th] THEN CONV_TAC NUM_REDUCE_CONV THEN
    GEN_TAC THEN ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN
    REWRITE_TAC[NOT_LE; REAL_NOT_LE] THEN DISCH_TAC THEN
    TRANS_TAC REAL_LTE_TRANS ab THEN CONJ_TAC THENL
     [CONV_TAC REAL_RAT_REDUCE_CONV;
      MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
       [CONV_TAC REAL_RAT_REDUCE_CONV;
        MATCH_MP_TAC REAL_POW_LE2 THEN
        REWRITE_TAC[REAL_POS; REAL_OF_NUM_LE] THEN
        ASM_ARITH_TAC]]);;

let cyclotomic_isqrt n = let r = int_of_float(Stdlib.sqrt(float_of_int n)) in
  let rec fix r = if (r + 1) * (r + 1) <= n then fix (r + 1)
                  else if r * r > n then fix (r - 1) else r in fix r;;

(* The disjunction q = q1 \/ ... (F for the empty list).                    *)
let cyclotomic_qdisj l =
  if l = [] then `F` else
  list_mk_disj(map (fun q -> mk_eq(`q:num`, mk_small_numeral q)) l);;

(* Tactic for one numeral case: decide prime n, n = p, the order of n, and *)
(* the membership disjunction by computation.                               *)
let CYCLOTOMIC_SMALL_PRIME_TAC p (asl,w) =
  let n = dest_small_numeral(rand(find_term (fun t -> is_comb t &&
            rator t = `prime` && is_numeral(rand t)) w)) in
  let ntac = if n >= 2 && n <> p &&
                (let rec isp d = d * d > n || (n mod d <> 0 && isp (d + 1)) in
                 isp 2)
             then REWRITE_TAC[ORDER_EVAL_RULE p n] else ALL_TAC in
  (CONV_TAC(ONCE_DEPTH_CONV PRIME_CONV) THEN REWRITE_TAC[] THEN ntac THEN
   CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]) (asl,w);;

(* |- !q. prime q /\ ~(q = p) /\ q EXP order p q <= B ==> q = q1 \/ ...      *)
let CYCLOTOMIC_SMALL_PRIMES_RULE p b l =
  let ptm = mk_small_numeral p and btm = mk_small_numeral b in
  let r = cyclotomic_isqrt b in
  let disj = cyclotomic_qdisj l in
  let rtm = mk_small_numeral (r + 1) in
  let t = (b - 1) / p in
  let ttm = mk_small_numeral (t + 1) in
  let small = prove(
    mk_forall(`q:num`,
      subst [ptm,`p:num`; btm,`B:num`; rtm,`R:num`; disj,`D:bool`]
       `q < R ==> prime q /\ ~(q = p) /\ q EXP order p q <= B ==> D`),
    CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC NUM_REDUCE_CONV THEN
    REPEAT CONJ_TAC THEN CYCLOTOMIC_SMALL_PRIME_TAC p) in
  let pt1 = mk_binary "+" (mk_binary "*" (ptm, `t:num`), `1`) in
  let large = prove(
    mk_forall(`t:num`,
      subst [ttm,`M:num`; rtm,`R:num`; pt1,`n:num`;
             vsubst [pt1,`q:num`] disj,`D:bool`]
       `(t:num) < M ==> prime n /\ R <= n ==> D`),
    CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC NUM_REDUCE_CONV THEN
    REPEAT CONJ_TAC THEN CONV_TAC(ONCE_DEPTH_CONV PRIME_CONV) THEN
    CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]) in
  let goal = mk_forall(`q:num`,
    subst [ptm,`p:num`; btm,`B:num`; disj,`D:bool`]
     `prime q /\ ~(q = p) /\ q EXP order p q <= B ==> D`) in
  prove(goal,
    X_GEN_TAC `q:num` THEN STRIP_TAC THEN
    ASM_CASES_TAC (mk_binary "<" (`q:num`, rtm)) THENL
     [MP_TAC(SPEC `q:num` small) THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN (subst [ptm,`p:num`] `order p q = 1`) ASSUME_TAC THENL
     [MATCH_MP_TAC(ARITH_RULE `!f. ~(f = 0) /\ ~(2 <= f) ==> f = 1`) THEN
      CONJ_TAC THENL
       [REWRITE_TAC[ORDER_EQ_0] THEN MATCH_MP_TAC DISTINCT_PRIME_COPRIME THEN
        CONV_TAC(ONCE_DEPTH_CONV PRIME_CONV) THEN ASM_MESON_TAC[];
        DISCH_TAC THEN
        UNDISCH_TAC (subst [ptm,`p:num`; btm,`B:num`]
                       `q EXP order p q <= B`) THEN
        REWRITE_TAC[NOT_LE] THEN
        TRANS_TAC LTE_TRANS `q EXP 2` THEN CONJ_TAC THENL
         [TRANS_TAC LTE_TRANS (mk_binary "EXP" (rtm, `2`)) THEN
          CONJ_TAC THENL [CONV_TAC NUM_REDUCE_CONV;
                          REWRITE_TAC[EXP_MONO_LE] THEN ASM_ARITH_TAC];
          REWRITE_TAC[LE_EXP] THEN COND_CASES_TAC THEN ASM_ARITH_TAC]];
      ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ORDER_EQ_1]) THEN
    REWRITE_TAC[CONG] THEN CONV_TAC NUM_REDUCE_CONV THEN DISCH_TAC THEN
    MP_TAC(SPECL [`q:num`; ptm] DIVISION) THEN CONV_TAC NUM_REDUCE_CONV THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    SUBGOAL_THEN (subst [btm,`B:num`] `(q:num) <= B`) ASSUME_TAC THENL
     [UNDISCH_TAC (subst [ptm,`p:num`; btm,`B:num`] `q EXP order p q <= B`) THEN
      ASM_REWRITE_TAC[EXP_1];
      ALL_TAC] THEN
    SUBGOAL_THEN (subst [ptm,`p:num`; ttm,`M:num`] `q DIV p < M`) ASSUME_TAC
    THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN (mk_binary "<=" (rtm, `q:num`)) ASSUME_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(SPEC (subst [ptm,`p:num`] `q DIV p`) large) THEN
    SUBGOAL_THEN (subst [ptm,`p:num`] `p * q DIV p + 1 = q`) SUBST1_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[]);;

(* |- !k z. hyps(p) ==> PID(ring_of_integers k), from the Hermite bound B,  *)
(* the enumeration of the primes q with q^f <= B and one certificate (an    *)
(* element of norm q^f, as coefficients of 1, z, z^2, ...) for each q.      *)
let CYCLOTOMIC_PID_RULE p b certs =
  let ptm = mk_small_numeral p and btm = mk_small_numeral b in
  let hb = CYCLOTOMIC_HERMITE_BOUND_RULE p b in
  let en = CYCLOTOMIC_SMALL_PRIMES_RULE p b (map fst certs) in
  let cts = map (fun (q,cs) ->
    UNDISCH_ALL(SPECL [`k:A ring`; `z:A`]
                  (CYCLOTOMIC_CERTIFICATE_RULE p q cs))) certs in
  prove(subst [ptm,`p:num`]
   `!(k:A ring) (z:A).
        number_field k /\ z IN ring_carrier k /\ ring_order k z = p /\
        subfield_generated k {z} = k
        ==> PID(ring_of_integers k)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC CYCLOTOMIC_FIELD_PID_CRITERION THEN
    MAP_EVERY EXISTS_TAC [`z:A`; ptm; btm] THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC(ONCE_DEPTH_CONV PRIME_CONV) THEN
    REWRITE_TAC[] THEN CONJ_TAC THENL
     [MP_TAC(SPECL [`k:A ring`; `z:A`] hb) THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `q:num` THEN DISCH_THEN(MP_TAC o MATCH_MP en) THEN
      REWRITE_TAC[] THEN
      DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
      FIRST(map ACCEPT_TAC cts)]);;

(* ------------------------------------------------------------------------- *)
(* The four class number one theorems.                                       *)
(* ------------------------------------------------------------------------- *)

let CYCLOTOMIC_FIELD_PID_5 = CYCLOTOMIC_PID_RULE 5 1 [];;

let CYCLOTOMIC_FIELD_PID_7 = CYCLOTOMIC_PID_RULE 7 5 [];;

let CYCLOTOMIC_FIELD_PID_11 = CYCLOTOMIC_PID_RULE 11 314
  [3, [1;1;-1;1;0;-1]; 23, [1;1;0;1]; 67, [1;-1;0;-1]; 89, [1;1;2;1];
   199, [1;1;-1]];;

let CYCLOTOMIC_FIELD_PID_13 = CYCLOTOMIC_PID_RULE 13 5950
  [2, [2];
   3, [1;1;0;-1];
   5, [1;-2;0;-2;1];
   53, [1;1;0;1];
   79, [1;1;0;0;-1];
   131, [1;-1;0;-1];
   157, [1;-1;1;0;1];
   313, [1;1;2;1];
   443, [1;1;-1;0;0;1];
   521, [1;1;-1];
   547, [1;-2;2;-1;0;1];
   599, [2;1;0;1;0;0;0;0;0;-1];
   677, [1;-1;-1;0;0;-1];
   859, [1;-1;1;1;0;1];
   911, [1;1;-1;0;-1;1];
   937, [1;1;2;0;0;0;1];
   1093, [2;1;2;1;0;0;-1];
   1171, [2;2;2;0;0;-1];
   1223, [1;1;0;1;2];
   1249, [1;-1;-1;0;0;0;-1];
   1301, [1;1;2;0;1];
   1327, [1;1;0;0;2];
   1483, [1;1;-1;-1;0;0;1];
   1613, [1;2;2];
   1847, [1;1;-2;2;0;0;0;0;1];
   1873, [1;2;0;0;-2];
   1951, [1;1;0;1;0;0;0;0;0;0;0;2];
   2003, [1;1;2];
   2029, [1;1;-1;-1;0;0;0;-1];
   2081, [1;-1;0;-2];
   2237, [1;-1;-1;-2;-1];
   2341, [1;-1;-2;1;0;-2];
   2393, [2;-1;1;0;-1];
   2549, [1;-1;2;-1;2];
   2731, [1;2];
   2861, [1;3;2;0;-1];
   2887, [1;-1;2;-1;0;1];
   2939, [1;1;0;-2;-1];
   3121, [1;-2;-1;-1;0;-2];
   3251, [1;1;2;1;0;0;0;0;-1];
   3329, [1;-1;1;0;1;0;0;-1];
   3407, [1;-1;0;-1;0;0;0;0;0;-2];
   3433, [1;2;-1;1;0;0;0;-2];
   3511, [2;-1;1;0;1];
   3719, [1;-1;0;2;-1];
   3797, [2;2;0;-1];
   3823, [1;1;0;2;1];
   4057, [1;-1;1;0;-1;0;0;1];
   4421, [1;2;1;0;0;1;2];
   4447, [1;-1;-1;1;0;0;0;1];
   4603, [1;1;-1;0;0;0;2];
   4733, [1;-1;2;1;0;2];
   4759, [1;1;2;0;0;0;-1];
   4889, [2;1;-1;0;1];
   4967, [1;-2;-1;2;0;0;-1];
   4993, [2;-1;1;0;0;0;-1];
   5227, [1;-1;2;0;0;0;1];
   5279, [1;-1;-1;1;0;-2];
   5591, [1;1;0;-1;0;0;0;0;0;2];
   5669, [1;1;0;2;0;0;0;0;0;-1];
   5851, [1;-1;-1;2;0;0;1];
   5903, [2;2;1;-1;0;0;1]];;
