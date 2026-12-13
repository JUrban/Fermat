(* ========================================================================= *)
(* Kummer's lemma for a regular prime: in Q(z), z of odd prime order p prime *)
(* to the class number, a unit congruent mod p to an integer is a p-th power *)
(* (CYCLOTOMIC_FIELD_KUMMER_LEMMA). No new constant.                         *)
(*                                                                           *)
(* Kummer's lemma is stated as in FLT/flt_regular_case_ii.ml, for O =        *)
(* ring_of_integers k: !u. ring_unit O u /\ (?n. ring_sub k u (ring_of_int k *)
(* n) IN ideal_generated O {ring_of_int k (&p)}) ==> ?v. ring_unit O v /\ u  *)
(* = ring_pow k v p.                                                         *)
(*                                                                           *)
(* Main results, for k = Q(z), O = Z[z] and l = 1 - z: a unit congruent mod  *)
(* p to an integer is congruent mod l^p to the p-th power of an integer      *)
(* (CYCLOTOMIC_FIELD_UNIT_CONGRUENT_POW); for u in a number field k with an  *)
(* element of prime order p, u not a p-th power, k(u^(1/p)) is a number      *)
(* field, Galois of degree p over k (NUMBER_FIELD_KUMMER_EXTENSION); a p-th  *)
(* root of a unit of O_k is a unit (KUMMER_ROOT_RING_OF_INTEGERS_UNIT); a    *)
(* Galois extension is unramified at P if every automorphism f <> I moves    *)
(* some integer off its class mod each prime above P                         *)
(* (NUMBER_FIELD_UNRAMIFIED_GALOIS_WITNESS), and k(u^(1/p)) has such         *)
(* witnesses when u is a unit congruent mod p to an integer                  *)
(* (KUMMER_EXTENSION_GALOIS_WITNESS).                                        *)
(*                                                                           *)
(* Route (Hilbert's, with no ramification theory of Kummer extensions beyond *)
(* inertia groups). If the unit u is not a p-th power, k(a) with a^p = u is  *)
(* Galois of degree p (Kronecker's construction for X^p - u,                 *)
(* KUMMER_EXTENSION_ABELIAN and KUMMER_EXTENSION_CYCLIC of                   *)
(* Library/galois.ml). Every inertia group is trivial                        *)
(* (NUMBER_FIELD_GALOIS_SPLITTING_TYPES), since f a = z^j a with 0 < j < p   *)
(* for f <> I: if l is not in P, f a - a = -(1 - z^j) a lies in no prime     *)
(* above P; if l is in P, u = d^p mod l^p for an integer d (a norm argument, *)
(* CYCLOTOMIC_FIELD_UNIT_CONGRUENT_POW), y = (a - d) / l is integral (its    *)
(* equation is the binomial expansion of a^p = u divided by l^p,             *)
(* KUMMER_SHIFTED_ROOT_INTEGRAL) and f y - y = -((1 - z^j) / l) a is a unit. *)
(* So k(a)/k is unramified at every nonzero prime, and p divides the class   *)
(* number by Hilbert's Theorem 94                                            *)
(* (NUMBER_FIELD_UNRAMIFIED_PRIME_DEGREE_CLASS_NUMBER of                     *)
(* FLT/hilbert94.ml).                                                        *)
(*                                                                           *)
(* Uses: FLT/flt_regular_case_ii.ml (the units (1 - z^j) / l and p /         *)
(* l^(p-1), and through it FLT/cyclotomic_kummer.ml and                      *)
(* FLT/cyclotomic_class.ml), FLT/hilbert94.ml, Library/galois.ml,            *)
(* ANT/decomposition_field.ml, ANT/relative_split.ml and                     *)
(* ANT/splitting_types.ml.                                                   *)
(*                                                                           *)
(* Use: FLT_REGULAR in FLT/flt_regular.ml.                                   *)
(* ========================================================================= *)

needs "Library/galois.ml";;
needs "ANT/decomposition_field.ml";;
needs "ANT/relative_split.ml";;
needs "ANT/splitting_types.ml";;
needs "FLT/flt_regular_case_ii.ml";;
needs "FLT/hilbert94.ml";;
needs "Library/pocklington_lemmas.ml";;

(* ------------------------------------------------------------------------- *)
(* Congruences for units of Q(z).                                            *)
(* ------------------------------------------------------------------------- *)

(* If x = a mod p in Z[z] then x = c mod (1 - z)^p for an integer c: with   *)
(* x - a = p beta and beta = b mod (1 - z), x - (a + p b) = p (beta - b), and *)
(* p (1 - z) = (1 - z)^p times a unit.                                       *)
let CYCLOTOMIC_FIELD_CONGRUENT_P_LAMBDA_POW = prove
 (`!(k:A ring) (z:A) p x a.
        number_field k /\ z IN ring_carrier k /\ ring_order k z = p /\
        subfield_generated k {z} = k /\ prime p /\
        x IN ring_carrier(ring_of_integers k) /\
        ring_sub k x (ring_of_int k a) IN
        ideal_generated (ring_of_integers k) {ring_of_int k (&p)}
        ==> ?c. ring_divides (ring_of_integers k)
                  (ring_pow k (ring_sub k (ring_1 k) z) p)
                  (ring_sub k x (ring_of_int k c))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN `!x:A. x IN ring_carrier(ring_of_integers k)
                      ==> x IN ring_carrier k`
  ASSUME_TAC THENL
   [MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_SUBSET) THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(z:A) IN ring_carrier(ring_of_integers k)` ASSUME_TAC THENL
   [MATCH_MP_TAC CYCLOTOMIC_ROOT_IN_RING_OF_INTEGERS THEN
    EXISTS_TAC `p:num` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ring_of_integers k:A ring`; `ring_of_int k (&p):A`;
                 `ring_sub k x (ring_of_int k a):A`]
    IN_IDEAL_GENERATED_SING_EQ) THEN
  ANTS_TAC THENL [RING_OF_INTEGERS_CARRIER_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o fst o EQ_IMP_RULE) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  REWRITE_TAC[ring_divides; RING_OF_INTEGERS] THEN
  DISCH_THEN(X_CHOOSE_THEN `beta:A` STRIP_ASSUME_TAC o CONJUNCT2 o
    CONJUNCT2) THEN
  MP_TAC(ISPECL [`k:A ring`; `z:A`; `p:num`; `beta:A`]
    CYCLOTOMIC_FIELD_CONGRUENT_INTEGER_MOD_LAMBDA) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `b:int`) THEN
  MP_TAC(ISPECL [`ring_of_integers k:A ring`;
                 `ring_sub k (ring_1 k) z:A`;
                 `ring_sub k beta (ring_of_int k b):A`]
    IN_IDEAL_GENERATED_SING_EQ) THEN
  ANTS_TAC THENL [RING_OF_INTEGERS_CARRIER_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o fst o EQ_IMP_RULE) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  REWRITE_TAC[ring_divides; RING_OF_INTEGERS] THEN
  DISCH_THEN(X_CHOOSE_THEN `delta:A` STRIP_ASSUME_TAC o CONJUNCT2 o
    CONJUNCT2) THEN
  MP_TAC(ISPECL [`k:A ring`; `z:A`; `p:num`]
    CYCLOTOMIC_FIELD_P_UNIT_LAMBDA_POW) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `s0:A` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
  EXISTS_TAC `a + &p * b:int` THEN REWRITE_TAC[ring_divides] THEN
  REPEAT CONJ_TAC THENL
   [RING_OF_INTEGERS_CARRIER_TAC; RING_OF_INTEGERS_CARRIER_TAC; ALL_TAC] THEN
  EXISTS_TAC `ring_mul k s0 delta:A` THEN
  CONJ_TAC THENL
   [RING_OF_INTEGERS_CARRIER_TAC; REWRITE_TAC[RING_OF_INTEGERS]] THEN
  REWRITE_TAC[RING_OF_INT_ADD; RING_OF_INT_MUL; RING_OF_INT_OF_NUM] THEN
  SUBGOAL_THEN
   `ring_pow k (ring_sub k (ring_1 k) z) p =
    ring_mul k (ring_sub k (ring_1 k) (z:A))
               (ring_pow k (ring_sub k (ring_1 k) z) (p - 1))`
  SUBST1_TAC THENL
   [SIMP_TAC[GSYM(CONJUNCT2 ring_pow);
             MATCH_MP (ARITH_RULE `~(p = 0) ==> SUC(p - 1) = p`)
                      (ASSUME `~(p = 0)`)];
    ALL_TAC] THEN
  MAP_EVERY UNDISCH_TAC
   [`ring_sub k x (ring_of_int k a):A =
     ring_mul k (ring_of_int k (&p)) beta`;
    `ring_sub k beta (ring_of_int k b):A =
     ring_mul k (ring_sub k (ring_1 k) z) delta`;
    `ring_of_num k p:A =
     ring_mul k (ring_pow k (ring_sub k (ring_1 k) z) (p - 1)) s0`] THEN
  REWRITE_TAC[RING_OF_INT_OF_NUM] THEN
  MAP_EVERY (fun t -> MP_TAC(ISPECL [`k:A ring`; t] RING_OF_INT))
   [`a:int`; `b:int`] THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`] RING_OF_NUM) THEN
  SUBGOAL_THEN
   `(x:A) IN ring_carrier k /\ (beta:A) IN ring_carrier k /\
    (delta:A) IN ring_carrier k /\ (s0:A) IN ring_carrier k /\
    ring_sub k (ring_1 k) (z:A) IN ring_carrier k /\
    ring_pow k (ring_sub k (ring_1 k) z) (p - 1):A IN ring_carrier k`
  MP_TAC THENL [ASM_SIMP_TAC[RING_SUB; RING_1; RING_POW]; ALL_TAC] THEN
  SPEC_TAC(`ring_pow k (ring_sub k (ring_1 k) z) (p - 1):A`,`L:A`) THEN
  SPEC_TAC(`ring_sub k (ring_1 k) z:A`,`l:A`) THEN
  SPEC_TAC(`ring_of_int k a:A`,`A0:A`) THEN
  SPEC_TAC(`ring_of_int k b:A`,`B0:A`) THEN
  SPEC_TAC(`ring_of_num k p:A`,`P:A`) THEN
  CONV_TAC RING_RULE);;

(* In Q(z), z of odd prime order p, a unit u congruent mod p to an integer   *)
(* is congruent mod (1 - z)^p to the p-th power of an integer. With          *)
(* l = 1 - z and u = c mod l^p (CYCLOTOMIC_FIELD_CONGRUENT_P_LAMBDA_POW),    *)
(* every s in the Galois group fixes c and maps l to 1 - z^j = l times a     *)
(* unit, so s u = c mod l^p and the norm N(u), the product of the s u        *)
(* (ALGEBRA_TRACE_NORM_GALOIS), is c^(p-1) mod l^p. N(u) = 1 or -1, and      *)
(* N(u) = -1 would put the integer -1 - c^(p-1) in (l), i.e. make p divide   *)
(* c^(p-1) + 1. So 1 - c^(p-1) is in (l^p), and so is                        *)
(* u - c^p = (u - c) + c (1 - c^(p-1)): take d = c.                          *)
let CYCLOTOMIC_FIELD_UNIT_CONGRUENT_POW = prove
 (`!(k:A ring) (z:A) p u.
        number_field k /\ z IN ring_carrier k /\ ring_order k z = p /\
        subfield_generated k {z} = k /\ prime p /\ ~(p = 2) /\
        ring_unit (ring_of_integers k) u /\
        (?n. ring_sub k u (ring_of_int k n) IN
             ideal_generated (ring_of_integers k) {ring_of_int k (&p)})
        ==> ?d. ring_divides (ring_of_integers k)
                  (ring_pow k (ring_sub k (ring_1 k) z) p)
                  (ring_sub k u (ring_pow k (ring_of_int k d) p))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 0) /\ 3 <= p` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_MESON_TAC[PRIME_IMP_NZ];
      FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN
      UNDISCH_TAC `~(p = 2)` THEN ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x:A. x IN ring_carrier(ring_of_integers k)
                      ==> x IN ring_carrier k`
  ASSUME_TAC THENL
   [MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_SUBSET) THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(z:A) IN ring_carrier(ring_of_integers k)` ASSUME_TAC THENL
   [MATCH_MP_TAC CYCLOTOMIC_ROOT_IN_RING_OF_INTEGERS THEN
    EXISTS_TAC `p:num` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(u:A) IN ring_carrier(ring_of_integers k)` ASSUME_TAC THENL
   [FIRST_ASSUM(ACCEPT_TAC o MATCH_MP RING_UNIT_IN_CARRIER); ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `z:A`; `p:num`; `u:A`; `n:int`]
    CYCLOTOMIC_FIELD_CONGRUENT_P_LAMBDA_POW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `c:int`) THEN
  EXISTS_TAC `c:int` THEN
  ABBREV_TAC `l = ring_sub k (ring_1 k) (z:A)` THEN
  SUBGOAL_THEN `(l:A) IN ring_carrier(ring_of_integers k) /\
                (l:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "l" THEN CONJ_TAC THENL
     [RING_OF_INTEGERS_CARRIER_TAC; ASM_SIMP_TAC[RING_SUB; RING_1]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s. s IN group_carrier(galois_group (subfield_generated k {},k) I)
        ==> (s:A->A) u IN ring_carrier(ring_of_integers k) /\
            ring_divides (ring_of_integers k) (ring_pow k l p)
              (ring_sub k (s u) (ring_of_int k c))`
  ASSUME_TAC THENL
   [X_GEN_TAC `s:A->A` THEN DISCH_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_GROUP_RING_HOMOMORPHISM) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_RING_OF_INTEGERS) THEN
    MP_TAC(ISPECL [`k:A ring`; `z:A`; `p:num`; `s:A->A`]
      CYCLOTOMIC_FIELD_GALOIS_GROUP_ROOT) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`k:A ring`; `z:A`; `p:num`; `j:num`]
      CYCLOTOMIC_FIELD_ONE_SUB_POW_LAMBDA_UNIT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `coprime(j:num,p)` THEN
      UNDISCH_TAC `prime p` THEN MESON_TAC[PRIME_COPRIME_EQ; COPRIME_SYM];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `w:A` STRIP_ASSUME_TAC) THEN
    UNDISCH_TAC `ring_unit (ring_of_integers k) (w:A)` THEN
    DISCH_THEN(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
    UNDISCH_TAC `ring_divides (ring_of_integers k) (ring_pow k l p)
                   (ring_sub k u (ring_of_int k c:A))` THEN
    REWRITE_TAC[ring_divides; RING_OF_INTEGERS] THEN
    DISCH_THEN(X_CHOOSE_THEN `t:A` STRIP_ASSUME_TAC o CONJUNCT2 o
      CONJUNCT2) THEN
    SUBGOAL_THEN `(s:A->A) u IN ring_carrier(ring_of_integers k) /\
                  (s:A->A) t IN ring_carrier(ring_of_integers k)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `ring_of_integers k:A ring` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [RING_OF_INTEGERS_CARRIER_TAC; ALL_TAC] THEN
    CONJ_TAC THENL [RING_OF_INTEGERS_CARRIER_TAC; ALL_TAC] THEN
    EXISTS_TAC `ring_mul k (ring_pow k w p) ((s:A->A) t)` THEN
    CONJ_TAC THENL [RING_OF_INTEGERS_CARRIER_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `(u:A) IN ring_carrier k /\ (t:A) IN ring_carrier k /\
                  (w:A) IN ring_carrier k /\ (s:A->A) t IN ring_carrier k /\
                  (s:A->A) u IN ring_carrier k`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(AP_TERM `s:A->A` (ASSUME
     `ring_sub k u (ring_of_int k c) = ring_mul k (ring_pow k l p) (t:A)`)) THEN
    SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB
              (ASSUME `ring_homomorphism(k,k) (s:A->A)`);
             MATCH_MP RING_HOMOMORPHISM_MUL
              (ASSUME `ring_homomorphism(k,k) (s:A->A)`);
             MATCH_MP RING_HOMOMORPHISM_POW
              (ASSUME `ring_homomorphism(k,k) (s:A->A)`);
             MATCH_MP RING_HOMOMORPHISM_RING_OF_INT
              (ASSUME `ring_homomorphism(k,k) (s:A->A)`);
             RING_OF_INT; RING_POW; ASSUME `(u:A) IN ring_carrier k`;
             ASSUME `(t:A) IN ring_carrier k`;
             ASSUME `(l:A) IN ring_carrier k`] THEN
    SUBGOAL_THEN `(s:A->A) l = ring_mul k l w` SUBST1_TAC THENL
     [UNDISCH_TAC `ring_sub k (ring_1 k) z = (l:A)` THEN
      DISCH_THEN(fun th ->
        GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM th]) THEN
      SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB
                (ASSUME `ring_homomorphism(k,k) (s:A->A)`);
               RING_1; ASSUME `(z:A) IN ring_carrier k`] THEN
      REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_1
                   (ASSUME `ring_homomorphism(k,k) (s:A->A)`)] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(K ALL_TAC) THEN
    ASM_SIMP_TAC[RING_MUL_POW; RING_MUL_ASSOC; RING_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `algebra_norm (subfield_generated k {},k) I (u:A) =
    ring_product k
      (group_carrier(galois_group (subfield_generated k {},k) I))
      (\s. s u)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`I:A->A`; `subfield_generated k {}:A ring`;
                   `k:A ring`; `u:A`] ALGEBRA_TRACE_NORM_GALOIS) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[] THEN CONJ_TAC THENL
       [UNDISCH_TAC `number_field (k:A ring)` THEN SIMP_TAC[number_field];
        MATCH_MP_TAC CYCLOTOMIC_FIELD_GALOIS_EXTENSION THEN
        MAP_EVERY EXISTS_TAC [`z:A`; `p:num`] THEN ASM_REWRITE_TAC[]];
      DISCH_THEN(ACCEPT_TAC o REWRITE_RULE[I_THM] o CONJUNCT1)];
    ALL_TAC] THEN
  ABBREV_TAC
   `G = group_carrier(galois_group (subfield_generated k {},k)
                                   (I:A->A))` THEN
  SUBGOAL_THEN `FINITE(G:(A->A)->bool) /\ CARD(G:(A->A)->bool) = p - 1`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `z:A`; `p:num`]
      CYCLOTOMIC_FIELD_GALOIS_GROUP_HAS_SIZE) THEN
    ASM_SIMP_TAC[HAS_SIZE; PHI_PRIME];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_divides (ring_of_integers k) (ring_pow k l p)
      (ring_sub k (algebra_norm (subfield_generated k {},k) I (u:A))
                  (ring_pow k (ring_of_int k c) (p - 1)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ring_of_integers k:A ring`;
                   `ideal_generated (ring_of_integers k) {ring_pow k l p:A}`;
                   `G:(A->A)->bool`; `\s:A->A. s u`;
                   `\s:A->A. ring_of_int k c:A`]
      RING_PRODUCT_SUB_IN_IDEAL) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN
      X_GEN_TAC `s:A->A` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `(s:A->A) u IN ring_carrier(ring_of_integers k) /\
        ring_divides (ring_of_integers k) (ring_pow k l p)
          (ring_sub k (s u) (ring_of_int k c))`
      STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL [RING_OF_INTEGERS_CARRIER_TAC; ALL_TAC] THEN
      MP_TAC(ISPECL [`ring_of_integers k:A ring`; `ring_pow k l p:A`;
                     `ring_sub (ring_of_integers k) ((s:A->A) u)
                                (ring_of_int k c)`]
        IN_IDEAL_GENERATED_SING_EQ) THEN
      ANTS_TAC THENL [RING_OF_INTEGERS_CARRIER_TAC; DISCH_THEN SUBST1_TAC] THEN
      ASM_REWRITE_TAC[RING_OF_INTEGERS];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `G:(A->A)->bool`; `\s:A->A. s u`]
      RING_PRODUCT_RING_OF_INTEGERS) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[] THEN ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`ring_of_integers k:A ring`; `ring_of_int k c:A`;
                   `G:(A->A)->bool`] RING_PRODUCT_CONST) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN RING_OF_INTEGERS_CARRIER_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN
    SUBGOAL_THEN `ring_pow k (l:A) p IN ring_carrier(ring_of_integers k)`
     (fun th -> SIMP_TAC[IN_IDEAL_GENERATED_SING_EQ; th]) THEN
    RING_OF_INTEGERS_CARRIER_TAC;
    ALL_TAC] THEN
  UNDISCH_TAC
   `algebra_norm (subfield_generated k {},k) I (u:A) =
    ring_product k G (\s. s u)` THEN
  DISCH_THEN(K ALL_TAC) THEN
  SUBGOAL_THEN
   `~(ring_divides (ring_of_integers k) (ring_pow k l p)
        (ring_sub k (ring_neg k (ring_1 k))
                    (ring_pow k (ring_of_int k c) (p - 1):A)))`
  ASSUME_TAC THENL
   [REWRITE_TAC[RING_OF_INT_CLAUSES] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `z:A`; `p:num`;
                   `--(&1) - (c:int) pow (p - 1)`]
      CYCLOTOMIC_FIELD_INTEGER_IN_LAMBDA) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(TAUT `p /\ ~q ==> ~(p <=> q)`) THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`ring_of_integers k:A ring`; `l:A`;
                     `ring_of_int k (--(&1) - (c:int) pow (p - 1)):A`]
        IN_IDEAL_GENERATED_SING_EQ) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      MATCH_MP_TAC RING_DIVIDES_TRANS THEN
      EXISTS_TAC `ring_pow k (l:A) p` THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[ring_divides] THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL [RING_OF_INTEGERS_CARRIER_TAC; ALL_TAC] THEN
      EXISTS_TAC `ring_pow k (l:A) (p - 1)` THEN
      CONJ_TAC THENL [RING_OF_INTEGERS_CARRIER_TAC; ALL_TAC] THEN
      REWRITE_TAC[RING_OF_INTEGERS] THEN
      SIMP_TAC[GSYM(CONJUNCT2 ring_pow);
               MATCH_MP (ARITH_RULE `~(p = 0) ==> SUC(p - 1) = p`)
                        (ASSUME `~(p = 0)`)];
      MP_TAC(SPECL [`p:num`; `c:int`]
        INT_PRIME_NOT_DIVIDES_POW_PRED_ADD_1) THEN
      ASM_REWRITE_TAC[CONTRAPOS_THM] THEN
      SPEC_TAC(`(c:int) pow (p - 1)`,`x:int`) THEN
      SPEC_TAC(`&p:int`,`e:int`) THEN CONV_TAC INTEGER_RULE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_divides (ring_of_integers k) (ring_pow k l p)
      (ring_sub k (ring_1 k) (ring_pow k (ring_of_int k c) (p - 1):A))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `u:A`] RING_OF_INTEGERS_UNIT_NORM_Q) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    UNDISCH_TAC
     `ring_divides (ring_of_integers k) (ring_pow k l p)
        (ring_sub k (algebra_norm (subfield_generated k {},k) I u)
                    (ring_pow k (ring_of_int k c) (p - 1):A))` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY UNDISCH_TAC
   [`ring_divides (ring_of_integers k) (ring_pow k l p)
       (ring_sub k u (ring_of_int k c:A))`;
    `ring_divides (ring_of_integers k) (ring_pow k l p)
       (ring_sub k (ring_1 k) (ring_pow k (ring_of_int k c) (p - 1):A))`] THEN
  REWRITE_TAC[ring_divides; RING_OF_INTEGERS] THEN
  DISCH_THEN(X_CHOOSE_THEN `t2:A` STRIP_ASSUME_TAC o CONJUNCT2 o CONJUNCT2) THEN
  DISCH_THEN(X_CHOOSE_THEN `t1:A` STRIP_ASSUME_TAC o CONJUNCT2 o CONJUNCT2) THEN
  CONJ_TAC THENL [RING_OF_INTEGERS_CARRIER_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [RING_OF_INTEGERS_CARRIER_TAC; ALL_TAC] THEN
  EXISTS_TAC `ring_add k t1 (ring_mul k (ring_of_int k c) t2):A` THEN
  CONJ_TAC THENL [RING_OF_INTEGERS_CARRIER_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_pow k (ring_of_int k c) p =
    ring_mul k (ring_of_int k c) (ring_pow k (ring_of_int k c) (p - 1)):A`
  SUBST1_TAC THENL
   [SIMP_TAC[GSYM(CONJUNCT2 ring_pow);
             MATCH_MP (ARITH_RULE `~(p = 0) ==> SUC(p - 1) = p`)
                      (ASSUME `~(p = 0)`)];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(u:A) IN ring_carrier k /\ (t1:A) IN ring_carrier k /\
    (t2:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MAP_EVERY UNDISCH_TAC
   [`ring_sub k u (ring_of_int k c) = ring_mul k (ring_pow k l p) (t1:A)`;
    `ring_sub k (ring_1 k) (ring_pow k (ring_of_int k c) (p - 1)) =
     ring_mul k (ring_pow k l p) (t2:A)`] THEN
  SUBGOAL_THEN
   `ring_of_int k c IN ring_carrier k /\
    ring_pow k (l:A) p IN ring_carrier k /\
    ring_pow k (ring_of_int k c) (p - 1) IN ring_carrier k`
  MP_TAC THENL [ASM_SIMP_TAC[RING_POW; RING_OF_INT]; ALL_TAC] THEN
  MAP_EVERY UNDISCH_TAC
   [`(u:A) IN ring_carrier k`; `(t1:A) IN ring_carrier k`;
    `(t2:A) IN ring_carrier k`] THEN
  SPEC_TAC(`ring_pow k (ring_of_int k c) (p - 1):A`,`D:A`) THEN
  SPEC_TAC(`ring_pow k (l:A) p`,`L:A`) THEN
  SPEC_TAC(`ring_of_int k c:A`,`C:A`) THEN
  CONV_TAC RING_RULE);;

(* ------------------------------------------------------------------------- *)
(* Kummer extensions of number fields.                                       *)
(* ------------------------------------------------------------------------- *)

(* For u in a number field k with a root of unity z of prime order p, if u  *)
(* is not a p-th power then k(u^(1/p)) is a Galois extension of degree p:   *)
(* Kronecker's construction for X^p - u (KRONECKER_SIMPLE_FIELD_EXTENSION),  *)
(* KUMMER_EXTENSION_ABELIAN/CYCLIC for the Galois group, of order dividing p *)
(* and not 1 since the root is not in k.                                     *)
let NUMBER_FIELD_KUMMER_EXTENSION = prove
 (`!(k:A ring) (z:A) p u.
        number_field k /\ z IN ring_carrier k /\ ring_order k z = p /\
        prime p /\ u IN ring_carrier k /\
        ~(?v. v IN ring_carrier k /\ ring_pow k v p = u)
        ==> ?(l:(((1->num)->A)->bool)ring) h a.
              number_field l /\ field_extension(k,l) h /\
              finite_extension(k,l) h /\ galois_extension(k,l) h /\
              extension_degree(k,l) h = p /\
              a IN ring_carrier l /\ ring_pow l a p = h u /\
              subfield_generated l (a INSERT IMAGE h (ring_carrier k)) = l`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
  ABBREV_TAC
   `P = poly_sub k (poly_pow k (poly_var k one) p) (poly_const k (u:A))` THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`; `u:A`] POLY_VAR_POW_SUB_CONST) THEN
  ASM_SIMP_TAC[FIELD_NONTRIVIAL] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:(1->num)->A`]
    KRONECKER_SIMPLE_FIELD_EXTENSION) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `x:A` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_neg(concl th) &&
      is_exists(rand(concl th)))) THEN
    REWRITE_TAC[] THEN EXISTS_TAC `x:A` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`I:A->A`; `k:A ring`; `k:A ring`; `p:num`; `u:A`; `x:A`]
      POLY_EVAL_VAR_POW_SUB_CONST) THEN
    ASM_REWRITE_TAC[RING_HOMOMORPHISM_I; I_O_ID; I_THM] THEN
    DISCH_THEN(MP_TAC o SYM) THEN ASM_SIMP_TAC[RING_SUB_EQ_0; RING_POW];
    ALL_TAC] THEN
  MAP_EVERY (fun t -> MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC t)
   [`l:(((1->num)->A)->bool)ring`; `h:A->((1->num)->A)->bool`;
    `a:((1->num)->A)->bool`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN
   `ring_pow l (a:((1->num)->A)->bool) p = (h:A->((1->num)->A)->bool) u`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`h:A->((1->num)->A)->bool`; `k:A ring`;
                   `l:(((1->num)->A)->bool)ring`; `p:num`; `u:A`;
                   `a:((1->num)->A)->bool`]
      POLY_EVAL_VAR_POW_SUB_CONST) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SYM) THEN
    MATCH_MP_TAC(TAUT `(p <=> q) ==> p ==> q`) THEN
    MATCH_MP_TAC RING_SUB_EQ_0 THEN
    ASM_SIMP_TAC[RING_POW] THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ring_homomorphism] o
      check (fun th -> concl th =
        `ring_homomorphism(k,l) (h:A->((1->num)->A)->bool)`)) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `subfield_generated l
      (a INSERT IMAGE (h:A->((1->num)->A)->bool) (ring_carrier k)) =
    (l:(((1->num)->A)->bool)ring)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`h:A->((1->num)->A)->bool`; `k:A ring`;
                   `l:(((1->num)->A)->bool)ring`; `a:((1->num)->A)->bool`]
      SUBFIELD_GENERATED_SIMPLE_ALGEBRAIC) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[algebraic_over] THEN EXISTS_TAC `P:(1->num)->A` THEN
      ASM_SIMP_TAC[POLY_EXTEND_EVALUATE; GSYM poly_eval; POLY_RING];
      DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1) THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `z:A`; `p:num`] ROOTS_OF_UNITY_RING_ORDER) THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:A->((1->num)->A)->bool`; `k:A ring`;
                 `l:(((1->num)->A)->bool)ring`; `a:((1->num)->A)->bool`;
                 `p:num`] KUMMER_EXTENSION_ABELIAN) THEN
  MP_TAC(ISPECL [`h:A->((1->num)->A)->bool`; `k:A ring`;
                 `l:(((1->num)->A)->bool)ring`; `a:((1->num)->A)->bool`;
                 `p:num`] KUMMER_EXTENSION_CYCLIC) THEN
  SUBGOAL_THEN
   `ring_pow l (a:((1->num)->A)->bool) p IN
    IMAGE (h:A->((1->num)->A)->bool) (ring_carrier k)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:A->((1->num)->A)->bool`; `k:A ring`;
                 `l:(((1->num)->A)->bool)ring`] GALOIS_EXTENSION_EQ_CARD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `extension_degree (k,l) (h:A->((1->num)->A)->bool) = p`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `extension_degree (k,l) (h:A->((1->num)->A)->bool) divides p`
    MP_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
        is_comb(lhs(concl th)) && fst(dest_const(fst(strip_comb
          (lhs(concl th))))) = "CARD")) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT2 o GEN_REWRITE_RULE I [prime] o
      check (fun th -> concl th = `prime p`)) THEN
    DISCH_THEN(fun th -> DISCH_THEN(DISJ_CASES_TAC o MATCH_MP th)) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`h:A->((1->num)->A)->bool`; `k:A ring`;
                   `l:(((1->num)->A)->bool)ring`] EXTENSION_DEGREE_EQ_1) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    UNDISCH_TAC
     `~((a:((1->num)->A)->bool) IN
        IMAGE (h:A->((1->num)->A)->bool) (ring_carrier k))` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC NUMBER_FIELD_FINITE_EXTENSION THEN
  MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->((1->num)->A)->bool`] THEN
  ASM_REWRITE_TAC[]);;

(* A p-th root of a unit u of O_k in an extension l is a unit of O_l: it is *)
(* integral (a root of X^p - u) and a (a^(p-1) h(1/u)) = 1.                 *)
let KUMMER_ROOT_RING_OF_INTEGERS_UNIT = prove
 (`!(k:A ring) (l:B ring) h u a p.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        ~(p = 0) /\ ring_unit (ring_of_integers k) u /\
        a IN ring_carrier l /\ ring_pow l a p = h u
        ==> ring_unit (ring_of_integers l) a`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_RING_OF_INTEGERS) THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_unit] o check (fun th ->
    concl th = `ring_unit (ring_of_integers k) (u:A)`)) THEN
  REWRITE_TAC[RING_OF_INTEGERS] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `v:A` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `!x:A. x IN ring_carrier(ring_of_integers k)
                      ==> x IN ring_carrier k`
  ASSUME_TAC THENL
   [MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_SUBSET) THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(u:A) IN ring_carrier k /\ (v:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!x:A. x IN ring_carrier k ==> (h:A->B) x IN ring_carrier l`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ring_homomorphism] o
      check (fun th -> concl th = `ring_homomorphism(k,l) (h:A->B)`)) THEN
    SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(a:B) IN ring_carrier(ring_of_integers l)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `a:B`]
      RING_OF_INTEGERS_INTEGRAL_ELEMENT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC INTEGRAL_ELEMENT_FROM_RELATION THEN
    MAP_EVERY EXISTS_TAC
     [`p:num`; `\i:num. if i = 0 then ring_neg k (u:A) else ring_0 k`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [ONCE_REWRITE_TAC[GSYM(CONJUNCT2 RING_OF_INTEGERS_SUBRING)] THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_FROM_SUBRING_GENERATED THEN
      ASM_REWRITE_TAC[];
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN COND_CASES_TAC THEN
      RING_OF_INTEGERS_CARRIER_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_sum l {i | i < p}
        (\i. ring_mul l ((h:A->B) (if i = 0 then ring_neg k u else ring_0 k))
                        (ring_pow l a i)) =
      ring_sum l {i | i < p}
        (\i. if i = 0 then ring_neg l (h u) else ring_0 l)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN COND_CASES_TAC THEN
      ASM_REWRITE_TAC[ring_pow] THEN
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_NEG
                    (ASSUME `ring_homomorphism(k,l) (h:A->B)`);
                   MATCH_MP RING_HOMOMORPHISM_0
                    (ASSUME `ring_homomorphism(k,l) (h:A->B)`);
                   RING_MUL_RID; RING_MUL_LZERO; RING_NEG; RING_POW];
      ALL_TAC] THEN
    REWRITE_TAC[RING_SUM_DELTA; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[LE_1; RING_NEG; RING_ADD_RNEG];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:A. x IN ring_carrier(ring_of_integers k)
          ==> (h:A->B) x IN ring_carrier(ring_of_integers l)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ring_homomorphism] o
      check (fun th -> concl th = `ring_homomorphism(ring_of_integers k,
                                     ring_of_integers l) (h:A->B)`)) THEN
    SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul l (a:B) (ring_pow l a (p - 1)) = (h:A->B) u`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
      lhs(concl th) = `ring_pow l (a:B) p`)) THEN
    SIMP_TAC[GSYM(CONJUNCT2 ring_pow);
             MATCH_MP (ARITH_RULE `~(p = 0) ==> SUC(p - 1) = p`)
                      (ASSUME `~(p = 0)`)];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul l ((h:A->B) u) (h v) = ring_1 l` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] RING_HOMOMORPHISM_MUL) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] RING_HOMOMORPHISM_1) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    DISCH_THEN(MP_TAC o SPECL [`u:A`; `v:A`]) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[ring_unit; RING_OF_INTEGERS] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  EXISTS_TAC `ring_mul l (ring_pow l a (p - 1)) ((h:A->B) v)` THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN
     `ring_mul (ring_of_integers l) (ring_pow (ring_of_integers l) a (p - 1))
               ((h:A->B) v) IN ring_carrier(ring_of_integers l)`
    MP_TAC THENL
     [MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[RING_POW];
      REWRITE_TAC[RING_OF_INTEGERS]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `a:B`; `p - 1`] RING_POW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(h:A->B) u IN ring_carrier l /\ (h:A->B) v IN ring_carrier l`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MAP_EVERY UNDISCH_TAC
   [`ring_mul l (a:B) (ring_pow l a (p - 1)) = (h:A->B) u`;
    `ring_mul l ((h:A->B) u) (h v) = ring_1 l`;
    `(a:B) IN ring_carrier l`; `ring_pow l (a:B) (p - 1) IN ring_carrier l`;
    `(h:A->B) u IN ring_carrier l`; `(h:A->B) v IN ring_carrier l`] THEN
  SPEC_TAC(`ring_pow l (a:B) (p - 1)`,`A1:B`) THEN
  SPEC_TAC(`(h:A->B) u`,`W:B`) THEN SPEC_TAC(`(h:A->B) v`,`V:B`) THEN
  CONV_TAC RING_RULE);;

(* ------------------------------------------------------------------------- *)
(* The Kummer extension is unramified.                                       *)
(* ------------------------------------------------------------------------- *)

(* A Galois extension is unramified at P if every nontrivial automorphism   *)
(* moves some integer x off its class mod each prime Q above P (the inertia *)
(* group is then trivial: NUMBER_FIELD_GALOIS_SPLITTING_TYPES).              *)
let NUMBER_FIELD_UNRAMIFIED_GALOIS_WITNESS = prove
 (`!(h:A->B) k l P.
        number_field k /\ number_field l /\ galois_extension(k,l) h /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        (!Q f. prime_ideal (ring_of_integers l) Q /\ IMAGE h P SUBSET Q /\
               f IN group_carrier(galois_group(k,l) h) /\ ~(f = I)
               ==> ?x. x IN ring_carrier(ring_of_integers l) /\
                       ~(ring_sub l (f x) x IN Q))
        ==> unramified (ring_of_integers k,ring_of_integers l) h P`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_IMP_FIELD_EXTENSION) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`]
    NUMBER_FIELD_PRIME_IDEALS_ABOVE) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN
  REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `Q:B->bool` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `P:A->bool`; `Q:B->bool`]
    NUMBER_FIELD_GALOIS_SPLITTING_TYPES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
  REWRITE_TAC[inertia_group] THEN MATCH_MP_TAC SUBSET_ANTISYM THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUBSET_TRANS THEN
    EXISTS_TAC `{group_id (galois_group(k,l) (h:A->B))}` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SUBGROUP_GENERATED_MINIMAL THEN
      REWRITE_TAC[TRIVIAL_SUBGROUP_OF] THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_SING; GALOIS_GROUP] THEN
      X_GEN_TAC `f:B->B` THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`Q:B->bool`; `f:B->B`] o check
        (fun th -> is_forall(concl th) &&
                   fst(dest_var(fst(dest_forall(concl th)))) = "Q")) THEN
      ASM_REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM] THEN
      MATCH_MP_TAC(TAUT `~q ==> (~p ==> q) ==> p`) THEN
      REWRITE_TAC[NOT_EXISTS_THM] THEN ASM_MESON_TAC[];
      REWRITE_TAC[GALOIS_GROUP; SUBSET_REFL]];
    REWRITE_TAC[SING_SUBSET] THEN
    W(fun (asl,w) -> MP_TAC(ISPEC (rand(rand w)) GROUP_ID)) THEN
    REWRITE_TAC[CONJUNCT1(CONJUNCT2 SUBGROUP_GENERATED);
                CONJUNCT1(CONJUNCT2 GALOIS_GROUP)]]);;

(* For y = (a - d) / (1 - z) with a^p = u and u = d^p mod (1 - z)^p (d an  *)
(* integer, t the quotient), y is integral: multiplied by (1 - z)^p, the    *)
(* relation y^p + sum_{i<p} c_i y^i = 0 with c_0 = -t and                  *)
(* c_i = s0 (binom(p,i) / p) (1 - z)^(i-1) d^(p-i), where p = (1 - z)^(p-1) *)
(* s0, is the binomial expansion of a^p - u = 0.                           *)
let KUMMER_SHIFTED_ROOT_INTEGRAL = prove
 (`!(k:A ring) (z:A) p (l:B ring) h u t d a y.
        number_field k /\ z IN ring_carrier k /\ ring_order k z = p /\
        subfield_generated k {z} = k /\ prime p /\
        number_field l /\ ring_homomorphism(k,l) h /\
        u IN ring_carrier k /\ t IN ring_carrier(ring_of_integers k) /\
        ring_sub k u (ring_pow k (ring_of_int k d) p) =
        ring_mul k (ring_pow k (ring_sub k (ring_1 k) z) p) t /\
        a IN ring_carrier l /\ ring_pow l a p = h u /\
        y IN ring_carrier l /\
        ring_mul l (h (ring_sub k (ring_1 k) z)) y =
        ring_sub l a (h (ring_of_int k d))
        ==> y IN ring_carrier(ring_of_integers l)`,
  let HOM_TAC =
    let hth = ASSUME `ring_homomorphism(k,l) (h:A->B)` in
    ASM_SIMP_TAC(map (fun t -> MATCH_MP t hth)
      [RING_HOMOMORPHISM_MUL; RING_HOMOMORPHISM_POW;
       RING_HOMOMORPHISM_RING_OF_NUM;
       RING_HOMOMORPHISM_NEG; RING_HOMOMORPHISM_SUB; RING_HOMOMORPHISM_ADD;
       RING_HOMOMORPHISM_1; RING_HOMOMORPHISM_0] @
     [RING_MUL; RING_POW; RING_OF_NUM; RING_NEG; RING_SUB; RING_ADD;
      RING_1; RING_0]) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 0) /\ 2 <= p` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_MESON_TAC[PRIME_IMP_NZ]; ASM_MESON_TAC[PRIME_GE_2]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x:A. x IN ring_carrier(ring_of_integers k)
                      ==> x IN ring_carrier k`
  ASSUME_TAC THENL
   [MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_SUBSET) THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(z:A) IN ring_carrier(ring_of_integers k)` ASSUME_TAC THENL
   [MATCH_MP_TAC CYCLOTOMIC_ROOT_IN_RING_OF_INTEGERS THEN
    EXISTS_TAC `p:num` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x:A. x IN ring_carrier k ==> (h:A->B) x IN ring_carrier l`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ring_homomorphism] o
      check (fun th -> concl th = `ring_homomorphism(k,l) (h:A->B)`)) THEN
    SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `z:A`; `p:num`]
    CYCLOTOMIC_FIELD_P_UNIT_LAMBDA_POW) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `s0:A` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
  ABBREV_TAC `lam = ring_sub k (ring_1 k) (z:A)` THEN
  ABBREV_TAC `D = ring_of_int k d:A` THEN
  SUBGOAL_THEN
   `(lam:A) IN ring_carrier(ring_of_integers k) /\
    (D:A) IN ring_carrier(ring_of_integers k) /\
    (lam:A) IN ring_carrier k /\ (D:A) IN ring_carrier k /\
    (s0:A) IN ring_carrier k /\ (t:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["lam"; "D"] THEN
    REPEAT CONJ_TAC THEN TRY RING_OF_INTEGERS_CARRIER_TAC THEN
    ASM_SIMP_TAC[RING_SUB; RING_1; RING_OF_INT];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((h:A->B) lam = ring_0 l)` ASSUME_TAC THENL
   [SUBGOAL_THEN `~(lam:A = ring_0 k)` ASSUME_TAC THENL
       [EXPAND_TAC "lam" THEN ASM_SIMP_TAC[RING_SUB_EQ_0; RING_1] THEN
        DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
        UNDISCH_TAC `ring_order k (ring_1 k:A) = p` THEN
        REWRITE_TAC[RING_ORDER_1] THEN DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
        UNDISCH_TAC `prime 1` THEN REWRITE_TAC[PRIME_1];
        ALL_TAC] THEN
      DISCH_TAC THEN
      SUBGOAL_THEN `field(k:A ring) /\ field(l:B ring)` STRIP_ASSUME_TAC THENL
       [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`; `lam:A`] RING_MUL_RINV) THEN
      ASM_SIMP_TAC[FIELD_UNIT] THEN
      DISCH_THEN(MP_TAC o AP_TERM `h:A->B`) THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
        RING_HOMOMORPHISM_MUL) THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] RING_HOMOMORPHISM_1) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      DISCH_THEN(fun th -> ASM_SIMP_TAC[th; RING_INV]) THEN
      ASM_SIMP_TAC[RING_MUL_LZERO; RING_INV] THEN
      ASM_SMT_TAC[FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `y:B`]
    RING_OF_INTEGERS_INTEGRAL_ELEMENT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC INTEGRAL_ELEMENT_FROM_RELATION THEN
  ABBREV_TAC
   `c = \i. if i = 0 then ring_neg k t
            else ring_mul k s0
                  (ring_mul k (ring_of_num k (binom(p,i) DIV p))
                    (ring_mul k (ring_pow k lam (i - 1))
                                (ring_pow k D (p - i)))):A` THEN
  MAP_EVERY EXISTS_TAC [`p:num`; `c:num->A`] THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [ONCE_REWRITE_TAC[GSYM(CONJUNCT2 RING_OF_INTEGERS_SUBRING)] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_FROM_SUBRING_GENERATED THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN EXPAND_TAC "c" THEN
    COND_CASES_TAC THEN RING_OF_INTEGERS_CARRIER_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_of_num l p =
    ring_mul l (ring_pow l ((h:A->B) lam) (p - 1)) (h s0)`
  ASSUME_TAC THENL
   [MP_TAC(AP_TERM `h:A->B` (ASSUME
     `ring_of_num k p:A = ring_mul k (ring_pow k lam (p - 1)) s0`)) THEN
    HOM_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub l ((h:A->B) u) (ring_pow l (h D) p) =
    ring_mul l (ring_pow l (h lam) p) (h t)`
  ASSUME_TAC THENL
   [MP_TAC(AP_TERM `h:A->B` (ASSUME
     `ring_sub k u (ring_pow k D p):A =
      ring_mul k (ring_pow k lam p) t`)) THEN
    HOM_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `L = (h:A->B) lam` THEN ABBREV_TAC `Dl = (h:A->B) D` THEN
  SUBGOAL_THEN
   `(L:B) IN ring_carrier l /\ (Dl:B) IN ring_carrier l /\
    (h:A->B) s0 IN ring_carrier l /\ (h:A->B) t IN ring_carrier l /\
    (h:A->B) u IN ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["L"; "Dl"] THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!i. (h:A->B) ((c:num->A) i) IN ring_carrier l` ASSUME_TAC THENL
   [GEN_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN EXPAND_TAC "c" THEN
    COND_CASES_TAC THEN RING_CARRIER_TAC;
    ALL_TAC] THEN
  ABBREV_TAC
   `tb = \i. ring_mul l (ring_of_num l (binom(p,i)))
              (ring_mul l (ring_pow l (ring_mul l L y) i)
                          (ring_pow l Dl (p - i))):B` THEN
  SUBGOAL_THEN `!i. (tb:num->B) i IN ring_carrier l` ASSUME_TAC THENL
   [GEN_TAC THEN EXPAND_TAC "tb" THEN RING_CARRIER_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_pow l (a:B) p =
    ring_add l (ring_sum l {i | i < p} tb) (ring_pow l (ring_mul l L y) p)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `(a:B) = ring_add l (ring_mul l L y) Dl` SUBST1_TAC THENL
     [UNDISCH_TAC `ring_mul l L y = ring_sub l a (Dl:B)` THEN
      MAP_EVERY UNDISCH_TAC
       [`(a:B) IN ring_carrier l`; `(L:B) IN ring_carrier l`;
        `(y:B) IN ring_carrier l`; `(Dl:B) IN ring_carrier l`] THEN
      CONV_TAC RING_RULE;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`l:B ring`; `p:num`; `ring_mul l L y:B`; `Dl:B`]
      RING_BINOMIAL_THEOREM) THEN
    ANTS_TAC THENL [CONJ_TAC THEN RING_CARRIER_TAC; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN
     `(\k. ring_mul l (ring_of_num l (binom(p,k)))
            (ring_mul l (ring_pow l (ring_mul l L y) k)
                        (ring_pow l Dl (p - k)))) = (tb:num->B)`
    SUBST1_TAC THENL [EXPAND_TAC "tb" THEN REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`l:B ring`; `tb:num->B`; `0`; `p:num`]
      RING_SUM_CLAUSES_RIGHT) THEN
    REWRITE_TAC[LE_0; ARITH_RULE `0 < p <=> ~(p = 0)`;
                ASSUME `~(p = 0)`;
                ASSUME `!i. (tb:num->B) i IN ring_carrier l`] THEN
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[NUMSEG_LT; ASSUME `~(p = 0)`] THEN AP_TERM_TAC THEN
    EXPAND_TAC "tb" THEN
    REWRITE_TAC[BINOM_REFL; SUB_REFL; RING_OF_NUM_1; ring_pow] THEN
    MP_TAC(ISPECL [`l:B ring`; `ring_mul l L y:B`; `p:num`] RING_POW) THEN
    ANTS_TAC THENL [RING_CARRIER_TAC; ALL_TAC] THEN
    SIMP_TAC[RING_MUL_LID; RING_MUL_RID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!j. ring_pow k (lam:A) j IN ring_carrier k) /\
    (!j. ring_pow k (D:A) j IN ring_carrier k)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_POW]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(h:A->B) (c 0) = ring_neg l (h t) /\
    (!i. ~(i = 0)
         ==> (h:A->B) (c i) =
             ring_mul l (h s0)
              (ring_mul l (ring_of_num l (binom(p,i) DIV p))
                 (ring_mul l (ring_pow l L (i - 1)) (ring_pow l Dl (p - i)))))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [EXPAND_TAC "c" THEN REWRITE_TAC[] THEN HOM_TAC;
      GEN_TAC THEN DISCH_TAC THEN EXPAND_TAC "c" THEN ASM_REWRITE_TAC[] THEN
      MAP_EVERY EXPAND_TAC ["L"; "Dl"] THEN HOM_TAC];
    ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    concl th = `ring_mul l L y = ring_sub l a (Dl:B)`)) THEN
  SUBGOAL_THEN
   `ring_sum l {i | i < p}
      (\i. ring_mul l (ring_pow l L p)
             (ring_mul l ((h:A->B) (c i)) (ring_pow l y i))) =
    ring_sub l (ring_sum l {i | i < p} tb) ((h:A->B) u)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_sum l {i | i < p}
        (\i. ring_mul l (ring_pow l L p)
               (ring_mul l ((h:A->B) (c i)) (ring_pow l y i))) =
      ring_sum l {i | i < p}
        (\i. ring_sub l (tb i) (if i = 0 then (h:A->B) u else ring_0 l))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN
      REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
      EXPAND_TAC "tb" THEN REWRITE_TAC[] THEN
      ASM_CASES_TAC `i = 0` THENL
       [ASM_REWRITE_TAC[CONJUNCT1 binom; SUB_0; ring_pow; RING_OF_NUM_1] THEN
        ASM_SIMP_TAC[RING_MUL_LID; RING_MUL_RID; RING_POW; RING_NEG] THEN
        UNDISCH_TAC
         `ring_sub l ((h:A->B) u) (ring_pow l Dl p) =
          ring_mul l (ring_pow l L p) (h t)` THEN
        MP_TAC(ISPECL [`l:B ring`; `L:B`; `p:num`] RING_POW) THEN
        MP_TAC(ISPECL [`l:B ring`; `Dl:B`; `p:num`] RING_POW) THEN
        ASM_REWRITE_TAC[] THEN
        SPEC_TAC(`ring_pow l (L:B) p`,`P1:B`) THEN
        SPEC_TAC(`ring_pow l (Dl:B) p`,`DP:B`) THEN
        MAP_EVERY UNDISCH_TAC
         [`(h:A->B) t IN ring_carrier l`; `(h:A->B) u IN ring_carrier l`] THEN
        CONV_TAC RING_RULE;
        ALL_TAC] THEN
      FIRST_ASSUM(SUBST1_TAC o C MP (ASSUME `~(i = 0)`) o SPEC `i:num` o
        check (fun th ->
          can (term_match [] `!i. ~(i = 0) ==> (h:A->B) (c i) = X`)
              (concl th))) THEN
      SUBGOAL_THEN
       `ring_of_num l (binom(p,i)) =
        ring_mul l (ring_of_num l p) (ring_of_num l (binom(p,i) DIV p)):B`
      SUBST1_TAC THENL
       [REWRITE_TAC[GSYM RING_OF_NUM_MUL] THEN AP_TERM_TAC THEN
        MP_TAC(SPECL [`i:num`; `p:num`] DIVIDES_PRIME_BINOM) THEN
        ANTS_TAC THENL
         [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `~(i = 0)` THEN ARITH_TAC;
          SIMP_TAC[DIVIDES_DIV_MULT] THEN MESON_TAC[MULT_SYM]];
        ALL_TAC] THEN
      FIRST_X_ASSUM(SUBST1_TAC o check (fun th -> is_eq(concl th) &&
        lhs(concl th) = `ring_of_num l p:B`)) THEN
      SUBGOAL_THEN
       `ring_mul l (ring_pow l L p) (ring_pow l L (i - 1)) =
        ring_mul l (ring_pow l L (p - 1)) (ring_pow l (L:B) i)`
      MP_TAC THENL
       [ASM_SIMP_TAC[GSYM RING_POW_ADD] THEN AP_TERM_TAC THEN
        MAP_EVERY UNDISCH_TAC [`~(i = 0)`; `~(p = 0)`] THEN ARITH_TAC;
        ALL_TAC] THEN
      ASM_SIMP_TAC[RING_MUL_POW] THEN
      MAP_EVERY (fun t -> MP_TAC(ISPECL [`l:B ring`; `L:B`; t] RING_POW))
       [`p:num`; `p - 1:num`; `i:num`; `i - 1:num`] THEN
      MP_TAC(ISPECL [`l:B ring`; `Dl:B`; `p - i:num`] RING_POW) THEN
      MP_TAC(ISPECL [`l:B ring`; `y:B`; `i:num`] RING_POW) THEN
      MP_TAC(ISPECL [`l:B ring`; `binom(p,i) DIV p`] RING_OF_NUM) THEN
      ASM_REWRITE_TAC[] THEN
      SPEC_TAC(`ring_pow l (L:B) p`,`L1:B`) THEN
      SPEC_TAC(`ring_pow l (L:B) (p - 1)`,`L2:B`) THEN
      SPEC_TAC(`ring_pow l (L:B) i`,`L3:B`) THEN
      SPEC_TAC(`ring_pow l (L:B) (i - 1)`,`L4:B`) THEN
      SPEC_TAC(`ring_pow l (Dl:B) (p - i)`,`D1:B`) THEN
      SPEC_TAC(`ring_pow l (y:B) i`,`Y1:B`) THEN
      SPEC_TAC(`ring_of_num l (binom(p,i) DIV p):B`,`Q:B`) THEN
      UNDISCH_TAC `(h:A->B) s0 IN ring_carrier l` THEN
      CONV_TAC RING_RULE;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`l:B ring`; `tb:num->B`;
                   `\i. if i = 0 then (h:A->B) u else ring_0 l`;
                   `{i:num | i < p}`] RING_SUM_SUB) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[FINITE_NUMSEG_LT] THEN GEN_TAC THEN DISCH_TAC THEN
      ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[RING_0];
      ALL_TAC] THEN
    REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[RING_SUM_DELTA; IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[ARITH_RULE `0 < p <=> ~(p = 0)`];
    ALL_TAC] THEN
  SUBGOAL_THEN `integral_domain (l:B ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD; FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  ABBREV_TAC
   `S = ring_sum l {i | i < p}
          (\i. ring_mul l ((h:A->B) (c i)) (ring_pow l y i))` THEN
  SUBGOAL_THEN `(S:B) IN ring_carrier l` ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN REWRITE_TAC[RING_SUM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul l (ring_pow l L p) S =
    ring_sub l (ring_sum l {i | i < p} tb) ((h:A->B) u)`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
      is_comb(rhs(concl th)) &&
      can (term_match [] `ring_sub l (ring_sum l s (f:num->B)) x`)
          (rhs(concl th)))) THEN
    EXPAND_TAC "S" THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC RING_SUM_LMUL THEN
    REWRITE_TAC[FINITE_NUMSEG_LT] THEN
    CONJ_TAC THENL [RING_CARRIER_TAC; ALL_TAC] THEN
    GEN_TAC THEN DISCH_TAC THEN ASM_SIMP_TAC[RING_MUL; RING_POW];
    ALL_TAC] THEN
  MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
  MAP_EVERY EXISTS_TAC [`l:B ring`; `ring_pow l (L:B) p`] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    RING_CARRIER_TAC;
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_POW_EQ_0];
    RING_CARRIER_TAC;
    REWRITE_TAC[RING_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `L:B`; `y:B`; `p:num`] RING_MUL_POW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MAP_EVERY UNDISCH_TAC
   [`ring_pow l (ring_mul l L y) p =
     ring_mul l (ring_pow l L p) (ring_pow l (y:B) p)`;
    `ring_pow l (a:B) p =
     ring_add l (ring_sum l {i | i < p} tb) (ring_pow l (ring_mul l L y) p)`;
    `ring_pow l (a:B) p = (h:A->B) u`;
    `ring_mul l (ring_pow l L p) S =
     ring_sub l (ring_sum l {i | i < p} tb) ((h:A->B) u)`] THEN
  MAP_EVERY (fun t -> MP_TAC(ISPECL [`l:B ring`; t; `p:num`] RING_POW))
   [`L:B`; `y:B`; `a:B`; `ring_mul l L y:B`] THEN
  MP_TAC(ISPECL [`l:B ring`; `{i:num | i < p}`; `tb:num->B`] RING_SUM) THEN
  ASM_SIMP_TAC[RING_MUL] THEN
  SPEC_TAC(`ring_sum l {i | i < p} (tb:num->B)`,`ST:B`) THEN
  SPEC_TAC(`ring_pow l (ring_mul l L y) p:B`,`LY:B`) THEN
  SPEC_TAC(`ring_pow l (L:B) p`,`LP:B`) THEN
  SPEC_TAC(`ring_pow l (y:B) p`,`YP:B`) THEN
  SPEC_TAC(`ring_pow l (a:B) p`,`AP:B`) THEN
  UNDISCH_TAC `(S:B) IN ring_carrier l` THEN
  UNDISCH_TAC `(h:A->B) u IN ring_carrier l` THEN
  CONV_TAC RING_RULE);;

(* In l = k(a), a^p = u a unit congruent mod p to an integer, every Galois   *)
(* automorphism f <> I moves an integer off its class mod each prime Q of l  *)
(* above a prime P of k: f a = z^j a with 0 < j < p; if 1 - z is not in P    *)
(* take x = a (f a - a = -(1 - z^j) a); if 1 - z is in P take x = y = (a -   *)
(* d) / (1 - z), integral by KUMMER_SHIFTED_ROOT_INTEGRAL with u = d^p mod   *)
(* (1 - z)^p (CYCLOTOMIC_FIELD_UNIT_CONGRUENT_POW), and f y - y is a unit.   *)
let KUMMER_EXTENSION_GALOIS_WITNESS = prove
 (`!(k:A ring) (z:A) p u (l:B ring) h a.
        number_field k /\ z IN ring_carrier k /\ ring_order k z = p /\
        subfield_generated k {z} = k /\ prime p /\ ~(p = 2) /\
        ring_unit (ring_of_integers k) u /\
        (?n. ring_sub k u (ring_of_int k n) IN
             ideal_generated (ring_of_integers k) {ring_of_int k (&p)}) /\
        number_field l /\ field_extension(k,l) h /\
        a IN ring_carrier l /\ ring_pow l a p = h u /\
        subfield_generated l (a INSERT IMAGE h (ring_carrier k)) = l
        ==> !P Q f. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
                    prime_ideal (ring_of_integers l) Q /\ IMAGE h P SUBSET Q /\
                    f IN group_carrier(galois_group(k,l) h) /\ ~(f = I)
                    ==> ?x. x IN ring_carrier(ring_of_integers l) /\
                            ~(ring_sub l (f x) x IN Q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`P:A->bool`; `Q:B->bool`; `f:B->B`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 0) /\ 3 <= p` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN
    UNDISCH_TAC `~(p = 2)` THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `field(k:A ring) /\ field(l:B ring)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `!x:A. x IN ring_carrier k ==> (h:A->B) x IN ring_carrier l`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ring_homomorphism] o
      check (fun th -> concl th = `ring_homomorphism(k,l) (h:A->B)`)) THEN
    SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `z:A`; `p:num`] ROOTS_OF_UNITY_RING_ORDER) THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:A->B`; `f:B->B`; `k:A ring`; `l:B ring`; `a:B`; `p:num`]
    GALOIS_GROUP_KUMMER_ROOT_OF_UNITY) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC FUN_IN_IMAGE THEN
    ASM_SMT_TAC[RING_UNIT_IN_CARRIER; RING_OF_INTEGERS_SUBSET; SUBSET];
    DISCH_THEN(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN `?j. 0 < j /\ j < p /\ c = ring_pow k (z:A) j`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `{x | x IN ring_carrier k /\ ring_pow k x p = ring_1 k} =
      IMAGE (ring_pow k (z:A)) {j | j < p}` THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o SPEC `c:A`) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `j:num` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[ARITH_RULE `0 < j <=> ~(j = 0)`] THEN
    DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `~(f:B->B = I)` THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC GALOIS_GROUP_EQ_ON_GENERATORS THEN
    MAP_EVERY EXISTS_TAC
     [`h:A->B`; `k:A ring`; `l:B ring`; `{a:B}`] THEN
    ASM_REWRITE_TAC[GALOIS_GROUP_I; IN_SING] THEN CONJ_TAC THENL
     [SUBGOAL_THEN
       `IMAGE (h:A->B) (ring_carrier k) UNION {a} =
        a INSERT IMAGE h (ring_carrier k)`
      SUBST1_TAC THENL [SET_TAC[]; ASM_REWRITE_TAC[]];
      X_GEN_TAC `x:B` THEN DISCH_THEN SUBST1_TAC THEN
      ASM_REWRITE_TAC[ring_pow; I_THM] THEN
      REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_1
                   (ASSUME `ring_homomorphism(k,l) (h:A->B)`)] THEN
      ASM_SIMP_TAC[RING_MUL_LID]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_unit (ring_of_integers l) (a:B)` ASSUME_TAC THENL
   [MATCH_MP_TAC KUMMER_ROOT_RING_OF_INTEGERS_UNIT THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`; `u:A`; `p:num`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `z:A`; `p:num`; `j:num`]
    CYCLOTOMIC_FIELD_ONE_SUB_POW_LAMBDA_UNIT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN
    MAP_EVERY UNDISCH_TAC [`0 < (j:num)`; `(j:num) < p`] THEN ARITH_TAC;
    DISCH_THEN(X_CHOOSE_THEN `w:A` STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN `(z:A) IN ring_carrier(ring_of_integers k)` ASSUME_TAC THENL
   [MATCH_MP_TAC CYCLOTOMIC_ROOT_IN_RING_OF_INTEGERS THEN
    EXISTS_TAC `p:num` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x:A. x IN ring_carrier(ring_of_integers k)
                      ==> x IN ring_carrier k`
  ASSUME_TAC THENL
   [MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_SUBSET) THEN SET_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER o check (fun th ->
    concl th = `ring_unit (ring_of_integers k) (w:A)`)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER o check (fun th ->
    concl th = `ring_unit (ring_of_integers l) (a:B)`)) THEN
  ABBREV_TAC `lam = ring_sub k (ring_1 k) (z:A)` THEN
  SUBGOAL_THEN
   `(lam:A) IN ring_carrier(ring_of_integers k) /\
    (lam:A) IN ring_carrier k /\ (w:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "lam" THEN CONJ_TAC THENL
     [RING_OF_INTEGERS_CARRIER_TAC; ASM_SIMP_TAC[RING_SUB; RING_1]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub l ((f:B->B) a) a =
    ring_neg l (ring_mul l ((h:A->B) (ring_mul k lam w)) a)`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
      lhs(concl th) = `ring_sub k (ring_1 k) (ring_pow k (z:A) j)`)) THEN
    ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB
                  (ASSUME `ring_homomorphism(k,l) (h:A->B)`);
                 MATCH_MP RING_HOMOMORPHISM_1
                  (ASSUME `ring_homomorphism(k,l) (h:A->B)`);
                 RING_1; RING_POW] THEN
    SUBGOAL_THEN `(h:A->B) (ring_pow k z j) IN ring_carrier l` MP_TAC THENL
     [ASM_SIMP_TAC[RING_POW]; ALL_TAC] THEN
    UNDISCH_TAC `(a:B) IN ring_carrier l` THEN
    SPEC_TAC(`(h:A->B) (ring_pow k z j)`,`Z:B`) THEN CONV_TAC RING_RULE;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `P:A->bool`; `Q:B->bool`]
    NUMBER_FIELD_PRIME_IDEAL_ABOVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~((a:B) IN Q) /\ ~((w:A) IN P)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC RING_UNIT_NOT_IN_PRIME_IDEAL THENL
     [EXISTS_TAC `ring_of_integers l:B ring`;
      EXISTS_TAC `ring_of_integers k:A ring`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `(lam:A) IN P` THENL
   [ALL_TAC;
    EXISTS_TAC `a:B` THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_mul (ring_of_integers l) ((h:A->B) (ring_mul k lam w)) a IN Q`
    MP_TAC THENL
     [SUBGOAL_THEN
       `ring_mul (ring_of_integers l) ((h:A->B) (ring_mul k lam w)) a =
        ring_neg (ring_of_integers l)
         (ring_neg l (ring_mul l ((h:A->B) (ring_mul k lam w)) a))`
      SUBST1_TAC THENL
       [REWRITE_TAC[RING_OF_INTEGERS] THEN CONV_TAC SYM_CONV THEN
        MATCH_MP_TAC RING_NEG_NEG THEN
        MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[RING_MUL];
        MATCH_MP_TAC IN_RING_IDEAL_NEG THEN ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(h:A->B) (ring_mul k lam w) IN ring_carrier(ring_of_integers l)`
    ASSUME_TAC THENL
     [SUBGOAL_THEN
       `ring_mul (ring_of_integers k) lam w:A IN
        ring_carrier(ring_of_integers k)`
      MP_TAC THENL
       [MATCH_MP_TAC RING_MUL THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[RING_OF_INTEGERS]] THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
        RING_HOMOMORPHISM_RING_OF_INTEGERS) THEN
      ASM_REWRITE_TAC[ring_homomorphism] THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN MESON_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MUL_IN_PRIME_IDEAL] THEN DISCH_TAC THEN
    SUBGOAL_THEN `ring_mul (ring_of_integers k) lam w:A IN P` MP_TAC THENL
     [REWRITE_TAC[RING_OF_INTEGERS] THEN
      FIRST_X_ASSUM((fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) o
        check (fun th -> is_eq(concl th) && rhs(concl th) = `P:A->bool`)) THEN
      REWRITE_TAC[IN_ELIM_THM] THEN ASM_SIMP_TAC[RING_MUL];
      ASM_SIMP_TAC[RING_MUL_IN_PRIME_IDEAL]]] THEN
  MP_TAC(ISPECL [`k:A ring`; `z:A`; `p:num`; `u:A`]
    CYCLOTOMIC_FIELD_UNIT_CONGRUENT_POW) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [EXISTS_TAC `n:int` THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:int` MP_TAC) THEN
  REWRITE_TAC[ring_divides; RING_OF_INTEGERS] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:A` STRIP_ASSUME_TAC o CONJUNCT2 o CONJUNCT2) THEN
  SUBGOAL_THEN `~(lam:A = ring_0 k)` ASSUME_TAC THENL
   [EXPAND_TAC "lam" THEN ASM_SIMP_TAC[RING_SUB_EQ_0; RING_1] THEN
    DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
    UNDISCH_TAC `ring_order k (ring_1 k:A) = p` THEN
    REWRITE_TAC[RING_ORDER_1] THEN UNDISCH_TAC `3 <= p` THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~((h:A->B) lam = ring_0 l)` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT2 o GEN_REWRITE_RULE I [ring_monomorphism] o
      MATCH_MP FIELD_EXTENSION_IMP_MONOMORPHISM) THEN
    DISCH_THEN(MP_TAC o SPECL [`lam:A`; `ring_0 k:A`]) THEN
    ASM_REWRITE_TAC[RING_0; MATCH_MP RING_HOMOMORPHISM_0
      (ASSUME `ring_homomorphism(k,l) (h:A->B)`)];
    ALL_TAC] THEN
  SUBGOAL_THEN `(h:A->B) lam IN ring_carrier l /\
                (h:A->B) (ring_of_int k d) IN ring_carrier l /\
                (h:A->B) w IN ring_carrier l`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_OF_INT]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_inv l ((h:A->B) lam) IN ring_carrier l /\
    ring_mul l ((h:A->B) lam) (ring_inv l (h lam)) = ring_1 l`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV; RING_MUL_RINV; FIELD_UNIT]; ALL_TAC] THEN
  ABBREV_TAC
   `y = ring_mul l (ring_sub l a ((h:A->B) (ring_of_int k d)))
                   (ring_inv l (h lam))` THEN
  SUBGOAL_THEN
   `(y:B) IN ring_carrier l /\
    ring_mul l ((h:A->B) lam) y = ring_sub l a (h (ring_of_int k d))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "y" THEN CONJ_TAC THENL [RING_CARRIER_TAC; ALL_TAC] THEN
    MAP_EVERY UNDISCH_TAC
     [`ring_mul l ((h:A->B) lam) (ring_inv l (h lam)) = ring_1 l`;
      `ring_inv l ((h:A->B) lam) IN ring_carrier l`;
      `(h:A->B) lam IN ring_carrier l`;
      `(h:A->B) (ring_of_int k d) IN ring_carrier l`;
      `(a:B) IN ring_carrier l`] THEN
    SPEC_TAC(`ring_inv l ((h:A->B) lam)`,`IL:B`) THEN
    SPEC_TAC(`(h:A->B) lam`,`HL:B`) THEN
    SPEC_TAC(`(h:A->B) (ring_of_int k d)`,`Hd0:B`) THEN
    CONV_TAC RING_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN `(y:B) IN ring_carrier(ring_of_integers l)` ASSUME_TAC THENL
   [MATCH_MP_TAC KUMMER_SHIFTED_ROOT_INTEGRAL THEN
    MAP_EVERY EXISTS_TAC
     [`k:A ring`; `z:A`; `p:num`; `h:A->B`; `u:A`; `t:A`; `d:int`; `a:B`] THEN
    ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  EXISTS_TAC `y:B` THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [IN_GALOIS_GROUP] o check
    (fun th -> concl th =
       `(f:B->B) IN group_carrier(galois_group(k,l) (h:A->B))`)) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2 o CONJUNCT2) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_GROUP_RING_HOMOMORPHISM o check
    (fun th -> concl th =
       `(f:B->B) IN group_carrier(galois_group(k,l) (h:A->B))`)) THEN
  SUBGOAL_THEN
   `ring_mul l ((h:A->B) lam) ((f:B->B) y) =
    ring_sub l (f a) (h (ring_of_int k d))`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o AP_TERM `f:B->B` o check (fun th ->
      concl th = `ring_mul l ((h:A->B) lam) y =
                  ring_sub l a (h (ring_of_int k d))`)) THEN
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL
                  (ASSUME `ring_homomorphism(l,l) (f:B->B)`);
                 MATCH_MP RING_HOMOMORPHISM_SUB
                  (ASSUME `ring_homomorphism(l,l) (f:B->B)`);
                 RING_OF_INT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub l ((f:B->B) y) y = ring_neg l (ring_mul l ((h:A->B) w) a)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
    MAP_EVERY EXISTS_TAC [`l:B ring`; `(h:A->B) lam`] THEN
    SUBGOAL_THEN `(f:B->B) y IN ring_carrier l /\ (f:B->B) a IN ring_carrier l`
    STRIP_ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ring_homomorphism] o
        check (fun th -> concl th = `ring_homomorphism(l,l) (f:B->B)`)) THEN
      ASM SET_TAC[];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN];
      FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
      RING_CARRIER_TAC; RING_CARRIER_TAC;
      ALL_TAC] THEN
    MP_TAC(MATCH_MP RING_HOMOMORPHISM_MUL
      (ASSUME `ring_homomorphism(k,l) (h:A->B)`)) THEN
    DISCH_THEN(MP_TAC o SPECL [`lam:A`; `w:A`]) THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `(h:A->B) (ring_mul k lam w) IN ring_carrier l` MP_TAC THENL
     [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
    MAP_EVERY UNDISCH_TAC
     [`ring_sub l ((f:B->B) a) a =
       ring_neg l (ring_mul l ((h:A->B) (ring_mul k lam w)) a)`;
      `(h:A->B) (ring_mul k lam w) = ring_mul l (h lam) (h w)`;
      `ring_mul l ((h:A->B) lam) ((f:B->B) y) =
       ring_sub l (f a) (h (ring_of_int k d))`;
      `ring_mul l ((h:A->B) lam) y = ring_sub l a (h (ring_of_int k d))`] THEN
    MAP_EVERY UNDISCH_TAC
     [`(f:B->B) y IN ring_carrier l`; `(f:B->B) a IN ring_carrier l`;
      `(y:B) IN ring_carrier l`; `(a:B) IN ring_carrier l`;
      `(h:A->B) lam IN ring_carrier l`; `(h:A->B) w IN ring_carrier l`;
      `(h:A->B) (ring_of_int k d) IN ring_carrier l`] THEN
    SPEC_TAC(`(h:A->B) (ring_mul k lam w)`,`HLW:B`) THEN
    SPEC_TAC(`(h:A->B) (ring_of_int k d)`,`Hd0:B`) THEN
    SPEC_TAC(`(h:A->B) lam`,`HL:B`) THEN
    SPEC_TAC(`(h:A->B) w`,`HW:B`) THEN
    SPEC_TAC(`(f:B->B) y`,`FY:B`) THEN
    SPEC_TAC(`(f:B->B) a`,`FA:B`) THEN
    CONV_TAC RING_RULE;
    ALL_TAC] THEN
  MATCH_MP_TAC RING_UNIT_NOT_IN_PRIME_IDEAL THEN
  EXISTS_TAC `ring_of_integers l:B ring` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_unit (ring_of_integers l)
     (ring_neg (ring_of_integers l)
       (ring_mul (ring_of_integers l) ((h:A->B) w) a))`
  MP_TAC THENL
   [MATCH_MP_TAC RING_UNIT_NEG THEN MATCH_MP_TAC RING_UNIT_MUL THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `ring_of_integers k:A ring` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_RING_OF_INTEGERS THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[RING_OF_INTEGERS]]);;

(* ------------------------------------------------------------------------- *)
(* Kummer's lemma.                                                           *)
(* ------------------------------------------------------------------------- *)

(* Kummer's lemma for a regular odd prime p: a unit of Z[z] congruent mod p  *)
(* to an integer is a p-th power. Otherwise k(u^(1/p)) is Galois of degree p *)
(* (NUMBER_FIELD_KUMMER_EXTENSION) and unramified at every nonzero prime     *)
(* (NUMBER_FIELD_UNRAMIFIED_GALOIS_WITNESS and                               *)
(* KUMMER_EXTENSION_GALOIS_WITNESS), so p divides the class number           *)
(* (NUMBER_FIELD_UNRAMIFIED_PRIME_DEGREE_CLASS_NUMBER).                      *)
let CYCLOTOMIC_FIELD_KUMMER_LEMMA = prove
 (`!(k:A ring) (z:A) p.
        number_field k /\ z IN ring_carrier k /\ ring_order k z = p /\
        subfield_generated k {z} = k /\ prime p /\ ~(p = 2) /\
        coprime(p,class_number(ring_of_integers k))
        ==> !u. ring_unit (ring_of_integers k) u /\
                (?n. ring_sub k u (ring_of_int k n) IN
                     ideal_generated (ring_of_integers k) {ring_of_int k (&p)})
                ==> ?v. ring_unit (ring_of_integers k) v /\
                        u = ring_pow k v p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `u:A` THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN `(u:A) IN ring_carrier k` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
    MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_SUBSET) THEN SET_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `?v:A. v IN ring_carrier k /\ ring_pow k v p = u` THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `v:A` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `v:A` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC KUMMER_ROOT_RING_OF_INTEGERS_UNIT THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `I:A->A`; `u:A`; `p:num`] THEN
    ASM_REWRITE_TAC[RING_HOMOMORPHISM_I; I_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `z:A`; `p:num`; `u:A`]
    NUMBER_FIELD_KUMMER_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`l:(((1->num)->A)->bool)ring`; `h:A->((1->num)->A)->bool`;
    `a:((1->num)->A)->bool`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:(((1->num)->A)->bool)ring`;
                 `h:A->((1->num)->A)->bool`; `p:num`]
    NUMBER_FIELD_UNRAMIFIED_PRIME_DEGREE_CLASS_NUMBER) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
    MATCH_MP_TAC NUMBER_FIELD_UNRAMIFIED_GALOIS_WITNESS THEN
    ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC
     [`Q:(((1->num)->A)->bool)->bool`;
      `f:(((1->num)->A)->bool)->((1->num)->A)->bool`] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `z:A`; `p:num`; `u:A`;
                   `l:(((1->num)->A)->bool)ring`;
                   `h:A->((1->num)->A)->bool`; `a:((1->num)->A)->bool`]
      KUMMER_EXTENSION_GALOIS_WITNESS) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN EXISTS_TAC `n:int` THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN(MP_TAC o SPECL
       [`P:A->bool`; `Q:(((1->num)->A)->bool)->bool`;
        `f:(((1->num)->A)->bool)->((1->num)->A)->bool`]) THEN
      ASM_REWRITE_TAC[]];
    DISCH_TAC THEN
    MP_TAC(SPECL [`p:num`; `class_number(ring_of_integers k:A ring)`]
      (NUMBER_RULE `!d n. d divides n /\ coprime(d,n) ==> d = 1`)) THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[PRIME_1]]);;
