(* ========================================================================= *)
(* Hecke operators on sequences, for a general weight.                       *)
(*                                                                           *)
(* For w, c:num->complex and natural numbers n and m,                        *)
(*                                                                           *)
(*   general_hecke_coefficient w n c m =                                     *)
(*     sum over the common divisors d of n and m of                          *)
(*     w d * c((n DIV d) * (m DIV d)).                                       *)
(*                                                                           *)
(* With w d = d^(k-1) this is the action of the Hecke operator of index n    *)
(* and weight k on a sequence of coefficients c, and a weight of the form    *)
(* chi(d) d^(k-1) with a Dirichlet character chi gives the Hecke operators   *)
(* with character. The relations between these operators only use that the   *)
(* weight w is completely multiplicative, which is written out as            *)
(*                                                                           *)
(*   w 1 = Cx(&1) /\ (!a b. ~(a = 0) /\ ~(b = 0) ==> w(a * b) = w a * w b)   *)
(*                                                                           *)
(* (the value w 0 is not used when n is not 0). Below, H n c is the sequence *)
(* \m. general_hecke_coefficient w n c m.                                    *)
(*                                                                           *)
(* Main results:                                                             *)
(*   GENERAL_HECKE_COEFFICIENT_SYM: symmetry in n and m. _EQ, _EQ_NONZERO:   *)
(*     the value only depends on the w d and c((n DIV d) * (m DIV d)) for    *)
(*     the common divisors d of n and m; for n and m not 0, only on the      *)
(*     values of w and c away from 0. _WEIGHT_COPRIME: for n coprime to q    *)
(*     the weight may be replaced by 0 at the numbers not coprime to q.      *)
(*     _0, _ADD, _CMUL, _NEG, _SUB, _VSUM: linearity in c, for n not 0.      *)
(*     _TWIST: for completely multiplicative u and n, m not 0, the weight    *)
(*     u^2 w takes the sequence of the u i * c i to u n * u m * H n c m.     *)
(*   GENERAL_HECKE_COEFFICIENT_1, _AT_1, _AT_0, _PRIME, _PRIME_POWER: if     *)
(*     w 1 = 1 then H 1 c = c, the term of index 1 of H n c is c n, and for  *)
(*     a prime p the term of index m of H p c is c(p m), plus w p c(m / p)   *)
(*     if p divides m; for n not 0 the term of index 0 of H n c is c 0 times *)
(*     the sum of the w d over the divisors d of n; and H (p^j) c for a      *)
(*     prime p and a completely multiplicative w in terms of H (p^(j-1)) c.  *)
(*   Relations, for a completely multiplicative w:                           *)
(*     GENERAL_HECKE_COEFFICIENT_MUL_COPRIME: H m (H n c) = H (m n) c for    *)
(*       coprime m and n (here w need only be multiplicative);               *)
(*     GENERAL_HECKE_COEFFICIENT_PRIME_POWER_RECURSION: H p (H (p^r) c) =    *)
(*       H (p^(r+1)) c + w p H (p^(r-1)) c for a prime p and r >= 1;         *)
(*     GENERAL_HECKE_COEFFICIENT_COMMUTE: H m (H n c) = H n (H m c) for m    *)
(*       and n not 0;                                                        *)
(*     GENERAL_HECKE_COEFFICIENT_MUL: for m and n not 0, H m (H n c) is the  *)
(*       sum over the common divisors d of m and n of                        *)
(*       w d H ((m DIV d) * (n DIV d)) c.                                    *)
(*     VSUM_DIVISORS_COMPLETELY_MULTIPLICATIVE_MUL is the product formula at *)
(*     the index 0: the same formula for the sums of the w d over the        *)
(*     divisors d of a number.                                               *)
(*   Eigen-sequences. Let w 1 = 1 and c 1 = 1.                               *)
(*     GENERAL_HECKE_COEFFICIENT_EIGEN: if for every n not 0 there is e n    *)
(*       with H n c m = e n c m for all m not 0, then e n = c n, c is        *)
(*       multiplicative, and c(p^(r+2)) = c p c(p^(r+1)) - w p c(p^r) for    *)
(*       all primes p. GENERAL_HECKE_COEFFICIENT_EIGEN_COPRIME: the same     *)
(*       when this is only assumed for the n coprime to a number q: then     *)
(*       e n = c n for these n, c(a b) = c a c b for coprime a and b with a  *)
(*       coprime to q, and the recursion holds for the primes not dividing   *)
(*       q. GENERAL_HECKE_COEFFICIENT_EIGEN_PRIME_ZERO: at a prime p with    *)
(*       w p = 0, c(p m) = c p c m for all m not 0, and c(p^r) = (c p)^r.    *)
(*     GENERAL_HECKE_COEFFICIENT_EIGEN_PRIMES: for completely multiplicative *)
(*       w, an eigen-sequence of the H p for the primes p is one of all H n. *)
(*     GENERAL_HECKE_COEFFICIENT_MULTIPLICATIVE: conversely, for completely  *)
(*       multiplicative w, a multiplicative sequence c with the recursion at *)
(*       all primes satisfies H n c m = c n c m for n and m not 0, which is  *)
(*       the product formula GENERAL_HECKE_COEFFICIENT_MULTIPLICATIVE_MUL    *)
(*       for c n c m. Both have versions _COPRIME for the n coprime to q.    *)
(*   Dirichlet series.                                                       *)
(*     GENERAL_HECKE_COEFFICIENT_EIGEN_EULER_PRODUCT, _COPRIME: the Euler    *)
(*       products for eigen-sequences: where the Dirichlet series of c       *)
(*       converges absolutely, its sum is the limit of the products of the   *)
(*       local factors 1 / (1 - c p / p^s + w p / p^(2 s)) over the primes   *)
(*       p <= n (over the primes not dividing q, for the series over the n   *)
(*       coprime to q). The Euler product for a multiplicative sequence      *)
(*       with the recursion at the primes, for any weight w, is in           *)
(*       Multivariate/zeta.ml.                                               *)
(*                                                                           *)
(* The relations are proved from the definition: the common divisors of a    *)
(* prime power and a number give the recursion, a bijection between pairs of *)
(* divisors gives the case of coprime m and n, commutativity follows first   *)
(* for powers of one prime by the recursion and then by induction, and the   *)
(* product formula from commutativity and the symmetry in n and m. The       *)
(* converse for eigen-sequences uses these relations: H n c m for m not 0    *)
(* only involves the terms of c of index not 0, so a sequence with           *)
(* H p c m = c p c m for all primes p and all m not 0 has the same property  *)
(* for prime powers, by the recursion, and then for all n. The Euler product *)
(* is EULER_PRODUCT_HECKE_RECURRENCE of Multivariate/zeta.ml                 *)
(* (EULER_PRODUCT_MULTIPLICATIVE with the local factors summed by            *)
(* SERIES_HECKE_RECURRENCE).                                                 *)
(* ========================================================================= *)

needs "Multivariate/zeta.ml";;

prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* The definition; symmetry in n and m; the value only depends on the values *)
(* of w and c that occur in the sum, so that for n coprime to q the weight   *)
(* may be cut off at the numbers not coprime to q.                           *)
(* ------------------------------------------------------------------------- *)

let general_hecke_coefficient = new_definition
 `general_hecke_coefficient (w:num->complex) n (c:num->complex) m =
        vsum {d | d divides n /\ d divides m}
             (\d. w d * c((n DIV d) * (m DIV d)))`;;

let GENERAL_HECKE_COEFFICIENT_SYM = prove
 (`!w n c m.
        general_hecke_coefficient w n c m = general_hecke_coefficient w m c n`,
  REPEAT GEN_TAC THEN REWRITE_TAC[general_hecke_coefficient] THEN
  GEN_REWRITE_TAC (RAND_CONV o ONCE_DEPTH_CONV) [CONJ_SYM] THEN
  GEN_REWRITE_TAC (RAND_CONV o ONCE_DEPTH_CONV) [MULT_SYM] THEN
  REFL_TAC);;

let GENERAL_HECKE_COEFFICIENT_EQ = prove
 (`!w w' n c c' m.
        (!d. d divides n /\ d divides m
             ==> w d = w' d /\
                 c((n DIV d) * (m DIV d)) = c'((n DIV d) * (m DIV d)))
        ==> general_hecke_coefficient w n c m =
            general_hecke_coefficient w' n c' m`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[general_hecke_coefficient] THEN
  MATCH_MP_TAC VSUM_EQ THEN ASM_SIMP_TAC[IN_ELIM_THM]);;

let GENERAL_HECKE_COEFFICIENT_EQ_NONZERO = prove
 (`!w w' n c c' m.
        ~(n = 0) /\ ~(m = 0) /\
        (!d. ~(d = 0) ==> w d = w' d) /\
        (!i. ~(i = 0) ==> c i = c' i)
        ==> general_hecke_coefficient w n c m =
            general_hecke_coefficient w' n c' m`,
  let lemma = prove
   (`!n d. ~(n = 0) /\ d divides n ==> ~(d = 0) /\ ~(n DIV d = 0)`,
    REWRITE_TAC[DIVIDES_DIV_MULT] THEN MESON_TAC[MULT_CLAUSES]) in
  REPEAT STRIP_TAC THEN MATCH_MP_TAC GENERAL_HECKE_COEFFICIENT_EQ THEN
  X_GEN_TAC `d:num` THEN STRIP_TAC THEN
  CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  REWRITE_TAC[MULT_EQ_0] THEN ASM_MESON_TAC[lemma]);;

let GENERAL_HECKE_COEFFICIENT_WEIGHT_COPRIME = prove
 (`!w q n c m.
        coprime(n,q)
        ==> general_hecke_coefficient
              (\d. if coprime(d,q) then w d else Cx(&0)) n c m =
            general_hecke_coefficient w n c m`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC GENERAL_HECKE_COEFFICIENT_EQ THEN
  X_GEN_TAC `d:num` THEN STRIP_TAC THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN `coprime(d:num,q)` (fun th -> REWRITE_TAC[th]) THEN
  UNDISCH_TAC `coprime(n:num,q)` THEN UNDISCH_TAC `(d:num) divides n` THEN
  CONV_TAC NUMBER_RULE);;

(* ------------------------------------------------------------------------- *)
(* The operator of index 1 and the terms of index 1 and 0. The first two     *)
(* need w 1 = 1, the last one n not 0 (the common divisors of 0 and 0 are    *)
(* all numbers).                                                             *)
(* ------------------------------------------------------------------------- *)

let GENERAL_HECKE_COEFFICIENT_1 = prove
 (`!w c. w 1 = Cx(&1) ==> general_hecke_coefficient w 1 c = c`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; general_hecke_coefficient] THEN
  SUBGOAL_THEN `!m. {d | d divides 1 /\ d divides m} = {1}`
   (fun th -> REWRITE_TAC[th])
  THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING; DIVIDES_ONE] THEN
    MESON_TAC[DIVIDES_1];
    ASM_REWRITE_TAC[VSUM_SING; DIV_1; MULT_CLAUSES; COMPLEX_MUL_LID]]);;

let GENERAL_HECKE_COEFFICIENT_AT_1 = prove
 (`!w n c. w 1 = Cx(&1) ==> general_hecke_coefficient w n c 1 = c n`,
  ONCE_REWRITE_TAC[GENERAL_HECKE_COEFFICIENT_SYM] THEN
  SIMP_TAC[GENERAL_HECKE_COEFFICIENT_1]);;

let GENERAL_HECKE_COEFFICIENT_AT_0 = prove
 (`!w n c. ~(n = 0)
           ==> general_hecke_coefficient w n c 0 =
               vsum {d | d divides n} w * c 0`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[general_hecke_coefficient; DIVIDES_0; DIV_0; MULT_CLAUSES] THEN
  ASM_SIMP_TAC[VSUM_COMPLEX_RMUL; FINITE_DIVISORS] THEN
  REWRITE_TAC[ETA_AX]);;

(* ------------------------------------------------------------------------- *)
(* Linearity in the sequence c, for n not 0, and twists: multiplying the     *)
(* terms of c by a completely multiplicative u goes with the weight u^2 w.   *)
(* ------------------------------------------------------------------------- *)

let GENERAL_HECKE_COEFFICIENT_0 = prove
 (`!w n m. general_hecke_coefficient w n (\i. Cx(&0)) m = Cx(&0)`,
  REWRITE_TAC[general_hecke_coefficient; COMPLEX_MUL_RZERO] THEN
  REWRITE_TAC[GSYM COMPLEX_VEC_0; VSUM_0]);;

let GENERAL_HECKE_COEFFICIENT_ADD = prove
 (`!w n c1 c2 m.
        ~(n = 0)
        ==> general_hecke_coefficient w n (\i. c1 i + c2 i) m =
            general_hecke_coefficient w n c1 m +
            general_hecke_coefficient w n c2 m`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[general_hecke_coefficient] THEN
  ASM_SIMP_TAC[GSYM VSUM_ADD; FINITE_COMMON_DIVISORS_EQ] THEN
  REWRITE_TAC[COMPLEX_ADD_LDISTRIB]);;

let GENERAL_HECKE_COEFFICIENT_CMUL = prove
 (`!w n a c m.
        ~(n = 0)
        ==> general_hecke_coefficient w n (\i. a * c i) m =
            a * general_hecke_coefficient w n c m`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[general_hecke_coefficient] THEN
  ASM_SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; FINITE_COMMON_DIVISORS_EQ] THEN
  REWRITE_TAC[COMPLEX_MUL_AC]);;

let GENERAL_HECKE_COEFFICIENT_NEG = prove
 (`!w n c m.
        general_hecke_coefficient w n (\i. --(c i)) m =
        --(general_hecke_coefficient w n c m)`,
  REWRITE_TAC[general_hecke_coefficient; COMPLEX_MUL_RNEG; VSUM_NEG]);;

let GENERAL_HECKE_COEFFICIENT_SUB = prove
 (`!w n c1 c2 m.
        ~(n = 0)
        ==> general_hecke_coefficient w n (\i. c1 i - c2 i) m =
            general_hecke_coefficient w n c1 m -
            general_hecke_coefficient w n c2 m`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[general_hecke_coefficient] THEN
  ASM_SIMP_TAC[GSYM VSUM_SUB; FINITE_COMMON_DIVISORS_EQ] THEN
  REWRITE_TAC[COMPLEX_SUB_LDISTRIB]);;

let GENERAL_HECKE_COEFFICIENT_VSUM = prove
 (`!w n (c:A->num->complex) s m.
        ~(n = 0) /\ FINITE s
        ==> general_hecke_coefficient w n (\i. vsum s (\j. c j i)) m =
            vsum s (\j. general_hecke_coefficient w n (c j) m)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[general_hecke_coefficient] THEN
  ASM_SIMP_TAC[GSYM VSUM_COMPLEX_LMUL] THEN
  W(MP_TAC o PART_MATCH (lhs o rand) VSUM_SWAP o lhs o snd) THEN
  ASM_SIMP_TAC[FINITE_COMMON_DIVISORS_EQ]);;

let GENERAL_HECKE_COEFFICIENT_TWIST = prove
 (`!u w n c m.
        (!a b. ~(a = 0) /\ ~(b = 0) ==> u(a * b) = u a * u b) /\
        ~(n = 0) /\ ~(m = 0)
        ==> general_hecke_coefficient (\d. u d pow 2 * w d) n
              (\i. u i * c i) m =
            u n * u m * general_hecke_coefficient w n c m`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[general_hecke_coefficient] THEN
  ASM_SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; FINITE_COMMON_DIVISORS_EQ] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `d:num` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN REWRITE_TAC[] THEN
  UNDISCH_TAC `(d:num) divides n` THEN
  DISCH_THEN(X_CHOOSE_THEN `n1:num` SUBST_ALL_TAC o REWRITE_RULE[divides]) THEN
  UNDISCH_TAC `(d:num) divides m` THEN
  DISCH_THEN(X_CHOOSE_THEN `m1:num` SUBST_ALL_TAC o REWRITE_RULE[divides]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[MULT_EQ_0; DE_MORGAN_THM]) THEN
  REPEAT(FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC)) THEN
  ASM_SIMP_TAC[DIV_MULT; MULT_EQ_0] THEN CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* The operators of prime and of prime power index: the common divisors of   *)
(* p^j and m are 1 and, if p divides m, the numbers p b with b a common      *)
(* divisor of p^(j-1) and m / p.                                             *)
(* ------------------------------------------------------------------------- *)

let GENERAL_HECKE_COEFFICIENT_PRIME = prove
 (`!w p c m.
        w 1 = Cx(&1) /\ prime p
        ==> general_hecke_coefficient w p c m =
            c(p * m) +
            (if p divides m then w p * c(m DIV p) else Cx(&0))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[general_hecke_coefficient] THEN
  SUBGOAL_THEN `~(p = 0) /\ ~(p = 1)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0; PRIME_1]; ALL_TAC] THEN
  SUBGOAL_THEN
   `{d | d divides p /\ d divides m} = if p divides m then {1,p} else {1}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `d:num` THEN
    COND_CASES_TAC THEN REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN
    ASM_SMT_TAC[prime; DIVIDES_1; DIVIDES_REFL];
    ALL_TAC] THEN
  COND_CASES_TAC THEN
  SIMP_TAC[VSUM_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_SING;
           NOT_IN_EMPTY] THEN
  ASM_SIMP_TAC[DIV_1; DIV_REFL] THEN
  REWRITE_TAC[MULT_CLAUSES; COMPLEX_VEC_0; COMPLEX_ADD_RID;
              COMPLEX_MUL_LID]);;

let GENERAL_HECKE_COEFFICIENT_PRIME_POWER = prove
 (`!w p j c m.
        w 1 = Cx(&1) /\
        (!a b. ~(a = 0) /\ ~(b = 0) ==> w(a * b) = w a * w b) /\
        prime p /\ ~(j = 0)
        ==> general_hecke_coefficient w (p EXP j) c m =
            c(p EXP j * m) +
            (if p divides m
             then w p * general_hecke_coefficient w (p EXP (j - 1)) c (m DIV p)
             else Cx(&0))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
  MP_TAC(SPEC `j:num` num_CASES) THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST1_TAC
    (X_CHOOSE_THEN `i:num` SUBST1_TAC)) THEN
  REWRITE_TAC[NOT_SUC; SUC_SUB1] THEN
  SUBGOAL_THEN `~(p = 0) /\ 2 <= p` STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[general_hecke_coefficient] THEN COND_CASES_TAC THENL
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
      ASM_REWRITE_TAC[VSUM_SING; DIV_1; COMPLEX_MUL_LID;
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
  ASM_REWRITE_TAC[DIV_1; COMPLEX_MUL_LID] THEN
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
  REWRITE_TAC[COMPLEX_MUL_AC]);;

(* ------------------------------------------------------------------------- *)
(* The relations for a completely multiplicative weight w:                   *)
(* H p (H (p^r) c) = H (p^(r+1)) c + w p H (p^(r-1)) c for a prime p and     *)
(* r >= 1; H m (H n c) = H (m n) c for coprime m and n (by the bijection     *)
(* (a,b) |-> a b between pairs of divisors; only w(a b) = w a w b for        *)
(* coprime a and b is used); and H m (H n c) = H n (H m c) (first for powers *)
(* of one prime, by the recursion, then by induction on m, splitting off the *)
(* powers of a prime factor).                                                *)
(* ------------------------------------------------------------------------- *)

let GENERAL_HECKE_COEFFICIENT_PRIME_POWER_RECURSION = prove
 (`!w p r c m.
        w 1 = Cx(&1) /\
        (!a b. ~(a = 0) /\ ~(b = 0) ==> w(a * b) = w a * w b) /\
        prime p /\ 1 <= r
        ==> general_hecke_coefficient w p
              (general_hecke_coefficient w (p EXP r) c) m =
            general_hecke_coefficient w (p EXP (r + 1)) c m +
            w p * general_hecke_coefficient w (p EXP (r - 1)) c m`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  MP_TAC(SPECL
   [`w:num->complex`; `p:num`;
    `general_hecke_coefficient w (p EXP r) c`; `m:num`]
   GENERAL_HECKE_COEFFICIENT_PRIME) THEN
  MP_TAC(SPECL
   [`w:num->complex`; `p:num`; `r + 1`; `c:num->complex`; `m:num`]
    GENERAL_HECKE_COEFFICIENT_PRIME_POWER) THEN
  MP_TAC(SPECL
   [`w:num->complex`; `p:num`; `r:num`; `c:num->complex`; `p * m:num`]
    GENERAL_HECKE_COEFFICIENT_PRIME_POWER) THEN
  ASM_SIMP_TAC[ADD_SUB; ARITH_RULE `1 <= r ==> ~(r = 0)`; ADD_EQ_0; ARITH_EQ;
               DIVIDES_RMUL; DIVIDES_REFL; DIV_MULT] THEN
  REPEAT(DISCH_THEN SUBST1_TAC) THEN
  REWRITE_TAC[GSYM ADD1; EXP; MULT_AC] THEN
  COND_CASES_TAC THEN CONV_TAC COMPLEX_RING);;

let GENERAL_HECKE_COEFFICIENT_MUL_COPRIME = prove
 (`!w m n c.
        w 1 = Cx(&1) /\
        (!a b. ~(a = 0) /\ ~(b = 0) /\ coprime(a,b)
               ==> w(a * b) = w a * w b) /\
        coprime(m,n)
        ==> general_hecke_coefficient w m (general_hecke_coefficient w n c) =
            general_hecke_coefficient w (m * n) c`,
  let lemma0 = prove
   (`!x d q. ~(d = 0) /\ x = d * q ==> x DIV d = q`,
    SIMP_TAC[DIV_MULT]) in
  let lemma1 = prove
   (`!m n j a b.
          ~(m = 0) /\ ~(n = 0) /\ coprime(m,n) /\
          (a divides m /\ a divides j) /\
          (b divides n /\ b divides (m DIV a) * (j DIV a))
          ==> (a * b divides m * n /\ a * b divides j) /\
              gcd(a * b,m) = a /\ (a * b) DIV gcd(a * b,m) = b /\
              (~(a = 0) /\ ~(b = 0) /\ coprime(a,b)) /\
              (m * n) DIV (a * b) * j DIV (a * b) =
              n DIV b * ((m DIV a) * (j DIV a)) DIV b`,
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
    ASM_REWRITE_TAC[NUMBER_RULE
                     `!a b m1 n1:num. a * b divides (a * m1) * (b * n1)`;
                    NUMBER_RULE `!a b j2:num. a * b divides a * b * j2`] THEN
    CONJ_TAC THENL
     [UNDISCH_TAC `coprime(a * m1:num,b * n1)` THEN CONV_TAC NUMBER_RULE;
      REWRITE_TAC[MULT_AC]]) in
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
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  ASM_CASES_TAC `m = 0` THENL
   [ASM_REWRITE_TAC[COPRIME_0] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[GENERAL_HECKE_COEFFICIENT_1; MULT_CLAUSES];
    ALL_TAC] THEN
  ASM_CASES_TAC `n = 0` THENL
   [ASM_REWRITE_TAC[COPRIME_0] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[GENERAL_HECKE_COEFFICIENT_1; MULT_CLAUSES];
    ALL_TAC] THEN
  DISCH_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `j:num` THEN
  REWRITE_TAC[general_hecke_coefficient] THEN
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
    MAP_EVERY X_GEN_TAC [`a:num`; `b:num`] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`m:num`; `n:num`; `j:num`; `a:num`; `b:num`] lemma1) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[COMPLEX_MUL_ASSOC]]);;

let GENERAL_HECKE_COEFFICIENT_COMMUTE = prove
 (`!w m n c.
        w 1 = Cx(&1) /\
        (!a b. ~(a = 0) /\ ~(b = 0) ==> w(a * b) = w a * w b) /\
        ~(m = 0) /\ ~(n = 0)
        ==> general_hecke_coefficient w m (general_hecke_coefficient w n c) =
            general_hecke_coefficient w n (general_hecke_coefficient w m c)`,
  let lemma1 = prove
   (`!w. w 1 = Cx(&1) /\
         (!a b. ~(a = 0) /\ ~(b = 0) ==> w(a * b) = w a * w b)
         ==> !p r c.
                prime p
                ==> general_hecke_coefficient w (p EXP (r + 2)) c =
                    \j. general_hecke_coefficient w p
                          (general_hecke_coefficient w (p EXP (r + 1)) c) j -
                        w p * general_hecke_coefficient w (p EXP r) c j`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `j:num` THEN
    MP_TAC(SPECL
     [`w:num->complex`; `p:num`; `r + 1`; `c:num->complex`; `j:num`]
     GENERAL_HECKE_COEFFICIENT_PRIME_POWER_RECURSION) THEN
    ASM_REWRITE_TAC[ARITH_RULE `1 <= r + 1`; ADD_SUB;
                    ARITH_RULE `(r + 1) + 1 = r + 2`] THEN
    CONV_TAC COMPLEX_RING) in
  let lemma2 = prove
   (`!w n a x y j.
          ~(n = 0)
          ==> general_hecke_coefficient w n (\i. x i - a * y i) j =
              general_hecke_coefficient w n x j -
              a * general_hecke_coefficient w n y j`,
    SIMP_TAC[GENERAL_HECKE_COEFFICIENT_SUB; GENERAL_HECKE_COEFFICIENT_CMUL;
             ETA_AX]) in
  let lemma3 = prove
   (`!w. w 1 = Cx(&1) /\
         (!a b. ~(a = 0) /\ ~(b = 0) ==> w(a * b) = w a * w b)
         ==> !p. prime p
                 ==> !r c. general_hecke_coefficient w p
                             (general_hecke_coefficient w (p EXP r) c) =
                           general_hecke_coefficient w (p EXP r)
                             (general_hecke_coefficient w p c)`,
    GEN_TAC THEN DISCH_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP lemma1) THEN
    FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC) THEN
    GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
     [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!r. (!c. general_hecke_coefficient w p
                 (general_hecke_coefficient w (p EXP r) c) =
               general_hecke_coefficient w (p EXP r)
                 (general_hecke_coefficient w p c)) /\
          (!c. general_hecke_coefficient w p
                 (general_hecke_coefficient w (p EXP (r + 1)) c) =
               general_hecke_coefficient w (p EXP (r + 1))
                 (general_hecke_coefficient w p c))`
     (fun th -> REWRITE_TAC[th]) THEN
    INDUCT_TAC THENL
     [ASM_SIMP_TAC[EXP; ADD_CLAUSES; EXP_1; GENERAL_HECKE_COEFFICIENT_1];
      ALL_TAC] THEN
    FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC) THEN
    ASM_REWRITE_TAC[ADD1] THEN
    REWRITE_TAC[ARITH_RULE `(r + 1) + 1 = r + 2`] THEN
    ASM_SIMP_TAC[] THEN
    X_GEN_TAC `c:num->complex` THEN REWRITE_TAC[FUN_EQ_THM] THEN
    X_GEN_TAC `j:num` THEN
    ASM_SIMP_TAC[lemma2; ETA_AX]) in
  let lemma4 = prove
   (`!w. w 1 = Cx(&1) /\
         (!a b. ~(a = 0) /\ ~(b = 0) ==> w(a * b) = w a * w b)
         ==> !p a b c.
                prime p
                ==> general_hecke_coefficient w (p EXP a)
                      (general_hecke_coefficient w (p EXP b) c) =
                    general_hecke_coefficient w (p EXP b)
                      (general_hecke_coefficient w (p EXP a) c)`,
    GEN_TAC THEN DISCH_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP lemma1) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP lemma3) THEN
    FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC) THEN
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `~(p = 0) /\ ~(p EXP a = 0)` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[PRIME_0; EXP_EQ_0]; ALL_TAC] THEN
    SPEC_TAC(`c:num->complex`,`c:num->complex`) THEN
    SUBGOAL_THEN
     `!b. (!c. general_hecke_coefficient w (p EXP a)
                 (general_hecke_coefficient w (p EXP b) c) =
               general_hecke_coefficient w (p EXP b)
                 (general_hecke_coefficient w (p EXP a) c)) /\
          (!c. general_hecke_coefficient w (p EXP a)
                 (general_hecke_coefficient w (p EXP (b + 1)) c) =
               general_hecke_coefficient w (p EXP (b + 1))
                 (general_hecke_coefficient w (p EXP a) c))`
     (fun th -> REWRITE_TAC[th]) THEN
    INDUCT_TAC THENL
     [ASM_SIMP_TAC[EXP; ADD_CLAUSES; EXP_1; GENERAL_HECKE_COEFFICIENT_1];
      ALL_TAC] THEN
    FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC) THEN
    ASM_REWRITE_TAC[ADD1] THEN
    REWRITE_TAC[ARITH_RULE `(b + 1) + 1 = b + 2`] THEN
    ASM_SIMP_TAC[] THEN
    X_GEN_TAC `c:num->complex` THEN REWRITE_TAC[FUN_EQ_THM] THEN
    X_GEN_TAC `j:num` THEN
    ASM_SIMP_TAC[lemma2; ETA_AX]) in
  GEN_TAC THEN
  REWRITE_TAC[TAUT `a /\ b /\ c /\ d ==> e <=> a /\ b ==> c ==> d ==> e`] THEN
  REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP lemma4) THEN
  SUBGOAL_THEN
   `!m n c. coprime(m,n)
            ==> general_hecke_coefficient w m
                  (general_hecke_coefficient w n c) =
                general_hecke_coefficient w (m * n) c`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC GENERAL_HECKE_COEFFICIENT_MUL_COPRIME THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC o check (is_conj o concl)) THEN
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `m:num` THEN DISCH_TAC THEN DISCH_TAC THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  ASM_CASES_TAC `m = 1` THENL
   [ASM_SIMP_TAC[GENERAL_HECKE_COEFFICIENT_1]; ALL_TAC] THEN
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
  FIRST_X_ASSUM(MP_TAC o SPEC `m':num` o check (fun th ->
    is_forall(concl th) && free_in `(<):num->num->bool` (concl th))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `n':num`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `coprime(m',p EXP b) /\ coprime(p EXP a,n') /\
    coprime(p EXP a,m') /\ coprime(p EXP b,n') /\
    coprime(p EXP b,m') /\ coprime(n',p EXP a)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[COPRIME_LEXP; COPRIME_REXP] THEN
    ASM_SMT_TAC[COPRIME_SYM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!c. general_hecke_coefficient w (p EXP a * m') c =
         general_hecke_coefficient w (p EXP a)
           (general_hecke_coefficient w m' c)) /\
    (!c. general_hecke_coefficient w (p EXP b * n') c =
         general_hecke_coefficient w (p EXP b)
           (general_hecke_coefficient w n' c))`
   (fun th -> REWRITE_TAC[th])
  THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x. general_hecke_coefficient w m'
           (general_hecke_coefficient w (p EXP b) x) =
         general_hecke_coefficient w (p EXP b)
           (general_hecke_coefficient w m' x)) /\
    (!x. general_hecke_coefficient w (p EXP a)
           (general_hecke_coefficient w n' x) =
         general_hecke_coefficient w n'
           (general_hecke_coefficient w (p EXP a) x))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[] THEN REWRITE_TAC[MULT_AC];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`p:num`; `a:num`; `b:num`] o check
   (fun th -> free_in `prime` (concl th) && is_forall(concl th))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The product formula: H m (H n c) is the sum over the common divisors d of *)
(* m and n of w d H ((m DIV d) * (n DIV d)) c. At an index j > 0 both sides  *)
(* are the term of index 1 of H j (H m (H n c)), by commutativity and the    *)
(* symmetry in n and m. At the index 0 the formula is the product formula    *)
(* for the sums of the w d over the divisors d of a number, which is its     *)
(* case for the constant sequence 1 at the index m n. That formula says      *)
(* that these sums are an eigen-sequence of all H n, in the sense of the     *)
(* next section.                                                             *)
(* ------------------------------------------------------------------------- *)

let GENERAL_HECKE_COEFFICIENT_MUL = prove
 (`!w m n c j.
        w 1 = Cx(&1) /\
        (!a b. ~(a = 0) /\ ~(b = 0) ==> w(a * b) = w a * w b) /\
        ~(m = 0) /\ ~(n = 0)
        ==> general_hecke_coefficient w m (general_hecke_coefficient w n c) j =
            vsum {d | d divides m /\ d divides n}
                 (\d. w d *
                      general_hecke_coefficient w
                        ((m DIV d) * (n DIV d)) c j)`,
  let lemma1 = prove
   (`!w m n c j.
          w 1 = Cx(&1) /\
          (!a b. ~(a = 0) /\ ~(b = 0) ==> w(a * b) = w a * w b) /\
          ~(m = 0) /\ ~(n = 0) /\ ~(j = 0)
          ==> general_hecke_coefficient w m
                (general_hecke_coefficient w n c) j =
              vsum {d | d divides m /\ d divides n}
                   (\d. w d *
                        general_hecke_coefficient w
                          ((m DIV d) * (n DIV d)) c j)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`w:num->complex`; `j:num`;
      `general_hecke_coefficient w m (general_hecke_coefficient w n c)`]
     GENERAL_HECKE_COEFFICIENT_AT_1) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(SPECL [`w:num->complex`; `m:num`; `n:num`; `c:num->complex`]
      GENERAL_HECKE_COEFFICIENT_COMMUTE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(SPECL
     [`w:num->complex`; `j:num`; `n:num`;
      `general_hecke_coefficient w m c`]
      GENERAL_HECKE_COEFFICIENT_COMMUTE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(SPECL [`w:num->complex`; `j:num`; `m:num`; `c:num->complex`]
      GENERAL_HECKE_COEFFICIENT_COMMUTE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[GENERAL_HECKE_COEFFICIENT_AT_1] THEN
    GEN_REWRITE_TAC LAND_CONV [general_hecke_coefficient] THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `d:num` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN AP_TERM_TAC THEN
    MATCH_ACCEPT_TAC GENERAL_HECKE_COEFFICIENT_SYM) in
  let lemma2 = prove
   (`!w x y. x divides y
             ==> general_hecke_coefficient w x (\i. Cx(&1)) y =
                 vsum {d | d divides x} w`,
    REPEAT STRIP_TAC THEN
    REWRITE_TAC[general_hecke_coefficient; COMPLEX_MUL_RID; ETA_AX] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
    ASM_MESON_TAC[DIVIDES_TRANS]) in
  let lemma3 = prove
   (`!w m n.
          w 1 = Cx(&1) /\
          (!a b. ~(a = 0) /\ ~(b = 0) ==> w(a * b) = w a * w b) /\
          ~(m = 0) /\ ~(n = 0)
          ==> vsum {d | d divides m} w * vsum {d | d divides n} w =
              vsum {d | d divides m /\ d divides n}
                   (\d. w d * vsum {e | e divides (m DIV d) * (n DIV d)} w)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(SPECL
     [`w:num->complex`; `m:num`; `n:num`; `\i:num. Cx(&1)`; `m * n:num`]
     lemma1) THEN
    ASM_REWRITE_TAC[MULT_EQ_0] THEN
    MATCH_MP_TAC EQ_IMP THEN BINOP_TAC THENL
     [GEN_REWRITE_TAC LAND_CONV [general_hecke_coefficient] THEN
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
  ASM_SIMP_TAC[GENERAL_HECKE_COEFFICIENT_AT_0; COMPLEX_MUL_ASSOC; lemma3] THEN
  ASM_SIMP_TAC[GSYM VSUM_COMPLEX_RMUL; FINITE_COMMON_DIVISORS_EQ] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `d:num` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM COMPLEX_MUL_ASSOC] THEN AP_TERM_TAC THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC GENERAL_HECKE_COEFFICIENT_AT_0 THEN
  UNDISCH_TAC `(d:num) divides m` THEN
  DISCH_THEN(X_CHOOSE_THEN `q:num` SUBST_ALL_TAC o
    REWRITE_RULE[divides]) THEN
  UNDISCH_TAC `(d:num) divides n` THEN
  DISCH_THEN(X_CHOOSE_THEN `r:num` SUBST_ALL_TAC o
    REWRITE_RULE[divides]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[MULT_EQ_0; DE_MORGAN_THM]) THEN
  ASM_SIMP_TAC[DIV_MULT; MULT_EQ_0]);;

let VSUM_DIVISORS_COMPLETELY_MULTIPLICATIVE_MUL = prove
 (`!w m n.
        w 1 = Cx(&1) /\
        (!a b. ~(a = 0) /\ ~(b = 0) ==> w(a * b) = w a * w b) /\
        ~(m = 0) /\ ~(n = 0)
        ==> vsum {d | d divides m} w * vsum {d | d divides n} w =
            vsum {d | d divides m /\ d divides n}
                 (\d. w d * vsum {e | e divides (m DIV d) * (n DIV d)} w)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL
   [`w:num->complex`; `m:num`; `n:num`; `\j:num. Cx(&1)`; `0`]
   GENERAL_HECKE_COEFFICIENT_MUL) THEN
  ASM_SIMP_TAC[GENERAL_HECKE_COEFFICIENT_AT_0; COMPLEX_MUL_RID] THEN
  DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `d:num` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN REWRITE_TAC[] THEN
  AP_TERM_TAC THEN
  MP_TAC(ISPECL [`w:num->complex`; `m DIV d * n DIV d`; `\j:num. Cx(&1)`]
    GENERAL_HECKE_COEFFICIENT_AT_0) THEN
  REWRITE_TAC[COMPLEX_MUL_RID] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  UNDISCH_TAC `(d:num) divides m` THEN
  DISCH_THEN(X_CHOOSE_THEN `q:num` SUBST_ALL_TAC o REWRITE_RULE[divides]) THEN
  UNDISCH_TAC `(d:num) divides n` THEN
  DISCH_THEN(X_CHOOSE_THEN `r:num` SUBST_ALL_TAC o REWRITE_RULE[divides]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[MULT_EQ_0; DE_MORGAN_THM]) THEN
  ASM_SIMP_TAC[DIV_MULT; MULT_EQ_0]);;

(* ------------------------------------------------------------------------- *)
(* Eigen-sequences. If w 1 = 1, c 1 = 1 and, for all n not 0 and coprime to  *)
(* q, H n c m = e n c m for all m not 0, then e n = c n for these n,         *)
(* c(a b) = c a c b for coprime a and b with a coprime to q, and             *)
(* c(p^(r+2)) = c p c(p^(r+1)) - w p c(p^r) for the primes p not dividing q; *)
(* q = 1 is the case of an eigen-sequence of all H n. No multiplicativity of *)
(* w is needed here. At a prime p with w p = 0, an eigen-sequence of H p has *)
(* c(p m) = c p c m for all m not 0.                                         *)
(* ------------------------------------------------------------------------- *)

let GENERAL_HECKE_COEFFICIENT_EIGEN_COPRIME = prove
 (`!w q c e.
        w 1 = Cx(&1) /\ c 1 = Cx(&1) /\
        (!n m. ~(n = 0) /\ coprime(n,q) /\ ~(m = 0)
               ==> general_hecke_coefficient w n c m = e n * c m)
        ==> (!n. ~(n = 0) /\ coprime(n,q) ==> e n = c n) /\
            (!a b. coprime(a,b) /\ coprime(a,q) ==> c(a * b) = c a * c b) /\
            (!p r. prime p /\ coprime(p,q)
                   ==> c(p EXP (r + 2)) =
                       c p * c(p EXP (r + 1)) - w p * c(p EXP r))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!n. ~(n = 0) /\ coprime(n,q) ==> (e:num->complex) n = c n`
  ASSUME_TAC THENL
   [X_GEN_TAC `n:num` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`n:num`; `1`]) THEN
    ASM_SIMP_TAC[GENERAL_HECKE_COEFFICIENT_AT_1; ARITH_EQ;
                 COMPLEX_MUL_RID] THEN
    DISCH_THEN(ACCEPT_TAC o SYM);
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`a:num`; `b:num`] THEN
    ASM_CASES_TAC `a = 0` THENL
     [ASM_REWRITE_TAC[COPRIME_0] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[MULT_CLAUSES; COMPLEX_MUL_RID];
      ALL_TAC] THEN
    ASM_CASES_TAC `b = 0` THENL
     [ASM_REWRITE_TAC[COPRIME_0] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[MULT_CLAUSES; COMPLEX_MUL_LID];
      ALL_TAC] THEN
    STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`a:num`; `b:num`]) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[general_hecke_coefficient] THEN
    SUBGOAL_THEN `{d | d divides a /\ d divides b} = {1}` SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING] THEN
      UNDISCH_TAC `coprime(a,b)` THEN REWRITE_TAC[coprime] THEN
      MESON_TAC[DIVIDES_1];
      ASM_REWRITE_TAC[VSUM_SING; DIV_1; COMPLEX_MUL_LID]];
    MAP_EVERY X_GEN_TAC [`p:num`; `r:num`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
     [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`p:num`; `p EXP (r + 1)`]) THEN
    ASM_SIMP_TAC[GENERAL_HECKE_COEFFICIENT_PRIME; EXP_EQ_0] THEN
    REWRITE_TAC[ARITH_RULE `r + 2 = SUC(SUC r)`; GSYM ADD1; EXP] THEN
    ASM_SIMP_TAC[DIV_MULT; DIVIDES_RMUL; DIVIDES_REFL] THEN
    CONV_TAC COMPLEX_RING]);;

let GENERAL_HECKE_COEFFICIENT_EIGEN = prove
 (`!w c e.
        w 1 = Cx(&1) /\ c 1 = Cx(&1) /\
        (!n m. ~(n = 0) /\ ~(m = 0)
               ==> general_hecke_coefficient w n c m = e n * c m)
        ==> (!n. ~(n = 0) ==> e n = c n) /\
            (!a b. coprime(a,b) ==> c(a * b) = c a * c b) /\
            (!p r. prime p
                   ==> c(p EXP (r + 2)) =
                       c p * c(p EXP (r + 1)) - w p * c(p EXP r))`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPECL [`w:num->complex`; `1`; `c:num->complex`; `e:num->complex`]
    GENERAL_HECKE_COEFFICIENT_EIGEN_COPRIME) THEN
  REWRITE_TAC[COPRIME_1]);;

let GENERAL_HECKE_COEFFICIENT_EIGEN_PRIME_ZERO = prove
 (`!w c e p.
        w 1 = Cx(&1) /\ c 1 = Cx(&1) /\ prime p /\ w p = Cx(&0) /\
        (!m. ~(m = 0) ==> general_hecke_coefficient w p c m = e * c m)
        ==> (!m. ~(m = 0) ==> c(p * m) = c p * c m) /\
            (!r. c(p EXP r) = c p pow r)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  SUBGOAL_THEN `!m. ~(m = 0) ==> (c:num->complex)(p * m) = e * c m`
  ASSUME_TAC THENL
   [X_GEN_TAC `m:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `m:num`) THEN
    ASM_SIMP_TAC[GENERAL_HECKE_COEFFICIENT_PRIME] THEN
    REWRITE_TAC[COMPLEX_MUL_LZERO; COND_ID; COMPLEX_ADD_RID];
    ALL_TAC] THEN
  SUBGOAL_THEN `e = (c:num->complex) p` SUBST_ALL_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `1` o check (fun th ->
      free_in `(*):num->num->num` (concl th))) THEN
    ASM_REWRITE_TAC[ARITH_EQ; MULT_CLAUSES; COMPLEX_MUL_RID] THEN
    DISCH_THEN(ACCEPT_TAC o SYM);
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN INDUCT_TAC THEN
  ASM_SIMP_TAC[EXP; complex_pow; EXP_EQ_0]);;

(* ------------------------------------------------------------------------- *)
(* Conversely, for a completely multiplicative w: an eigen-sequence of the   *)
(* H p for the primes p not dividing q, with c 1 = 1, is an eigen-sequence   *)
(* of H n with the eigenvalue c n for every n not 0 and coprime to q (for    *)
(* prime powers by the recursion, then by induction on n, splitting off the  *)
(* powers of a prime factor; H n c m for n and m not 0 only depends on the   *)
(* terms of c of index not 0). Hence a sequence c with c 1 = 1 that is       *)
(* multiplicative and satisfies the recursion at the primes is one, and      *)
(* c n c m is the sum over the common divisors d of n and m of               *)
(* w d c((n DIV d) * (m DIV d)).                                             *)
(* ------------------------------------------------------------------------- *)

let GENERAL_HECKE_COEFFICIENT_EIGEN_PRIMES_COPRIME = prove
 (`!w q c e.
        w 1 = Cx(&1) /\
        (!a b. ~(a = 0) /\ ~(b = 0) ==> w(a * b) = w a * w b) /\
        c 1 = Cx(&1) /\
        (!p m. prime p /\ coprime(p,q) /\ ~(m = 0)
               ==> general_hecke_coefficient w p c m = e p * c m)
        ==> !n m. ~(n = 0) /\ coprime(n,q) /\ ~(m = 0)
                  ==> general_hecke_coefficient w n c m = c n * c m`,
  let lemma = prove
   (`!w n c a x m.
          ~(n = 0) /\ ~(m = 0) /\ (!i. ~(i = 0) ==> x i = a * c i)
          ==> general_hecke_coefficient w n x m =
              a * general_hecke_coefficient w n c m`,
    REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[GSYM GENERAL_HECKE_COEFFICIENT_CMUL] THEN
    MATCH_MP_TAC GENERAL_HECKE_COEFFICIENT_EQ_NONZERO THEN
    ASM_SIMP_TAC[]) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
  DISCH_THEN(fun th ->
    SUBGOAL_THEN
     `!p m. prime p /\ coprime(p,q) /\ ~(m = 0)
            ==> general_hecke_coefficient w p c m = c p * c m`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(SPECL [`p:num`; `m:num`] th) THEN
      MP_TAC(SPECL [`p:num`; `1`] th) THEN
      ASM_SIMP_TAC[GENERAL_HECKE_COEFFICIENT_AT_1; ARITH_EQ;
                   COMPLEX_MUL_RID];
      ALL_TAC]) THEN
  SUBGOAL_THEN
   `!p. prime p /\ coprime(p,q)
        ==> !r m. ~(m = 0)
                  ==> general_hecke_coefficient w (p EXP r) c m =
                      c(p EXP r) * c m`
  ASSUME_TAC THENL
   [GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
     [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!r. (!m. ~(m = 0)
               ==> general_hecke_coefficient w (p EXP r) c m =
                   c(p EXP r) * c m) /\
          (!m. ~(m = 0)
               ==> general_hecke_coefficient w (p EXP (r + 1)) c m =
                   c(p EXP (r + 1)) * c m)`
     (fun th -> SIMP_TAC[th]) THEN
    INDUCT_TAC THENL
     [ASM_SIMP_TAC[EXP; ADD_CLAUSES; EXP_1; GENERAL_HECKE_COEFFICIENT_1;
                   COMPLEX_MUL_LID];
      ALL_TAC] THEN
    FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC) THEN
    ASM_REWRITE_TAC[ADD1] THEN
    REWRITE_TAC[ARITH_RULE `(r + 1) + 1 = r + 2`] THEN
    SUBGOAL_THEN
     `!m. ~(m = 0)
          ==> general_hecke_coefficient w (p EXP (r + 2)) c m =
              (c p * c(p EXP (r + 1)) - w p * c(p EXP r)) * c m`
     (fun th ->
        MP_TAC(SPEC `1` th) THEN
        ASM_SIMP_TAC[GENERAL_HECKE_COEFFICIENT_AT_1; ARITH_EQ;
                     COMPLEX_MUL_RID] THEN
        DISCH_THEN SUBST1_TAC THEN ACCEPT_TAC th) THEN
    X_GEN_TAC `m:num` THEN DISCH_TAC THEN
    MP_TAC(SPECL
     [`w:num->complex`; `p:num`; `r + 1`; `c:num->complex`; `m:num`]
     GENERAL_HECKE_COEFFICIENT_PRIME_POWER_RECURSION) THEN
    ASM_REWRITE_TAC[ARITH_RULE `1 <= r + 1`; ADD_SUB;
                    ARITH_RULE `(r + 1) + 1 = r + 2`] THEN
    MP_TAC(SPECL
     [`w:num->complex`; `p:num`; `c:num->complex`;
      `(c:num->complex)(p EXP (r + 1))`;
      `general_hecke_coefficient w (p EXP (r + 1)) c`; `m:num`] lemma) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  REWRITE_TAC[TAUT `a /\ b /\ c ==> d <=> a /\ b ==> c ==> d`] THEN
  REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN STRIP_TAC THEN
  ASM_CASES_TAC `n = 1` THENL
   [ASM_SIMP_TAC[GENERAL_HECKE_COEFFICIENT_1; COMPLEX_MUL_LID]; ALL_TAC] THEN
  FIRST_ASSUM(X_CHOOSE_THEN `p:num` STRIP_ASSUME_TAC o
    MATCH_MP PRIME_FACTOR) THEN
  MP_TAC(SPECL [`n:num`; `p:num`] INDEX_DECOMPOSITION_PRIME) THEN
  ASM_REWRITE_TAC[] THEN ABBREV_TAC `a = index p n` THEN
  DISCH_THEN(X_CHOOSE_THEN `n':num`
    (CONJUNCTS_THEN2 (SUBST_ALL_TAC o SYM) ASSUME_TAC)) THEN
  SUBGOAL_THEN `~(p = 0) /\ ~(p EXP a = 0) /\ 1 < p`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[EXP_EQ_0] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(n' = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[MULT_CLAUSES]; ALL_TAC] THEN
  SUBGOAL_THEN `~(a = 0)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `p divides p EXP a * n'` THEN
    ASM_REWRITE_TAC[EXP; MULT_CLAUSES] THEN
    ASM_MESON_TAC[PRIME_COPRIME_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `n' < p EXP a * n'` ASSUME_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [ARITH_RULE `n' = 1 * n'`] THEN
    ASM_REWRITE_TAC[LT_MULT_RCANCEL] THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM(SPEC `a:num` EXP_ONE)] THEN
    ASM_REWRITE_TAC[EXP_MONO_LT];
    ALL_TAC] THEN
  SUBGOAL_THEN `coprime(p EXP a,n') /\ coprime(p,q) /\ coprime(n',q)`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[COPRIME_LEXP] THEN
    UNDISCH_TAC `coprime(p EXP a * n',q)` THEN
    UNDISCH_TAC `p divides p EXP a * n'` THEN
    CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m. ~(m = 0)
        ==> general_hecke_coefficient w (p EXP a * n') c m =
            (c n' * c(p EXP a)) * c m`
   (fun th ->
      MP_TAC(SPEC `1` th) THEN
      ASM_SIMP_TAC[GENERAL_HECKE_COEFFICIENT_AT_1; ARITH_EQ;
                   COMPLEX_MUL_RID] THEN
      DISCH_THEN SUBST1_TAC THEN ACCEPT_TAC th) THEN
  X_GEN_TAC `m:num` THEN DISCH_TAC THEN
  MP_TAC(SPECL
   [`w:num->complex`; `p EXP a`; `n':num`; `c:num->complex`]
   GENERAL_HECKE_COEFFICIENT_MUL_COPRIME) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(SPECL
   [`w:num->complex`; `p EXP a`; `c:num->complex`; `(c:num->complex) n'`;
    `general_hecke_coefficient w n' c`; `m:num`] lemma) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[COMPLEX_MUL_ASSOC]);;

let GENERAL_HECKE_COEFFICIENT_EIGEN_PRIMES = prove
 (`!w c e.
        w 1 = Cx(&1) /\
        (!a b. ~(a = 0) /\ ~(b = 0) ==> w(a * b) = w a * w b) /\
        c 1 = Cx(&1) /\
        (!p m. prime p /\ ~(m = 0)
               ==> general_hecke_coefficient w p c m = e p * c m)
        ==> !n m. ~(n = 0) /\ ~(m = 0)
                  ==> general_hecke_coefficient w n c m = c n * c m`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPECL [`w:num->complex`; `1`; `c:num->complex`; `e:num->complex`]
    GENERAL_HECKE_COEFFICIENT_EIGEN_PRIMES_COPRIME) THEN
  REWRITE_TAC[COPRIME_1]);;

let GENERAL_HECKE_COEFFICIENT_MULTIPLICATIVE_COPRIME = prove
 (`!w q c.
        w 1 = Cx(&1) /\
        (!a b. ~(a = 0) /\ ~(b = 0) ==> w(a * b) = w a * w b) /\
        c 1 = Cx(&1) /\
        (!a b. coprime(a,b) /\ coprime(a,q) ==> c(a * b) = c a * c b) /\
        (!p r. prime p /\ coprime(p,q)
               ==> c(p EXP (r + 2)) =
                   c p * c(p EXP (r + 1)) - w p * c(p EXP r))
        ==> !n m. ~(n = 0) /\ coprime(n,q) /\ ~(m = 0)
                  ==> general_hecke_coefficient w n c m = c n * c m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC GENERAL_HECKE_COEFFICIENT_EIGEN_PRIMES_COPRIME THEN
  EXISTS_TAC `c:num->complex` THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`p:num`; `m:num`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  ASM_SIMP_TAC[GENERAL_HECKE_COEFFICIENT_PRIME] THEN
  COND_CASES_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[COMPLEX_ADD_RID] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[PRIME_COPRIME_EQ]] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `m1:num` SUBST_ALL_TAC o
    REWRITE_RULE[divides]) THEN
  MP_TAC(SPECL [`m1:num`; `p:num`] INDEX_DECOMPOSITION_PRIME) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `~(m1 = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[MULT_CLAUSES]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`index p m1`,`k:num`) THEN X_GEN_TAC `k:num` THEN
  DISCH_THEN(X_CHOOSE_THEN `m':num`
   (CONJUNCTS_THEN2 (SUBST_ALL_TAC o SYM) ASSUME_TAC)) THEN
  ASM_SIMP_TAC[DIV_MULT] THEN
  SUBGOAL_THEN
   `!j. (c:num->complex)(p EXP j * m') = c(p EXP j) * c m'`
  ASSUME_TAC THENL
   [GEN_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[COPRIME_LEXP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `p * p * p EXP k * m' = p EXP (k + 2) * m' /\
    p * p EXP k * m' = p EXP (k + 1) * m'`
   (CONJUNCTS_THEN SUBST1_TAC)
  THENL [REWRITE_TAC[EXP_ADD; EXP_2; EXP_1; MULT_AC]; ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN CONV_TAC COMPLEX_RING);;

let GENERAL_HECKE_COEFFICIENT_MULTIPLICATIVE = prove
 (`!w c.
        w 1 = Cx(&1) /\
        (!a b. ~(a = 0) /\ ~(b = 0) ==> w(a * b) = w a * w b) /\
        c 1 = Cx(&1) /\
        (!a b. coprime(a,b) ==> c(a * b) = c a * c b) /\
        (!p r. prime p
               ==> c(p EXP (r + 2)) =
                   c p * c(p EXP (r + 1)) - w p * c(p EXP r))
        ==> !n m. ~(n = 0) /\ ~(m = 0)
                  ==> general_hecke_coefficient w n c m = c n * c m`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPECL [`w:num->complex`; `1`; `c:num->complex`]
    GENERAL_HECKE_COEFFICIENT_MULTIPLICATIVE_COPRIME) THEN
  REWRITE_TAC[COPRIME_1]);;

let GENERAL_HECKE_COEFFICIENT_MULTIPLICATIVE_MUL = prove
 (`!w c.
        w 1 = Cx(&1) /\
        (!a b. ~(a = 0) /\ ~(b = 0) ==> w(a * b) = w a * w b) /\
        c 1 = Cx(&1) /\
        (!a b. coprime(a,b) ==> c(a * b) = c a * c b) /\
        (!p r. prime p
               ==> c(p EXP (r + 2)) =
                   c p * c(p EXP (r + 1)) - w p * c(p EXP r))
        ==> !n m. ~(n = 0) /\ ~(m = 0)
                  ==> c n * c m =
                      vsum {d | d divides n /\ d divides m}
                           (\d. w d * c((n DIV d) * (m DIV d)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP GENERAL_HECKE_COEFFICIENT_MULTIPLICATIVE) THEN
  REWRITE_TAC[general_hecke_coefficient] THEN
  MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `n:num` THEN
  MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `m:num` THEN
  MATCH_MP_TAC MONO_IMP THEN REWRITE_TAC[] THEN
  DISCH_THEN(ACCEPT_TAC o SYM));;

(* ------------------------------------------------------------------------- *)
(* Dirichlet series. For a sequence c with c 1 = 1 and the recursion         *)
(* c(p^(r+2)) = c p c(p^(r+1)) - w p c(p^r), the series of the               *)
(* c(p^r) / p^(r s) has the sum 1 / (1 - c p / p^s + w p / p^(2 s)), if it   *)
(* converges; so the Dirichlet series of a multiplicative sequence with the  *)
(* recursion at all primes is the limit of the products of these factors     *)
(* over the primes p <= n, where it converges absolutely. For a sequence     *)
(* that is multiplicative and has the recursion away from q the same holds   *)
(* for the series over the numbers coprime to q and the primes not dividing  *)
(* q.                                                                        *)
(* ------------------------------------------------------------------------- *)

let GENERAL_HECKE_COEFFICIENT_EIGEN_EULER_PRODUCT = prove
 (`!w c e s.
        w 1 = Cx(&1) /\ c 1 = Cx(&1) /\
        (!n m. ~(n = 0) /\ ~(m = 0)
               ==> general_hecke_coefficient w n c m = e n * c m) /\
        real_summable (from 1) (\n. norm(c n / Cx(&n) cpow s))
        ==> ((\n. cproduct {p | prime p /\ p <= n}
                    (\p. inv(Cx(&1) - c p / Cx(&p) cpow s +
                             w p / Cx(&p) cpow (Cx(&2) * s))))
             --> infsum (from 1) (\n. c n / Cx(&n) cpow s)) sequentially`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC EULER_PRODUCT_HECKE_RECURRENCE THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`w:num->complex`; `c:num->complex`; `e:num->complex`]
    GENERAL_HECKE_COEFFICIENT_EIGEN) THEN
  ASM_SIMP_TAC[]);;

let GENERAL_HECKE_COEFFICIENT_EIGEN_EULER_PRODUCT_COPRIME = prove
 (`!w q c e s.
        w 1 = Cx(&1) /\ c 1 = Cx(&1) /\
        (!n m. ~(n = 0) /\ coprime(n,q) /\ ~(m = 0)
               ==> general_hecke_coefficient w n c m = e n * c m) /\
        real_summable (from 1) (\n. norm(c n / Cx(&n) cpow s))
        ==> ((\n. cproduct {p | prime p /\ p <= n /\ coprime(p,q)}
                    (\p. inv(Cx(&1) - c p / Cx(&p) cpow s +
                             w p / Cx(&p) cpow (Cx(&2) * s))))
             --> infsum (from 1)
                   (\n. if coprime(n,q) then c n / Cx(&n) cpow s
                        else Cx(&0))) sequentially`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC EULER_PRODUCT_HECKE_RECURRENCE_COPRIME THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL
   [`w:num->complex`; `q:num`; `c:num->complex`; `e:num->complex`]
   GENERAL_HECKE_COEFFICIENT_EIGEN_COPRIME) THEN
  ASM_SIMP_TAC[]);;
