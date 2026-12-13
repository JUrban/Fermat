(* ========================================================================= *)
(* The algebra of Hecke operators: multiplicativity, the prime power         *)
(* recursion and commutativity.                                              *)
(*                                                                           *)
(* On coefficient sequences T_n acts by heckecoeff,                          *)
(*   (T_n c)(N) = sum_{a | (n,N)} a^(k-1) c(nN/a^2),                         *)
(* and the identities are proved there first:                                *)
(*   - T_m T_n = T_mn for coprime m, n (HECKECOEFF_MUL_COPRIME), by the      *)
(*     bijection (a,b) |-> ab between pairs of divisors;                     *)
(*   - T_p T_{p^r} = T_{p^(r+1)} + p^(k-1) T_{p^(r-1)}                       *)
(*     (HECKECOEFF_PRIME_POWER_OP), by splitting off the divisor 1           *)
(*     (HECKECOEFF_PRIME_SPLIT);                                             *)
(*   - the recursion makes powers of one prime commute                       *)
(*     (HECKECOEFF_COMMUTE_PRIME_POWERS), and induction on the number of     *)
(*     prime factors gives T_m T_n = T_n T_m for all m, n >= 1               *)
(*     (HECKECOEFF_COMMUTE).                                                 *)
(*                                                                           *)
(* Since T_n f has the q-expansion with coefficients T_n c                   *)
(* (HECKE_QEXPANSION_SERIES), the same identities hold for the operators on  *)
(* any function with a q-expansion, in particular on M_k(Gamma0(N))          *)
(* (HECKE_COMMUTE, HECKE_MUL_COPRIME, HECKE_PRIME_POWER and the _GAMMA0      *)
(* corollaries). Also U_p commutes with T_n for (n,p) = 1                    *)
(* (HECKE_UOP_COMMUTE), and U_p U_q = U_pq (UOP_UOP).                        *)
(* ========================================================================= *)
(* Pruned for this repository: 27 of the 28 theorems of this file are kept.  *)

needs "FLT/mf_ramanujan.ml";;
needs "FLT/mf_level.ml";;
let mf_heckealg_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* The Hecke action on coefficient sequences: basic facts and the prime     *)
(* power recursion.                                                          *)
(* ------------------------------------------------------------------------- *)

let HECKECOEFF_ONE = prove
 (`!k c N. heckecoeff 1 k c N = c N`,
  REPEAT GEN_TAC THEN REWRITE_TAC[heckecoeff] THEN
  SUBGOAL_THEN `{a | a divides 1 /\ a divides N} = {1}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING; DIVIDES_ONE] THEN
    MESON_TAC[DIVIDES_1];
    REWRITE_TAC[VSUM_SING; DIV_1; MULT_CLAUSES; COMPLEX_POW_ONE;
                COMPLEX_MUL_LID]]);;

let FINITE_COMMON_DIVISORS = prove
 (`!n N. ~(n = 0) ==> FINITE {a | a divides n /\ a divides N}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `{a | a divides n}` THEN ASM_SIMP_TAC[FINITE_DIVISORS] THEN
  SET_TAC[]);;

let HECKECOEFF_LINEAR = prove
 (`!n k a b x y N.
        ~(n = 0)
        ==> heckecoeff n k (\M. a * x M + b * y M) N =
            a * heckecoeff n k x N + b * heckecoeff n k y N`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[heckecoeff] THEN
  ASM_SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; GSYM VSUM_ADD;
               FINITE_COMMON_DIVISORS] THEN
  MATCH_MP_TAC VSUM_EQ THEN REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
  CONV_TAC COMPLEX_RING);;

let HECKECOEFF_PRIME_SPLIT = prove
 (`!p j k c N.
        prime p /\ 1 <= j
        ==> heckecoeff (p EXP j) k c N =
            c(p EXP j * N) +
            (if p divides N
             then Cx(&p) pow (k - 1) * heckecoeff (p EXP (j - 1)) k c (N DIV p)
             else Cx(&0))`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  MP_TAC(SPEC `j:num` num_CASES) THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST1_TAC
    (X_CHOOSE_THEN `i:num` SUBST1_TAC)) THEN
  REWRITE_TAC[ARITH_RULE `~(1 <= 0)`; SUC_SUB1] THEN DISCH_THEN(K ALL_TAC) THEN
  SUBGOAL_THEN `~(p = 0) /\ 2 <= p` STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[heckecoeff] THEN COND_CASES_TAC THENL
   [ALL_TAC;
    SUBGOAL_THEN `{a | a divides p EXP SUC i /\ a divides N} = {1}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING] THEN X_GEN_TAC `a:num` THEN
      EQ_TAC THENL [ALL_TAC; SIMP_TAC[DIVIDES_1]] THEN
      ASM_SIMP_TAC[DIVIDES_PRIMEPOW] THEN
      DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `e:num` STRIP_ASSUME_TAC)
        MP_TAC) THEN
      ASM_REWRITE_TAC[] THEN ASM_CASES_TAC `e = 0` THEN
      ASM_REWRITE_TAC[EXP] THEN DISCH_TAC THEN
      UNDISCH_TAC `~(p divides N)` THEN MATCH_MP_TAC(TAUT `p ==> ~p
        ==> q`) THEN
      MATCH_MP_TAC DIVIDES_TRANS THEN EXISTS_TAC `p EXP e` THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `p EXP e = p * p EXP (e - 1)` SUBST1_TAC THENL
       [REWRITE_TAC[GSYM(CONJUNCT2 EXP)] THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
        REWRITE_TAC[NUMBER_RULE `!p x:num. p divides p * x`]];
      REWRITE_TAC[VSUM_SING; DIV_1; COMPLEX_POW_ONE; COMPLEX_MUL_LID;
                  COMPLEX_ADD_RID]]] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `M:num` SUBST_ALL_TAC o
    REWRITE_RULE[divides]) THEN
  ASM_SIMP_TAC[DIV_MULT] THEN
  SUBGOAL_THEN
   `{a | a divides p EXP SUC i /\ a divides p * M} =
    1 INSERT IMAGE (\b. p * b) {b | b divides p EXP i /\ b divides M}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INSERT; IN_IMAGE] THEN
    X_GEN_TAC `a:num` THEN EQ_TAC THENL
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
  SUBGOAL_THEN `FINITE {b | b divides p EXP i /\ b divides M}`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_COMMON_DIVISORS THEN
    ASM_REWRITE_TAC[EXP_EQ_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(1 IN IMAGE (\b. p * b) {b | b divides p EXP i /\ b divides M})`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_IMAGE; NOT_EXISTS_THM] THEN ONCE_REWRITE_TAC[EQ_SYM_EQ] THEN
    REWRITE_TAC[MULT_EQ_1] THEN GEN_TAC THEN
    MATCH_MP_TAC(TAUT `~a ==> ~(a /\ b)`) THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[VSUM_CLAUSES; FINITE_IMAGE] THEN
  REWRITE_TAC[DIV_1; COMPLEX_POW_ONE; COMPLEX_MUL_LID] THEN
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
  REWRITE_TAC[GSYM REAL_OF_NUM_MUL; CX_MUL; COMPLEX_POW_MUL] THEN
  CONV_TAC COMPLEX_RING);;

let HECKECOEFF_PRIME_POWER_OP = prove
 (`!p r k c N.
        prime p /\ 1 <= r
        ==> heckecoeff p k (heckecoeff (p EXP r) k c) N =
            heckecoeff (p EXP (r + 1)) k c N +
            Cx(&p) pow (k - 1) * heckecoeff (p EXP (r - 1)) k c N`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  MP_TAC(SPECL [`p:num`; `1`; `k:num`; `heckecoeff (p EXP r) k c`; `N:num`]
    HECKECOEFF_PRIME_SPLIT) THEN
  MP_TAC(SPECL [`p:num`; `r + 1`; `k:num`; `c:num->complex`; `N:num`]
    HECKECOEFF_PRIME_SPLIT) THEN
  MP_TAC(SPECL [`p:num`; `r:num`; `k:num`; `c:num->complex`; `p * N:num`]
    HECKECOEFF_PRIME_SPLIT) THEN
  ASM_SIMP_TAC[EXP_1; SUB_REFL; EXP; HECKECOEFF_ONE; LE_REFL; ADD_SUB;
               ARITH_RULE `1 <= r + 1`; DIVIDES_RMUL; DIVIDES_REFL; DIV_MULT;
               ONCE_REWRITE_RULE[MULT_SYM] DIV_MULT] THEN
  REPEAT(DISCH_THEN SUBST1_TAC) THEN
  REWRITE_TAC[GSYM ADD1; EXP; MULT_AC] THEN
  COND_CASES_TAC THEN CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* Multiplicativity for coprime indices, by the bijection (a,b) <-> ab.      *)
(* ------------------------------------------------------------------------- *)

let DIV_EQ_ON_MUL = prove
 (`!x d q. ~(d = 0) /\ x = d * q ==> x DIV d = q`,
  SIMP_TAC[DIV_MULT]);;

let HECKE_MUL_FWD = prove
 (`!m n N a b k (c:num->complex).
        ~(m = 0) /\ ~(n = 0) /\ coprime(m,n) /\
        (a divides m /\ a divides N) /\
        (b divides n /\ b divides (m DIV a) * (N DIV a))
        ==> (a * b divides m * n /\ a * b divides N) /\
            gcd(a * b,m) = a /\ (a * b) DIV gcd(a * b,m) = b /\
            Cx(&(a * b)) pow (k - 1) * c((m * n) DIV (a * b) * N DIV (a * b)) =
            Cx(&a) pow (k - 1) *
            Cx(&b) pow (k - 1) * c(n DIV b * ((m DIV a) * (N DIV a)) DIV b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `(a:num) divides m` THEN
  DISCH_THEN(X_CHOOSE_THEN `m1:num` SUBST_ALL_TAC o REWRITE_RULE[divides]) THEN
  UNDISCH_TAC `(b:num) divides n` THEN
  DISCH_THEN(X_CHOOSE_THEN `n1:num` SUBST_ALL_TAC o REWRITE_RULE[divides]) THEN
  UNDISCH_TAC `(a:num) divides N` THEN
  DISCH_THEN(X_CHOOSE_THEN `N1:num` SUBST_ALL_TAC o REWRITE_RULE[divides]) THEN
  SUBGOAL_THEN `~(a = 0) /\ ~(m1 = 0) /\ ~(b = 0) /\ ~(n1 = 0)`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[MULT_EQ_0; DE_MORGAN_THM]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  UNDISCH_TAC `b divides ((a * m1) DIV a) * ((a * N1) DIV a)` THEN
  ASM_SIMP_TAC[DIV_MULT] THEN DISCH_TAC THEN
  SUBGOAL_THEN `b divides N1` MP_TAC THENL
   [MATCH_MP_TAC(NUMBER_RULE
     `!a m1 b n1 N1:num. coprime(a * m1,b * n1) /\ b divides m1 * N1
                         ==> b divides N1`) THEN
    MAP_EVERY EXISTS_TAC [`a:num`; `m1:num`; `n1:num`] THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `N2:num` SUBST_ALL_TAC o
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
    (a * b * N2) DIV (a * b) = N2 /\
    (a * b) DIV a = b /\ (b * n1) DIV b = n1 /\ (a * m1) DIV a = m1 /\
    (a * b * N2) DIV a = b * N2 /\
    (m1 * (b * N2)) DIV b = m1 * N2`
  (fun th -> REWRITE_TAC[th]) THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC DIV_EQ_ON_MUL THEN
    ASM_REWRITE_TAC[MULT_EQ_0] THEN REWRITE_TAC[MULT_AC];
    ALL_TAC] THEN
  REWRITE_TAC[NUMBER_RULE `!a b m1 n1:num. a * b divides (a * m1) * (b * n1)`;
              NUMBER_RULE `!a b N2:num. a * b divides a * b * N2`] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_MUL; CX_MUL; COMPLEX_POW_MUL] THEN
  REWRITE_TAC[MULT_AC] THEN REWRITE_TAC[COMPLEX_MUL_ASSOC]);;

let HECKE_MUL_BWD = prove
 (`!m n N e.
        ~(m = 0) /\ ~(n = 0) /\ coprime(m,n) /\
        e divides m * n /\ e divides N
        ==> ((gcd(e,m) divides m /\ gcd(e,m) divides N) /\
             e DIV gcd(e,m) divides n /\
             e DIV gcd(e,m) divides (m DIV gcd(e,m)) * (N DIV gcd(e,m))) /\
            gcd(e,m) * e DIV gcd(e,m) = e`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`e:num`; `m:num`] GCD_COPRIME_FACTORS) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `g = gcd(e:num,m)` THEN
  DISCH_THEN(X_CHOOSE_THEN `e1:num` (X_CHOOSE_THEN `m1:num`
    STRIP_ASSUME_TAC)) THEN
  UNDISCH_TAC `(e:num) divides N` THEN
  DISCH_THEN(X_CHOOSE_THEN `N3:num` SUBST_ALL_TAC o REWRITE_RULE[divides]) THEN
  SUBGOAL_THEN `e DIV g = e1 /\ m DIV g = m1 /\ (e * N3) DIV g = e1 * N3`
  (fun th -> REWRITE_TAC[th]) THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC DIV_EQ_ON_MUL THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[MULT_AC];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[NUMBER_RULE `!g m1:num. g divides g * m1`;
              NUMBER_RULE `!g e1 N3:num. g divides (g * e1) * N3`;
              NUMBER_RULE `!m1 e1 N3:num. e1 divides m1 * e1 * N3`] THEN
  UNDISCH_TAC `(e:num) divides m * n` THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM MULT_ASSOC] THEN ASM_SIMP_TAC[DIVIDES_LMUL2_EQ] THEN
  UNDISCH_TAC `coprime(e1:num,m1)` THEN CONV_TAC NUMBER_RULE);;

let HECKECOEFF_MUL_COPRIME = prove
 (`!m n k c N.
        ~(m = 0) /\ ~(n = 0) /\ coprime(m,n)
        ==> heckecoeff m k (heckecoeff n k c) N = heckecoeff (m * n) k c N`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[heckecoeff] THEN
  ASM_SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; FINITE_COMMON_DIVISORS] THEN
  W(MP_TAC o PART_MATCH (lhs o rand) VSUM_VSUM_PRODUCT o lhs o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_COMMON_DIVISORS; IN_ELIM_THM];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC VSUM_EQ_GENERAL_INVERSES THEN
  EXISTS_TAC `\(a:num,b:num). a * b` THEN
  EXISTS_TAC `\e:num. gcd(e,m),e DIV gcd(e,m)` THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN REWRITE_TAC[IN_ELIM_PAIR_THM] THEN
  REWRITE_TAC[IN_ELIM_THM; PAIR_EQ] THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC HECKE_MUL_BWD THEN
    ASM_REWRITE_TAC[];
    REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[GSYM CONJ_ASSOC] THEN
    MATCH_MP_TAC(REWRITE_RULE[GSYM CONJ_ASSOC] HECKE_MUL_FWD) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Commutativity: first for powers of one prime, then by induction on the    *)
(* number of prime factors.                                                  *)
(* ------------------------------------------------------------------------- *)

let HECKECOEFF_ONE_FUN = prove
 (`!k. heckecoeff 1 k = I`,
  REWRITE_TAC[FUN_EQ_THM; I_THM; HECKECOEFF_ONE]);;

let HECKECOEFF_MUL_COPRIME_O = prove
 (`!m n k. ~(m = 0) /\ ~(n = 0) /\ coprime(m,n)
           ==> heckecoeff m k o heckecoeff n k = heckecoeff (m * n) k`,
  SIMP_TAC[FUN_EQ_THM; o_THM; HECKECOEFF_MUL_COPRIME]);;

let HECKECOEFF_COPRIME_COMMUTE = prove
 (`!m n k. ~(m = 0) /\ ~(n = 0) /\ coprime(m,n)
           ==> heckecoeff m k o heckecoeff n k =
               heckecoeff n k o heckecoeff m k`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`m:num`; `n:num`; `k:num`] HECKECOEFF_MUL_COPRIME_O) THEN
  MP_TAC(SPECL [`n:num`; `m:num`; `k:num`] HECKECOEFF_MUL_COPRIME_O) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [ASM_MESON_TAC[COPRIME_SYM]; ALL_TAC] THEN
  REWRITE_TAC[MULT_SYM] THEN MESON_TAC[]);;

let HECKECOEFF_PRIME_RECURSION = prove
 (`!p r k. prime p
           ==> heckecoeff (p EXP (r + 2)) k =
               \c N. heckecoeff p k (heckecoeff (p EXP (r + 1)) k c) N -
                     Cx(&p) pow (k - 1) * heckecoeff (p EXP r) k c N`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
  MAP_EVERY X_GEN_TAC [`c:num->complex`; `N:num`] THEN
  MP_TAC(SPECL [`p:num`; `r + 1`; `k:num`; `c:num->complex`; `N:num`]
    HECKECOEFF_PRIME_POWER_OP) THEN
  ASM_REWRITE_TAC[ARITH_RULE `1 <= r + 1`; ADD_SUB;
                  ARITH_RULE `(r + 1) + 1 = r + 2`] THEN
  CONV_TAC COMPLEX_RING);;

let HECKECOEFF_SUB_LINEAR = prove
 (`!n k a x y N.
        ~(n = 0)
        ==> heckecoeff n k (\M. x M - a * y M) N =
            heckecoeff n k x N - a * heckecoeff n k y N`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`n:num`; `k:num`; `Cx(&1)`; `--a:complex`;
                `x:num->complex`; `y:num->complex`; `N:num`]
    HECKECOEFF_LINEAR) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(\M:num. Cx(&1) * x M + --a * y M) = (\M. x M - a * y M)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN CONV_TAC COMPLEX_RING;
    DISCH_THEN SUBST1_TAC THEN CONV_TAC COMPLEX_RING]);;

let HECKECOEFF_COMMUTE_PRIME = prove
 (`!p r k. prime p
           ==> heckecoeff p k o heckecoeff (p EXP r) k =
               heckecoeff (p EXP r) k o heckecoeff p k`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!r. heckecoeff p k o heckecoeff (p EXP r) k =
        heckecoeff (p EXP r) k o heckecoeff p k /\
        heckecoeff p k o heckecoeff (p EXP (r + 1)) k =
        heckecoeff (p EXP (r + 1)) k o heckecoeff p k`
   (fun th -> REWRITE_TAC[th]) THEN
  INDUCT_TAC THENL
   [REWRITE_TAC[EXP; ADD_CLAUSES; EXP_1; HECKECOEFF_ONE_FUN; I_O_ID];
    ALL_TAC] THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN2 (LABEL_TAC "r0") (LABEL_TAC "r1")) THEN
  ASM_REWRITE_TAC[ADD1] THEN
  REWRITE_TAC[ARITH_RULE `(r + 1) + 1 = r + 2`] THEN
  ASM_SIMP_TAC[HECKECOEFF_PRIME_RECURSION] THEN
  REWRITE_TAC[FUN_EQ_THM; o_THM] THEN
  MAP_EVERY X_GEN_TAC [`c:num->complex`; `N:num`] THEN
  ASM_SIMP_TAC[HECKECOEFF_SUB_LINEAR; ETA_AX] THEN
  REMOVE_THEN "r1" (fun th ->
    REWRITE_TAC[GSYM(REWRITE_RULE[o_THM]
                       (ONCE_REWRITE_RULE[FUN_EQ_THM] th))]) THEN
  REMOVE_THEN "r0" (fun th ->
    REWRITE_TAC[GSYM(REWRITE_RULE[o_THM]
                       (ONCE_REWRITE_RULE[FUN_EQ_THM] th))]));;

let HECKECOEFF_COMMUTE_PRIME_POWERS = prove
 (`!p a b k. prime p
             ==> heckecoeff (p EXP a) k o heckecoeff (p EXP b) k =
                 heckecoeff (p EXP b) k o heckecoeff (p EXP a) k`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(p = 0) /\ ~(p EXP a = 0)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0; EXP_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!b. heckecoeff (p EXP a) k o heckecoeff (p EXP b) k =
        heckecoeff (p EXP b) k o heckecoeff (p EXP a) k /\
        heckecoeff (p EXP a) k o heckecoeff (p EXP (b + 1)) k =
        heckecoeff (p EXP (b + 1)) k o heckecoeff (p EXP a) k`
   (fun th -> REWRITE_TAC[th]) THEN
  INDUCT_TAC THENL
   [REWRITE_TAC[EXP; ADD_CLAUSES; EXP_1; HECKECOEFF_ONE_FUN; I_O_ID] THEN
    ASM_MESON_TAC[HECKECOEFF_COMMUTE_PRIME];
    ALL_TAC] THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN2 (LABEL_TAC "b0") (LABEL_TAC "b1")) THEN
  ASM_REWRITE_TAC[ADD1] THEN
  REWRITE_TAC[ARITH_RULE `(b + 1) + 1 = b + 2`] THEN
  ASM_SIMP_TAC[HECKECOEFF_PRIME_RECURSION] THEN
  REWRITE_TAC[FUN_EQ_THM; o_THM] THEN
  MAP_EVERY X_GEN_TAC [`c:num->complex`; `N:num`] THEN
  ASM_SIMP_TAC[HECKECOEFF_SUB_LINEAR; ETA_AX] THEN
  MP_TAC(SPECL [`p:num`; `a:num`; `k:num`] HECKECOEFF_COMMUTE_PRIME) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[GSYM(REWRITE_RULE[o_THM]
    (ONCE_REWRITE_RULE[FUN_EQ_THM] th))]) THEN
  REMOVE_THEN "b1" (fun th ->
    REWRITE_TAC[GSYM(REWRITE_RULE[o_THM]
                       (ONCE_REWRITE_RULE[FUN_EQ_THM] th))]) THEN
  REMOVE_THEN "b0" (fun th ->
    REWRITE_TAC[GSYM(REWRITE_RULE[o_THM]
                       (ONCE_REWRITE_RULE[FUN_EQ_THM] th))]));;

let HECKECOEFF_COMMUTE = prove
 (`!m n k. ~(m = 0) /\ ~(n = 0)
           ==> heckecoeff m k o heckecoeff n k =
               heckecoeff n k o heckecoeff m k`,
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `m:num` THEN DISCH_TAC THEN DISCH_TAC THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN X_GEN_TAC `k:num` THEN
  ASM_CASES_TAC `m = 1` THENL
   [ASM_REWRITE_TAC[HECKECOEFF_ONE_FUN; I_O_ID]; ALL_TAC] THEN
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
  DISCH_THEN(ASSUME_TAC o REWRITE_RULE[o_THM] o
    ONCE_REWRITE_RULE[FUN_EQ_THM] o SPEC `k:num`) THEN
  SUBGOAL_THEN `coprime(m',p EXP b) /\ coprime(p EXP a,n') /\
                coprime(p EXP a,m') /\ coprime(p EXP b,n')`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[COPRIME_LEXP; COPRIME_REXP] THEN
    ASM_MESON_TAC[COPRIME_SYM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `heckecoeff (p EXP a * m') k = heckecoeff (p EXP a) k o heckecoeff m' k /\
    heckecoeff (p EXP b * n') k = heckecoeff (p EXP b) k o heckecoeff n' k`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [ASM_SIMP_TAC[HECKECOEFF_MUL_COPRIME_O]; ALL_TAC] THEN
  MP_TAC(SPECL [`m':num`; `p EXP b`; `k:num`] HECKECOEFF_COPRIME_COMMUTE) THEN
  MP_TAC(SPECL [`p EXP a`; `n':num`; `k:num`] HECKECOEFF_COPRIME_COMMUTE) THEN
  MP_TAC(SPECL [`p:num`; `a:num`; `b:num`; `k:num`]
    HECKECOEFF_COMMUTE_PRIME_POWERS) THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT(DISCH_THEN(ASSUME_TAC o REWRITE_RULE[o_THM] o
    ONCE_REWRITE_RULE[FUN_EQ_THM])) THEN
  REWRITE_TAC[FUN_EQ_THM; o_THM] THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The operators T_n on functions with a q-expansion (any Gamma0(N)).       *)
(* ------------------------------------------------------------------------- *)

let HECKE_HECKE_QEXPANSION = prove
 (`!m n k f c.
        ~(m = 0) /\ ~(n = 0) /\ 1 <= k /\
        (!w. w IN upper_halfplane
         ==> ((\j. c j * nome (&1) w pow j) sums f w) (from 0))
        ==> !z. z IN upper_halfplane
                ==> ((\N. heckecoeff m k (heckecoeff n k c) N *
                          nome (&1) z pow N)
                     sums hecke m k (hecke n k f) z) (from 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC HECKE_QEXPANSION_SERIES THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC HECKE_QEXPANSION_SERIES THEN ASM_REWRITE_TAC[]);;

let HECKE_COMMUTE = prove
 (`!m n k f c.
        ~(m = 0) /\ ~(n = 0) /\ 1 <= k /\
        (!w. w IN upper_halfplane
         ==> ((\j. c j * nome (&1) w pow j) sums f w) (from 0))
        ==> !z. z IN upper_halfplane
                ==> hecke m k (hecke n k f) z = hecke n k (hecke m k f) z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  MATCH_MP_TAC SERIES_UNIQUE THEN
  EXISTS_TAC `\N. heckecoeff m k (heckecoeff n k c) N * nome (&1)
    z pow N` THEN
  EXISTS_TAC `from 0` THEN CONJ_TAC THENL
   [MP_TAC(SPECL [`m:num`; `n:num`; `k:num`; `f:complex->complex`;
                  `c:num->complex`] HECKE_HECKE_QEXPANSION) THEN
    ASM_SIMP_TAC[];
    MP_TAC(SPECL [`n:num`; `m:num`; `k:num`; `f:complex->complex`;
                  `c:num->complex`] HECKE_HECKE_QEXPANSION) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `z:complex`) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`m:num`; `n:num`; `k:num`] HECKECOEFF_COMMUTE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[REWRITE_RULE[FUN_EQ_THM; o_THM] th])]);;

let HECKE_MUL_COPRIME = prove
 (`!m n k f c.
        ~(m = 0) /\ ~(n = 0) /\ coprime(m,n) /\ 1 <= k /\
        (!w. w IN upper_halfplane
         ==> ((\j. c j * nome (&1) w pow j) sums f w) (from 0))
        ==> !z. z IN upper_halfplane
            ==> hecke m k (hecke n k f) z = hecke (m * n) k f z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  MATCH_MP_TAC SERIES_UNIQUE THEN
  EXISTS_TAC `\N. heckecoeff m k (heckecoeff n k c) N * nome (&1)
    z pow N` THEN
  EXISTS_TAC `from 0` THEN CONJ_TAC THENL
   [MP_TAC(SPECL [`m:num`; `n:num`; `k:num`; `f:complex->complex`;
                  `c:num->complex`] HECKE_HECKE_QEXPANSION) THEN
    ASM_SIMP_TAC[];
    ASM_SIMP_TAC[HECKECOEFF_MUL_COPRIME] THEN
    MP_TAC(SPECL [`m * n:num`; `k:num`; `f:complex->complex`;
                  `c:num->complex`] HECKE_QEXPANSION_SERIES) THEN
    ASM_SIMP_TAC[MULT_EQ_0]]);;

let HECKE_PRIME_POWER = prove
 (`!p r k f c.
        prime p /\ 1 <= r /\ 1 <= k /\
        (!w. w IN upper_halfplane
         ==> ((\j. c j * nome (&1) w pow j) sums f w) (from 0))
        ==> !z. z IN upper_halfplane
                ==> hecke p k (hecke (p EXP r) k f) z =
                    hecke (p EXP (r + 1)) k f z +
                    Cx(&p) pow (k - 1) * hecke (p EXP (r - 1)) k f z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  MATCH_MP_TAC SERIES_UNIQUE THEN
  EXISTS_TAC
   `\N. heckecoeff p k (heckecoeff (p EXP r) k c) N * nome (&1) z pow N` THEN
  EXISTS_TAC `from 0` THEN CONJ_TAC THENL
   [MP_TAC(SPECL [`p:num`; `p EXP r`; `k:num`; `f:complex->complex`;
                  `c:num->complex`] HECKE_HECKE_QEXPANSION) THEN
    ASM_SIMP_TAC[EXP_EQ_0];
    ASM_SIMP_TAC[HECKECOEFF_PRIME_POWER_OP] THEN
    REWRITE_TAC[COMPLEX_ADD_RDISTRIB; GSYM COMPLEX_MUL_ASSOC] THEN
    MATCH_MP_TAC SERIES_ADD THEN CONJ_TAC THENL
     [ALL_TAC; MATCH_MP_TAC SERIES_COMPLEX_LMUL] THEN
    MATCH_MP_TAC(REWRITE_RULE[RIGHT_IMP_FORALL_THM; IMP_IMP]
      HECKE_QEXPANSION_SERIES) THEN
    ASM_REWRITE_TAC[EXP_EQ_0]]);;

let HECKE_COMMUTE_GAMMA0 = prove
 (`!N m n k f.
        ~(m = 0) /\ ~(n = 0) /\ 1 <= k /\
            modular_form k (congruence_subgroup_0 N) f
        ==> !z. z IN upper_halfplane
                ==> hecke m k (hecke n k f) z = hecke n k (hecke m k f) z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC HECKE_COMMUTE THEN EXISTS_TAC `qcoefficient (&1) f` THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MODULAR_FORM_GAMMA0_QEXPANSION THEN
  MAP_EVERY EXISTS_TAC [`k:num`; `N:num`] THEN ASM_REWRITE_TAC[]);;

let HECKE_MUL_COPRIME_GAMMA0 = prove
 (`!N m n k f.
        ~(m = 0) /\ ~(n = 0) /\ coprime(m,n) /\ 1 <= k /\
        modular_form k (congruence_subgroup_0 N) f
        ==> !z. z IN upper_halfplane
            ==> hecke m k (hecke n k f) z = hecke (m * n) k f z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC HECKE_MUL_COPRIME THEN EXISTS_TAC `qcoefficient (&1) f` THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MODULAR_FORM_GAMMA0_QEXPANSION THEN
  MAP_EVERY EXISTS_TAC [`k:num`; `N:num`] THEN ASM_REWRITE_TAC[]);;

let HECKE_PRIME_POWER_GAMMA0 = prove
 (`!N p r k f.
        prime p /\ 1 <= r /\ 1 <= k /\
            modular_form k (congruence_subgroup_0 N) f
        ==> !z. z IN upper_halfplane
                ==> hecke p k (hecke (p EXP r) k f) z =
                    hecke (p EXP (r + 1)) k f z +
                    Cx(&p) pow (k - 1) * hecke (p EXP (r - 1)) k f z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC HECKE_PRIME_POWER THEN EXISTS_TAC `qcoefficient (&1) f` THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MODULAR_FORM_GAMMA0_QEXPANSION THEN
  MAP_EVERY EXISTS_TAC [`k:num`; `N:num`] THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* U_p commutes with T_n for (n,p) = 1, and U_p U_q = U_pq.                  *)
(* ------------------------------------------------------------------------- *)

let HECKECOEFF_UOP = prove
 (`!n p k c N.
        ~(n = 0) /\ ~(p = 0) /\ coprime(n,p)
        ==> heckecoeff n k (\j. c(p * j)) N = heckecoeff n k c (p * N)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[heckecoeff] THEN
  SUBGOAL_THEN
   `{a | a divides n /\ a divides p * N} = {a | a divides n /\ a divides N}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `a:num` THEN
    ASM_CASES_TAC `(a:num) divides n` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(NUMBER_RULE
     `!a n p N:num. coprime(n,p) /\ a divides n
                    ==> (a divides p * N <=> a divides N)`) THEN
    EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `a:num` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN REWRITE_TAC[] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN
  UNDISCH_TAC `(a:num) divides N` THEN
  DISCH_THEN(X_CHOOSE_THEN `N1:num` SUBST1_TAC o REWRITE_RULE[divides]) THEN
  SUBGOAL_THEN `~(a = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[DIVIDES_ZERO]; ALL_TAC] THEN
  REWRITE_TAC[ARITH_RULE `p * a * N1 = a * p * N1:num`] THEN
  ASM_SIMP_TAC[DIV_MULT] THEN REWRITE_TAC[MULT_AC]);;

let HECKE_UOP_COMMUTE = prove
 (`!n p k f c.
        ~(n = 0) /\ ~(p = 0) /\ coprime(n,p) /\ 1 <= k /\
        (!w. w IN upper_halfplane
         ==> ((\j. c j * nome (&1) w pow j) sums f w) (from 0))
        ==> !z. z IN upper_halfplane ==> hecke n k (uop p k f) z = uop p k
          (hecke n k f) z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  MATCH_MP_TAC SERIES_UNIQUE THEN
  EXISTS_TAC `\N. heckecoeff n k c (p * N) * nome (&1) z pow N` THEN
  EXISTS_TAC `from 0` THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[GSYM HECKECOEFF_UOP] THEN
    MP_TAC(SPECL [`n:num`; `k:num`; `uop p k f`; `\j. (c:num->complex)(p * j)`]
      HECKE_QEXPANSION_SERIES) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [MATCH_MP_TAC UOP_QEXPANSION_SERIES THEN ASM_REWRITE_TAC[];
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    MP_TAC(SPECL [`p:num`; `k:num`; `hecke n k f`; `heckecoeff n k c`]
      UOP_QEXPANSION_SERIES) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [MATCH_MP_TAC HECKE_QEXPANSION_SERIES THEN ASM_REWRITE_TAC[];
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]]);;

let UOP_UOP = prove
 (`!p q k f c.
        ~(p = 0) /\ ~(q = 0) /\ 1 <= k /\
        (!w. w IN upper_halfplane
         ==> ((\j. c j * nome (&1) w pow j) sums f w) (from 0))
        ==> !z. z IN upper_halfplane
            ==> uop p k (uop q k f) z = uop (p * q) k f z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  MATCH_MP_TAC SERIES_UNIQUE THEN
  EXISTS_TAC `\j. (c:num->complex)((p * q) * j) * nome (&1) z pow j` THEN
  EXISTS_TAC `from 0` THEN CONJ_TAC THENL
   [MP_TAC(SPECL [`p:num`; `k:num`; `uop q k f`; `\j. (c:num->complex)(q * j)`]
      UOP_QEXPANSION_SERIES) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [MATCH_MP_TAC UOP_QEXPANSION_SERIES THEN ASM_REWRITE_TAC[];
      DISCH_THEN(MP_TAC o SPEC `z:complex`) THEN
      ASM_REWRITE_TAC[MULT_AC]];
    MATCH_MP_TAC(REWRITE_RULE[RIGHT_IMP_FORALL_THM; IMP_IMP]
      UOP_QEXPANSION_SERIES) THEN
    ASM_REWRITE_TAC[MULT_EQ_0]]);;
the_interface := mf_heckealg_saved_interface;;
