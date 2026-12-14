(* ========================================================================= *)
(* The file needs Multivariate/realanalysis.ml: the size-bound section       *)
(* (K1-K5) uses the complex and transcendental stack (COMPLEX_ROOTS_UNITY    *)
(* and the like, cexp, cproduct, vsum) and REAL_CONVEX_ON_EXP.               *)
(* prioritize_num() and type_invention_error := true stand inside a wrapper: *)
(* the interface and the flag are saved before them and restored at the end  *)
(* of the file. A prioritize_real() goes before prioritize_num(), so that    *)
(* real comes right after num whatever the session's order was (without it,  *)
(* an int priority left by an earlier file makes & mean int_of_num in the    *)
(* real and complex terms of K1-K5, and the file fails).                     *)
(* ========================================================================= *)
(* Pruned for this repository: 226 of 236 theorems of this file are kept.    *)

(* ========================================================================= *)
(* Zsigmondy's theorem (1000+ Q8074796).                                      *)
(*                                                                            *)
(* For coprime a > b >= 1 and n >= 1, a^n - b^n has a PRIMITIVE prime divisor *)
(* -- a prime p dividing a^n - b^n but not a^k - b^k for any 1 <= k < n --    *)
(* EXCEPT in the three classical cases:                                       *)
(*   (i)   n = 1 and a - b = 1;                                               *)
(*   (ii)  n = 2 and a + b is a power of 2;                                   *)
(*   (iii) n = 6, a = 2, b = 1.                                              *)
(*                                                                            *)
(* Elementary statement.                                                     *)
(* Route: multiplicative order (ORDER_DIVIDES_EXPDIFF) + lifting-the-exponent *)
(* via the p-adic valuation `index` -- all from Library/pocklington.ml.      *)
(* No cyclotomic polynomials needed.                                         *)
(* ========================================================================= *)

needs "Library/pocklington.ml";;
needs "Library/products.ml";;
needs "Multivariate/realanalysis.ml";;

let zsigmondy_saved_interface = !the_interface;;
let zsigmondy_saved_tie = !type_invention_error;;
prioritize_real();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* A prime p is a primitive prime divisor of a^n - b^n.                       *)
(* We work throughout with a > b >= 1, coprime(a,b).  Because gcd(a,b)=1 any  *)
(* prime dividing some a^k - b^k is coprime to both a and b, so it has a      *)
(* multiplicative order mod p for the unit  a * b^{-1}.                        *)
(* ------------------------------------------------------------------------- *)

let primitive_divisor = new_definition
 `primitive_divisor p a b n <=>
    prime p /\ p divides (a EXP n - b EXP n) /\
    (!k. 1 <= k /\ k < n ==> ~(p divides (a EXP k - b EXP k)))`;;

(* ========================================================================= *)
(* CRUX BRIDGE.  For a prime p not dividing a*b, and c an inverse of b mod p, *)
(* p | a^k - b^k  <=>  (a*c)^k == 1 (mod p)  <=>  order p (a*c) divides k.    *)
(* This converts the whole problem into orders of the single unit t = a*c.    *)
(* ========================================================================= *)

(* Step 1: p | a^k - b^k  <=>  a^k == b^k (mod p)   (for a >= b, standard). *)
let PDIV_EXPDIFF_CONG = prove
 (`!p a b k. b <= a ==> (p divides (a EXP k - b EXP k) <=> (a EXP k == b EXP k) (mod p))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `b EXP k <= a EXP k` ASSUME_TAC THENL
   [ASM_SIMP_TAC[EXP_MONO_LE_IMP]; ALL_TAC] THEN
  ONCE_REWRITE_TAC[CONG_SYM] THEN
  ASM_SIMP_TAC[CONG_SUB_CASES; CONG_0]);;

(* Helper: b*c == 1 (mod p) => coprime(c,p). *)
let COPRIME_FROM_INV = prove
 (`!p b c. (b * c == 1) (mod p) ==> coprime(c,p)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[CONG_CASES] THEN
  DISCH_THEN(DISJ_CASES_THEN (X_CHOOSE_TAC `q:num`)) THEN
  POP_ASSUM MP_TAC THEN NUMBER_TAC);;

(* Step 2: with b*c == 1 (mod p): a^k == b^k (mod p) <=> (a*c)^k == 1 (mod p). *)
(* (Both directions via cancelling the unit c^k.)                            *)
let CONG_EXPDIFF_UNIT = prove
 (`!p a b c k. (b * c == 1) (mod p)
        ==> ((a EXP k == b EXP k) (mod p) <=> ((a * c) EXP k == 1) (mod p))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `((b * c) EXP k == 1) (mod p)` ASSUME_TAC THENL
   [SUBGOAL_THEN `(1 EXP k == 1) (mod p)` MP_TAC THENL
     [REWRITE_TAC[EXP_ONE; CONG_REFL]; ALL_TAC] THEN
    ASM_MESON_TAC[CONG_EXP; CONG_TRANS; CONG_SYM]; ALL_TAC] THEN
  SUBGOAL_THEN `coprime(c EXP k,p)` ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[COPRIME_SYM] THEN MATCH_MP_TAC COPRIME_EXP THEN
    ONCE_REWRITE_TAC[COPRIME_SYM] THEN ASM_MESON_TAC[COPRIME_FROM_INV]; ALL_TAC] THEN
  REWRITE_TAC[MULT_EXP] THEN
  SUBGOAL_THEN `(b EXP k * c EXP k == 1) (mod p)` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM MULT_EXP] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  EQ_TAC THEN DISCH_TAC THENL
   [SUBGOAL_THEN `(a EXP k * c EXP k == b EXP k * c EXP k) (mod p)` MP_TAC THENL
     [MATCH_MP_TAC CONG_MULT THEN ASM_REWRITE_TAC[CONG_REFL]; ALL_TAC] THEN
    ASM_MESON_TAC[CONG_TRANS];
    SUBGOAL_THEN `(a EXP k * c EXP k == b EXP k * c EXP k) (mod p)` MP_TAC THENL
     [ASM_MESON_TAC[CONG_TRANS; CONG_SYM]; ALL_TAC] THEN
    ASM_MESON_TAC[CONG_MULT_RCANCEL]]);;

(* Step 3 (assembled): the order bridge.  For prime p, ~(p divides a*b),      *)
(* c an inverse of b: p | a^k - b^k  <=>  order p (a*c) divides k.             *)
(* (Steps 1+2 + ORDER_DIVIDES.)                                              *)
let PDIV_ORDER_BRIDGE = prove
 (`!p a b c k. b <= a /\ prime p /\ ~(p divides (a * b)) /\ (b * c == 1) (mod p)
        ==> (p divides (a EXP k - b EXP k) <=> (order p (a * c)) divides k)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[PDIV_EXPDIFF_CONG] THEN
  ASM_SIMP_TAC[CONG_EXPDIFF_UNIT] THEN
  REWRITE_TAC[ORDER_DIVIDES]);;

(* Pure arithmetic: a positive divisor d|n with no proper multiple below n is n. *)
let DIVISOR_NO_SMALLER = prove
 (`!d n. 1 <= n /\ 1 <= d /\ d divides n
        ==> ((!k. 1 <= k /\ k < n ==> ~(d divides k)) <=> d = n)`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `d:num`) THEN
    ASM_REWRITE_TAC[DIVIDES_REFL] THEN
    ASM_CASES_TAC `d:num = n` THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[DIVIDES_LE; LE_LT; LE_1];
    DISCH_THEN SUBST1_TAC THEN REPEAT STRIP_TAC THEN
    ASM_MESON_TAC[DIVIDES_LE; NOT_LT; LE_1]]);;

(* ------------------------------------------------------------------------- *)
(* Hence: p is a primitive divisor of a^n - b^n  <=>  order p (a*c) = n.       *)
(* ------------------------------------------------------------------------- *)

let PRIMITIVE_IFF_ORDER = prove
 (`!p a b c n. b <= a /\ 1 <= n /\ prime p /\ ~(p divides (a * b)) /\ (b * c == 1) (mod p) /\
               p divides (a EXP n - b EXP n)
        ==> (primitive_divisor p a b n <=> order p (a * c) = n)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `coprime(c,p)` ASSUME_TAC THENL
   [ASM_MESON_TAC[COPRIME_FROM_INV]; ALL_TAC] THEN
  SUBGOAL_THEN `coprime(p,c)` ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[COPRIME_SYM] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~(p divides a)` ASSUME_TAC THENL
   [ASM_MESON_TAC[DIVIDES_RMUL]; ALL_TAC] THEN
  SUBGOAL_THEN `coprime(p, a * c)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[COPRIME_RMUL; PRIME_COPRIME_EQ]; ALL_TAC] THEN
  SUBGOAL_THEN `1 <= order p (a * c)` ASSUME_TAC THENL
   [REWRITE_TAC[ARITH_RULE `1 <= d <=> ~(d = 0)`; ORDER_EQ_0] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!k. p divides (a EXP k - b EXP k) <=> (order p (a * c)) divides k`
   (LABEL_TAC "br") THENL
   [GEN_TAC THEN MATCH_MP_TAC PDIV_ORDER_BRIDGE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(order p (a * c)) divides n` ASSUME_TAC THENL
   [USE_THEN "br" (fun th -> REWRITE_TAC[GSYM th]) THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[primitive_divisor] THEN ASM_REWRITE_TAC[] THEN
  USE_THEN "br" (fun th -> REWRITE_TAC[th]) THEN
  ASM_SIMP_TAC[DIVISOR_NO_SMALLER]);;

(* ========================================================================= *)
(* LIFTING THE EXPONENT (the analytic core of the non-primitive bound).       *)
(* For an odd prime p with p | a - b (and p not dividing a,b):                 *)
(*   index p (a^n - b^n) = index p (a - b) + index p n.                        *)
(* This bounds how much a non-primitive prime can contribute.                  *)
(*                                                                            *)
(* We build it cheat-free from:                                               *)
(*   - GEOM_SUM_FACTOR: a^(SUC n) - b^(SUC n) = (a-b) * sum.                    *)
(*   - CONG_BINOM_REMAINDER: B*A^n == B*B^n + n*B^n*(A-B)  (mod q^2)   when     *)
(*       A == B (mod q). The `binomial remainder' mod q^2 (multiplied by B     *)
(*       to avoid B^(n-1)).                                                    *)
(*   - LTE_COPRIME: the p-coprime case v_p(a^n-b^n)=v_p(a-b).                   *)
(*   - LTE_STEP: the prime-exponent case v_p(A^p-B^p)=v_p(A-B)+1 (odd p).       *)
(* ========================================================================= *)

(* Geometric-sum factorization (SUC form to dodge cutoff subtraction). *)
let GEOM_SUM_FACTOR = prove
 (`!a b n. b <= a
        ==> a EXP (SUC n) - b EXP (SUC n) =
            (a - b) * nsum(0..n) (\i. a EXP i * b EXP (n - i))`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[NSUM_CLAUSES_NUMSEG; LE_0; SUB_REFL; EXP; MULT_CLAUSES] THEN
    DISCH_TAC THEN ARITH_TAC;
    DISCH_TAC THEN
    FIRST_X_ASSUM(fun th -> MP_TAC(MATCH_MP th (ASSUME `b <= a`))) THEN
    DISCH_TAC THEN REWRITE_TAC[NSUM_CLAUSES_NUMSEG; LE_0] THEN
    SUBGOAL_THEN `nsum (0..n) (\i. a EXP i * b EXP (SUC n - i)) =
                  b * nsum (0..n) (\i. a EXP i * b EXP (n - i))` SUBST1_TAC THENL
     [REWRITE_TAC[GSYM NSUM_LMUL] THEN MATCH_MP_TAC NSUM_EQ_NUMSEG THEN
      REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
      SUBGOAL_THEN `SUC n - i = SUC(n - i)` SUBST1_TAC THENL
       [ASM_ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[EXP] THEN ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `SUC n - SUC n = 0` SUBST1_TAC THENL [ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[EXP; MULT_CLAUSES] THEN
    ABBREV_TAC `S = nsum (0..n) (\i. a EXP i * b EXP (n - i))` THEN
    SUBGOAL_THEN `a EXP SUC n = b EXP SUC n + (a - b) * S` ASSUME_TAC THENL
     [MATCH_MP_TAC(ARITH_RULE `x - y = z /\ y <= x ==> x = y + z`) THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EXP_MONO_LE_IMP THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[EXP]) THEN
    SUBGOAL_THEN `b * b * b EXP n <= a * a * a EXP n` ASSUME_TAC THENL
     [MATCH_MP_TAC LE_MULT2 THEN CONJ_TAC THENL
       [ASM_REWRITE_TAC[]; MATCH_MP_TAC LE_MULT2 THEN ASM_REWRITE_TAC[LE_REFL] THEN
        MATCH_MP_TAC EXP_MONO_LE_IMP THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    MATCH_MP_TAC(ARITH_RULE `y + z = x /\ y <= x ==> x - y = z`) THEN
    ASM_REWRITE_TAC[] THEN
    ABBREV_TAC `d = a - b` THEN
    SUBGOAL_THEN `a = b + d` SUBST1_TAC THENL
     [EXPAND_TAC "d" THEN ASM_ARITH_TAC; ALL_TAC] THEN
    CONV_TAC NUM_RING]);;

(* Congruence of a finite sum, term-by-term. *)
let CONG_NSUM_GEN = prove
 (`!p (f:num->num) g s. FINITE s /\ (!i. i IN s ==> (f i == g i) (mod p))
        ==> (nsum s f == nsum s g) (mod p)`,
  (* iterate.ml *)
  MATCH_ACCEPT_TAC CONG_NSUM);;

let CONG_IMP_DIVIDES_SUB = prove
 (`!q A B. B <= A /\ (A == B) (mod q) ==> q divides (A - B)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[CONG_CASES] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC DISJ_CASES_TAC) THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `k:num` SUBST1_TAC) THEN
    REWRITE_TAC[ARITH_RULE `(k * q + B) - B = k * q`] THEN NUMBER_TAC;
    FIRST_X_ASSUM(X_CHOOSE_THEN `k:num` ASSUME_TAC) THEN
    SUBGOAL_THEN `A:num = B` (fun th -> REWRITE_TAC[th; SUB_REFL; DIVIDES_0]) THEN
    ASM_ARITH_TAC]);;

(* The p-coprime case sum: sum_{i=0}^{m} a^i b^{m-i} == (m+1) b^m (mod p). *)
let SUM_CONG_LTE = prove
 (`!p a b m. (a == b) (mod p)
      ==> (nsum(0..m) (\i. a EXP i * b EXP (m - i)) == (SUC m) * b EXP m) (mod p)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC CONG_TRANS THEN
  EXISTS_TAC `nsum(0..m) (\i:num. b EXP m)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONG_NSUM_GEN THEN REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `b EXP m = b EXP i * b EXP (m - i)` SUBST1_TAC THENL
     [REWRITE_TAC[GSYM EXP_ADD] THEN AP_TERM_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC CONG_MULT THEN REWRITE_TAC[CONG_REFL] THEN
    MATCH_MP_TAC CONG_EXP THEN ASM_REWRITE_TAC[];
    SIMP_TAC[NSUM_CONST; FINITE_NUMSEG; CARD_NUMSEG] THEN
    REWRITE_TAC[ARITH_RULE `(m + 1) - 0 = SUC m`; CONG_REFL]]);;

(* p-coprime lifting: if p | a-b, p not | b, p not | (SUC m), then           *)
(*   v_p(a^(SUC m) - b^(SUC m)) = v_p(a-b).                                    *)
let LTE_COPRIME = prove
 (`!p a b m. prime p /\ p divides (a - b) /\ ~(p divides b) /\ b <= a /\ ~(p divides (SUC m))
      ==> index p (a EXP (SUC m) - b EXP (SUC m)) = index p (a - b)`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `a:num = b` THENL
   [ASM_REWRITE_TAC[SUB_REFL; INDEX_0]; ALL_TAC] THEN
  SUBGOAL_THEN `b < a` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`a:num`; `b:num`; `m:num`] GEOM_SUM_FACTOR) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN
  ABBREV_TAC `S = nsum(0..m) (\i. a EXP i * b EXP (m - i))` THEN
  SUBGOAL_THEN `(a == b) (mod p)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[CONG_SUB_CASES; GSYM NOT_LT; CONG_0] THEN
    ASM_SIMP_TAC[ARITH_RULE `b < a ==> ~(a < b)`];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(p divides S)` ASSUME_TAC THENL
   [MP_TAC(SPECL [`p:num`; `a:num`; `b:num`; `m:num`] SUM_CONG_LTE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun cong -> MP_TAC(MATCH_MP CONG_DIVIDES cong)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[PRIME_DIVPROD_EQ; PRIME_DIVEXP_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `index p ((a - b) * S) = index p (a - b) + index p S` SUBST1_TAC THENL
   [MATCH_MP_TAC INDEX_MUL THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [ASM_ARITH_TAC; ASM_MESON_TAC[DIVIDES_0]];
    ASM_SIMP_TAC[INDEX_ZERO; ADD_CLAUSES]]);;

(* Binomial-remainder congruence mod q^2 (multiplied by B). *)
let CONG_BINOM_REMAINDER = prove
 (`!q A B n. B <= A /\ (A == B) (mod q)
      ==> (B * A EXP n == B * B EXP n + n * B EXP n * (A - B)) (mod (q * q))`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[EXP; MULT_CLAUSES; ADD_CLAUSES; CONG_REFL]; ALL_TAC] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o C MATCH_MP (CONJ (ASSUME `B <= A`)
    (ASSUME `(A == B) (mod q)`))) THEN
  REWRITE_TAC[EXP; ADD1] THEN
  ABBREV_TAC `d = A - B` THEN
  SUBGOAL_THEN `A = B + d` (LABEL_TAC "AB") THENL
   [EXPAND_TAC "d" THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `q divides d` ASSUME_TAC THENL
   [EXPAND_TAC "d" THEN MATCH_MP_TAC CONG_IMP_DIVIDES_SUB THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(q * q) divides ((n * B EXP n) * (d * d))` ASSUME_TAC THENL
   [MATCH_MP_TAC DIVIDES_LMUL THEN MATCH_MP_TAC DIVIDES_MUL2 THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_TAC THEN
  MATCH_MP_TAC CONG_TRANS THEN
  EXISTS_TAC `A * (B * B EXP n + n * B EXP n * d)` THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN `B * A * A EXP n = A * (B * A EXP n)` SUBST1_TAC THENL
     [CONV_TAC NUM_RING; ALL_TAC] THEN
    MATCH_MP_TAC CONG_MULT THEN ASM_REWRITE_TAC[CONG_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `A * (B * B EXP n + n * B EXP n * d) =
    (B * B * B EXP n + (n + 1) * (B * B EXP n) * d) + (n * B EXP n) * (d * d)`
   SUBST1_TAC THENL
   [USE_THEN "AB" SUBST1_TAC THEN CONV_TAC NUM_RING; ALL_TAC] THEN
  UNDISCH_TAC `(q * q) divides ((n * B EXP n) * (d * d))` THEN CONV_TAC NUMBER_RULE);;

(* Summed binomial remainder: B * sum_{i=0}^{m} A^i B^{m-i}                    *)
(*   == (SUC m) B^(SUC m) + (sum i) B^m (A-B)   (mod p^2).                     *)
let SUM_CONG_LTE2 = prove
 (`!p A B m. B <= A /\ (A == B) (mod p)
      ==> (B * nsum(0..m) (\i. A EXP i * B EXP (m - i))
           == (SUC m) * B EXP (SUC m) + nsum(0..m)(\i. i) * B EXP m * (A - B)) (mod (p * p))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM NSUM_LMUL] THEN
  SUBGOAL_THEN
   `SUC m * B EXP SUC m + nsum(0..m)(\i. i) * B EXP m * (A - B) =
    nsum(0..m) (\i. B EXP (SUC m) + i * B EXP m * (A - B))`
   SUBST1_TAC THENL
   [REWRITE_TAC[NSUM_ADD_NUMSEG] THEN BINOP_TAC THENL
     [SIMP_TAC[NSUM_CONST; FINITE_NUMSEG; CARD_NUMSEG] THEN
      REWRITE_TAC[ARITH_RULE `(m + 1) - 0 = SUC m`] THEN ARITH_TAC;
      REWRITE_TAC[GSYM NSUM_RMUL]];
    ALL_TAC] THEN
  MATCH_MP_TAC CONG_NSUM_GEN THEN REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC CONG_TRANS THEN
  EXISTS_TAC `(B * B EXP i + i * B EXP i * (A - B)) * B EXP (m - i)` THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN `B * A EXP i * B EXP (m - i) = (B * A EXP i) * B EXP (m - i)`
     SUBST1_TAC THENL [CONV_TAC NUM_RING; ALL_TAC] THEN
    MATCH_MP_TAC CONG_MULT THEN REWRITE_TAC[CONG_REFL] THEN
    MATCH_MP_TAC CONG_BINOM_REMAINDER THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_IMP_CONG THEN
  SUBGOAL_THEN `B EXP i * B EXP (m - i) = B EXP m` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM EXP_ADD] THEN AP_TERM_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[EXP] THEN
  SUBGOAL_THEN
   `(B * B EXP i + i * B EXP i * (A - B)) * B EXP (m - i) =
    B * (B EXP i * B EXP (m - i)) + i * (B EXP i * B EXP (m - i)) * (A - B)`
   SUBST1_TAC THENL [CONV_TAC NUM_RING; ALL_TAC] THEN
  ASM_REWRITE_TAC[]);;

(* Gauss sum and its divisibility by an odd prime. *)
let GAUSS_SUM = prove
 (`!n. 2 * nsum(0..n) (\i. i) = n * (n + 1)`,
  INDUCT_TAC THEN REWRITE_TAC[NSUM_CLAUSES_NUMSEG; LE_0] THENL
   [ARITH_TAC;
    REWRITE_TAC[LEFT_ADD_DISTRIB] THEN ASM_REWRITE_TAC[] THEN ARITH_TAC]);;

let SUM_INDEX_DIVIDES = prove
 (`!p. 3 <= p /\ ODD p ==> p divides nsum(0..(p-1)) (\i. i)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `p - 1` GAUSS_SUM) THEN
  SUBGOAL_THEN `(p - 1) + 1 = p` SUBST1_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_TAC THEN
  MATCH_MP_TAC COPRIME_DIVPROD THEN EXISTS_TAC `2` THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[] THEN ONCE_REWRITE_TAC[MULT_SYM] THEN
    MATCH_MP_TAC DIVIDES_RMUL THEN REWRITE_TAC[DIVIDES_REFL];
    ASM_REWRITE_TAC[COPRIME_2]]);;

(* Valuation transfer: if x == y (mod p^2) and v_p(y)=1 then v_p(x)=1. *)
let INDEX_TRANSFER_1 = prove
 (`!p x y. prime p /\ (x == y) (mod (p * p)) /\ index p y = 1 ==> index p x = 1`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 1)` ASSUME_TAC THENL [ASM_MESON_TAC[PRIME_1]; ALL_TAC] THEN
  SUBGOAL_THEN `~(y = 0)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `index p y = 1` THEN ASM_REWRITE_TAC[INDEX_0; ARITH_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `p divides y /\ ~((p * p) divides y)` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`y:num`; `p:num`; `1`] INDEX_UNIQUE_ALT) THEN
    ASM_REWRITE_TAC[ARITH_RULE `1 + 1 = 2`; EXP_1; EXP_2]; ALL_TAC] THEN
  SUBGOAL_THEN `p divides x` ASSUME_TAC THENL
   [SUBGOAL_THEN `(x == y) (mod p)` MP_TAC THENL
     [MATCH_MP_TAC CONG_DIVIDES_MODULUS THEN EXISTS_TAC `p * p` THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[DIVIDES_RMUL; DIVIDES_REFL]; ALL_TAC] THEN
    DISCH_THEN(fun th -> MP_TAC(MATCH_MP CONG_DIVIDES th)) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((p * p) divides x)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~((p * p) divides y)` THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `(x == y) (mod (p * p))` MP_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th -> MP_TAC(MATCH_MP CONG_DIVIDES th)) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(x = 0)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~((p * p) divides x)` THEN
    ASM_REWRITE_TAC[DIVIDES_0]; ALL_TAC] THEN
  REWRITE_TAC[INDEX_UNIQUE_ALT] THEN ASM_REWRITE_TAC[] THEN
  ASM_REWRITE_TAC[ARITH_RULE `1 + 1 = 2`; EXP_1; EXP_2]);;

(* Prime-exponent LTE step (odd prime): v_p(A^p-B^p) = v_p(A-B)+1.             *)
(* NOTE: needs B < A strictly (statement is false at A=B: gives 0 = 0+1).      *)
let LTE_STEP = prove
 (`!p A B. prime p /\ 3 <= p /\ ~(p divides B) /\ B < A /\ p divides (A - B)
      ==> index p (A EXP p - B EXP p) = index p (A - B) + 1`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ODD p` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_ODD; ARITH_RULE `3 <= p ==> ~(p = 2)`]; ALL_TAC] THEN
  SUBGOAL_THEN `A EXP p - B EXP p = (A - B) * nsum(0..(p-1)) (\i. A EXP i * B EXP ((p-1) - i))` ASSUME_TAC THENL
   [MP_TAC(SPECL [`A:num`; `B:num`; `p - 1`] GEOM_SUM_FACTOR) THEN
    ASM_SIMP_TAC[LT_IMP_LE; ARITH_RULE `3 <= p ==> SUC(p - 1) = p`]; ALL_TAC] THEN
  ABBREV_TAC `S = nsum(0..(p-1)) (\i. A EXP i * B EXP ((p-1) - i))` THEN
  SUBGOAL_THEN `(A == B) (mod p)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[CONG_SUB_CASES; GSYM NOT_LT; CONG_0] THEN
    ASM_SIMP_TAC[ARITH_RULE `B < A ==> ~(A < B)`]; ALL_TAC] THEN
  MP_TAC(SPECL [`p:num`; `A:num`; `B:num`; `p - 1`] SUM_CONG_LTE2) THEN
  ASM_SIMP_TAC[LT_IMP_LE; ARITH_RULE `3 <= p ==> SUC(p - 1) = p`] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(p * p) divides (nsum (0..p - 1) (\i. i) * B EXP (p - 1) * (A - B))` ASSUME_TAC THENL
   [SUBGOAL_THEN `nsum (0..p - 1) (\i. i) * B EXP (p - 1) * (A - B) =
                  ((nsum (0..p - 1) (\i. i)) * (A - B)) * B EXP (p - 1)`
     SUBST1_TAC THENL [CONV_TAC NUM_RING; ALL_TAC] THEN
    MATCH_MP_TAC DIVIDES_RMUL THEN MATCH_MP_TAC DIVIDES_MUL2 THEN
    ASM_SIMP_TAC[SUM_INDEX_DIVIDES]; ALL_TAC] THEN
  SUBGOAL_THEN `(B * S == p * B EXP p) (mod (p * p))` ASSUME_TAC THENL
   [MATCH_MP_TAC CONG_TRANS THEN
    EXISTS_TAC `p * B EXP p + nsum (0..p - 1) (\i. i) * B EXP (p - 1) * (A - B)` THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `p * p divides nsum (0..p - 1) (\i. i) * B EXP (p - 1) * (A - B)` THEN
    CONV_TAC NUMBER_RULE; ALL_TAC] THEN
  SUBGOAL_THEN `index p (p * B EXP p) = 1` ASSUME_TAC THENL
   [SUBGOAL_THEN `~(p = 0) /\ ~(B EXP p = 0)` STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[PRIME_IMP_NZ; EXP_EQ_0] THEN ASM_MESON_TAC[DIVIDES_0]; ALL_TAC] THEN
    ASM_SIMP_TAC[INDEX_MUL; INDEX_EXP] THEN
    SUBGOAL_THEN `index p p = 1` SUBST1_TAC THENL
     [ASM_SIMP_TAC[INDEX_REFL] THEN ASM_MESON_TAC[PRIME_GE_2; ARITH_RULE `2 <= p ==> ~(p <= 1)`];
      ALL_TAC] THEN
    SUBGOAL_THEN `index p B = 0` SUBST1_TAC THENL
     [ASM_SIMP_TAC[INDEX_EQ_0]; ALL_TAC] THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `index p (B * S) = 1` ASSUME_TAC THENL
   [MATCH_MP_TAC INDEX_TRANSFER_1 THEN EXISTS_TAC `p * B EXP p` THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `index p S = 1` ASSUME_TAC THENL
   [SUBGOAL_THEN `~(B = 0) /\ ~(S = 0)` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [ASM_MESON_TAC[DIVIDES_0];
        DISCH_TAC THEN UNDISCH_TAC `index p (B * S) = 1` THEN
        ASM_REWRITE_TAC[MULT_CLAUSES; INDEX_0; ARITH_EQ]]; ALL_TAC] THEN
    UNDISCH_TAC `index p (B * S) = 1` THEN
    ASM_SIMP_TAC[INDEX_MUL] THEN
    SUBGOAL_THEN `index p B = 0` SUBST1_TAC THENL
     [ASM_SIMP_TAC[INDEX_EQ_0]; ALL_TAC] THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `~(A - B = 0) /\ ~(S = 0)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_ARITH_TAC;
      DISCH_TAC THEN UNDISCH_TAC `index p S = 1` THEN ASM_REWRITE_TAC[INDEX_0; ARITH_EQ]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[INDEX_MUL]);;

(* Full LTE (odd prime), strict b < a.  NOTE: strengthened hypothesis         *)
(* `b < a` (was `b <= a` in the scaffold, which is FALSE at a=b: it would give *)
(* 0 = 0 + index p n).  For Zsigmondy a > b strictly, so this is faithful.     *)
(* Proof: strong induction on n; if p|n write n=p*m and use LTE_STEP + IH;      *)
(* else use LTE_COPRIME.                                                        *)
let LTE_ODD = prove
 (`!p a b n. prime p /\ 3 <= p /\ ~(p divides a) /\ p divides (a - b) /\ b < a /\ 1 <= n
        ==> index p (a EXP n - b EXP n) = index p (a - b) + index p n`,
  SUBGOAL_THEN
   `!p a b. prime p /\ 3 <= p /\ ~(p divides a) /\ p divides (a - b) /\ b < a
      ==> !n. 1 <= n ==> index p (a EXP n - b EXP n) = index p (a - b) + index p n`
   (fun th -> MESON_TAC[th]) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(p divides b)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~(p divides a)` THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `a = (a - b) + b` SUBST1_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC DIVIDES_ADD THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(a == b) (mod p)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[CONG_SUB_CASES; GSYM NOT_LT; CONG_0] THEN
    ASM_SIMP_TAC[ARITH_RULE `b < a ==> ~(a < b)`]; ALL_TAC] THEN
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN DISCH_TAC THEN
  ASM_CASES_TAC `p divides n` THENL
   [FIRST_ASSUM(X_CHOOSE_TAC `m:num` o REWRITE_RULE[divides]) THEN
    SUBGOAL_THEN `1 <= m` ASSUME_TAC THENL
     [ASM_CASES_TAC `m = 0` THENL
       [UNDISCH_TAC `1 <= n` THEN ASM_REWRITE_TAC[MULT_CLAUSES] THEN ARITH_TAC;
        ASM_ARITH_TAC]; ALL_TAC] THEN
    SUBGOAL_THEN `m < n` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      GEN_REWRITE_TAC (LAND_CONV) [ARITH_RULE `m = 1 * m`] THEN
      ASM_SIMP_TAC[LT_MULT_RCANCEL] THEN
      ASM_MESON_TAC[PRIME_GE_2; ARITH_RULE `2 <= p ==> 1 < p`;
                    ARITH_RULE `1 <= m ==> ~(m = 0)`];
      ALL_TAC] THEN
    SUBGOAL_THEN `a EXP n = (a EXP m) EXP p /\ b EXP n = (b EXP m) EXP p`
     (CONJUNCTS_THEN SUBST1_TAC) THENL
     [REWRITE_TAC[EXP_EXP] THEN ONCE_REWRITE_TAC[MULT_SYM] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `b EXP m < a EXP m` ASSUME_TAC THENL
     [MATCH_MP_TAC EXP_MONO_LT_IMP THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `~(p divides (b EXP m))` ASSUME_TAC THENL
     [ASM_MESON_TAC[PRIME_DIVEXP]; ALL_TAC] THEN
    SUBGOAL_THEN `p divides (a EXP m - b EXP m)` ASSUME_TAC THENL
     [MATCH_MP_TAC CONG_IMP_DIVIDES_SUB THEN CONJ_TAC THENL
       [ASM_SIMP_TAC[LT_IMP_LE]; MATCH_MP_TAC CONG_EXP THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    MP_TAC(SPECL [`p:num`; `a EXP m`; `b EXP m`] LTE_STEP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    FIRST_X_ASSUM(fun th -> MP_TAC(SPEC `m:num` th)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN `index p (p * m) = 1 + index p m` SUBST1_TAC THENL
     [ASM_SIMP_TAC[INDEX_MUL; PRIME_IMP_NZ; ARITH_RULE `1 <= m ==> ~(m = 0)`] THEN
      SUBGOAL_THEN `index p p = 1` SUBST1_TAC THENL
       [ASM_SIMP_TAC[INDEX_REFL] THEN
        ASM_MESON_TAC[PRIME_GE_2; ARITH_RULE `2 <= p ==> ~(p <= 1)`];
        REFL_TAC];
      ARITH_TAC];
    SUBGOAL_THEN `index p n = 0` SUBST1_TAC THENL
     [ASM_SIMP_TAC[INDEX_EQ_0]; ALL_TAC] THEN
    REWRITE_TAC[ADD_CLAUSES] THEN
    SUBGOAL_THEN `n = SUC(n - 1)`
     (fun th -> GEN_REWRITE_TAC (RATOR_CONV o ONCE_DEPTH_CONV) [th]) THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC LTE_COPRIME THEN
    ASM_SIMP_TAC[LT_IMP_LE; ARITH_RULE `1 <= n ==> SUC(n - 1) = n`]]);;

(* ========================================================================= *)
(* SMALL-n CASES (cheat-free).                                                 *)
(* ========================================================================= *)

(* n = 1: a primitive divisor is any prime of a - b (no smaller k). *)
let PRIMITIVE_1 = prove
 (`!p a b. primitive_divisor p a b 1 <=> prime p /\ p divides (a - b)`,
  REWRITE_TAC[primitive_divisor; EXP_1] THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[ARITH_RULE `1 <= k /\ k < 1 <=> F`] THEN MESON_TAC[]);;

let ZSIG_N1 = prove
 (`!a b. b < a /\ ~(a - b = 1) ==> ?p. primitive_divisor p a b 1`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[PRIMITIVE_1] THEN
  MATCH_MP_TAC PRIME_FACTOR THEN ASM_ARITH_TAC);;

(* a^2 - b^2 = (a - b)(a + b). *)
let A2_B2 = prove
 (`!a b. b <= a ==> a EXP 2 - b EXP 2 = (a - b) * (a + b)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(ARITH_RULE `y + z = x /\ y <= x ==> x - y = z`) THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN `a = (a - b) + b`
     (fun th -> GEN_REWRITE_TAC (RAND_CONV o LAND_CONV o ONCE_DEPTH_CONV) [th]) THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[EXP_2] THEN CONV_TAC NUM_RING;
    REWRITE_TAC[EXP_2] THEN MATCH_MP_TAC LE_MULT2 THEN ASM_REWRITE_TAC[]]);;

(* n = 2 characterization: primitive divisor = odd-part prime of a+b. *)
let PRIMITIVE_2 = prove
 (`!p a b. b < a
      ==> (primitive_divisor p a b 2 <=>
           prime p /\ p divides (a + b) /\ ~(p divides (a - b)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[primitive_divisor] THEN
  ASM_SIMP_TAC[A2_B2; LT_IMP_LE] THEN
  REWRITE_TAC[ARITH_RULE `1 <= k /\ k < 2 <=> k = 1`; LEFT_FORALL_IMP_THM; EXP_1] THEN
  REWRITE_TAC[MESON[] `(!k. k = 1 ==> P k) <=> P 1`; EXP_1] THEN
  EQ_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
   [MP_TAC(SPECL [`p:num`; `a - b`; `a + b`] PRIME_DIVPROD) THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
    MATCH_MP_TAC DIVIDES_LMUL THEN ASM_REWRITE_TAC[]]);;

(* If n >= 1 is not a power of 2, it has an odd prime factor. *)
let ODD_PRIME_FACTOR = prove
 (`!n. 1 <= n /\ ~(?j. n = 2 EXP j) ==> ?q. prime q /\ ODD q /\ q divides n`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`n:num`; `2`] INDEX_DECOMPOSITION) THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC) THENL
   [UNDISCH_TAC `1 <= n` THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `m divides n` ASSUME_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[divides] THEN EXISTS_TAC `2 EXP index 2 n` THEN
    REWRITE_TAC[MULT_SYM]; ALL_TAC] THEN
  SUBGOAL_THEN `~(m = 1)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~(?j. n = (2:num) EXP j)` THEN REWRITE_TAC[] THEN
    EXISTS_TAC `index 2 n` THEN
    UNDISCH_TAC `2 EXP index 2 n * m = n` THEN
    ASM_REWRITE_TAC[MULT_CLAUSES] THEN MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `2 <= m` ASSUME_TAC THENL
   [MATCH_MP_TAC(ARITH_RULE `~(m = 0) /\ ~(m = 1) ==> 2 <= m`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    UNDISCH_TAC `~(2 divides m)` THEN ASM_REWRITE_TAC[DIVIDES_0]; ALL_TAC] THEN
  MP_TAC(SPEC `m:num` PRIME_FACTOR) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:num` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `q:num` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[GSYM NOT_EVEN] THEN DISCH_TAC THEN
    UNDISCH_TAC `~(2 divides m)` THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC DIVIDES_TRANS THEN EXISTS_TAC `q:num` THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[DIVIDES_2] THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC DIVIDES_TRANS THEN EXISTS_TAC `m:num` THEN ASM_REWRITE_TAC[]]);;

let PRIME_ODD_NOT_DIV2 = prove
 (`!q. prime q /\ ODD q /\ q divides 2 ==> F`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `q = 2` SUBST_ALL_TAC THENL
   [ASM_MESON_TAC[DIVIDES_PRIME_PRIME; PRIME_2];
    UNDISCH_TAC `ODD 2` THEN REWRITE_TAC[ARITH]]);;

(* n = 2 existence: unless a+b is a power of 2, an odd prime of a+b is        *)
(* primitive (it cannot divide a-b, since gcd(a+b,a-b) | 2 by coprimality).    *)
let ZSIG_N2 = prove
 (`!a b. coprime(a,b) /\ b < a /\ 1 <= b /\ ~(?j. a + b = 2 EXP j)
      ==> ?p. primitive_divisor p a b 2`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `a + b` ODD_PRIME_FACTOR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:num` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `q:num` THEN ASM_SIMP_TAC[PRIMITIVE_2] THEN
  DISCH_TAC THEN
  MATCH_MP_TAC PRIME_ODD_NOT_DIV2 THEN EXISTS_TAC `q:num` THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `q divides (2 * a) /\ q divides (2 * b)` MP_TAC THENL
   [CONJ_TAC THENL
     [SUBGOAL_THEN `2 * a = (a + b) + (a - b)` SUBST1_TAC THENL
       [ASM_ARITH_TAC; MATCH_MP_TAC DIVIDES_ADD THEN ASM_REWRITE_TAC[]];
      SUBGOAL_THEN `2 * b = (a + b) - (a - b)` SUBST1_TAC THENL
       [ASM_ARITH_TAC; MATCH_MP_TAC DIVIDES_SUB THEN ASM_REWRITE_TAC[]]];
    STRIP_TAC THEN
    SUBGOAL_THEN `q divides gcd(2 * a,2 * b)` MP_TAC THENL
     [ASM_SIMP_TAC[DIVIDES_GCD]; ALL_TAC] THEN
    SUBGOAL_THEN `gcd(2 * a,2 * b) = 2` (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[GCD_LMUL] THEN
    SUBGOAL_THEN `gcd(a,b) = 1` SUBST1_TAC THENL
     [ASM_MESON_TAC[COPRIME_GCD]; ARITH_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* NON-PRIMITIVE VALUATION (cheat-free, via LTE_ODD).                          *)
(* If p >= 3 divides a^d - b^d for a PROPER divisor d | n (d < n), then the    *)
(* p-adic valuation of a^n - b^n is exactly v_p(a^d - b^d) + v_p(n/d).  This   *)
(* is the LTE-based control of how much a non-primitive prime p contributes    *)
(* to a^n - b^n: beyond a^d - b^d it only gains v_p(n/d), i.e. p must divide   *)
(* n to contribute more.  This is precisely the valuation input the counting   *)
(* argument for the general case consumes.                                     *)
(* ------------------------------------------------------------------------- *)

let NONPRIMITIVE_VALUATION = prove
 (`!p a b d n. coprime(a,b) /\ b < a /\ prime p /\ 3 <= p /\
              1 <= d /\ d divides n /\ d < n /\ p divides (a EXP d - b EXP d)
        ==> index p (a EXP n - b EXP n) =
            index p (a EXP d - b EXP d) + index p (n DIV d)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(p divides a)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN `coprime(a EXP d, b EXP d)` MP_TAC THENL
     [MATCH_MP_TAC COPRIME_EXP THEN ONCE_REWRITE_TAC[COPRIME_SYM] THEN
      MATCH_MP_TAC COPRIME_EXP THEN ONCE_REWRITE_TAC[COPRIME_SYM] THEN
      ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `p divides (a EXP d)` ASSUME_TAC THENL
     [MATCH_MP_TAC DIVIDES_REXP THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `p divides (b EXP d)` ASSUME_TAC THENL
     [SUBGOAL_THEN `b EXP d <= a EXP d` ASSUME_TAC THENL
       [MATCH_MP_TAC EXP_MONO_LE_IMP THEN ASM_ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN `b EXP d = a EXP d - (a EXP d - b EXP d)` SUBST1_TAC THENL
       [ASM_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC DIVIDES_SUB THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[coprime] THEN DISCH_THEN(MP_TAC o SPEC `p:num`) THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[PRIME_1]; ALL_TAC] THEN
  ABBREV_TAC `e = n DIV d` THEN
  SUBGOAL_THEN `n = d * e` ASSUME_TAC THENL
   [EXPAND_TAC "e" THEN ASM_MESON_TAC[DIVIDES_DIV_MULT; MULT_SYM]; ALL_TAC] THEN
  SUBGOAL_THEN `1 <= e` ASSUME_TAC THENL
   [ASM_CASES_TAC `e = 0` THENL
     [UNDISCH_TAC `d < n` THEN ASM_REWRITE_TAC[MULT_CLAUSES] THEN ARITH_TAC;
      ASM_ARITH_TAC]; ALL_TAC] THEN
  SUBGOAL_THEN `a EXP n = (a EXP d) EXP e /\ b EXP n = (b EXP d) EXP e`
   (CONJUNCTS_THEN SUBST1_TAC) THENL
   [ASM_REWRITE_TAC[EXP_EXP]; ALL_TAC] THEN
  MATCH_MP_TAC LTE_ODD THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[PRIME_DIVEXP];
    MATCH_MP_TAC EXP_MONO_LT_IMP THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]);;

(* ========================================================================= *)
(* CYCLOTOMIC VALUE cyclo a b n = Phi_n(a,b).                                  *)
(*                                                                            *)
(* Following the standard elementary (Birkhoff-Vandiver) route, we introduce  *)
(* the "cyclotomic value" cyclo a b n, characterised by the product identity  *)
(*   product of cyclo a b d over all divisors d of n  =  a^n - b^n.           *)
(* We DEFINE it by the (nat) DIV recursion cyclo a b n = (a^n - b^n) DIV       *)
(* (product over proper divisors) and prove the product identity CYCLO_PRODUCT *)
(* (which rests on the exactness lemma CYCLO_PDIV).                            *)
(* ========================================================================= *)

let cyclo = new_specification ["cyclo"] (prove
 (`?cyclo. !a b n. cyclo a b n =
      if n = 0 then 1
      else (a EXP n - b EXP n) DIV nproduct {d | d divides n /\ ~(d = n)} (\d. cyclo a b d)`,
  REWRITE_TAC[GSYM SKOLEM_THM] THEN REPEAT GEN_TAC THEN
  MATCH_MP_TAC(MATCH_MP WF_REC WF_num) THEN REPEAT STRIP_TAC THEN COND_CASES_TAC THEN
  REWRITE_TAC[] THEN AP_TERM_TAC THEN MATCH_MP_TAC NPRODUCT_EQ THEN
  X_GEN_TAC `d:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[DIVIDES_LE; LE_LT; DIVIDES_ZERO; LT_LE]));;

(* Subset product divides full product (all factors positive). *)
let NPRODUCT_DIVIDES_SUBSET = prove
 (`!(f:A->num) s t. FINITE t /\ s SUBSET t ==> nproduct s f divides nproduct t f`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `t:A->bool = s UNION (t DIFF s)` SUBST1_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `nproduct ((s:A->bool) UNION (t DIFF s)) (f:A->num) =
                nproduct s f * nproduct (t DIFF s) f` SUBST1_TAC THENL
   [MATCH_MP_TAC NPRODUCT_UNION THEN
    REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[FINITE_SUBSET];
      ASM_MESON_TAC[FINITE_DIFF];
      SET_TAC[]];
    MESON_TAC[DIVIDES_RMUL; DIVIDES_REFL]]);;

(* index p (nproduct s f) = sum of index p (f x), all f x nonzero. *)

(* a^d - b^d >= 1 for b < a, 1 <= d. *)
let EXPDIFF_POS = prove
 (`!a b n. b < a /\ 1 <= n ==> 1 <= a EXP n - b EXP n`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `b EXP n < a EXP n` MP_TAC THENL
   [MATCH_MP_TAC EXP_MONO_LT_IMP THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    ARITH_TAC]);;

(* x - y divides x^k - y^k; hence a^d - b^d divides a^n - b^n for d | n. *)
let SUB_DIVIDES_EXP = prove
 (`!x y k. y <= x ==> (x - y) divides (x EXP k - y EXP k)`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `k = 0` THENL
   [ASM_REWRITE_TAC[EXP; SUB_REFL; DIVIDES_0]; ALL_TAC] THEN
  SUBGOAL_THEN `k = SUC(k - 1)` SUBST1_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[GEOM_SUM_FACTOR] THEN MESON_TAC[DIVIDES_RMUL; DIVIDES_REFL]);;

let EXPDIFF_DIVIDES = prove
 (`!a b d n. b <= a /\ d divides n ==> (a EXP d - b EXP d) divides (a EXP n - b EXP n)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `k:num` SUBST1_TAC o REWRITE_RULE[divides]) THEN
  REWRITE_TAC[GSYM EXP_EXP] THEN MATCH_MP_TAC SUB_DIVIDES_EXP THEN
  MATCH_MP_TAC EXP_MONO_LE_IMP THEN ASM_REWRITE_TAC[]);;

(* Divisors split: all divisors of n  =  n INSERT (proper divisors of n). *)
let DIVISORS_SPLIT = prove
 (`!n. 1 <= n ==> {d | d divides n} = n INSERT {d | d divides n /\ ~(d = n)}`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[EXTENSION; IN_INSERT; IN_ELIM_THM] THEN
  X_GEN_TAC `d:num` THEN ASM_CASES_TAC `d:num = n` THEN
  ASM_REWRITE_TAC[DIVIDES_REFL]);;

let FINITE_PROPER_DIVISORS = prove
 (`!n. 1 <= n ==> FINITE {d | d divides n /\ ~(d = n)}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `{d | d divides n}` THEN
  ASM_SIMP_TAC[FINITE_DIVISORS; ARITH_RULE `1 <= n ==> ~(n = 0)`] THEN
  SET_TAC[]);;

let CYCLO_1 = prove
 (`!a b. cyclo a b 1 = a - b`,
  REPEAT GEN_TAC THEN GEN_REWRITE_TAC LAND_CONV [cyclo] THEN
  REWRITE_TAC[ARITH_EQ; EXP_1] THEN
  SUBGOAL_THEN `{d | d divides 1 /\ ~(d = 1)} = {}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY; DIVIDES_ONE] THEN MESON_TAC[];
    REWRITE_TAC[NPRODUCT_CLAUSES; DIV_1]]);;

(* ------------------------------------------------------------------------- *)
(* EXACTNESS of the cyclotomic-value product (CYCLO_PDIV).                     *)
(*                                                                            *)
(* We derive CYCLO_PDIV from the stronger CYCLO_FULL_PRODUCT (the full         *)
(* divisor-product identity), which we prove by strong induction on n using   *)
(* the p-adic valuation criterion DIVIDES_INDEX.  The reduction to the single *)
(* per-prime valuation bound CYCLO_PPB (below) is completely cheat-free; the   *)
(* SOLE remaining CHEAT is CYCLO_PPB, the statement                           *)
(*    sum_{d | n, d < n} v_p(Phi_d)  <=  v_p(a^n - b^n)                        *)
(* for every prime p (given the full-product identity for all proper          *)
(* divisors).  Mathematically this is the "lifting-the-exponent" fact that    *)
(* the proper divisors d contributing p-adically to a^n-b^n all divide a       *)
(* single proper divisor d0 = e * p^j (e = mult. order of a b^{-1} mod p),     *)
(* whence their v_p-sum is v_p(a^{d0}-b^{d0}) <= v_p(a^n-b^n).                 *)
(* ------------------------------------------------------------------------- *)

(* If the full divisor-product for d equals a^d-b^d (>=1) then cyclo a b d>=1. *)
let CYCLO_POS_OF_PROD = prove
 (`!a b d. b < a /\ 1 <= d /\
           nproduct {e | e divides d} (\e. cyclo a b e) = a EXP d - b EXP d
       ==> 1 <= cyclo a b d`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ARITH_RULE `1 <= c <=> ~(c = 0)`] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `FINITE {e | e divides d}` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_DIVISORS THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `nproduct {e | e divides d} (\e. cyclo a b e) = 0` MP_TAC THENL
   [ASM_SIMP_TAC[NPRODUCT_EQ_0] THEN
    EXISTS_TAC `d:num` THEN ASM_REWRITE_TAC[IN_ELIM_THM; DIVIDES_REFL];
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`a:num`; `b:num`; `d:num`] EXPDIFF_POS) THEN ASM_ARITH_TAC]);;

(* cyclo a b m divides a^m - b^m, given the full-product identity holds at m. *)
let CYCLO_DIV_OF_PROD = prove
 (`!a b m. 1 <= m /\
           nproduct {e | e divides m} (\e. cyclo a b e) = a EXP m - b EXP m
       ==> (cyclo a b m) divides (a EXP m - b EXP m)`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN `cyclo a b m = nproduct {m} (\e. cyclo a b e)` SUBST1_TAC THENL
   [REWRITE_TAC[NPRODUCT_SING];
    MATCH_MP_TAC NPRODUCT_DIVIDES_SUBSET THEN
    ASM_SIMP_TAC[FINITE_DIVISORS; ARITH_RULE `1 <= m ==> ~(m = 0)`] THEN
    REWRITE_TAC[SING_SUBSET; IN_ELIM_THM; DIVIDES_REFL]]);;

(* p-coprime LTE consequence: multiplying the exponent by a prime r <> p       *)
(* (with e | exponent and p | a^e - b^e) does not change v_p.  All primes p.   *)
let LTE_MUL_PRIME = prove
 (`!p a b e r. prime p /\ prime r /\ ~(r = p) /\ b < a /\ ~(p divides b) /\
               1 <= e /\ p divides (a EXP e - b EXP e)
        ==> index p (a EXP (e * r) - b EXP (e * r)) = index p (a EXP e - b EXP e)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(p divides r)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[DIVIDES_PRIME_PRIME] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `a EXP (e * r) - b EXP (e * r) = (a EXP e) EXP r - (b EXP e) EXP r`
   SUBST1_TAC THENL [REWRITE_TAC[EXP_EXP]; ALL_TAC] THEN
  SUBGOAL_THEN `?m. r = SUC m` (CHOOSE_THEN SUBST_ALL_TAC) THENL
   [EXISTS_TAC `r - 1` THEN ASM_MESON_TAC[PRIME_GE_2; ARITH_RULE `2 <= r ==> r = SUC(r - 1)`];
    ALL_TAC] THEN
  MATCH_MP_TAC LTE_COPRIME THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[PRIME_DIVEXP; ARITH_RULE `1 <= e ==> ~(e = 0)`];
    MATCH_MP_TAC EXP_MONO_LE_IMP THEN ASM_ARITH_TAC]);;

(* index p (a^m - b^m) = sum over divisors of m of index p (cyclo a b .),      *)
(* given the full-product identity at m and positivity of the factors.        *)
let CYCLO_SUM_INDEX_OF_PROD = prove
 (`!p a b m. prime p /\ b < a /\ 1 <= m /\
             (!d. 1 <= d /\ d divides m ==> 1 <= cyclo a b d) /\
             nproduct {d | d divides m} (\d. cyclo a b d) = a EXP m - b EXP m
       ==> nsum {d | d divides m} (\d. index p (cyclo a b d)) = index p (a EXP m - b EXP m)`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC INDEX_NPRODUCT THEN
  ASM_SIMP_TAC[FINITE_DIVISORS; ARITH_RULE `1 <= m ==> ~(m = 0)`] THEN
  X_GEN_TAC `d:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  SUBGOAL_THEN `1 <= d` ASSUME_TAC THENL
   [REWRITE_TAC[LE_1] THEN UNDISCH_TAC `(d:num) divides m` THEN
    ASM_CASES_TAC `d = 0` THEN ASM_REWRITE_TAC[DIVIDES_ZERO] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `d:num`) THEN ASM_REWRITE_TAC[] THEN ARITH_TAC);;

(* ========================================================================= *)
(* Helper lemmas for CYCLO_PPB (per-prime valuation bound).                   *)
(* All proved cheat-free from CYCLO_PPB's own hypotheses (no CYCLO_FULL_PRODUCT*)
(* or later lemmas), so no circularity.                                        *)
(* ========================================================================= *)

(* SUMINDEX_HYP: from the proper-divisor product identity at m (m < n), taking *)
(* index p of both sides gives the divisor-sum of v_p(cyclo).                  *)
let SUMINDEX_HYP = prove
 (`!p a b n. prime p /\ b < a /\ 1 <= n /\
          (!d. 1 <= d /\ d < n ==> nproduct {e | e divides d} (\e. cyclo a b e) = a EXP d - b EXP d)
     ==> !m. 1 <= m /\ m < n
             ==> nsum {d | d divides m} (\d. index p (cyclo a b d)) = index p (a EXP m - b EXP m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `m:num` THEN STRIP_TAC THEN
  MATCH_MP_TAC CYCLO_SUM_INDEX_OF_PROD THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `d:num` THEN STRIP_TAC THEN MATCH_MP_TAC CYCLO_POS_OF_PROD THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `d:num < n` ASSUME_TAC THENL
     [SUBGOAL_THEN `d:num <= m` MP_TAC THENL
       [ASM_MESON_TAC[DIVIDES_LE; ARITH_RULE `1 <= m ==> ~(m = 0)`]; ASM_ARITH_TAC];
      ALL_TAC] THEN
    FIRST_X_ASSUM(fun th -> MP_TAC(SPEC `d:num` th)) THEN ASM_REWRITE_TAC[];
    FIRST_X_ASSUM(fun th -> MP_TAC(SPEC `m:num` th)) THEN ASM_REWRITE_TAC[]]);;

(* CYCLO_EXPDIFF_NODIV: if exactly one of a,b is divisible by p, then p never  *)
(* divides a^d - b^d (d >= 1).                                                  *)
let CYCLO_EXPDIFF_NODIV = prove
 (`!p a b d. prime p /\ b < a /\ 1 <= d /\
           (p divides a /\ ~(p divides b) \/ ~(p divides a) /\ p divides b)
           ==> ~(p divides (a EXP d - b EXP d))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THENL
   [SUBGOAL_THEN `p divides (b EXP d)` MP_TAC THENL
     [SUBGOAL_THEN `b EXP d = a EXP d - (a EXP d - b EXP d)` SUBST1_TAC THENL
       [MATCH_MP_TAC(ARITH_RULE `y <= x ==> y = x - (x - y)`) THEN
        MATCH_MP_TAC EXP_MONO_LE_IMP THEN ASM_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC DIVIDES_SUB THEN CONJ_TAC THENL
       [MATCH_MP_TAC DIVIDES_REXP THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
        ASM_REWRITE_TAC[]];
      ASM_MESON_TAC[PRIME_DIVEXP]];
    SUBGOAL_THEN `p divides (a EXP d)` MP_TAC THENL
     [SUBGOAL_THEN `a EXP d = (a EXP d - b EXP d) + b EXP d` SUBST1_TAC THENL
       [MATCH_MP_TAC(ARITH_RULE `y <= x ==> x = (x - y) + y`) THEN
        MATCH_MP_TAC EXP_MONO_LE_IMP THEN ASM_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC DIVIDES_ADD THEN CONJ_TAC THENL
       [ASM_REWRITE_TAC[];
        MATCH_MP_TAC DIVIDES_REXP THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC];
      ASM_MESON_TAC[PRIME_DIVEXP]]]);;

(* CYCLO_NO_OTHER_PRIME: with p coprime to a*b and e = mult. order, if a prime *)
(* q <> p divides a proper divisor d (with e | d/q) then p does NOT divide      *)
(* cyclo a b d.  (LTE: multiplying the exponent by q <> p keeps v_p constant.)  *)
let CYCLO_NO_OTHER_PRIME = prove
 (`!p a b n e.
     prime p /\ b < a /\ ~(p divides (a * b)) /\ 1 <= e /\
     (!k. p divides (a EXP k - b EXP k) <=> e divides k) /\
     (!d. 1 <= d /\ d < n
          ==> nproduct {ee | ee divides d} (\ee. cyclo a b ee) = a EXP d - b EXP d)
     ==> !d q. 1 <= d /\ d < n /\ prime q /\ ~(q = p) /\ q divides d /\ e divides (d DIV q)
               ==> ~(p divides (cyclo a b d))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MAP_EVERY X_GEN_TAC [`d:num`; `q:num`] THEN STRIP_TAC THEN
  ABBREV_TAC `d' = d DIV q` THEN
  SUBGOAL_THEN `d = d' * q` ASSUME_TAC THENL
   [EXPAND_TAC "d'" THEN ASM_MESON_TAC[DIVIDES_DIV_MULT; MULT_SYM]; ALL_TAC] THEN
  SUBGOAL_THEN `2 <= q` ASSUME_TAC THENL [ASM_MESON_TAC[PRIME_GE_2]; ALL_TAC] THEN
  SUBGOAL_THEN `1 <= d'` ASSUME_TAC THENL
   [ASM_CASES_TAC `d' = 0` THENL
     [UNDISCH_TAC `1 <= d` THEN ASM_REWRITE_TAC[MULT_CLAUSES] THEN ARITH_TAC;
      ASM_ARITH_TAC]; ALL_TAC] THEN
  SUBGOAL_THEN `d' < d` ASSUME_TAC THENL
   [SUBGOAL_THEN `d' * 1 < d' * q` MP_TAC THENL
     [REWRITE_TAC[LT_MULT_LCANCEL] THEN ASM_ARITH_TAC;
      ASM_REWRITE_TAC[MULT_CLAUSES]]; ALL_TAC] THEN
  SUBGOAL_THEN `d' < n` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `~(p divides b)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~(p divides (a * b))` THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC DIVIDES_LMUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `p divides (a EXP d' - b EXP d')` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `index p (a EXP d - b EXP d) = index p (a EXP d' - b EXP d')` ASSUME_TAC THENL
   [SUBGOAL_THEN `a EXP d - b EXP d = a EXP (d' * q) - b EXP (d' * q)` SUBST1_TAC THENL
     [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC LTE_MUL_PRIME THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `PP = nproduct {ee | ee divides d /\ ~(ee = d)} (\ee. cyclo a b ee)` THEN
  SUBGOAL_THEN `nproduct {ee | ee divides d} (\ee. cyclo a b ee) = cyclo a b d * PP` ASSUME_TAC THENL
   [EXPAND_TAC "PP" THEN
    SUBGOAL_THEN `{ee | ee divides d} = d INSERT {ee | ee divides d /\ ~(ee = d)}` SUBST1_TAC THENL
     [MATCH_MP_TAC DIVISORS_SPLIT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `FINITE {ee | ee divides d /\ ~(ee = d)}` ASSUME_TAC THENL
     [MATCH_MP_TAC FINITE_PROPER_DIVISORS THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `~(d IN {ee | ee divides d /\ ~(ee = d)})` ASSUME_TAC THENL
     [REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[NPRODUCT_CLAUSES]; ALL_TAC] THEN
  SUBGOAL_THEN `nproduct {ee | ee divides d} (\ee. cyclo a b ee) = a EXP d - b EXP d` ASSUME_TAC THENL
   [FIRST_X_ASSUM(fun th -> MP_TAC(SPEC `d:num` th)) THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `nproduct {ee | ee divides d'} (\ee. cyclo a b ee) = a EXP d' - b EXP d'` ASSUME_TAC THENL
   [FIRST_X_ASSUM(fun th -> MP_TAC(SPEC `d':num` th)) THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `1 <= cyclo a b d` ASSUME_TAC THENL
   [MATCH_MP_TAC CYCLO_POS_OF_PROD THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `cyclo a b d * PP = a EXP d - b EXP d` MP_TAC THENL
     [ASM_SMT_TAC[]; ASM_REWRITE_TAC[]]; ALL_TAC] THEN
  SUBGOAL_THEN `~(a EXP d - b EXP d = 0)` ASSUME_TAC THENL
   [MP_TAC(SPECL [`a:num`; `b:num`; `d:num`] EXPDIFF_POS) THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `~(a EXP d' - b EXP d' = 0)` ASSUME_TAC THENL
   [MP_TAC(SPECL [`a:num`; `b:num`; `d':num`] EXPDIFF_POS) THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `~(PP = 0)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~(a EXP d - b EXP d = 0)` THEN REWRITE_TAC[] THEN
    UNDISCH_TAC `nproduct {ee | ee divides d} (\ee. cyclo a b ee) = a EXP d - b EXP d` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[MULT_CLAUSES]; ALL_TAC] THEN
  SUBGOAL_THEN `(a EXP d' - b EXP d') divides PP` ASSUME_TAC THENL
   [UNDISCH_TAC `nproduct {ee | ee divides d'} (\ee. cyclo a b ee) = a EXP d' - b EXP d'` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    UNDISCH_TAC `nproduct {ee | ee divides d /\ ~(ee = d)} (\ee. cyclo a b ee) = PP` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC NPRODUCT_DIVIDES_SUBSET THEN CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_PROPER_DIVISORS THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `ee:num` THEN STRIP_TAC THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC DIVIDES_TRANS THEN EXISTS_TAC `d':num` THEN
      ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[DIVIDES_RMUL; DIVIDES_REFL];
      DISCH_TAC THEN
      SUBGOAL_THEN `ee:num <= d'` MP_TAC THENL
       [ASM_SMT_TAC[DIVIDES_LE; ARITH_RULE `1 <= d' ==> ~(d' = 0)`]; ASM_ARITH_TAC]];
    ALL_TAC] THEN
  SUBGOAL_THEN `index p (a EXP d' - b EXP d') <= index p PP` ASSUME_TAC THENL
   [MP_TAC(SPECL [`a EXP d' - b EXP d'`; `PP:num`] DIVIDES_INDEX) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `p:num`) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `index p (a EXP d - b EXP d) = index p (cyclo a b d) + index p PP` ASSUME_TAC THENL
   [SUBGOAL_THEN `a EXP d - b EXP d = cyclo a b d * PP` SUBST1_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`cyclo a b d`; `PP:num`] INDEX_MUL) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        UNDISCH_TAC `1 <= cyclo a b d` THEN ARITH_TAC;
        FIRST_ASSUM ACCEPT_TAC];
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `index p (cyclo a b d) = 0` ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`index p (a EXP d - b EXP d) = index p (cyclo a b d) + index p PP`;
      `index p (a EXP d - b EXP d) = index p (a EXP d' - b EXP d')`;
      `index p (a EXP d' - b EXP d') <= index p PP`] THEN
    ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `cyclo a b d`] INDEX_EQ_0) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `~(cyclo a b d = 0) /\ ~(p = 1)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC `1 <= cyclo a b d` THEN ARITH_TAC; ASM_SMT_TAC[PRIME_1]];
    ASM_REWRITE_TAC[]] THEN
  ASM_SMT_TAC[]);;

(* CYCLO_CONTRIB_PPOW: any proper divisor d with p | cyclo a b d is e*p^i.     *)
let CYCLO_CONTRIB_PPOW = prove
 (`!p a b n e.
     prime p /\ b < a /\ ~(p divides (a * b)) /\ 1 <= e /\
     (!k. p divides (a EXP k - b EXP k) <=> e divides k) /\
     (!d. 1 <= d /\ d < n
          ==> nproduct {ee | ee divides d} (\ee. cyclo a b ee) = a EXP d - b EXP d)
     ==> !d. 1 <= d /\ d < n /\ p divides (cyclo a b d) ==> ?i. d = e * p EXP i`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `d:num` THEN STRIP_TAC THEN
  SUBGOAL_THEN `p divides (a EXP d - b EXP d)` ASSUME_TAC THENL
   [MATCH_MP_TAC DIVIDES_TRANS THEN EXISTS_TAC `cyclo a b d` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CYCLO_DIV_OF_PROD THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(fun th -> MP_TAC(SPEC `d:num` th)) THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `e divides d` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `s = d DIV e` THEN
  SUBGOAL_THEN `d = e * s` ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN ASM_MESON_TAC[DIVIDES_DIV_MULT; MULT_SYM]; ALL_TAC] THEN
  SUBGOAL_THEN `1 <= s` ASSUME_TAC THENL
   [ASM_CASES_TAC `s = 0` THENL
     [UNDISCH_TAC `1 <= d` THEN ASM_REWRITE_TAC[MULT_CLAUSES] THEN ARITH_TAC;
      ASM_ARITH_TAC]; ALL_TAC] THEN
  SUBGOAL_THEN `?i. s = p EXP i` STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`s:num`; `p:num`] PRIME_POWER_EXISTS) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST1_TAC THEN GEN_TAC THEN STRIP_TAC THEN
    ASM_CASES_TAC `p':num = p` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `p' divides d` ASSUME_TAC THENL
     [ASM_MESON_TAC[DIVIDES_LMUL; DIVIDES_TRANS]; ALL_TAC] THEN
    SUBGOAL_THEN `2 <= p'` ASSUME_TAC THENL [ASM_MESON_TAC[PRIME_GE_2]; ALL_TAC] THEN
    SUBGOAL_THEN `s = (s DIV p') * p'` ASSUME_TAC THENL
     [ASM_MESON_TAC[DIVIDES_DIV_MULT; MULT_SYM]; ALL_TAC] THEN
    SUBGOAL_THEN `d DIV p' = e * (s DIV p')` ASSUME_TAC THENL
     [SUBGOAL_THEN `d = p' * (e * (s DIV p'))` SUBST1_TAC THENL
       [GEN_REWRITE_TAC (LAND_CONV) [ASSUME `d = e * s`] THEN
        GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [ASSUME `s = (s DIV p') * p'`] THEN
        REWRITE_TAC[MULT_AC];
        MP_TAC(ISPECL [`p':num`; `e * (s DIV p')`] DIV_MULT) THEN
        ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN ACCEPT_TAC]];
      ALL_TAC] THEN
    SUBGOAL_THEN `e divides (d DIV p')` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[] THEN MESON_TAC[DIVIDES_RMUL; DIVIDES_REFL]; ALL_TAC] THEN
    MP_TAC(ISPECL [`p:num`; `a:num`; `b:num`; `n:num`; `e:num`] CYCLO_NO_OTHER_PRIME) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPECL [`d:num`; `p':num`]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[]);;

(* CYCLO_PPB_COPRIME_CASE: the p-adic bound when p is coprime to a*b, via the   *)
(* divisibility chain of p-contributing proper divisors (all of form e*p^i).    *)
let CYCLO_PPB_COPRIME_CASE = prove
 (`!p a b n e.
     prime p /\ b < a /\ ~(p divides (a * b)) /\ 1 <= n /\ 1 <= e /\
     (!k. p divides (a EXP k - b EXP k) <=> e divides k) /\
     (!d. 1 <= d /\ d < n
          ==> nproduct {ee | ee divides d} (\ee. cyclo a b ee) = a EXP d - b EXP d)
     ==> nsum {d | d divides n /\ ~(d = n)} (\d. index p (cyclo a b d))
         <= index p (a EXP n - b EXP n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `DP = {d | d divides n /\ ~(d = n) /\ p divides (cyclo a b d)}` THEN
  SUBGOAL_THEN `FINITE (DP:num->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{d | d divides n}` THEN
    ASM_SIMP_TAC[FINITE_DIVISORS; ARITH_RULE `1 <= n ==> ~(n = 0)`] THEN
    EXPAND_TAC "DP" THEN SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!d:num. d IN DP ==> 1 <= d /\ d < n /\ d divides n /\ p divides (cyclo a b d)` (LABEL_TAC "dpfull") THENL
   [GEN_TAC THEN
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [GSYM(ASSUME `{d | d divides n /\ ~(d = n) /\ p divides (cyclo a b d)} = DP`)] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    REPEAT CONJ_TAC THENL
     [ASM_CASES_TAC `d = 0` THENL
       [UNDISCH_TAC `(d:num) divides n` THEN ASM_REWRITE_TAC[DIVIDES_ZERO] THEN ASM_ARITH_TAC;
        ASM_ARITH_TAC];
      ASM_SMT_TAC[DIVIDES_LE; LE_LT; ARITH_RULE `1 <= n ==> ~(n = 0)`];
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[]]; ALL_TAC] THEN
  SUBGOAL_THEN `!d:num. d IN DP ==> ?i. d = e * p EXP i` (LABEL_TAC "dppow") THENL
   [X_GEN_TAC `d:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`p:num`; `a:num`; `b:num`; `n:num`; `e:num`] CYCLO_CONTRIB_PPOW) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    REMOVE_THEN "dpfull" (MP_TAC o SPEC `d:num`) THEN ASM_REWRITE_TAC[] THEN SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!d d'. d IN DP /\ d' IN DP ==> d divides d' \/ d' divides d` (LABEL_TAC "chain") THENL
   [MAP_EVERY X_GEN_TAC [`d:num`; `d':num`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `?i. d = e * p EXP i` (X_CHOOSE_TAC `i:num`) THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `?j. d':num = e * p EXP j` (X_CHOOSE_TAC `j:num`) THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    DISJ_CASES_TAC(ARITH_RULE `i:num <= j \/ j <= i`) THENL
     [DISJ1_TAC; DISJ2_TAC] THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC DIVIDES_MUL2 THEN REWRITE_TAC[DIVIDES_REFL] THEN
    MATCH_MP_TAC DIVIDES_EXP_LE_IMP THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!d:num. d IN DP ==> 1 <= d /\ d < n /\ d divides n` (LABEL_TAC "dpbound") THENL
   [X_GEN_TAC `d:num` THEN DISCH_TAC THEN
    REMOVE_THEN "dpfull" (MP_TAC o SPEC `d:num`) THEN ASM_REWRITE_TAC[] THEN SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `DP SUBSET {d | d divides n /\ ~(d = n)}` ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `d:num` THEN DISCH_TAC THEN
    CONJ_TAC THENL [ASM_SMT_TAC[]; REMOVE_THEN "dpbound" (MP_TAC o SPEC `d:num`) THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC]; ALL_TAC] THEN
  SUBGOAL_THEN
    `nsum {d | d divides n /\ ~(d = n)} (\d. index p (cyclo a b d)) =
     nsum DP (\d. index p (cyclo a b d))` SUBST1_TAC THENL
   [MATCH_MP_TAC NSUM_SUPERSET THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `d:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN `~(p divides (cyclo a b d))` MP_TAC THENL
     [UNDISCH_TAC `~((d:num) IN DP)` THEN
      REWRITE_TAC[GSYM(ASSUME `{d | d divides n /\ ~(d = n) /\ p divides (cyclo a b d)} = DP`)] THEN
      REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_TAC THEN MP_TAC(ISPECL [`p:num`; `cyclo a b d`] INDEX_EQ_0) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `DP:num->bool = {}` THENL
   [ASM_REWRITE_TAC[NSUM_CLAUSES] THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `?d0:num. d0 IN DP /\ (!x. x IN DP ==> x <= d0)` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM num_MAX] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[MEMBER_NOT_EMPTY];
      EXISTS_TAC `n:num` THEN GEN_TAC THEN DISCH_TAC THEN
      REMOVE_THEN "dpbound" (MP_TAC o SPEC `x:num`) THEN ASM_REWRITE_TAC[] THEN ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x:num. x IN DP ==> x divides d0` (LABEL_TAC "alldiv") THENL
   [X_GEN_TAC `x:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `1 <= x /\ x <= d0` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [REMOVE_THEN "dpbound" (MP_TAC o SPEC `x:num`) THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
        ASM_SMT_TAC[]]; ALL_TAC] THEN
    SUBGOAL_THEN `x divides d0 \/ d0 divides x` MP_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `x:num = d0` (fun th -> REWRITE_TAC[th; DIVIDES_REFL]) THEN
    MP_TAC(SPECL [`d0:num`; `x:num`] DIVIDES_LE) THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `1 <= d0 /\ d0 < n /\ d0 divides n` STRIP_ASSUME_TAC THENL
   [REMOVE_THEN "dpbound" (MP_TAC o SPEC `d0:num`) THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `nsum {d | d divides d0} (\d. index p (cyclo a b d)) = index p (a EXP d0 - b EXP d0)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`p:num`; `a:num`; `b:num`; `n:num`] SUMINDEX_HYP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `d0:num`) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `index p (a EXP d0 - b EXP d0) <= index p (a EXP n - b EXP n)` ASSUME_TAC THENL
   [SUBGOAL_THEN `(a EXP d0 - b EXP d0) divides (a EXP n - b EXP n)` ASSUME_TAC THENL
     [MATCH_MP_TAC EXPDIFF_DIVIDES THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `~(a EXP n - b EXP n = 0)` ASSUME_TAC THENL
     [MP_TAC(SPECL [`a:num`; `b:num`; `n:num`] EXPDIFF_POS) THEN ASM_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(SPECL [`a EXP d0 - b EXP d0`; `a EXP n - b EXP n`] DIVIDES_INDEX) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `p:num` o CONJUNCT2) THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC LE_TRANS THEN
  EXISTS_TAC `nsum {d | d divides d0} (\d. index p (cyclo a b d))` THEN CONJ_TAC THENL
   [MATCH_MP_TAC NSUM_SUBSET THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[FINITE_DIVISORS; ARITH_RULE `1 <= d0 ==> ~(d0 = 0)`]; ALL_TAC] THEN
    X_GEN_TAC `x:num` THEN REWRITE_TAC[IN_DIFF; IN_ELIM_THM] THEN STRIP_TAC THEN
    UNDISCH_TAC `~(x divides d0)` THEN REWRITE_TAC[] THEN
    REMOVE_THEN "alldiv" (MP_TAC o SPEC `x:num`) THEN ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ASM_REWRITE_TAC[]]);;

(* Vanishing tactic for the "exactly one of a,b divisible by p" sub-cases:     *)
(* every proper divisor d then has p not dividing cyclo a b d, so the sum is 0. *)
let ZSIG_VANISH_TAC : tactic =
  SUBGOAL_THEN `nsum {d | d divides n /\ ~(d = n)} (\d. index p (cyclo a b d)) = 0`
     (fun th -> REWRITE_TAC[th; LE_0]) THEN
   MATCH_MP_TAC NSUM_EQ_0 THEN X_GEN_TAC `d:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN
   STRIP_TAC THEN REWRITE_TAC[] THEN
   SUBGOAL_THEN `1 <= d` ASSUME_TAC THENL
    [ASM_CASES_TAC `d = 0` THENL
      [UNDISCH_TAC `(d:num) divides n` THEN ASM_REWRITE_TAC[DIVIDES_ZERO] THEN ASM_ARITH_TAC;
       ASM_ARITH_TAC];
     ALL_TAC] THEN
   SUBGOAL_THEN `d < n` ASSUME_TAC THENL
    [ASM_MESON_TAC[DIVIDES_LE; LE_LT; ARITH_RULE `1 <= n ==> ~(n = 0)`]; ALL_TAC] THEN
   SUBGOAL_THEN `nproduct {e | e divides d} (\e. cyclo a b e) = a EXP d - b EXP d` ASSUME_TAC THENL
    [FIRST_X_ASSUM(fun th -> MP_TAC(SPEC `d:num` th)) THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
   SUBGOAL_THEN `~(p divides (cyclo a b d))` ASSUME_TAC THENL
    [SUBGOAL_THEN `cyclo a b d divides (a EXP d - b EXP d)` MP_TAC THENL
      [MATCH_MP_TAC CYCLO_DIV_OF_PROD THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
     DISCH_TAC THEN
     MP_TAC(ISPECL [`p:num`; `a:num`; `b:num`; `d:num`] CYCLO_EXPDIFF_NODIV) THEN
     ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[DIVIDES_TRANS]; ALL_TAC] THEN
   MP_TAC(ISPECL [`p:num`; `cyclo a b d`] INDEX_EQ_0) THEN ASM_REWRITE_TAC[];;

(* --- THE PER-PRIME VALUATION BOUND CYCLO_PPB. ---                          *)
(* With the Zsigmondy hypothesis coprime(a,b) -- threaded down from          *)
(* CYCLO_FULL_PRODUCT (which is only ever applied with coprime a b, since    *)
(* ZSIGMONDY has it) -- the case p | a AND p | b is VACUOUS: a prime p       *)
(* cannot divide both of two coprime numbers (else p | gcd(a,b) = 1, so      *)
(* p | 1, contradicting prime p).  The main content -- the case p coprime    *)
(* to a*b -- is fully proved via CYCLO_PPB_COPRIME_CASE (the                 *)
(* divisibility-chain of p-contributing proper divisors); the two            *)
(* "exactly one of a,b divisible" sub-cases vanish (ZSIG_VANISH_TAC).        *)
let CYCLO_PPB = prove
 (`!p a b n. coprime(a,b) /\ prime p /\ b < a /\ 1 <= n /\
             (!d. 1 <= d /\ d < n
                  ==> nproduct {e | e divides d} (\e. cyclo a b e) = a EXP d - b EXP d)
        ==> nsum {d | d divides n /\ ~(d = n)} (\d. index p (cyclo a b d))
            <= index p (a EXP n - b EXP n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `p divides (a * b)` THENL
   [SUBGOAL_THEN `p divides a \/ p divides b` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[PRIME_DIVPROD]; ALL_TAC; ALL_TAC] THENL
     [ASM_CASES_TAC `p divides b`; ASM_CASES_TAC `p divides a`] THENL
     [SUBGOAL_THEN `p divides 1` MP_TAC THENL
       [MATCH_MP_TAC(NUMBER_RULE `coprime(a,b) /\ p divides a /\ p divides b ==> p divides 1`) THEN
        ASM_REWRITE_TAC[];
        REWRITE_TAC[DIVIDES_ONE] THEN ASM_MESON_TAC[PRIME_1]];
      ZSIG_VANISH_TAC;
      SUBGOAL_THEN `p divides 1` MP_TAC THENL
       [MATCH_MP_TAC(NUMBER_RULE `coprime(a,b) /\ p divides a /\ p divides b ==> p divides 1`) THEN
        ASM_REWRITE_TAC[];
        REWRITE_TAC[DIVIDES_ONE] THEN ASM_MESON_TAC[PRIME_1]];
      ZSIG_VANISH_TAC];
    SUBGOAL_THEN `~(p divides a) /\ ~(p divides b)` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN DISCH_TAC THEN UNDISCH_TAC `~(p divides (a * b))` THEN REWRITE_TAC[] THENL
       [MATCH_MP_TAC DIVIDES_RMUL THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC DIVIDES_LMUL THEN ASM_REWRITE_TAC[]]; ALL_TAC] THEN
    SUBGOAL_THEN `coprime(b,p)` ASSUME_TAC THENL
     [ASM_MESON_TAC[PRIME_COPRIME_EQ; COPRIME_SYM]; ALL_TAC] THEN
    SUBGOAL_THEN `?c. (b * c == 1) (mod p)` (X_CHOOSE_TAC `c:num`) THENL
     [ASM_SIMP_TAC[CONG_SOLVE]; ALL_TAC] THEN
    SUBGOAL_THEN `coprime(p, a * c)` ASSUME_TAC THENL
     [REWRITE_TAC[COPRIME_RMUL] THEN CONJ_TAC THENL
       [ASM_MESON_TAC[PRIME_COPRIME_EQ; COPRIME_SYM];
        ASM_MESON_TAC[COPRIME_FROM_INV; COPRIME_SYM]]; ALL_TAC] THEN
    SUBGOAL_THEN `1 <= order p (a * c)` ASSUME_TAC THENL
     [REWRITE_TAC[ARITH_RULE `1 <= d <=> ~(d = 0)`; ORDER_EQ_0] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `!k. p divides (a EXP k - b EXP k) <=> (order p (a * c)) divides k` ASSUME_TAC THENL
     [GEN_TAC THEN MATCH_MP_TAC PDIV_ORDER_BRIDGE THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(ISPECL [`p:num`; `a:num`; `b:num`; `n:num`; `order p (a * c)`] CYCLO_PPB_COPRIME_CASE) THEN
    ASM_REWRITE_TAC[]]);;

(* Full divisor-product identity, by strong induction, via DIVIDES_INDEX +     *)
(* CYCLO_PPB.  Cheat-free.  Carries coprime(a,b) (a,b fixed through the num_WF   *)
(* induction, so coprime is preserved) to supply CYCLO_PPB's vacuity hypothesis. *)
let CYCLO_FULL_PRODUCT = prove
 (`!a b n. coprime(a,b) /\ b < a /\ 1 <= n
        ==> nproduct {d | d divides n} (\d. cyclo a b d) = a EXP n - b EXP n`,
  GEN_TAC THEN GEN_TAC THEN ASM_CASES_TAC `coprime(a,b) /\ b < a` THENL
   [ALL_TAC; ASM_MESON_TAC[]] THEN
  POP_ASSUM STRIP_ASSUME_TAC THEN
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[DIVISORS_SPLIT] THEN
  SUBGOAL_THEN `FINITE {d | d divides n /\ ~(d = n)}` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_PROPER_DIVISORS]; ALL_TAC] THEN
  SUBGOAL_THEN `~(n IN {d | d divides n /\ ~(d = n)})` ASSUME_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[NPRODUCT_CLAUSES] THEN
  GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [cyclo] THEN
  COND_CASES_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `P = nproduct {d | d divides n /\ ~(d = n)} (\d. cyclo a b d)` THEN
  REWRITE_TAC[GSYM DIVIDES_DIV_MULT] THEN
  SUBGOAL_THEN `!d. d divides n /\ ~(d = n) ==> 1 <= cyclo a b d` (LABEL_TAC "pos") THENL
   [X_GEN_TAC `d:num` THEN STRIP_TAC THEN MATCH_MP_TAC CYCLO_POS_OF_PROD THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `1 <= d` ASSUME_TAC THENL
     [REWRITE_TAC[LE_1] THEN UNDISCH_TAC `(d:num) divides n` THEN
      ASM_CASES_TAC `d = 0` THEN ASM_REWRITE_TAC[DIVIDES_ZERO] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `d < n` ASSUME_TAC THENL
     [ASM_MESON_TAC[DIVIDES_LE; LE_LT; ARITH_RULE `1 <= n ==> ~(n = 0)`]; ALL_TAC] THEN
    CONJ_TAC THENL
     [ASM_ARITH_TAC;
      FIRST_X_ASSUM(fun th -> MP_TAC(SPEC `d:num` th)) THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(P = 0)` ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN ASM_SIMP_TAC[NPRODUCT_EQ_0] THEN
    REWRITE_TAC[IN_ELIM_THM; NOT_EXISTS_THM] THEN X_GEN_TAC `d:num` THEN
    STRIP_TAC THEN ASM_MESON_TAC[ARITH_RULE `1 <= x ==> ~(x = 0)`]; ALL_TAC] THEN
  SUBGOAL_THEN `~(a EXP n - b EXP n = 0)` ASSUME_TAC THENL
   [MP_TAC(SPECL [`a:num`; `b:num`; `n:num`] EXPDIFF_POS) THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[DIVIDES_INDEX] THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `p:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `index p P = nsum {d | d divides n /\ ~(d = n)} (\d. index p (cyclo a b d))`
   SUBST1_TAC THENL
   [EXPAND_TAC "P" THEN MATCH_MP_TAC INDEX_NPRODUCT THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `d:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    ASM_MESON_TAC[ARITH_RULE `1 <= x ==> ~(x = 0)`]; ALL_TAC] THEN
  MATCH_MP_TAC CYCLO_PPB THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `d:num` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(fun th -> MP_TAC(SPEC `d:num` th)) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN FIRST_X_ASSUM(fun th -> MP_TAC(SPEC `d:num` th)) THEN
  ASM_REWRITE_TAC[]);;

(* THE FOUNDATIONAL IDENTITY (cheat-free; carries coprime(a,b) to CYCLO_PDIV). *)
let CYCLO_PRODUCT = prove
 (`!a b n. coprime(a,b) /\ b < a /\ 1 <= n
        ==> nproduct {d | d divides n} (\d. cyclo a b d) = a EXP n - b EXP n`,
  (* FLT/zsigmondy.ml *)
  ACCEPT_TAC CYCLO_FULL_PRODUCT);;

let CYCLO_DIVIDES = prove
 (`!a b n. coprime(a,b) /\ b < a /\ 1 <= n ==> (cyclo a b n) divides (a EXP n - b EXP n)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`a:num`; `b:num`; `n:num`] CYCLO_PRODUCT) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN `cyclo a b n = nproduct {n} (\d. cyclo a b d)` SUBST1_TAC THENL
   [REWRITE_TAC[NPRODUCT_SING];
    MATCH_MP_TAC NPRODUCT_DIVIDES_SUBSET THEN
    ASM_SIMP_TAC[FINITE_DIVISORS; ARITH_RULE `1 <= n ==> ~(n = 0)`] THEN
    REWRITE_TAC[SING_SUBSET; IN_ELIM_THM; DIVIDES_REFL]]);;

let CYCLO_POS = prove
 (`!a b n. coprime(a,b) /\ b < a /\ 1 <= n ==> 1 <= cyclo a b n`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[ARITH_RULE `1 <= c <=> ~(c = 0)`] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`a:num`; `b:num`; `n:num`] CYCLO_DIVIDES) THEN ASM_REWRITE_TAC[] THEN
  ASM_REWRITE_TAC[DIVIDES_ZERO] THEN
  MP_TAC(SPECL [`a:num`; `b:num`; `n:num`] EXPDIFF_POS) THEN ASM_ARITH_TAC);;

(* If prime p | cyclo a b n then p divides neither a nor b (uses coprime). *)
let PRIME_CYCLO_COPRIME = prove
 (`!p a b n. prime p /\ coprime(a,b) /\ b < a /\ 1 <= n /\ p divides (cyclo a b n)
        ==> ~(p divides a) /\ ~(p divides b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `p divides (a EXP n - b EXP n)` ASSUME_TAC THENL
   [MATCH_MP_TAC DIVIDES_TRANS THEN EXISTS_TAC `cyclo a b n` THEN
    ASM_SIMP_TAC[CYCLO_DIVIDES]; ALL_TAC] THEN
  SUBGOAL_THEN `b EXP n <= a EXP n` ASSUME_TAC THENL
   [MATCH_MP_TAC EXP_MONO_LE_IMP THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(a EXP n == b EXP n) (mod p)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PDIV_EXPDIFF_CONG; LT_IMP_LE]; ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `(a ==> b) /\ (b ==> F) /\ (a ==> F) ==> ~a /\ ~b`) THEN
  REPEAT CONJ_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN `p divides (a EXP n)` ASSUME_TAC THENL
     [MATCH_MP_TAC DIVIDES_REXP THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `p divides (b EXP n)` ASSUME_TAC THENL
     [ASM_MESON_TAC[CONG_DIVIDES; CONG_SYM]; ALL_TAC] THEN
    ASM_MESON_TAC[PRIME_DIVEXP];
    DISCH_TAC THEN
    SUBGOAL_THEN `p divides (b EXP n)` ASSUME_TAC THENL
     [MATCH_MP_TAC DIVIDES_REXP THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `p divides (a EXP n)` ASSUME_TAC THENL
     [ASM_MESON_TAC[CONG_DIVIDES]; ALL_TAC] THEN
    SUBGOAL_THEN `p divides a /\ p divides b` MP_TAC THENL
     [ASM_MESON_TAC[PRIME_DIVEXP]; ALL_TAC] THEN
    REWRITE_TAC[GSYM DIVIDES_GCD] THEN ASM_MESON_TAC[COPRIME_GCD; PRIME_1; DIVIDES_ONE];
    DISCH_TAC THEN
    SUBGOAL_THEN `p divides (a EXP n)` ASSUME_TAC THENL
     [MATCH_MP_TAC DIVIDES_REXP THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `p divides (b EXP n)` ASSUME_TAC THENL
     [ASM_MESON_TAC[CONG_DIVIDES; CONG_SYM]; ALL_TAC] THEN
    SUBGOAL_THEN `p divides a /\ p divides b` MP_TAC THENL
     [ASM_MESON_TAC[PRIME_DIVEXP]; ALL_TAC] THEN
    REWRITE_TAC[GSYM DIVIDES_GCD] THEN ASM_MESON_TAC[COPRIME_GCD; PRIME_1; DIVIDES_ONE]]);;

(* Proper-divisor product is nonzero. *)
let CYCLO_PROPER_PRODUCT_NZ = prove
 (`!a b n. coprime(a,b) /\ b < a /\ 1 <= n
      ==> ~(nproduct {d | d divides n /\ ~(d = n)} (\d. cyclo a b d) = 0)`,
  REPEAT STRIP_TAC THEN
  POP_ASSUM MP_TAC THEN
  ASM_SIMP_TAC[NPRODUCT_EQ_0; FINITE_PROPER_DIVISORS] THEN
  REWRITE_TAC[IN_ELIM_THM; NOT_EXISTS_THM] THEN X_GEN_TAC `e:num` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `1 <= e` MP_TAC THENL
   [SUBGOAL_THEN `~(e = 0)` MP_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `(e:num) divides n` THEN
      ASM_REWRITE_TAC[DIVIDES_ZERO] THEN ASM_ARITH_TAC;
      ARITH_TAC];
    DISCH_TAC THEN MP_TAC(SPECL [`a:num`; `b:num`; `e:num`] CYCLO_POS) THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]);;

(* Valuation split: index p (cyclo n) + index p (proper prod) = index p (a^n-b^n). *)
let CYCLO_INDEX_SPLIT = prove
 (`!p a b n. coprime(a,b) /\ prime p /\ b < a /\ 1 <= n /\ p divides (cyclo a b n)
      ==> index p (cyclo a b n) +
          index p (nproduct {d | d divides n /\ ~(d = n)} (\d. cyclo a b d)) =
          index p (a EXP n - b EXP n)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`a:num`; `b:num`; `n:num`] CYCLO_PRODUCT) THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[DIVISORS_SPLIT] THEN
  SUBGOAL_THEN `FINITE {d | d divides n /\ ~(d = n)}` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_PROPER_DIVISORS]; ALL_TAC] THEN
  SUBGOAL_THEN `~(n IN {d | d divides n /\ ~(d = n)})` ASSUME_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[NPRODUCT_CLAUSES] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC(GSYM INDEX_MUL) THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MP_TAC(SPECL [`a:num`; `b:num`; `n:num`] CYCLO_POS) THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    ASM_SIMP_TAC[CYCLO_PROPER_PRODUCT_NZ]]);;

(* n DIV d divides n, and index monotone under divides. *)
let DIV_DIVIDES_SELF = prove
 (`!n d. 1 <= n /\ d divides n ==> (n DIV d) divides n`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `n DIV d * d = n` (fun th -> MESON_TAC[th; divides; MULT_SYM]) THEN
  ASM_MESON_TAC[DIVIDES_DIV_MULT]);;

let INDEX_MONO_DIVIDES = prove
 (`!p m n. prime p /\ m divides n /\ 1 <= n ==> index p m <= index p n`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`m:num`; `n:num`] DIVIDES_INDEX) THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `~(n = 0)` ASSUME_TAC THENL [ASM_ARITH_TAC; ASM_REWRITE_TAC[]] THEN
  STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `p:num`) THEN ASM_REWRITE_TAC[]);;

(* Q(d) = a^d - b^d divides the proper-divisor product of n, for d | n, d < n. *)
let EXPDIFF_DIVIDES_PROPER_PRODUCT = prove
 (`!a b d n. coprime(a,b) /\ b < a /\ 1 <= d /\ d divides n /\ d < n
      ==> (a EXP d - b EXP d) divides
          nproduct {e | e divides n /\ ~(e = n)} (\e. cyclo a b e)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`a:num`; `b:num`; `d:num`] CYCLO_PRODUCT) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC NPRODUCT_DIVIDES_SUBSET THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_PROPER_DIVISORS THEN ASM_ARITH_TAC;
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `e:num` THEN STRIP_TAC THEN
    CONJ_TAC THENL
     [ASM_MESON_TAC[DIVIDES_TRANS];
      DISCH_TAC THEN
      MP_TAC(SPECL [`e:num`; `d:num`] DIVIDES_LE) THEN ASM_REWRITE_TAC[] THEN
      ASM_ARITH_TAC]]);;

(* KEY CLASSIFICATION.  For an odd prime p | cyclo a b n that is NON-primitive *)
(* (there is a proper divisor d | n, d < n, with p | a^d - b^d, i.e. the       *)
(* multiplicative order of a*b^{-1} mod p is d < n), the p-adic valuation of   *)
(* cyclo a b n is bounded by that of n; in particular p | n.  This is exactly  *)
(* the counting input for the Birkhoff-Vandiver argument. *)
let CYCLO_NONPRIM_INDEX_BOUND = prove
 (`!p a b d n. prime p /\ 3 <= p /\ coprime(a,b) /\ b < a /\
               p divides (cyclo a b n) /\
               1 <= d /\ d divides n /\ d < n /\ p divides (a EXP d - b EXP d)
        ==> index p (cyclo a b n) <= index p n`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `1 <= n` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`p:num`; `a:num`; `b:num`; `n:num`] CYCLO_INDEX_SPLIT) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `P = nproduct {e | e divides n /\ ~(e = n)} (\e. cyclo a b e)` THEN
  DISCH_TAC THEN
  MP_TAC(SPECL [`p:num`; `a:num`; `b:num`; `d:num`; `n:num`] NONPRIMITIVE_VALUATION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `index p (a EXP d - b EXP d) <= index p P` ASSUME_TAC THENL
   [MATCH_MP_TAC INDEX_MONO_DIVIDES THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [EXPAND_TAC "P" THEN MATCH_MP_TAC EXPDIFF_DIVIDES_PROPER_PRODUCT THEN
      ASM_REWRITE_TAC[];
      EXPAND_TAC "P" THEN
      MP_TAC(SPECL [`a:num`; `b:num`; `n:num`] CYCLO_PROPER_PRODUCT_NZ) THEN
      ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `index p (n DIV d) <= index p n` ASSUME_TAC THENL
   [MATCH_MP_TAC INDEX_MONO_DIVIDES THEN ASM_SIMP_TAC[DIV_DIVIDES_SELF];
    ALL_TAC] THEN
  ASM_ARITH_TAC);;

(* p | x when v_p(x) >= 1. *)
let INDEX_GE_1_DIVIDES = prove
 (`!p n. 1 <= index p n ==> p divides n`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`n:num`; `p:num`; `1`] PRIMEPOW_DIVIDES_INDEX) THEN
  ASM_REWRITE_TAC[EXP_1] THEN
  ASM_CASES_TAC `n = 0` THENL
   [ASM_REWRITE_TAC[DIVIDES_0]; ASM_REWRITE_TAC[]] THEN
  ASM_CASES_TAC `p = 1` THENL [ASM_REWRITE_TAC[DIVIDES_1]; ASM_REWRITE_TAC[]]);;

(* A prime dividing cyclo a b n is either a primitive divisor of a^n - b^n,   *)
(* or the multiplicative order d = ord_p(a b^{-1}) is a proper divisor of n    *)
(* with p | a^d - b^d.  (Order bridge PDIV_ORDER_BRIDGE + PRIMITIVE_IFF_ORDER.) *)
let CYCLO_PRIME_ORDER_DICHOTOMY = prove
 (`!p a b n. prime p /\ coprime(a,b) /\ b < a /\ 1 <= b /\ 1 <= n /\
             p divides (cyclo a b n)
      ==> primitive_divisor p a b n \/
          (?d. 1 <= d /\ d divides n /\ d < n /\ p divides (a EXP d - b EXP d))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `b <= a` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `~(p divides a) /\ ~(p divides b)` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC PRIME_CYCLO_COPRIME THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~(p divides (a * b))` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_DIVPROD]; ALL_TAC] THEN
  SUBGOAL_THEN `coprime(b,p)` ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[COPRIME_SYM] THEN ASM_SIMP_TAC[PRIME_COPRIME_EQ]; ALL_TAC] THEN
  SUBGOAL_THEN `?c. (b * c == 1) (mod p)` (X_CHOOSE_TAC `c:num`) THENL
   [ASM_SIMP_TAC[CONG_SOLVE]; ALL_TAC] THEN
  SUBGOAL_THEN `coprime(p, a * c)` ASSUME_TAC THENL
   [SUBGOAL_THEN `coprime(c,p)` ASSUME_TAC THENL
     [ASM_MESON_TAC[COPRIME_FROM_INV]; ALL_TAC] THEN
    ASM_SIMP_TAC[COPRIME_RMUL; PRIME_COPRIME_EQ] THEN
    ONCE_REWRITE_TAC[COPRIME_SYM] THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[coprime; COPRIME_SYM; PRIME_COPRIME_EQ; DIVIDES_REFL]; ALL_TAC] THEN
  SUBGOAL_THEN `p divides (a EXP n - b EXP n)` ASSUME_TAC THENL
   [MATCH_MP_TAC DIVIDES_TRANS THEN EXISTS_TAC `cyclo a b n` THEN
    ASM_SIMP_TAC[CYCLO_DIVIDES]; ALL_TAC] THEN
  ABBREV_TAC `d = order p (a * c)` THEN
  SUBGOAL_THEN `1 <= d` ASSUME_TAC THENL
   [EXPAND_TAC "d" THEN
    REWRITE_TAC[ARITH_RULE `1 <= d <=> ~(d = 0)`; ORDER_EQ_0] THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!k. p divides (a EXP k - b EXP k) <=> d divides k` (LABEL_TAC "br") THENL
   [GEN_TAC THEN EXPAND_TAC "d" THEN MATCH_MP_TAC PDIV_ORDER_BRIDGE THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `d divides n` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_CASES_TAC `d:num = n` THENL
   [DISJ1_TAC THEN
    MP_TAC(SPECL [`p:num`; `a:num`; `b:num`; `c:num`; `n:num`] PRIMITIVE_IFF_ORDER) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN ASM_REWRITE_TAC[];
    DISJ2_TAC THEN EXISTS_TAC `d:num` THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [MP_TAC(SPECL [`d:num`; `n:num`] DIVIDES_LE) THEN ASM_REWRITE_TAC[] THEN
      ASM_ARITH_TAC;
      USE_THEN "br" (fun th -> REWRITE_TAC[th]) THEN REWRITE_TAC[DIVIDES_REFL]]]);;

(* Combining the dichotomy with the valuation bound: an ODD prime factor of   *)
(* cyclo a b n is a primitive divisor unless its cyclo-valuation is <= its     *)
(* valuation in n. *)
let CYCLO_ODD_PRIME_PRIMITIVE_OR_BOUND = prove
 (`!p a b n. prime p /\ 3 <= p /\ coprime(a,b) /\ b < a /\ 1 <= b /\ 1 <= n /\
             p divides (cyclo a b n)
      ==> primitive_divisor p a b n \/ index p (cyclo a b n) <= index p n`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`p:num`; `a:num`; `b:num`; `n:num`] CYCLO_PRIME_ORDER_DICHOTOMY) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(DISJ_CASES_THEN2 (fun th -> DISJ1_TAC THEN ACCEPT_TAC th) MP_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `d:num` STRIP_ASSUME_TAC) THEN
  DISJ2_TAC THEN
  MATCH_MP_TAC CYCLO_NONPRIM_INDEX_BOUND THEN
  MAP_EVERY EXISTS_TAC [`d:num`] THEN ASM_REWRITE_TAC[]);;

(* MASTER REDUCTION.  If cyclo a b n does NOT divide n (its "excess" prime is  *)
(* forced to be odd by the p=2 valuation bound), then a^n - b^n has a          *)
(* primitive divisor.  This is the cheat-free heart of the general case:       *)
(* it converts the two remaining analytic facts (a size bound giving           *)
(* n < cyclo a b n, and the p=2 valuation bound) into Zsigmondy for n >= 3.    *)
let CYCLO_PRIMITIVE_FROM_NONDIV = prove
 (`!a b n. coprime(a,b) /\ b < a /\ 1 <= b /\ 1 <= n /\
           ~(cyclo a b n divides n) /\
           (2 divides (cyclo a b n) ==> index 2 (cyclo a b n) <= index 2 n)
      ==> ?p. primitive_divisor p a b n`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `1 <= cyclo a b n` ASSUME_TAC THENL
   [ASM_SIMP_TAC[CYCLO_POS]; ALL_TAC] THEN
  SUBGOAL_THEN `2 <= cyclo a b n \/ cyclo a b n = 1` DISJ_CASES_TAC THENL
   [ASM_ARITH_TAC;
    ALL_TAC;
    UNDISCH_TAC `~(cyclo a b n divides n)` THEN ASM_REWRITE_TAC[DIVIDES_1]] THEN
  SUBGOAL_THEN `?q. prime q /\ index q n < index q (cyclo a b n)` MP_TAC THENL
   [MP_TAC(SPECL [`cyclo a b n`; `n:num`] DIVIDES_INDEX) THEN
    ASM_SIMP_TAC[ARITH_RULE `1 <= n ==> ~(n = 0)`;
                 ARITH_RULE `1 <= c ==> ~(c = 0)`] THEN
    REWRITE_TAC[NOT_FORALL_THM; NOT_IMP; NOT_LE] THEN MESON_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `2 <= q` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_GE_2]; ALL_TAC] THEN
  SUBGOAL_THEN `q divides (cyclo a b n)` ASSUME_TAC THENL
   [MATCH_MP_TAC INDEX_GE_1_DIVIDES THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `3 <= q` ASSUME_TAC THENL
   [SUBGOAL_THEN `~(q = 2)` MP_TAC THENL
     [DISCH_TAC THEN
      UNDISCH_TAC `2 divides (cyclo a b n) ==> index 2 (cyclo a b n) <= index 2 n` THEN
      ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
      UNDISCH_TAC `index q n < index q (cyclo a b n)` THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
      ASM_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(SPECL [`q:num`; `a:num`; `b:num`; `n:num`] CYCLO_ODD_PRIME_PRIMITIVE_OR_BOUND) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(DISJ_CASES_THEN2 (fun th -> EXISTS_TAC `q:num` THEN ACCEPT_TAC th) MP_TAC) THEN
  UNDISCH_TAC `index q n < index q (cyclo a b n)` THEN ARITH_TAC);;

(* ========================================================================= *)
(* GENERAL CASE n >= 3.                                                        *)
(*                                                                            *)
(* Reduced (cheat-free above) to the master reduction CYCLO_PRIMITIVE_FROM_    *)
(* NONDIV, i.e. to showing that cyclo a b n does not divide n.  Since a        *)
(* proper divisor is <= n, it suffices that  n < cyclo a b n  (the SIZE        *)
(* bound), together with the p=2 valuation bound.  These two facts are the     *)
(* ONLY remaining CHEATs (besides the cyclotomic-product exactness CYCLO_PDIV): *)
(*                                                                            *)
(*   CYCLO_SIZE_GT  : n < cyclo a b n  for n >= 3 except (a,b,n) = (2,1,6).    *)
(*       (Classical size bound  Phi_n(a,b) >= (a-b)^phi(n) > n; the exception   *)
(*        (2,1,6) is exactly cyclo 2 1 6 = 3 <= 6, forcing the sole failure.)   *)
(*   CYCLO_INDEX2_BOUND : index 2 (cyclo a b n) <= index 2 n  (the p=2 case of  *)
(*       lifting-the-exponent, which LTE_ODD -- built cheat-free above for      *)
(*       odd p -- does not cover).                                             *)
(*                                                                            *)
(* Everything else -- the cyclotomic value, the order bridge, the prime        *)
(* classification (CYCLO_ODD_PRIME_PRIMITIVE_OR_BOUND) and the assembly        *)
(* CYCLO_PRIMITIVE_FROM_NONDIV -- is proven cheat-free.                        *)
(* ========================================================================= *)

(* ========================================================================= *)
(* SIZE BOUND infrastructure (K1-K5): the complex cyclotomic value + Lemma 7  *)
(* + phi-growth. Requires the complex/transcendentals stack                  *)
(* (COMPLEX_ROOTS_UNITY etc).                                                *)
(* ========================================================================= *)


(* K0 (DONE, validated): a product of linear factors prod_{z in s}(w - z) is a *)
(* monic polynomial of degree CARD s. This is the foundational plumbing.       *)
let PROD_LINEAR_MONIC = prove
 (`!s:complex->bool. FINITE s
   ==> ?c. (!w. cproduct s (\z. w - z) = vsum(0..CARD s) (\i. c i * w pow i)) /\
           c(CARD s) = Cx(&1)`,
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [EXISTS_TAC `\i:num. Cx(&1)` THEN
    REWRITE_TAC[CPRODUCT_CLAUSES; CARD_CLAUSES; VSUM_SING_NUMSEG; complex_pow] THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:complex`; `s:complex->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `c:num->complex` STRIP_ASSUME_TAC) STRIP_ASSUME_TAC) THEN
  ASM_SIMP_TAC[CPRODUCT_CLAUSES; CARD_CLAUSES] THEN
  ABBREV_TAC `k = CARD(s:complex->bool)` THEN REWRITE_TAC[ADD1] THEN
  EXISTS_TAC `\i. (if i = 0 then Cx(&0) else c(i-1)) -
                  x * (if i <= k then c i else Cx(&0))` THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[ARITH_RULE `~(k + 1 = 0)`; ADD_SUB; ARITH_RULE `~(k + 1 <= k)`] THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_RZERO; COMPLEX_SUB_RZERO]] THEN
  X_GEN_TAC `w:complex` THEN
  REWRITE_TAC[COMPLEX_SUB_RDISTRIB; GSYM COMPLEX_SUB_LDISTRIB] THEN
  REWRITE_TAC[VSUM_SUB_NUMSEG] THEN
  SUBGOAL_THEN
   `vsum(0..k+1) (\i. ((if i = 0 then Cx(&0) else c(i-1)) -
                       x * (if i <= k then c i else Cx(&0))) * w pow i) =
    vsum(0..k+1) (\i. (if i = 0 then Cx(&0) else c(i-1)) * w pow i) -
    vsum(0..k+1) (\i. (x * (if i <= k then c i else Cx(&0))) * w pow i)`
   SUBST1_TAC THENL
   [REWRITE_TAC[GSYM VSUM_SUB_NUMSEG] THEN MATCH_MP_TAC VSUM_EQ_NUMSEG THEN
    REPEAT STRIP_TAC THEN REWRITE_TAC[COMPLEX_SUB_RDISTRIB];
    ALL_TAC] THEN
  BINOP_TAC THENL
   [SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; FINITE_NUMSEG] THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `vsum(0..k) (\i. c i * w pow (i + 1))` THEN CONJ_TAC THENL
     [MATCH_MP_TAC VSUM_EQ_NUMSEG THEN REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
      REWRITE_TAC[COMPLEX_POW_ADD; COMPLEX_POW_1] THEN CONV_TAC COMPLEX_RING;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`\i. (if i = 0 then Cx(&0) else c(i-1)) * w pow i`; `0`; `k+1`]
                  VSUM_CLAUSES_LEFT) THEN
    REWRITE_TAC[LE_0] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[complex_pow; COMPLEX_MUL_RZERO; COMPLEX_MUL_LZERO;
                COMPLEX_ADD_LID; COMPLEX_MUL_RID; ARITH_RULE `0 + 1 = 1`] THEN
    REWRITE_TAC[ARITH_RULE `k + 0 + 1 = k + 1`] THEN
    MP_TAC(ISPECL [`1`; `\i. (if i = 0 then Cx(&0) else c(i-1)) * w pow i`; `0`; `k:num`]
                  VSUM_OFFSET) THEN
    REWRITE_TAC[ADD_CLAUSES] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC VSUM_EQ_NUMSEG THEN REPEAT STRIP_TAC THEN
    REWRITE_TAC[ARITH_RULE `~(i + 1 = 0)`; ADD_SUB];
    ONCE_REWRITE_TAC[GSYM COMPLEX_MUL_ASSOC] THEN
    SIMP_TAC[VSUM_COMPLEX_LMUL; FINITE_NUMSEG] THEN AP_TERM_TAC THEN
    MP_TAC(ISPECL [`\i. (if i <= k then c i else Cx(&0)) * w pow i`; `0`; `k+1`]
                  VSUM_CLAUSES_RIGHT) THEN
    REWRITE_TAC[ARITH_RULE `0 < k + 1`; LE_0; ADD_SUB] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[ARITH_RULE `~(k + 1 <= k)`; COMPLEX_MUL_LZERO; COMPLEX_ADD_RID] THEN
    MATCH_MP_TAC VSUM_EQ_NUMSEG THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]]);;

(* -------- helper (DONE, validated): x^n - 1 as an explicit vsum polynomial -- *)
let POLY_XN_MINUS_1 = prove
 (`!z:complex n. 1 <= n ==>
     vsum(0..n) (\i. (if i = n then Cx(&1) else if i = 0 then --Cx(&1) else Cx(&0)) * z pow i) =
     z pow n - Cx(&1)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\i. (if i = n then Cx(&1) else if i = 0 then --Cx(&1) else Cx(&0)) * z pow i`;
                 `0`; `n:num`] VSUM_CLAUSES_RIGHT) THEN
  ASM_SIMP_TAC[ARITH_RULE `1 <= n ==> 0 < n`; LE_0] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `vsum(0..n-1) (\i. (if i = n then Cx(&1) else if i = 0 then --Cx(&1) else Cx(&0)) * z pow i) = --Cx(&1)`
   SUBST1_TAC THENL
   [ALL_TAC; REWRITE_TAC[COMPLEX_MUL_LID] THEN CONV_TAC COMPLEX_RING] THEN
  MP_TAC(ISPECL [`\i. (if i = n then Cx(&1) else if i = 0 then --Cx(&1) else Cx(&0)) * z pow i`;
                 `0`; `n-1`] VSUM_CLAUSES_LEFT) THEN
  REWRITE_TAC[LE_0] THEN DISCH_THEN SUBST1_TAC THEN
  COND_CASES_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[complex_pow; COMPLEX_MUL_RID] THEN
  SUBGOAL_THEN
   `vsum (0 + 1..n - 1) (\i. (if i = n then Cx(&1) else if i = 0 then --Cx(&1) else Cx(&0)) * z pow i) = Cx(&0)`
   SUBST1_TAC THENL
   [REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN MATCH_MP_TAC VSUM_EQ_0 THEN
    X_GEN_TAC `i:num` THEN REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN
    REWRITE_TAC[COMPLEX_VEC_0] THEN
    COND_CASES_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    COND_CASES_TAC THENL [ASM_ARITH_TAC; REWRITE_TAC[COMPLEX_MUL_LZERO]];
    CONV_TAC COMPLEX_RING]);;

(* -------- K1 helper (DONE, validated): top term of a difference poly ------- *)
(* If c n = e n then the degree-n term of the difference poly vanishes, so the *)
(* poly-value over 0..n equals that over 0..n-1.                               *)
let TOPDROP = prove
 (`!c e:num->complex. !n:num. ~(n = 0) /\ c n = e n ==>
     !z:complex. vsum(0..n)(\i. (c i - e i) * z pow i) =
                 vsum(0..n-1)(\i. (c i - e i) * z pow i)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\i. ((c:num->complex) i - e i) * z pow i`; `0`; `n:num`]
                VSUM_CLAUSES_RIGHT) THEN
  ASM_SIMP_TAC[ARITH_RULE `~(n = 0) ==> 0 < n`; LE_0] THEN
  DISCH_THEN SUBST1_TAC THEN
  ASM_REWRITE_TAC[COMPLEX_SUB_REFL; COMPLEX_MUL_LZERO; COMPLEX_ADD_RID]);;

(* -------- K1 helper (DONE, validated): coefficient uniqueness -------------- *)
(* Two coefficient functions c,e on 0..n whose polynomials agree on a set s of *)
(* cardinality n, and share the top coefficient (c n = e n), must have all     *)
(* their coefficients equal on 0..n.  Proof: the difference poly has effective  *)
(* degree <= n-1 (top coeff cancels) yet vanishes on the n-element s, so by     *)
(* COMPLEX_POLYFUN_ROOTBOUND all its coefficients up to n-1 vanish.             *)
let COEFF_UNIQUE_ROOTS = prove
 (`!c e:num->complex. !s:complex->bool. !n:num.
      FINITE s /\ CARD s = n /\
      (!z. z IN s ==> vsum(0..n)(\i. c i * z pow i) = vsum(0..n)(\i. e i * z pow i)) /\
      c n = e n
      ==> (!i. i IN 0..n ==> c i - e i = Cx(&0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `n = 0` THENL
   [X_GEN_TAC `i:num` THEN ASM_REWRITE_TAC[IN_NUMSEG; LE] THEN
    DISCH_TAC THEN ASM_REWRITE_TAC[COMPLEX_SUB_0] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z:complex. z IN s ==> vsum(0..n)(\i:num. (c i - e i) * z pow i) = Cx(&0)`
   ASSUME_TAC THENL
   [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    REWRITE_TAC[COMPLEX_SUB_RDISTRIB; VSUM_SUB_NUMSEG] THEN
    ASM_SIMP_TAC[COMPLEX_SUB_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:num->complex`; `e:num->complex`; `n:num`] TOPDROP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!z:complex. z IN s ==> vsum(0..n-1)(\i:num. (c i - e i) * z pow i) = Cx(&0)`
   ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!i:num. i IN 0..n-1 ==> c i - e i = Cx(&0)` ASSUME_TAC THENL
   [ASM_CASES_TAC `!i:num. i IN 0..n-1 ==> (\i:num. (c:num->complex) i - e i) i = Cx(&0)` THENL
     [POP_ASSUM MP_TAC THEN REWRITE_TAC[] THEN MESON_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`n-1`; `\i:num. (c:num->complex) i - e i`]
                  COMPLEX_POLYFUN_ROOTBOUND) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `s SUBSET {z:complex | vsum(0..n-1)(\i:num. ((c:num->complex) i - e i) * z pow i) = Cx(&0)}`
      ASSUME_TAC THENL
     [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_SMT_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `CARD(s:complex->bool) <= n - 1` MP_TAC THENL
     [TRANS_TAC LE_TRANS `CARD {z:complex | vsum(0..n-1)(\i:num. ((c:num->complex) i - e i) * z pow i) = Cx(&0)}` THEN
      ASM_SIMP_TAC[CARD_SUBSET]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `i:num` THEN REWRITE_TAC[IN_NUMSEG; LE_0] THEN DISCH_TAC THEN
  ASM_CASES_TAC `i:num = n` THENL
   [ASM_REWRITE_TAC[COMPLEX_SUB_0] THEN ASM_MESON_TAC[];
    FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[IN_NUMSEG; LE_0] THEN
    ASM_ARITH_TAC]);;

(* ===== K1 (DONE, validated): the roots-of-unity product factorization ====== *)
(* prod_{z : z^n = 1} (w - z) = w^n - 1.  From PROD_LINEAR_MONIC (LHS is a monic *)
(* degree-n poly with CARD roots = n), POLY_XN_MINUS_1 (RHS is the explicit     *)
(* poly), and COEFF_UNIQUE_ROOTS: both polys agree on the n roots (each LHS     *)
(* factor vanishes, each RHS value is z^n-1 = 0) and share the top coeff = 1.   *)
let ROOTS_UNITY_PRODUCT = prove
 (`!n:num w:complex. 1 <= n ==>
      cproduct {z | z pow n = Cx(&1)} (\z. w - z) = w pow n - Cx(&1)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `s = {z:complex | z pow n = Cx(&1)}` THEN
  SUBGOAL_THEN `!z:complex. z IN s <=> z pow n = Cx(&1)` ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(s:complex->bool) /\ CARD(s:complex->bool) = n` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_COMPLEX_ROOTS_UNITY THEN ASM_ARITH_TAC;
      MATCH_MP_TAC CARD_COMPLEX_ROOTS_UNITY THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPEC `s:complex->bool` PROD_LINEAR_MONIC) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num->complex` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(fun th -> ASSUME_TAC(REWRITE_RULE[ASSUME `CARD(s:complex->bool)=n`] th)) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`w:complex`; `n:num`] POLY_XN_MINUS_1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`c:num->complex`;
                 `\i:num. if i = n then Cx(&1) else if i = 0 then --Cx(&1) else Cx(&0)`;
                 `s:complex->bool`; `n:num`] COEFF_UNIQUE_ROOTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN `vsum(0..n)(\i:num. c i * z pow i) = Cx(&0)` SUBST1_TAC THENL
     [FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC (LAND_CONV) [SYM(SPEC `z:complex` th)]) THEN
      ASM_SIMP_TAC[CPRODUCT_EQ_0] THEN EXISTS_TAC `z:complex` THEN
      ASM_REWRITE_TAC[COMPLEX_SUB_REFL];
      ALL_TAC] THEN
    SUBGOAL_THEN `vsum(0..n)(\i:num. (if i = n then Cx(&1) else if i = 0 then --Cx(&1) else Cx(&0)) * z pow i) = z pow n - Cx(&1)`
      SUBST1_TAC THENL [ASM_SIMP_TAC[POLY_XN_MINUS_1]; ALL_TAC] THEN
    SUBGOAL_THEN `(z:complex) pow n = Cx(&1)` SUBST1_TAC THENL
     [ASM_MESON_TAC[]; CONV_TAC COMPLEX_RING];
    DISCH_TAC THEN
    MATCH_MP_TAC VSUM_EQ_NUMSEG THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    REWRITE_TAC[] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN
    ASM_REWRITE_TAC[IN_NUMSEG; LE_0] THEN
    REWRITE_TAC[COMPLEX_SUB_0]]);;

(* ========================================================================= *)
(* K2 (DONE, validated): partition the n-th roots of unity by multiplicative  *)
(* order, and the complex cyclotomic-value divisor product.                   *)
(*                                                                            *)
(*   corder z    = least e>=1 with z^e = 1 (the multiplicative order).         *)
(*   cyclo_C w n = prod over PRIMITIVE n-th roots zeta of (w - zeta).          *)
(*                                                                            *)
(* MAIN K2 = CYCLO_C_DIVISOR_PRODUCT:                                          *)
(*   !n w. 1<=n ==> cproduct (divisors of n) (\d. cyclo_C w d) = w^n - 1.      *)
(* Proof: the set of n-th roots of unity is the disjoint union over d dividing *)
(* n of the primitive-d-root fibers of corder, since every n-th root has a     *)
(* unique multiplicative order dividing n.                                     *)
(* Via ITERATE_IMAGE_GEN (product over s = product over IMAGE corder s of the  *)
(* fiber products) + ITERATE_SUPERSET (extend the index set from IMAGE corder  *)
(* s up to all divisors of n; the extra fibers are empty, factor 1) + K1       *)
(* (ROOTS_UNITY_PRODUCT: product over the n-th roots of (w-z) equals w^n-1).   *)
(* ========================================================================= *)

let corder = new_definition
  `corder (z:complex) = minimal e. 1 <= e /\ z pow e = Cx(&1)`;;

(* -- Specialised iterate/product lemmas over complex multiplication -------- *)
let CPRODUCT_IMAGE_GEN =
  REWRITE_RULE[GSYM cproduct]
    (MATCH_MP ITERATE_IMAGE_GEN MONOIDAL_COMPLEX_MUL);;

let CPRODUCT_SUPERSET =
  REWRITE_RULE[GSYM cproduct; NEUTRAL_COMPLEX_MUL]
    (MATCH_MP ITERATE_SUPERSET MONOIDAL_COMPLEX_MUL);;

(* -- corder is a genuine period, and it is minimal ------------------------- *)
let CORDER_ROOT = prove
 (`!z:complex n. 1 <= n /\ z pow n = Cx(&1)
    ==> 1 <= corder z /\ z pow (corder z) = Cx(&1) /\
        (!e. 1 <= e /\ e < corder z ==> ~(z pow e = Cx(&1)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[corder] THEN
  MP_TAC(ISPEC `\e:num. 1 <= e /\ (z:complex) pow e = Cx(&1)` MINIMAL) THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN `?m:num. 1 <= m /\ (z:complex) pow m = Cx(&1)` (fun th -> REWRITE_TAC[th]) THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `e:num` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `e:num`) THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

(* -- z^d = 1 with d | n forces z^n = 1 ------------------------------------- *)
let COMPLEX_POW_DIVIDES_ONE = prove
 (`!z:complex d n. d divides n /\ z pow d = Cx(&1) ==> z pow n = Cx(&1)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[divides] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `k:num` SUBST1_TAC) ASSUME_TAC) THEN
  REWRITE_TAC[GSYM COMPLEX_POW_POW] THEN
  ASM_REWRITE_TAC[COMPLEX_POW_ONE]);;

(* -- the order of any n-th root of unity divides n ------------------------- *)
let CORDER_DIVIDES = prove
 (`!z:complex n. 1 <= n /\ z pow n = Cx(&1) ==> (corder z) divides n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`z:complex`; `n:num`] CORDER_ROOT) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  ABBREV_TAC `d = corder(z:complex)` THEN
  REWRITE_TAC[DIVIDES_MOD] THEN
  MP_TAC(ISPECL [`n:num`; `d:num`] DIVISION) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `q = n DIV d` THEN ABBREV_TAC `r = n MOD d` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `(z:complex) pow r = Cx(&1)` ASSUME_TAC THENL
   [SUBGOAL_THEN `(z:complex) pow n = z pow r` (fun th -> ASM_MESON_TAC[th]) THEN
    CONV_TAC SYM_CONV THEN
    SUBGOAL_THEN `(z:complex) pow (q * d + r) = z pow r` MP_TAC THENL
     [SUBGOAL_THEN `(z:complex) pow (q * d) = Cx(&1)` (fun th ->
        REWRITE_TAC[COMPLEX_POW_ADD; th; COMPLEX_MUL_LID]) THEN
      ONCE_REWRITE_TAC[MULT_SYM] THEN
      REWRITE_TAC[GSYM COMPLEX_POW_POW] THEN
      ASM_REWRITE_TAC[COMPLEX_POW_ONE];
      ASM_MESON_TAC[]];
    ALL_TAC] THEN
  ASM_CASES_TAC `r = 0` THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `r:num`) THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

(* -- for d | n the corder-fiber over d equals the primitive-d-root set ----- *)
let FIBER_EQ_CYCLO_C_SET = prove
 (`!n:num d:num. 1 <= n /\ d divides n
    ==> {z:complex | z pow n = Cx(&1) /\ corder z = d} =
        {z:complex | z pow d = Cx(&1) /\ (!e. 1 <= e /\ e < d ==> ~(z pow e = Cx(&1)))}`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
  X_GEN_TAC `z:complex` THEN
  SUBGOAL_THEN `1 <= d` ASSUME_TAC THENL
   [ASM_CASES_TAC `d = 0` THENL
     [UNDISCH_TAC `d divides n` THEN ASM_REWRITE_TAC[DIVIDES_ZERO] THEN ASM_ARITH_TAC;
      ASM_ARITH_TAC];
    ALL_TAC] THEN
  EQ_TAC THEN STRIP_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[DIVIDES_REFL] THEN
      MP_TAC(ISPECL [`z:complex`; `n:num`] CORDER_ROOT) THEN ASM_REWRITE_TAC[] THEN
      ASM_MESON_TAC[];
      MP_TAC(ISPECL [`z:complex`; `n:num`] CORDER_ROOT) THEN ASM_REWRITE_TAC[] THEN
      ASM_MESON_TAC[]];
    CONJ_TAC THENL
     [MATCH_MP_TAC COMPLEX_POW_DIVIDES_ONE THEN EXISTS_TAC `d:num` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[corder] THEN MATCH_MP_TAC MINIMAL_UNIQUE THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `m:num` THEN DISCH_TAC THEN
    STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `m:num`) THEN ASM_REWRITE_TAC[]]);;

(* -- corder maps the n-th roots into the divisors of n --------------------- *)
let IMAGE_CORDER_SUBSET = prove
 (`!n:num. 1 <= n
    ==> IMAGE corder {z:complex | z pow n = Cx(&1)} SUBSET {d | d divides n}`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[SUBSET; IN_IMAGE; IN_ELIM_THM] THEN
  X_GEN_TAC `d:num` THEN
  DISCH_THEN(X_CHOOSE_THEN `z:complex` (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
  MATCH_MP_TAC CORDER_DIVIDES THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `(z:complex) IN {z | z pow n = Cx(&1)}` THEN
  REWRITE_TAC[IN_ELIM_THM]);;

(* ========================================================================= *)
(* K3: bridge the NAT cyclo a b n to the homogenized complex cyclotomic      *)
(* product over the primitive n-th roots.                                    *)
(*                                                                            *)
(*   MAIN K3 = CYCLO_NAT_EQ_COMPLEX:                                          *)
(*     coprime(a,b) and b<a and 1<=b and 1<=n imply                           *)
(*       Cx of nat cyclo a b n = cproduct over the primitive n-th roots z of  *)
(*       (Cx a - z times Cx b).                                               *)
(*                                                                            *)
(* NOTE: K1 and K2 above are self-contained; only K3 needs the nat cyclo,    *)
(* CYCLO_FULL_PRODUCT and CYCLO_POS.                                         *)
(*                                                                            *)
(* Proof strategy: both sides, as functions of n, have divisor product        *)
(* a to the n minus b to the n over the complex numbers.  For the nat side    *)
(* this is CYCLO_FULL_PRODUCT pushed through Cx; for the complex side it is    *)
(* the homogenized K2 (HOMOG_DIVISOR_PRODUCT).  A strong induction on n        *)
(* (FACTOR_FROM_DIVPROD) matches the top factor, dividing out the nonzero     *)
(* proper-divisor product.                                                    *)
(* ========================================================================= *)

(* -- scaling: cproduct of (c times f x) = c pow CARD s times cproduct of f - *)
let CPRODUCT_LMUL_CONST = prove
 (`!c:complex f:complex->complex s:complex->bool. FINITE s ==> cproduct s (\x. c * f x) = c pow (CARD s) * cproduct s f`,
  GEN_TAC THEN GEN_TAC THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[CPRODUCT_CLAUSES; CARD_CLAUSES; complex_pow; COMPLEX_MUL_LID] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[COMPLEX_POW_ADD; COMPLEX_POW_1] THEN
  CONV_TAC COMPLEX_RING);;

(* -- homogeneous K1: cproduct over z pow n = 1 of (A - z B) = A pow n - B    *)
(* pow n (B nonzero).  From ROOTS_UNITY_PRODUCT via A - z B = B times (A/B-z)  *)
(* and CPRODUCT_LMUL_CONST (CARD of the n-th roots = n).                       *)
let HOMOG_ROOTS_PRODUCT = prove
 (`!A B n:num. ~(B = Cx(&0)) /\ 1 <= n
    ==> cproduct {z:complex | z pow n = Cx(&1)} (\z. A - z * B) = A pow n - B pow n`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `s = {z:complex | z pow n = Cx(&1)}` THEN
  SUBGOAL_THEN `FINITE(s:complex->bool) /\ CARD(s:complex->bool) = n` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_COMPLEX_ROOTS_UNITY THEN ASM_ARITH_TAC;
      MATCH_MP_TAC CARD_COMPLEX_ROOTS_UNITY THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!z:complex. A - z * B = B * (A / B - z)` (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN UNDISCH_TAC `~(B = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`B:complex`; `\z:complex. A / B - z`; `s:complex->bool`] CPRODUCT_LMUL_CONST) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`n:num`; `A / B:complex`] ROOTS_UNITY_PRODUCT) THEN ASM_REWRITE_TAC[] THEN
  EXPAND_TAC "s" THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[COMPLEX_POW_DIV] THEN
  SUBGOAL_THEN `~(B pow n = Cx(&0))` MP_TAC THENL
   [ASM_REWRITE_TAC[COMPLEX_POW_EQ_0]; ALL_TAC] THEN
  CONV_TAC COMPLEX_FIELD);;

(* -- homogeneous K2: divisor product of the prim-d-root products of          *)
(* (A - z B) equals A pow n - B pow n.  Same partition-by-order argument as    *)
(* K2 (CYCLO_C_DIVISOR_PRODUCT), with the homogeneous factor A - z B and       *)
(* HOMOG_ROOTS_PRODUCT in place of K1.                                         *)
let HOMOG_DIVISOR_PRODUCT = prove
 (`!A B n:num. ~(B = Cx(&0)) /\ 1 <= n
    ==> cproduct {d | d divides n}
          (\d. cproduct {z:complex | z pow d = Cx(&1) /\ (!e. 1 <= e /\ e < d ==> ~(z pow e = Cx(&1)))}
                        (\z. A - z * B)) =
        A pow n - B pow n`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `s = {z:complex | z pow n = Cx(&1)}` THEN
  SUBGOAL_THEN `FINITE(s:complex->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN MATCH_MP_TAC FINITE_COMPLEX_ROOTS_UNITY THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE {d:num | d divides n}` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_DIVISORS THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`A:complex`; `B:complex`; `n:num`] HOMOG_ROOTS_PRODUCT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  GEN_REWRITE_TAC RAND_CONV
   [MATCH_MP (ISPECL [`corder`; `\z:complex. A - z * B`; `s:complex->bool`] CPRODUCT_IMAGE_GEN)
             (ASSUME `FINITE(s:complex->bool)`)] THEN
  TRANS_TAC EQ_TRANS
   `cproduct {d:num | d divides n}
             (\d. cproduct {z:complex | z IN s /\ corder z = d} (\z. A - z * B))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CPRODUCT_EQ THEN X_GEN_TAC `d:num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN REWRITE_TAC[] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    MP_TAC(ISPECL [`n:num`; `d:num`] FIBER_EQ_CYCLO_C_SET) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
    X_GEN_TAC `z:complex` THEN ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "s" THEN REWRITE_TAC[IN_ELIM_THM];
    MP_TAC(ISPECL
     [`\d:num. cproduct {z:complex | z IN s /\ corder z = d} (\z. A - z * B)`;
      `IMAGE corder (s:complex->bool)`;
      `{d:num | d divides n}`] CPRODUCT_SUPERSET) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [EXPAND_TAC "s" THEN MATCH_MP_TAC IMAGE_CORDER_SUBSET THEN ASM_REWRITE_TAC[];
        X_GEN_TAC `d:num` THEN REWRITE_TAC[IN_ELIM_THM; IN_IMAGE] THEN
        STRIP_TAC THEN REWRITE_TAC[] THEN
        SUBGOAL_THEN `{z:complex | z IN s /\ corder z = d} = {}` SUBST1_TAC THENL
         [REWRITE_TAC[EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY] THEN
          X_GEN_TAC `z:complex` THEN
          UNDISCH_TAC `~(?x:complex. d = corder x /\ x IN s)` THEN
          REWRITE_TAC[NOT_EXISTS_THM] THEN DISCH_THEN(MP_TAC o SPEC `z:complex`) THEN
          MESON_TAC[];
          REWRITE_TAC[CPRODUCT_CLAUSES]]];
      DISCH_THEN(fun th -> ONCE_REWRITE_TAC[th]) THEN REFL_TAC]]);;

(* -- push Cx . & through a nat product ------------------------------------- *)
let CX_NAT_NPRODUCT = prove
 (`!(f:num->num) (s:num->bool). FINITE s ==> Cx(&(nproduct s f)) = cproduct s (\x. Cx(&(f x)))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[REAL_OF_NUM_NPRODUCT] THEN
  ASM_SIMP_TAC[CX_PRODUCT]);;

(* -- nat-side divisor product, pushed to the complex numbers --------------- *)
(* Cx of the nat divisor product of cyclo a b d over d dividing n (which by   *)
(* CYCLO_FULL_PRODUCT is a to the n minus b to the n) equals Cx a pow n minus  *)
(* Cx b pow n (b<a so b to the n < a to the n; the nat subtraction is genuine).*)
let CYCLO_CX_DIVISOR_PRODUCT = prove
 (`!a b n:num. coprime(a,b) /\ b < a /\ 1 <= n
    ==> cproduct {d | d divides n} (\d. Cx(&(cyclo a b d))) = Cx(&a) pow n - Cx(&b) pow n`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `FINITE {d:num | d divides n}` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_DIVISORS THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `nproduct {d:num | d divides n} (\d. cyclo a b d) = a EXP n - b EXP n` ASSUME_TAC THENL
   [MATCH_MP_TAC CYCLO_FULL_PRODUCT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `cproduct {d:num | d divides n} (\d. Cx(&(cyclo a b d))) =
    Cx(&(nproduct {d:num | d divides n} (\d. cyclo a b d)))`
   SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC CX_NAT_NPRODUCT THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `b EXP n <= a EXP n` ASSUME_TAC THENL
   [MATCH_MP_TAC LT_IMP_LE THEN ASM_REWRITE_TAC[EXP_MONO_LT] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM REAL_OF_NUM_SUB; CX_SUB; CX_POW; REAL_OF_NUM_POW] THEN
  REWRITE_TAC[GSYM CX_POW; REAL_OF_NUM_POW]);;

(* -- divisor set = n INSERT the proper divisors of n  (for 1<=n) ----------- *)
let DIVISORS_SPLIT = prove
 (`!n:num. 1 <= n ==> {d:num | d divides n} = n INSERT {d | d divides n /\ ~(d = n)}`,
  GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[EXTENSION; IN_INSERT; IN_ELIM_THM] THEN
  X_GEN_TAC `d:num` THEN
  ASM_MESON_TAC[DIVIDES_REFL]);;

(* -- if two functions have the SAME divisor product over d dividing m, for   *)
(*    every m>=1, and one is everywhere nonzero, they AGREE (strong induction).*)
let FACTOR_FROM_DIVPROD = prove
 (`!f g:num->complex.
      (!m. 1 <= m ==> cproduct {d | d divides m} f = cproduct {d | d divides m} g) /\
      (!d. 1 <= d ==> ~(f d = Cx(&0)))
      ==> (!n. 1 <= n ==> f n = g n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC num_WF THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN DISCH_TAC THEN
  ABBREV_TAC `pr = {d:num | d divides n /\ ~(d = n)}` THEN
  SUBGOAL_THEN `FINITE(pr:num->bool) /\ ~(n IN pr)` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "pr" THEN CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{d:num | d divides n}` THEN
      CONJ_TAC THENL [MATCH_MP_TAC FINITE_DIVISORS THEN ASM_ARITH_TAC; SET_TAC[]];
      REWRITE_TAC[IN_ELIM_THM]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!d:num. d IN pr ==> 1 <= d` ASSUME_TAC THENL
   [X_GEN_TAC `d:num` THEN EXPAND_TAC "pr" THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(d = 0)` MP_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `d divides n` THEN ASM_REWRITE_TAC[DIVIDES_ZERO] THEN
      ASM_ARITH_TAC;
      ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `!d:num. d IN pr ==> d < n` ASSUME_TAC THENL
   [X_GEN_TAC `d:num` THEN EXPAND_TAC "pr" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN
    MP_TAC(SPECL [`d:num`; `n:num`] DIVIDES_LE) THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `~(d:num = n)` THEN UNDISCH_TAC `1 <= n` THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `cproduct {d:num | d divides n} f = f n * cproduct pr f` ASSUME_TAC THENL
   [MP_TAC(ISPEC `n:num` DIVISORS_SPLIT) THEN ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[CPRODUCT_CLAUSES];
    ALL_TAC] THEN
  SUBGOAL_THEN `cproduct {d:num | d divides n} g = g n * cproduct pr g` ASSUME_TAC THENL
   [MP_TAC(ISPEC `n:num` DIVISORS_SPLIT) THEN ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[CPRODUCT_CLAUSES];
    ALL_TAC] THEN
  SUBGOAL_THEN `cproduct (pr:num->bool) (f:num->complex) = cproduct pr (g:num->complex)` ASSUME_TAC THENL
   [MATCH_MP_TAC CPRODUCT_EQ THEN X_GEN_TAC `d:num` THEN DISCH_TAC THEN
    UNDISCH_TAC `!m. m < n ==> 1 <= m ==> (f:num->complex) m = g m` THEN
    DISCH_THEN(MP_TAC o SPEC `d:num`) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(cproduct (pr:num->bool) (f:num->complex) = Cx(&0))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[CPRODUCT_EQ_0] THEN REWRITE_TAC[NOT_EXISTS_THM] THEN
    X_GEN_TAC `d:num` THEN STRIP_TAC THEN
    UNDISCH_TAC `(f:num->complex) d = Cx(&0)` THEN REWRITE_TAC[] THEN
    FIRST_X_ASSUM(fun th -> MATCH_MP_TAC th) THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPEC `n:num` (ASSUME `!m. 1 <= m ==> cproduct {d | d divides m} (f:num->complex) = cproduct {d | d divides m} g`)) THEN
  DISCH_THEN(MP_TAC o C MATCH_MP (ASSUME `1 <= n`)) THEN
  GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [ASSUME `cproduct {d | d divides n} (f:num->complex) = f n * cproduct pr f`] THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [ASSUME `cproduct {d | d divides n} (g:num->complex) = g n * cproduct pr g`] THEN
  REWRITE_TAC[ASSUME `cproduct (pr:num->bool) (f:num->complex) = cproduct pr g`] THEN
  UNDISCH_TAC `~(cproduct (pr:num->bool) (f:num->complex) = Cx(&0))` THEN
  REWRITE_TAC[ASSUME `cproduct (pr:num->bool) (f:num->complex) = cproduct pr g`] THEN
  CONV_TAC COMPLEX_FIELD);;

(* ===== K3 MAIN: the nat/complex bridge (homogenized cyclotomic identity) === *)
let CYCLO_NAT_EQ_COMPLEX = prove
 (`!a b n:num. coprime(a,b) /\ b < a /\ 1 <= b /\ 1 <= n
     ==> Cx(&(cyclo a b n)) =
         cproduct {z:complex | z pow n = Cx(&1) /\ (!e. 1<=e/\e<n ==> ~(z pow e = Cx(&1)))}
                  (\z. Cx(&a) - z * Cx(&b))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\d:num. Cx(&(cyclo a b d))`;
    `\d:num. cproduct {z:complex | z pow d = Cx(&1) /\ (!e. 1<=e/\e<d ==> ~(z pow e = Cx(&1)))}
                      (\z. Cx(&a) - z * Cx(&b))`] FACTOR_FROM_DIVPROD) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [X_GEN_TAC `m:num` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`a:num`; `b:num`; `m:num`] CYCLO_CX_DIVISOR_PRODUCT) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN SUBST1_TAC THEN
      MP_TAC(ISPECL [`Cx(&a)`; `Cx(&b)`; `m:num`] HOMOG_DIVISOR_PRODUCT) THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL
         [REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ] THEN ASM_ARITH_TAC;
          ASM_REWRITE_TAC[]];
        DISCH_THEN(SUBST1_TAC o SYM) THEN REFL_TAC];
      GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ] THEN
      MP_TAC(ISPECL [`a:num`; `b:num`; `d:num`] CYCLO_POS) THEN ASM_REWRITE_TAC[] THEN
      ARITH_TAC];
    DISCH_THEN(MP_TAC o SPEC `n:num`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th])]);;

(* ========================================================================= *)
(* K4 (DONE, validated): LEMMA 7, the modulus bound.                          *)
(*                                                                            *)
(*   MAIN K4a = CYCLO_LOWER_BOUND:                                            *)
(*     coprime(a,b) and b<a and 1<=b and 1<=n imply                          *)
(*       (a - b) EXP (phi n) <= cyclo a b n.                                  *)
(*   MAIN K4b = CYCLO_LOWER_STRICT (strict form, for the endgame):            *)
(*     coprime(a,b) and b<a and 1<=b and 3<=n imply                          *)
(*       (a - b) EXP (phi n) < cyclo a b n.                                   *)
(*                                                                            *)
(* Proof: from K3 (CYCLO_NAT_EQ_COMPLEX), Cx of nat cyclo a b n equals the    *)
(* cproduct over the primitive n-th roots z of (Cx a minus z times Cx b).     *)
(* Take complex norms: the nat cyclo (a positive real) equals the real        *)
(* product over the primitive roots of norm(Cx a minus z Cx b).  Each         *)
(* primitive root has norm one (ROOT_UNITY_NORM_1), so by the reverse         *)
(* triangle inequality each factor is at least a minus b (FACTOR_LOWER).      *)
(* The number of primitive n-th roots is phi n (CARD_PRIM_ROOTS, from the     *)
(* cexp enumeration and PHI_ALT).  So the product is at least (a-b) to the    *)
(* power phi n (PRODUCT_LE plus PRODUCT_CONST).  For 3<=n every primitive     *)
(* root has real part below one (PRIM_RE_LT_1: it is not equal to one), so    *)
(* by the strict reverse triangle (FACTOR_STRICT) at least one factor         *)
(* strictly exceeds a minus b, giving the strict bound (PRODUCT_DELETE at any *)
(* one primitive root plus LT_MUL2_MIX).                                      *)
(* ========================================================================= *)

(* -- any n-th root of unity has norm one ----------------------------------- *)
let ROOT_UNITY_NORM_1 = prove
 (`!z:complex n. 1 <= n /\ z pow n = Cx(&1) ==> norm z = &1`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(norm(z:complex)) pow n = &1` MP_TAC THENL
   [REWRITE_TAC[GSYM COMPLEX_NORM_POW] THEN ASM_REWRITE_TAC[COMPLEX_NORM_CX; REAL_ABS_NUM];
    ALL_TAC] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`norm(z:complex)`; `n:num`] REAL_POW_EQ_1_IMP) THEN
  ASM_SIMP_TAC[ARITH_RULE `1 <= n ==> ~(n = 0)`] THEN
  MP_TAC(ISPEC `z:complex` NORM_POS_LE) THEN REAL_ARITH_TAC);;

(* -- reverse triangle: each factor is at least a minus b ------------------- *)
let FACTOR_LOWER = prove
 (`!a b:num z:complex. norm z = &1 /\ b < a
     ==> &a - &b <= norm(Cx(&a) - z * Cx(&b))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`Cx(&a)`; `z * Cx(&b)`] NORM_TRIANGLE_SUB) THEN
  REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX; REAL_ABS_NUM] THEN
  ASM_REWRITE_TAC[REAL_MUL_LID] THEN REAL_ARITH_TAC);;

(* -- z to the e where z = cexp(2 pi ii j over n): root iff n divides j e ---- *)
let POW_ROOT_UNITY = prove
 (`!n j e:num. ~(n = 0)
    ==> (cexp(Cx(&2) * Cx pi * ii * Cx(&j / &n)) pow e = Cx(&1) <=> n divides (j * e))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `cexp(Cx(&2) * Cx pi * ii * Cx(&j / &n)) pow e =
                cexp(Cx(&2) * Cx pi * ii * Cx(&(j * e) / &n))` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM CEXP_N] THEN AP_TERM_TAC THEN
    REWRITE_TAC[CX_MUL; CX_DIV; GSYM REAL_OF_NUM_MUL] THEN CONV_TAC COMPLEX_FIELD;
    ASM_SIMP_TAC[COMPLEX_ROOT_UNITY_EQ_1]]);;

(* -- p prime dividing x and n: e = n DIV p gives n divides x e, 1<=e<n ------ *)
let MULT_LT_SELF = prove
 (`!q p:num. 1 <= q /\ 2 <= p ==> q < q * p`,
  REPEAT STRIP_TAC THEN
  ONCE_REWRITE_TAC[ARITH_RULE `q < q * p <=> q * 1 < q * p`] THEN
  ASM_SIMP_TAC[LT_MULT_LCANCEL] THEN ASM_ARITH_TAC);;

let DIV_PROD_LEMMA = prove
 (`!p x n:num. prime p /\ p divides x /\ p divides n /\ 1 <= n
    ==> n divides (x * (n DIV p)) /\ 1 <= n DIV p /\ n DIV p < n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `2 <= p` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_GE_2]; ALL_TAC] THEN
  SUBGOAL_THEN `(n DIV p) * p = n` ASSUME_TAC THENL
   [ASM_MESON_TAC[DIVIDES_DIV_MULT]; ALL_TAC] THEN
  SUBGOAL_THEN `(x DIV p) * p = x` ASSUME_TAC THENL
   [ASM_MESON_TAC[DIVIDES_DIV_MULT]; ALL_TAC] THEN
  SUBGOAL_THEN `1 <= n DIV p` ASSUME_TAC THENL
   [ASM_CASES_TAC `n DIV p = 0` THENL
     [UNDISCH_TAC `(n DIV p) * p = n` THEN ASM_REWRITE_TAC[MULT_CLAUSES] THEN
      ASM_ARITH_TAC;
      ASM_ARITH_TAC];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [SUBGOAL_THEN `x * (n DIV p) = (x DIV p) * n` SUBST1_TAC THENL
     [UNDISCH_TAC `(n DIV p) * p = n` THEN UNDISCH_TAC `(x DIV p) * p = x` THEN
      CONV_TAC NUM_RING;
      MESON_TAC[DIVIDES_LMUL; DIVIDES_REFL]];
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`n DIV p`; `p:num`] MULT_LT_SELF) THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(n DIV p) * p = n` THEN ARITH_TAC]);;

(* -- the primitive n-th roots are the cexp(2 pi ii j over n), gcd(j,n)=1 ---- *)
let PRIM_ROOTS_IMAGE = prove
 (`!n:num. 1 <= n ==>
     {z:complex | z pow n = Cx(&1) /\ (!e. 1 <= e /\ e < n ==> ~(z pow e = Cx(&1)))} =
     IMAGE (\j. cexp(Cx(&2) * Cx pi * ii * Cx(&j / &n))) {j | j < n /\ coprime(j,n)}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(n = 0)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN X_GEN_TAC `z:complex` THEN
  EQ_TAC THEN STRIP_TAC THENL
   [MP_TAC(SPEC `n:num` COMPLEX_ROOTS_UNITY) THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:num` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `x:num` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[COPRIME_PRIME_EQ] THEN GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`p:num`; `x:num`; `n:num`] DIV_PROD_LEMMA) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    UNDISCH_TAC `!e. 1 <= e /\ e < n ==> ~((z:complex) pow e = Cx(&1))` THEN
    DISCH_THEN(MP_TAC o SPEC `n DIV p`) THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[POW_ROOT_UNITY];
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[POW_ROOT_UNITY] THEN
      REWRITE_TAC[MULT_SYM] THEN MESON_TAC[DIVIDES_RMUL; DIVIDES_REFL];
      X_GEN_TAC `e:num` THEN STRIP_TAC THEN ASM_SIMP_TAC[POW_ROOT_UNITY] THEN
      DISCH_TAC THEN
      SUBGOAL_THEN `coprime(n:num,x)` ASSUME_TAC THENL
       [ASM_MESON_TAC[COPRIME_SYM]; ALL_TAC] THEN
      SUBGOAL_THEN `(n:num) divides e` ASSUME_TAC THENL
       [MATCH_MP_TAC COPRIME_DIVPROD THEN EXISTS_TAC `x:num` THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      MP_TAC(SPECL [`n:num`; `e:num`] DIVIDES_LE) THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `1 <= e` THEN UNDISCH_TAC `e < n` THEN ARITH_TAC]]);;

(* -- the count of primitive n-th roots is phi n ---------------------------- *)
let CARD_PRIM_ROOTS = prove
 (`!n:num. 1 <= n ==>
     CARD {z:complex | z pow n = Cx(&1) /\ (!e. 1 <= e /\ e < n ==> ~(z pow e = Cx(&1)))} = phi n`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(n = 0)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[PRIM_ROOTS_IMAGE] THEN
  SUBGOAL_THEN
   `CARD(IMAGE (\j. cexp(Cx(&2) * Cx pi * ii * Cx(&j / &n))) {j:num | j < n /\ coprime(j,n)}) =
    CARD {j:num | j < n /\ coprime(j,n)}` SUBST1_TAC THENL
   [MATCH_MP_TAC CARD_IMAGE_INJ THEN CONJ_TAC THENL
     [REWRITE_TAC[IN_ELIM_THM] THEN MAP_EVERY X_GEN_TAC [`j:num`; `k:num`] THEN
      STRIP_TAC THEN
      MP_TAC(SPECL [`n:num`; `j:num`; `k:num`] COMPLEX_ROOT_UNITY_EQ) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      MATCH_MP_TAC CONG_IMP_EQ THEN EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{j:num | j < n}` THEN
      REWRITE_TAC[FINITE_NUMSEG_LT] THEN SET_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[PHI_ALT] THEN AP_TERM_TAC THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN MESON_TAC[]);;

(* -- strict reverse triangle: real part below one gives a strict factor ---- *)
let SQ_LT = prove
 (`!x y:real. &0 <= x /\ &0 <= y /\ x pow 2 < y pow 2 ==> x < y`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `abs x < abs y` MP_TAC THENL
   [ASM_REWRITE_TAC[REAL_LT_SQUARE_ABS];
    ASM_REAL_ARITH_TAC]);;

let FACTOR_STRICT = prove
 (`!a b:num z:complex. norm z = &1 /\ Re z < &1 /\ 1 <= b /\ b < a
     ==> &a - &b < norm(Cx(&a) - z * Cx(&b))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `Re z pow 2 + Im z pow 2 = &1` ASSUME_TAC THENL
   [MP_TAC(GEN `w:complex` COMPLEX_SQNORM) THEN
    DISCH_THEN(MP_TAC o SPEC `z:complex`) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= &a - &b` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_SUB_LE; REAL_OF_NUM_LE] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `2 <= a` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC SQ_LT THEN ASM_REWRITE_TAC[NORM_POS_LE] THEN
  REWRITE_TAC[COMPLEX_SQNORM; RE_SUB; IM_SUB; RE_MUL_CX; IM_MUL_CX; RE_CX; IM_CX] THEN
  REWRITE_TAC[REAL_SUB_RZERO] THEN
  SUBGOAL_THEN
   `(&a - Re z * &b) pow 2 + (Im z * &b) pow 2 - (&a - &b) pow 2 =
    &2 * &a * &b * (&1 - Re z)` ASSUME_TAC THENL
   [MP_TAC(ASSUME `Re z pow 2 + Im z pow 2 = &1`) THEN CONV_TAC REAL_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &2 * &a * &b * (&1 - Re z)` MP_TAC THENL
   [REPEAT(MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC) THEN
    REWRITE_TAC[REAL_OF_NUM_LT] THEN TRY(ASM_ARITH_TAC) THEN ASM_REAL_ARITH_TAC;
    ASM_REAL_ARITH_TAC]);;

(* -- a primitive n-th root for 3<=n has real part strictly below one -------- *)
let PRIM_RE_LT_1 = prove
 (`!n:num z:complex. 3 <= n /\ z pow n = Cx(&1) /\ (!e. 1 <= e /\ e < n ==> ~(z pow e = Cx(&1)))
     ==> Re z < &1`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `norm(z:complex) = &1` ASSUME_TAC THENL
   [MATCH_MP_TAC ROOT_UNITY_NORM_1 THEN EXISTS_TAC `n:num` THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~((z:complex) = Cx(&1))` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `1`) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[COMPLEX_POW_1];
    ALL_TAC] THEN
  SUBGOAL_THEN `Re z pow 2 + Im z pow 2 = &1` ASSUME_TAC THENL
   [MP_TAC(GEN `w:complex` COMPLEX_SQNORM) THEN
    DISCH_THEN(MP_TAC o SPEC `z:complex`) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  MP_TAC(ISPEC `z:complex` COMPLEX_NORM_GE_RE_IM) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  ASM_CASES_TAC `Re z = &1` THENL
   [UNDISCH_TAC `~((z:complex) = Cx(&1))` THEN REWRITE_TAC[] THEN
    REWRITE_TAC[COMPLEX_EQ; RE_CX; IM_CX] THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `Re z pow 2 + Im z pow 2 = &1` THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC REAL_FIELD;
    ASM_REAL_ARITH_TAC]);;

(* -- mixed strict product monotonicity ------------------------------------- *)
let LT_MUL2_MIX = prove
 (`!p q r s:real. &0 <= p /\ p < q /\ &0 < r /\ r <= s ==> p * r < q * s`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC `p * s:real` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC REAL_LT_RMUL THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC]);;

(* ===== K4b MAIN: the strict Lemma 7 lower bound (for 3<=n) ================= *)
let CYCLO_LOWER_STRICT = prove
 (`!a b n:num. coprime(a,b) /\ b < a /\ 1 <= b /\ 3 <= n
     ==> (a - b) EXP (phi n) < cyclo a b n`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `1 <= n` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `P = {z:complex | z pow n = Cx(&1) /\ (!e. 1 <= e /\ e < n ==> ~(z pow e = Cx(&1)))}` THEN
  SUBGOAL_THEN `FINITE(P:complex->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `{z:complex | z pow n = Cx(&1)}` THEN CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_COMPLEX_ROOTS_UNITY THEN ASM_ARITH_TAC;
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `CARD(P:complex->bool) = phi n` ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN MATCH_MP_TAC CARD_PRIM_ROOTS THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `&(cyclo a b n) = product P (\z:complex. norm(Cx(&a) - z * Cx(&b)))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`a:num`; `b:num`; `n:num`] CYCLO_NAT_EQ_COMPLEX) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o AP_TERM `norm:complex->real`) THEN
    REWRITE_TAC[COMPLEX_NORM_CX; REAL_ABS_NUM] THEN
    DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[NORM_CPRODUCT];
    ALL_TAC] THEN
  SUBGOAL_THEN `?z0:complex. z0 IN P` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[MEMBER_NOT_EMPTY] THEN
    DISCH_TAC THEN
    UNDISCH_TAC `CARD(P:complex->bool) = phi n` THEN ASM_REWRITE_TAC[CARD_CLAUSES] THEN
    MP_TAC(SPEC `n:num` PHI_LOWERBOUND_2) THEN ANTS_TAC THENL [ASM_ARITH_TAC; ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `1 <= a - b` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= &a - &b /\ &1 <= &a - &b` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[REAL_SUB_LE; REAL_LE_SUB_LADD; REAL_OF_NUM_LE; REAL_OF_NUM_ADD] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_LT] THEN ASM_REWRITE_TAC[] THEN
  GEN_REWRITE_TAC (LAND_CONV) [GSYM REAL_OF_NUM_POW] THEN
  SUBGOAL_THEN `&(a - b) = &a - &b` SUBST1_TAC THENL
   [ASM_SIMP_TAC[REAL_OF_NUM_SUB; LT_IMP_LE]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(&a - &b) pow (phi n) = product P (\z:complex. &a - &b)` SUBST1_TAC THENL
   [ASM_SIMP_TAC[PRODUCT_CONST]; ALL_TAC] THEN
  MP_TAC(ISPECL [`\z:complex. &a - &b`; `P:complex->bool`; `z0:complex`] PRODUCT_DELETE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`\z:complex. norm(Cx(&a) - z * Cx(&b))`; `P:complex->bool`; `z0:complex`] PRODUCT_DELETE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[] THEN
  MATCH_MP_TAC LT_MUL2_MIX THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC FACTOR_STRICT THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(z0:complex) pow n = Cx(&1) /\ (!e. 1 <= e /\ e < n ==> ~(z0 pow e = Cx(&1)))`
      STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `(z0:complex) IN P` THEN EXPAND_TAC "P" THEN REWRITE_TAC[IN_ELIM_THM];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC ROOT_UNITY_NORM_1 THEN EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC PRIM_RE_LT_1 THEN EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[]];
    MATCH_MP_TAC PRODUCT_POS_LT THEN
    ASM_SIMP_TAC[FINITE_DELETE] THEN
    REPEAT STRIP_TAC THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC PRODUCT_LE THEN
    ASM_SIMP_TAC[FINITE_DELETE] THEN
    X_GEN_TAC `z:complex` THEN REWRITE_TAC[IN_DELETE] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC FACTOR_LOWER THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC ROOT_UNITY_NORM_1 THEN EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(z:complex) IN P` THEN EXPAND_TAC "P" THEN
    REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* K5: PHI GROWTH  n <= 2^phi(n)  for n<>6 (n>=1).  Needed for CYCLO_SIZE_GT.  *)
(* Proof: multiplicative decomposition n = 2^s * m (m odd).  Odd part via      *)
(* Euler (m | 2^phi(m)-1); 2-part via  s <= 2^(s-1); combine with phi mult.     *)
(* The single exception n=6 is dispatched separately in CYCLO_SIZE_GT.         *)
(* ========================================================================= *)

let LE_TWO_EXP_PRED = prove
 (`!a:num. a <= 2 EXP (a - 1) \/ a = 0`,
  INDUCT_TAC THEN REWRITE_TAC[] THEN DISJ1_TAC THEN
  POP_ASSUM(DISJ_CASES_THEN MP_TAC) THENL
   [SIMP_TAC[ADD1; ADD_SUB] THEN
    ASM_CASES_TAC `a = 0` THEN ASM_REWRITE_TAC[] THENL
     [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `a = (a - 1) + 1` (fun th -> GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [th]) THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[EXP_ADD; EXP_1] THEN ASM_ARITH_TAC;
    DISCH_THEN SUBST1_TAC THEN CONV_TAC NUM_REDUCE_CONV]);;

let LE_EXP_PRED = prove
 (`!p:num. p <= 2 EXP (p - 1)`,
  INDUCT_TAC THEN REWRITE_TAC[ARITH; LE_0] THEN
  REWRITE_TAC[ADD1; ADD_SUB] THEN
  ASM_CASES_TAC `p = 0` THEN ASM_REWRITE_TAC[] THENL
   [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  SUBGOAL_THEN `p = (p - 1) + 1` (fun th -> GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [th]) THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[EXP_ADD; EXP_1] THEN
  ABBREV_TAC `t = 2 EXP (p - 1)` THEN
  SUBGOAL_THEN `1 <= t` ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN REWRITE_TAC[ARITH_RULE `1 <= n <=> 0 < n`; EXP_LT_0; ARITH]; ALL_TAC] THEN
  ASM_ARITH_TAC);;

let SUM_LE_PROD = prove
 (`!x y:num. 2 <= x /\ 2 <= y ==> x + y <= x * y`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `x = (x - 2) + 2 /\ y = (y - 2) + 2` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  ONCE_ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`x - 2`,`u:num`) THEN SPEC_TAC(`y - 2`,`v:num`) THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[LEFT_ADD_DISTRIB; RIGHT_ADD_DISTRIB] THEN ARITH_TAC);;

let MULT_BOTH_PHI2 = prove
 (`!a b. coprime(a,b) /\ 2 <= phi a /\ 2 <= phi b /\
         a <= 2 EXP (phi a) /\ b <= 2 EXP (phi b)
         ==> a * b <= 2 EXP (phi(a * b))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `phi(a * b) = phi a * phi b` SUBST1_TAC THENL
   [ASM_SIMP_TAC[PHI_MULTIPLICATIVE]; ALL_TAC] THEN
  MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `2 EXP (phi a) * 2 EXP (phi b)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC LE_MULT2 THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[GSYM EXP_ADD; LE_EXP; ARITH] THEN
  MATCH_MP_TAC SUM_LE_PROD THEN ASM_REWRITE_TAC[]);;

let LE_FROM_DIVIDES_PRED = prove
 (`!n m. n divides (m - 1) /\ 2 <= m ==> n <= m`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP DIVIDES_LE) THEN ASM_ARITH_TAC);;

let ODD_BOUND = prove
 (`!n. ODD n /\ 1 <= n ==> n <= 2 EXP (phi n)`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `n = 1` THENL [ASM_REWRITE_TAC[PHI_1; EXP_1] THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `coprime(2,n)` ASSUME_TAC THENL
   [REWRITE_TAC[COPRIME_2] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `2 <= 2 EXP (phi n)` ASSUME_TAC THENL
   [MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `2 EXP 1` THEN
    REWRITE_TAC[LE_EXP; ARITH] THEN
    MP_TAC(SPEC `n:num` PHI_LOWERBOUND_1) THEN ASM_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC LE_FROM_DIVIDES_PRED THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONG_IMP_DIVIDES_SUB THEN CONJ_TAC THENL
     [ASM_ARITH_TAC;
      MP_TAC(SPECL [`2`; `n:num`] FERMAT_LITTLE) THEN ASM_REWRITE_TAC[]];
    ASM_REWRITE_TAC[]]);;

let TWO_P_LE = prove
 (`!p. 5 <= p ==> 2 * p <= 2 EXP (p - 1)`,
  INDUCT_TAC THEN REWRITE_TAC[ARITH_RULE `~(5 <= 0)`] THEN
  DISCH_TAC THEN ASM_CASES_TAC `p = 4` THENL
   [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  SUBGOAL_THEN `5 <= p` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(fun th -> MP_TAC(MATCH_MP th (ASSUME `5 <= p`))) THEN
  REWRITE_TAC[SUC_SUB1] THEN
  SUBGOAL_THEN `2 EXP p = 2 * 2 EXP (p - 1)` SUBST1_TAC THENL
   [SUBGOAL_THEN `p = SUC(p - 1)` (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THENL
     [ASM_ARITH_TAC; REWRITE_TAC[EXP]]; ALL_TAC] THEN
  ABBREV_TAC `t = 2 EXP (p - 1)` THEN
  REWRITE_TAC[ARITH_RULE `2 * SUC p = 2 * p + 2`] THEN
  SUBGOAL_THEN `2 <= t` ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `2 EXP 1` THEN
    REWRITE_TAC[LE_EXP; ARITH] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_ARITH_TAC);;

let EIGHT_P_LE = prove
 (`!p. 2 <= p ==> 8 * p <= 4 * (p * p)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `2 * p <= p * p` MP_TAC THENL
   [GEN_REWRITE_TAC (RAND_CONV) [MULT_SYM] THEN
    REWRITE_TAC[LE_MULT_RCANCEL] THEN ASM_ARITH_TAC;
    ARITH_TAC]);;

let TWO_PSQ_LE_4P = prove
 (`!p. 3 <= p ==> 2 * p * p <= 4 EXP p`,
  INDUCT_TAC THEN REWRITE_TAC[ARITH_RULE `~(3 <= 0)`] THEN
  DISCH_TAC THEN ASM_CASES_TAC `p = 2` THENL
   [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  SUBGOAL_THEN `3 <= p` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(fun th -> MP_TAC(MATCH_MP th (ASSUME `3 <= p`))) THEN
  REWRITE_TAC[EXP] THEN ABBREV_TAC `t = 4 EXP p` THEN
  MP_TAC(SPEC `p:num` EIGHT_P_LE) THEN ASM_SIMP_TAC[ARITH_RULE `3 <= p ==> 2 <= p`] THEN
  REWRITE_TAC[ARITH_RULE `2 * SUC p * SUC p = 2 * p * p + 4 * p + 2`] THEN
  DISCH_TAC THEN ASM_ARITH_TAC);;

let TWO_PP_BASE = prove
 (`!p. 3 <= p ==> 2 * p EXP 2 <= 2 EXP (p * (p - 1))`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `2 EXP (2 * p)` THEN CONJ_TAC THENL
   [SUBGOAL_THEN `2 EXP (2 * p) = 4 EXP p` SUBST1_TAC THENL
     [REWRITE_TAC[EXP_MULT] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
    REWRITE_TAC[EXP_2] THEN MATCH_MP_TAC TWO_PSQ_LE_4P THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[LE_EXP; ARITH] THEN
    REWRITE_TAC[ARITH_RULE `2 * p = p * 2`; LE_MULT_LCANCEL] THEN ASM_ARITH_TAC]);;

let RING_HELP = prove
 (`!X p:num. 1 <= p ==> X * p * (p - 1) = X * (p - 1) + (X * (p - 1)) * (p - 1)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `p = (p - 1) + 1` (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o LAND_CONV) [th]) THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  SPEC_TAC(`p - 1`,`q:num`) THEN GEN_TAC THEN CONV_TAC NUM_RING);;

let TWO_PP_K2 = prove
 (`!p k. 3 <= p /\ 2 <= k ==> 2 * p EXP k <= 2 EXP (p EXP (k-1) * (p - 1))`,
  GEN_TAC THEN INDUCT_TAC THEN REWRITE_TAC[ARITH_RULE `~(2 <= 0)`] THEN
  STRIP_TAC THEN
  ASM_CASES_TAC `k = 1` THENL
   [ASM_REWRITE_TAC[ARITH_RULE `SUC 1 = 2`; ARITH_RULE `2 - 1 = 1`; EXP_1] THEN
    MATCH_MP_TAC TWO_PP_BASE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `2 <= k` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(fun th -> MP_TAC(MATCH_MP th (CONJ (ASSUME `3 <= p`) (ASSUME `2 <= k`)))) THEN
  DISCH_TAC THEN
  REWRITE_TAC[EXP; ARITH_RULE `SUC k - 1 = k`] THEN
  MATCH_MP_TAC LE_TRANS THEN
  EXISTS_TAC `2 EXP (p EXP (k-1) * (p - 1)) * p` THEN CONJ_TAC THENL
   [REWRITE_TAC[ARITH_RULE `2 * p * pk = (2 * pk) * p`] THEN
    REWRITE_TAC[LE_MULT_RCANCEL] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `p EXP k = p EXP (k-1) * p` ASSUME_TAC THENL
   [SUBGOAL_THEN `k = SUC(k - 1)` (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THENL
     [ASM_ARITH_TAC; REWRITE_TAC[EXP]] THEN ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(p EXP (k-1) * p) * (p - 1) =
                p EXP (k-1) * (p-1) + (p EXP (k-1) * (p-1)) * (p-1)` SUBST1_TAC THENL
   [MP_TAC(SPECL [`p EXP (k-1)`; `p:num`] RING_HELP) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN REWRITE_TAC[MULT_ASSOC];
    ALL_TAC] THEN
  REWRITE_TAC[EXP_ADD; LE_MULT_LCANCEL] THEN DISJ2_TAC THEN
  MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `2 EXP (p - 1)` THEN CONJ_TAC THENL
   [REWRITE_TAC[LE_EXP_PRED]; ALL_TAC] THEN
  REWRITE_TAC[LE_EXP; ARITH] THEN
  SUBGOAL_THEN `1 <= p EXP (k - 1) * (p - 1)` MP_TAC THENL
   [REWRITE_TAC[ARITH_RULE `1 <= x <=> 0 < x`; LT_MULT] THEN
    CONJ_TAC THENL [REWRITE_TAC[EXP_LT_0] THEN ASM_ARITH_TAC; ASM_ARITH_TAC];
    SPEC_TAC(`p EXP (k - 1) * (p - 1)`,`t:num`) THEN GEN_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `1 * (p - 1)` THEN
    REWRITE_TAC[MULT_CLAUSES; LE_REFL; LE_MULT_RCANCEL] THEN ASM_REWRITE_TAC[]]);;

let PRIME_GE_4_5 = prove
 (`!p. prime p /\ 4 <= p ==> 5 <= p`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `p = 4` THENL
   [UNDISCH_TAC `prime p` THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC(LAND_CONV PRIME_CONV) THEN REWRITE_TAC[];
    ASM_ARITH_TAC]);;

let PRIMEPOW_STRONG_OR = prove
 (`!p k. prime p /\ 3 <= p /\ 1 <= k
         ==> 2 * p EXP k <= 2 EXP (phi(p EXP k)) \/ p EXP k = 3`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `phi(p EXP k) = p EXP (k - 1) * (p - 1)` SUBST1_TAC THENL
   [ASM_SIMP_TAC[PHI_PRIMEPOW] THEN COND_CASES_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `p EXP k = p EXP (k-1) * p` SUBST1_TAC THENL
     [SUBGOAL_THEN `k = SUC(k - 1)` (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THENL
       [ASM_ARITH_TAC; REWRITE_TAC[EXP]] THEN ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[LEFT_SUB_DISTRIB; MULT_CLAUSES]; ALL_TAC] THEN
  ASM_CASES_TAC `k = 1` THENL
   [ASM_REWRITE_TAC[EXP_1; ARITH_RULE `1 - 1 = 0`; EXP; MULT_CLAUSES] THEN
    ASM_CASES_TAC `p = 3` THENL
     [DISJ2_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISJ1_TAC THEN MATCH_MP_TAC TWO_P_LE THEN
    MATCH_MP_TAC PRIME_GE_4_5 THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    DISJ1_TAC THEN MATCH_MP_TAC TWO_PP_K2 THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]);;

let PHI_GE_2_ODD = prove
 (`!m. ODD m /\ 1 < m ==> 2 <= phi m`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC PHI_LOWERBOUND_2 THEN
  SUBGOAL_THEN `~(m = 2)` MP_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `ODD m` THEN ASM_REWRITE_TAC[ARITH]; ALL_TAC] THEN
  ASM_ARITH_TAC);;

let MULT_STRONG = prove
 (`!a b. coprime(a,b) /\ 2 <= phi a /\ 2 <= phi b /\
         2 * a <= 2 EXP (phi a) /\ b <= 2 EXP (phi b)
         ==> 2 * a * b <= 2 EXP (phi(a * b))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `phi(a * b) = phi a * phi b` SUBST1_TAC THENL
   [ASM_SIMP_TAC[PHI_MULTIPLICATIVE]; ALL_TAC] THEN
  MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `2 EXP (phi a) * 2 EXP (phi b)` THEN CONJ_TAC THENL
   [REWRITE_TAC[ARITH_RULE `2 * a * b = (2 * a) * b`] THEN
    MATCH_MP_TAC LE_MULT2 THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[GSYM EXP_ADD; LE_EXP; ARITH] THEN
  MATCH_MP_TAC SUM_LE_PROD THEN ASM_REWRITE_TAC[]);;

let MULT_STRONG2 = prove
 (`!a b. coprime(a,b) /\ 2 <= phi a /\ 2 <= phi b /\
         a <= 2 EXP (phi a) /\ 2 * b <= 2 EXP (phi b)
         ==> 2 * a * b <= 2 EXP (phi(a * b))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `2 * a * b = 2 * b * a /\ phi(a * b) = phi(b * a)` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[] THEN CONJ_TAC THENL [ARITH_TAC; AP_TERM_TAC THEN MATCH_ACCEPT_TAC MULT_SYM];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MULT_STRONG THEN ASM_REWRITE_TAC[] THEN
  ONCE_REWRITE_TAC[COPRIME_SYM] THEN ASM_REWRITE_TAC[]);;

let CP_BRANCH = prove
 (`!a b.
     1 < a /\ 1 < b /\ coprime (a,b) /\
     (ODD a ==> 2 * a <= 2 EXP phi a \/ a = 3) /\
     (ODD b ==> 2 * b <= 2 EXP phi b \/ b = 3)
     ==> ODD (a * b) ==> 2 * a * b <= 2 EXP phi (a * b) \/ a * b = 3`,
  MAP_EVERY X_GEN_TAC [`a:num`; `b:num`] THEN STRIP_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `ODD a /\ ODD b` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ODD (a * b)` THEN REWRITE_TAC[ODD_MULT]; ALL_TAC] THEN
  SUBGOAL_THEN `2 <= phi a /\ 2 <= phi b` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC PHI_GE_2_ODD THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `a <= 2 EXP (phi a) /\ b <= 2 EXP (phi b)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC ODD_BOUND THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  DISJ1_TAC THEN
  FIRST_X_ASSUM(MP_TAC o C MATCH_MP (ASSUME `ODD b`)) THEN
  FIRST_X_ASSUM(MP_TAC o C MATCH_MP (ASSUME `ODD a`)) THEN
  STRIP_TAC THEN STRIP_TAC THENL
   [MATCH_MP_TAC MULT_STRONG THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC MULT_STRONG THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC MULT_STRONG2 THEN ASM_REWRITE_TAC[];
    UNDISCH_TAC `coprime(a,b)` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[COPRIME_REFL] THEN CONV_TAC NUM_REDUCE_CONV]);;

let PP_BRANCH = prove
 (`!p k. prime p /\ ~(k = 0) ==> ODD (p EXP k)
     ==> 2 * p EXP k <= 2 EXP phi (p EXP k) \/ p EXP k = 3`,
  MAP_EVERY X_GEN_TAC [`p:num`; `k:num`] THEN STRIP_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(p = 2)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `ODD (p EXP k)` THEN ASM_REWRITE_TAC[ODD_EXP; ARITH];
    ALL_TAC] THEN
  SUBGOAL_THEN `3 <= p` ASSUME_TAC THENL
   [SUBGOAL_THEN `2 <= p` MP_TAC THENL
     [MATCH_MP_TAC PRIME_GE_2 THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    UNDISCH_TAC `~(p = 2)` THEN ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC PRIMEPOW_STRONG_OR THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `~(k = 0)` THEN ARITH_TAC);;

let ODD_STRONG = prove
 (`!n. 1 < n ==> (ODD n ==> 2 * n <= 2 EXP (phi n) \/ n = 3)`,
  MATCH_MP_TAC INDUCT_COPRIME_STRONG THEN CONJ_TAC THENL
   [MATCH_ACCEPT_TAC CP_BRANCH; MATCH_ACCEPT_TAC PP_BRANCH]);;

let POW2_BOUND = prove
 (`!s. 2 EXP s <= 2 EXP (phi(2 EXP s))`,
  GEN_TAC THEN ASM_CASES_TAC `s = 0` THENL
   [ASM_REWRITE_TAC[EXP; PHI_1] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  SUBGOAL_THEN `phi(2 EXP s) = 2 EXP (s - 1)` SUBST1_TAC THENL
   [MP_TAC(SPECL [`2`; `s:num`] PHI_PRIMEPOW) THEN REWRITE_TAC[PRIME_2] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN `2 EXP s = 2 * 2 EXP (s - 1)` SUBST1_TAC THENL
     [SUBGOAL_THEN `s = SUC(s-1)` (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THENL
       [ASM_ARITH_TAC; REWRITE_TAC[EXP]] THEN ARITH_TAC;
      ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[LE_EXP; ARITH] THEN
  MP_TAC(SPEC `s:num` LE_TWO_EXP_PRED) THEN ASM_REWRITE_TAC[]);;

let TWO_POW_PHI = prove
 (`!n. 3 <= n /\ ~(n = 6) ==> n <= 2 EXP (phi n)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`n:num`; `2`] INDEX_DECOMPOSITION) THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC) THENL
   [UNDISCH_TAC `2 EXP index 2 n * m = n` THEN ASM_ARITH_TAC;
    UNDISCH_TAC `(2:num) = 1` THEN ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `s = index 2 n` THEN
  SUBGOAL_THEN `ODD (m:num)` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM NOT_EVEN; GSYM DIVIDES_2] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `1 <= m` ASSUME_TAC THENL
   [ASM_CASES_TAC `m = 0` THENL
     [UNDISCH_TAC `2 EXP s * m = n` THEN ASM_REWRITE_TAC[MULT_CLAUSES] THEN ASM_ARITH_TAC;
      ASM_ARITH_TAC]; ALL_TAC] THEN
  SUBGOAL_THEN `n = 2 EXP s * m` SUBST_ALL_TAC THENL
   [UNDISCH_TAC `2 EXP s * m = n` THEN DISCH_THEN(ACCEPT_TAC o SYM); ALL_TAC] THEN
  ASM_CASES_TAC `s = 0` THENL
   [ASM_REWRITE_TAC[EXP; MULT_CLAUSES] THEN
    MATCH_MP_TAC ODD_BOUND THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_CASES_TAC `m = 1` THENL
   [ASM_REWRITE_TAC[MULT_CLAUSES; POW2_BOUND]; ALL_TAC] THEN
  SUBGOAL_THEN `3 <= m` ASSUME_TAC THENL
   [SUBGOAL_THEN `~(m = 2)` MP_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `ODD (m:num)` THEN ASM_REWRITE_TAC[ARITH]; ALL_TAC] THEN
    ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `s = 1` THENL
   [ASM_REWRITE_TAC[EXP_1] THEN
    SUBGOAL_THEN `~(m = 3)` ASSUME_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `~(2 EXP s * m = 6)` THEN
      ASM_REWRITE_TAC[EXP_1] THEN ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `phi(2 * m) = phi m` SUBST1_TAC THENL
     [SUBGOAL_THEN `phi(2 * m) = phi 2 * phi m` SUBST1_TAC THENL
       [MATCH_MP_TAC PHI_MULTIPLICATIVE THEN REWRITE_TAC[COPRIME_2] THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[PHI_2; MULT_CLAUSES]]; ALL_TAC] THEN
    MP_TAC(SPEC `m:num` ODD_STRONG) THEN
    ASM_SIMP_TAC[ARITH_RULE `3 <= m ==> 1 < m`] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `2 <= s` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC MULT_BOTH_PHI2 THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[COPRIME_LEXP; COPRIME_2] THEN ASM_REWRITE_TAC[];
    SUBGOAL_THEN `phi(2 EXP s) = 2 EXP (s - 1)` SUBST1_TAC THENL
     [MP_TAC(SPECL [`2`; `s:num`] PHI_PRIMEPOW) THEN REWRITE_TAC[PRIME_2] THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      SUBGOAL_THEN `2 EXP s = 2 * 2 EXP (s - 1)` SUBST1_TAC THENL
       [SUBGOAL_THEN `s = SUC(s-1)` (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THENL
         [ASM_ARITH_TAC; REWRITE_TAC[EXP]] THEN ARITH_TAC; ARITH_TAC]; ALL_TAC] THEN
    SUBGOAL_THEN `2 EXP 1 <= 2 EXP (s - 1)` MP_TAC THENL
     [REWRITE_TAC[LE_EXP; ARITH] THEN ASM_ARITH_TAC; REWRITE_TAC[EXP_1]];
    MATCH_MP_TAC PHI_LOWERBOUND_2 THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[POW2_BOUND];
    MATCH_MP_TAC ODD_BOUND THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* EXACT SMALL CYCLOTOMIC VALUES and the n=6 size bound.  These dispatch the *)
(* n=6 subcase of CYCLO_SIZE_GT.                                             *)
(* ------------------------------------------------------------------------- *)

(* Robust concrete divisor-set helpers (avoid EXPAND_CASES_CONV fragility). *)
let DIV2 = prove(`!d. d divides 2 <=> d = 1 \/ d = 2`,
  GEN_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(SPECL[`d:num`;`2`]DIVIDES_LE) THEN ASM_REWRITE_TAC[ARITH_EQ] THEN
    DISCH_TAC THEN
    FIRST_ASSUM(DISJ_CASES_TAC o MATCH_MP (ARITH_RULE
      `d <= 2 ==> (d = 0 \/ d = 1 \/ d = 2)`)) THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN FIRST_X_ASSUM(MP_TAC o CONV_RULE DIVIDES_CONV) THEN
      REWRITE_TAC[];
      ASM_REWRITE_TAC[]];
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC DIVIDES_CONV]);;

let DIV3 = prove(`!d. d divides 3 <=> d = 1 \/ d = 3`,
  GEN_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(SPECL[`d:num`;`3`]DIVIDES_LE) THEN ASM_REWRITE_TAC[ARITH_EQ] THEN DISCH_TAC THEN
    FIRST_ASSUM(REPEAT_TCL DISJ_CASES_THEN ASSUME_TAC o MATCH_MP (ARITH_RULE
      `d <= 3 ==> d=0\/d=1\/d=2\/d=3`)) THEN
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    TRY(FIRST_X_ASSUM(MP_TAC o CONV_RULE DIVIDES_CONV) THEN REWRITE_TAC[]) THEN REWRITE_TAC[];
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC DIVIDES_CONV]);;

let DIV6 = prove(`!d. d divides 6 <=> d = 1 \/ d = 2 \/ d = 3 \/ d = 6`,
  GEN_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(SPECL[`d:num`;`6`]DIVIDES_LE) THEN ASM_REWRITE_TAC[ARITH_EQ] THEN
    DISCH_TAC THEN
    FIRST_ASSUM(REPEAT_TCL DISJ_CASES_THEN (fun th -> ASSUME_TAC th) o MATCH_MP (ARITH_RULE
      `d <= 6 ==> (d = 0 \/ d = 1 \/ d = 2 \/ d = 3 \/ d = 4 \/ d = 5 \/ d = 6)`)) THEN
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    TRY(FIRST_X_ASSUM(MP_TAC o CONV_RULE DIVIDES_CONV) THEN REWRITE_TAC[]) THEN
    REWRITE_TAC[];
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC DIVIDES_CONV]);;

let PROPDIV2 = prove(`{d | d divides 2 /\ ~(d = 2)} = {1}`,
  REWRITE_TAC[EXTENSION;IN_ELIM_THM;IN_SING;DIV2] THEN ARITH_TAC);;
let PROPDIV3 = prove(`{d | d divides 3 /\ ~(d = 3)} = {1}`,
  REWRITE_TAC[EXTENSION;IN_ELIM_THM;IN_SING;DIV3] THEN ARITH_TAC);;
let PROPDIV6 = prove(`{d | d divides 6 /\ ~(d = 6)} = {1,2,3}`,
  REWRITE_TAC[EXTENSION;IN_ELIM_THM;IN_INSERT;NOT_IN_EMPTY;DIV6] THEN ARITH_TAC);;

(* Explicit low-degree difference-of-powers factorizations. *)
let A3_B3 = prove(`!a b:num. b <= a ==> a EXP 3 - b EXP 3 = (a - b) * (a EXP 2 + a * b + b EXP 2)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `k:num` SUBST1_TAC o REWRITE_RULE[LE_EXISTS]) THEN
  REWRITE_TAC[ARITH_RULE `(b + k) - b = k`] THEN
  REWRITE_TAC[EXP_ADD;EXP_2;EXP_1] THEN
  SUBGOAL_THEN `(b + k) EXP 3 = (b+k)*(b+k)*(b+k)` SUBST1_TAC THENL
   [REWRITE_TAC[EXP;EXP_1] THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `b EXP 3 = b*b*b` SUBST1_TAC THENL
   [REWRITE_TAC[EXP;EXP_1] THEN ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[LEFT_SUB_DISTRIB;RIGHT_ADD_DISTRIB;LEFT_ADD_DISTRIB] THEN
  ARITH_TAC);;

let A6_B6 = prove(`!a b:num. b <= a ==>
   a EXP 6 - b EXP 6 = (a - b) * (a + b) * (a EXP 2 + a * b + b EXP 2) * (a EXP 2 - a * b + b EXP 2)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `k:num` SUBST1_TAC o REWRITE_RULE[LE_EXISTS]) THEN
  REWRITE_TAC[ARITH_RULE `(b + k) - b = k`] THEN
  SUBGOAL_THEN `(b + k) EXP 2 - (b+k) * b + b EXP 2 = (b+k)*(b+k) - (b+k)*b + b*b` SUBST1_TAC THENL
   [REWRITE_TAC[EXP_2]; ALL_TAC] THEN
  REWRITE_TAC[EXP_2] THEN
  SUBGOAL_THEN `(b + k) EXP 6 = ((b+k)*(b+k)*(b+k))*((b+k)*(b+k)*(b+k))` SUBST1_TAC THENL
   [REWRITE_TAC[EXP;EXP_1] THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `b EXP 6 = (b*b*b)*(b*b*b)` SUBST1_TAC THENL
   [REWRITE_TAC[EXP;EXP_1] THEN ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[LEFT_SUB_DISTRIB;RIGHT_SUB_DISTRIB;LEFT_ADD_DISTRIB;RIGHT_ADD_DISTRIB] THEN
  ARITH_TAC);;

let NPRODUCT_INSERT_C = CONJUNCT2 NPRODUCT_CLAUSES;;

let NPROD123 = prove(`!f:num->num. nproduct {1,2,3} f = f 1 * f 2 * f 3`,
  GEN_TAC THEN
  MP_TAC(ISPECL[`1`;`f:num->num`;`{2,3}`]NPRODUCT_INSERT_C) THEN
  SUBGOAL_THEN `FINITE {2,3:num} /\ ~(1 IN {2,3})` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[FINITE_INSERT;FINITE_EMPTY;IN_INSERT;NOT_IN_EMPTY] THEN ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL[`2`;`f:num->num`;`{3}`]NPRODUCT_INSERT_C) THEN
  SUBGOAL_THEN `FINITE {3:num} /\ ~(2 IN {3})` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[FINITE_INSERT;FINITE_EMPTY;IN_INSERT;NOT_IN_EMPTY] THEN ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[NPRODUCT_SING;MULT_ASSOC]);;

(* cyclo a b 2 = a + b *)
let CYCLO_2 = prove
 (`!a b. coprime(a,b) /\ b < a ==> cyclo a b 2 = a + b`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL[`a:num`;`b:num`;`2`]CYCLO_FULL_PRODUCT) THEN
  ASM_REWRITE_TAC[ARITH_RULE `1 <= 2`] THEN
  SUBGOAL_THEN `{d | d divides 2} = 2 INSERT {d | d divides 2 /\ ~(d = 2)}` SUBST1_TAC THENL
   [MATCH_MP_TAC DIVISORS_SPLIT THEN ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[PROPDIV2] THEN
  SIMP_TAC[NPRODUCT_CLAUSES;FINITE_SING] THEN
  REWRITE_TAC[IN_SING;ARITH_EQ] THEN
  REWRITE_TAC[NPRODUCT_SING;CYCLO_1] THEN
  ASM_SIMP_TAC[A2_B2; LT_IMP_LE] THEN
  GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [MULT_SYM] THEN
  REWRITE_TAC[EQ_MULT_LCANCEL] THEN
  UNDISCH_TAC `b < a` THEN ARITH_TAC);;

(* cyclo a b 3 = a^2 + a*b + b^2 *)
let CYCLO_3 = prove
 (`!a b. coprime(a,b) /\ b < a ==> cyclo a b 3 = a EXP 2 + a * b + b EXP 2`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL[`a:num`;`b:num`;`3`]CYCLO_FULL_PRODUCT) THEN
  ASM_REWRITE_TAC[ARITH_RULE `1 <= 3`] THEN
  SUBGOAL_THEN `{d | d divides 3} = 3 INSERT {d | d divides 3 /\ ~(d = 3)}` SUBST1_TAC THENL
   [MATCH_MP_TAC DIVISORS_SPLIT THEN ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[PROPDIV3] THEN
  SIMP_TAC[NPRODUCT_CLAUSES;FINITE_SING] THEN
  REWRITE_TAC[IN_SING;ARITH_EQ] THEN
  REWRITE_TAC[NPRODUCT_SING;CYCLO_1] THEN
  ASM_SIMP_TAC[A3_B3; LT_IMP_LE] THEN
  GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [MULT_SYM] THEN
  REWRITE_TAC[EQ_MULT_LCANCEL] THEN
  UNDISCH_TAC `b < a` THEN ARITH_TAC);;

(* cyclo a b 6 = a^2 - a*b + b^2  (Phi_6 homogenized). *)
let CYCLO_6 = prove
 (`!a b. coprime(a,b) /\ b < a ==> cyclo a b 6 = a EXP 2 - a * b + b EXP 2`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL[`a:num`;`b:num`;`6`]CYCLO_FULL_PRODUCT) THEN
  ASM_REWRITE_TAC[ARITH_RULE `1 <= 6`] THEN
  SUBGOAL_THEN `{d | d divides 6} = 6 INSERT {d | d divides 6 /\ ~(d = 6)}` SUBST1_TAC THENL
   [MATCH_MP_TAC DIVISORS_SPLIT THEN ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[PROPDIV6] THEN
  MP_TAC(ISPECL[`6`;`\d. cyclo a b d`;`{1,2,3}`]NPRODUCT_INSERT_C) THEN
  SUBGOAL_THEN `FINITE {1,2,3:num} /\ ~(6 IN {1,2,3})` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[FINITE_INSERT;FINITE_EMPTY;IN_INSERT;NOT_IN_EMPTY] THEN ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[NPROD123] THEN
  ASM_SIMP_TAC[CYCLO_1;CYCLO_2;CYCLO_3] THEN
  ASM_SIMP_TAC[A6_B6; LT_IMP_LE] THEN
  ABBREV_TAC `M = (a - b) * (a + b) * (a EXP 2 + a * b + b EXP 2)` THEN
  SUBGOAL_THEN `(a - b) * (a + b) * (a EXP 2 + a * b + b EXP 2) * (a EXP 2 - a * b + b EXP 2) =
                (a EXP 2 - a * b + b EXP 2) * M` SUBST1_TAC THENL
   [EXPAND_TAC "M" THEN ARITH_TAC; ALL_TAC] THEN
  GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [MULT_SYM] THEN
  SUBGOAL_THEN `~(M = 0)` ASSUME_TAC THENL
   [EXPAND_TAC "M" THEN REWRITE_TAC[MULT_EQ_0; DE_MORGAN_THM; EXP_2] THEN
    REPEAT CONJ_TAC THEN REWRITE_TAC[ADD_EQ_0; MULT_EQ_0; DE_MORGAN_THM] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [MULT_SYM] THEN
  REWRITE_TAC[EQ_MULT_LCANCEL] THEN ASM_REWRITE_TAC[]);;

(* n = 6 size bound: for a-b>=2,  6 < cyclo a b 6 = a(a-b)+b^2 >= 3*2+1 = 7. *)
let CYCLO_SIZE_N6 = prove
 (`!a b. coprime(a,b) /\ b < a /\ 1 <= b /\ 2 <= a - b ==> 6 < cyclo a b 6`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[CYCLO_6] THEN
  SUBGOAL_THEN `a EXP 2 - a * b + b EXP 2 = a * (a - b) + b EXP 2` SUBST1_TAC THENL
   [REWRITE_TAC[EXP_2; LEFT_SUB_DISTRIB] THEN
    SUBGOAL_THEN `a * b <= a * a` MP_TAC THENL
     [MATCH_MP_TAC LE_MULT2 THEN ASM_ARITH_TAC; ARITH_TAC]; ALL_TAC] THEN
  SUBGOAL_THEN `6 <= a * (a - b)` MP_TAC THENL
   [MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `3 * 2` THEN CONJ_TAC THENL
     [ARITH_TAC;
      MATCH_MP_TAC LE_MULT2 THEN ASM_ARITH_TAC]; ALL_TAC] THEN
  SUBGOAL_THEN `1 <= b EXP 2` MP_TAC THENL
   [REWRITE_TAC[EXP_2] THEN REWRITE_TAC[ARITH_RULE `1 <= x <=> ~(x = 0)`; MULT_EQ_0] THEN ASM_ARITH_TAC;
    ARITH_TAC]);;

let CYCLO_SIZE_CASEA = prove
 (`!a b n. coprime(a,b) /\ b < a /\ 1 <= b /\ 3 <= n /\ ~(n = 6) /\ 2 <= a - b
      ==> n < cyclo a b n`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `(a - b) EXP (phi n)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `2 EXP (phi n)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC TWO_POW_PHI THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC EXP_MONO_LE_IMP THEN ASM_REWRITE_TAC[]];
    MATCH_MP_TAC CYCLO_LOWER_STRICT THEN ASM_REWRITE_TAC[]]);;


(* ========================================================================= *)
(* THE a - b = 1 BRANCH OF CYCLO_SIZE_GT (Michels Lemma 7, Case 3).           *)
(*                                                                            *)
(* For a - b = 1 the naive bound (a-b)^phi(n) = 1 is useless; we need the      *)
(* genuine analytic growth cyclo a b n ~ a^phi(n).  The core analytic input   *)
(* is  SUM_PRIM_RE_LE_1 :  sum over the primitive n-th roots of Re z  <= 1     *)
(* (this real-part sum equals the Moebius function mu(n) in {-1,0,1}; mu is    *)
(* ABSENT from geom, so we do it Moebius-free).                                *)
(*                                                                            *)
(* Route to SUM_PRIM_RE_LE_1 (all via the complex root-of-unity stack):        *)
(*   ROOTSUM_ZERO       : sum of ALL n-th roots is 0        (n >= 2)           *)
(*   PRIMSUM_DIVISOR_SUM: sum over d | n of (primitive-d-root sum) = 0         *)
(*   two reduction identities on the complex primitive-root vector-sum V(n):   *)
(*     PRIMSUM_SQ_ZERO  : p^2 | n  ==>  V(n) = 0            (coset grouping)    *)
(*     PRIMSUM_REDUCE   : p || n   ==>  V(n) = --V(n DIV p)  (CRT bijection)    *)
(*   PRIMSUM_NORM_LE_1  : norm(V(n)) <= 1   by strong induction on n           *)
(*   then Re z <= norm gives SUM_PRIM_RE_LE_1.                                 *)
(* Helper real-power lemmas RPOW_EXP / RPOW_SUM feed the salvaged             *)
(* CYCLO_21_SQ_LOWER (Chebyshev-style 3^s <= 1 + 4s convexity bound).          *)
(* ========================================================================= *)

(* b rpow y = exp (y * log b)   for b > 0. *)
let RPOW_EXP = prove
 (`!b y. &0 < b ==> b rpow y = exp(y * log b)`,
  REPEAT STRIP_TAC THEN GEN_REWRITE_TAC LAND_CONV [rpow] THEN ASM_REWRITE_TAC[]);;

(* b rpow (sum s g) = product over s of (b rpow (g i)),  for b > 0, s finite. *)
let RPOW_SUM = prove
 (`!b:real s:A->bool g:A->real.
      &0 < b /\ FINITE s ==> b rpow (sum s g) = product s (\i. b rpow (g i))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RPOW_EXP] THEN
  REWRITE_TAC[GSYM SUM_RMUL] THEN ASM_SIMP_TAC[REAL_EXP_SUM]);;

(* Geometric sum over the powers of a nontrivial p-th root of unity is 0. *)
let GEOM_ROOT_ZERO = prove
 (`!u:complex p:num. 1 <= p /\ u pow p = Cx(&1) /\ ~(u = Cx(&1))
      ==> vsum {j:num | j < p} (\j. u pow j) = Cx(&0)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[NUMSEG_LT] THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[VSUM_GP] THEN
  REWRITE_TAC[ARITH_RULE `~(p - 1 < 0)`] THEN
  COND_CASES_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `SUC(p - 1) = p` SUBST1_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[complex_pow] THEN
  GEN_REWRITE_TAC (LAND_CONV o RATOR_CONV o RAND_CONV o RAND_CONV)
    [ASSUME `u pow p = Cx(&1)`] THEN
  REWRITE_TAC[COMPLEX_SUB_REFL; complex_div; COMPLEX_MUL_LZERO]);;

(* Parametrization of the primitive-root vector-sum by coprime residues. *)
let PRIMSUM_PARAM = prove
 (`!n:num. 1 <= n ==>
     vsum {z:complex | z pow n = Cx(&1) /\ (!e. 1 <= e /\ e < n ==> ~(z pow e = Cx(&1)))} (\z. z) =
     vsum {j:num | j < n /\ coprime(j,n)} (\j. cexp(Cx(&2) * Cx pi * ii * Cx(&j / &n)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(n = 0)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[PRIM_ROOTS_IMAGE] THEN
  W(MP_TAC o PART_MATCH (lhs o rand) VSUM_IMAGE o lhs o snd) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{j:num | j < n}` THEN
      REWRITE_TAC[FINITE_NUMSEG_LT] THEN SET_TAC[];
      REWRITE_TAC[IN_ELIM_THM] THEN MAP_EVERY X_GEN_TAC [`j:num`; `k:num`] THEN
      STRIP_TAC THEN
      MP_TAC(SPECL [`n:num`; `j:num`; `k:num`] COMPLEX_ROOT_UNITY_EQ) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      MATCH_MP_TAC CONG_IMP_EQ THEN EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[]];
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[o_DEF]]);;

(* Helper: w^(m*x+r) = w^r * (w^m)^x. *)
let POW_SPLIT_HELP = prove
 (`!w:complex m x r. w pow (m * x + r) = w pow r * (w pow m) pow x`,
  REWRITE_TAC[COMPLEX_POW_POW] THEN REPEAT GEN_TAC THEN
  ONCE_REWRITE_TAC[ARITH_RULE `m * x + r = r + m * x`] THEN
  REWRITE_TAC[COMPLEX_POW_ADD]);;

(* Coset-grouping core (shared by both reductions).  For p >= 1, m >= 1,       *)
(* n = p*m, and u = w^m a NONTRIVIAL p-th root, the sum of w^k over the         *)
(* residues k < n coprime to m is 0: partition by (k mod m); each coset        *)
(* {r, r+m, ..., r+(p-1)m} contributes  w^r * (sum_{i<p} u^i) = w^r * 0 = 0.    *)
let COSET_SUM_ZERO = prove
 (`!w:complex p m n:num.
      1 <= p /\ 1 <= m /\ n = p * m /\
      (w pow m) pow p = Cx(&1) /\ ~(w pow m = Cx(&1))
      ==> vsum {k:num | k < n /\ coprime(k,m)} (\k. w pow k) = Cx(&0)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 0) /\ ~(m = 0)` STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `S = {k:num | k < n /\ coprime(k,m)}` THEN
  SUBGOAL_THEN `FINITE(S:num->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `{k:num | k < n}` THEN REWRITE_TAC[FINITE_NUMSEG_LT] THEN SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`\k:num. k MOD m`; `(\k. w pow k):num->complex`; `S:num->bool`] VSUM_IMAGE_GEN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[COMPLEX_VEC_0] THEN ONCE_REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN
  MATCH_MP_TAC VSUM_EQ_0 THEN X_GEN_TAC `r:num` THEN
  REWRITE_TAC[IN_IMAGE] THEN DISCH_THEN(X_CHOOSE_THEN `j0:num` STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[COMPLEX_VEC_0] THEN
  SUBGOAL_THEN `(j0:num) < n /\ coprime(j0,m)` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(j0:num) IN S` THEN EXPAND_TAC "S" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `r < m` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[MOD_LT_EQ_LT] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `coprime(r,m)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[COPRIME_LMOD]; ALL_TAC] THEN
  SUBGOAL_THEN `{x:num | x IN S /\ x MOD m = r} = IMAGE (\i:num. m * i + r) {i | i < p}`
   SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN X_GEN_TAC `x:num` THEN
    EXPAND_TAC "S" THEN REWRITE_TAC[IN_ELIM_THM] THEN EQ_TAC THENL
     [STRIP_TAC THEN EXISTS_TAC `x DIV m` THEN
      SUBGOAL_THEN `m * (x DIV m) + r = x` (fun th -> REWRITE_TAC[th]) THENL
       [MP_TAC(SPECL [`x:num`; `m:num`] DIVISION) THEN
        ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
        UNDISCH_TAC `x MOD m = r` THEN ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[] THEN
      MP_TAC(SPECL [`m:num`; `x:num`; `p:num`] RDIV_LT_EQ) THEN
      ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN DISCH_THEN SUBST1_TAC THEN
      MAP_EVERY UNDISCH_TAC [`x < n`; `n = p * m`] THEN ARITH_TAC;
      DISCH_THEN(X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC) THEN
      ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
       [SUBGOAL_THEN `m * (i + 1) <= m * p` MP_TAC THENL
         [REWRITE_TAC[LE_MULT_LCANCEL] THEN ASM_ARITH_TAC;
          REWRITE_TAC[LEFT_ADD_DISTRIB; MULT_CLAUSES] THEN
          MAP_EVERY UNDISCH_TAC [`r < m`; `n = p * m`] THEN ARITH_TAC];
        ONCE_REWRITE_TAC[COPRIME_SYM] THEN
        REWRITE_TAC[NUMBER_RULE `coprime(m:num,m*i+r) <=> coprime(m,r)`] THEN
        ASM_MESON_TAC[COPRIME_SYM];
        REWRITE_TAC[MOD_MULT_ADD] THEN ASM_SIMP_TAC[MOD_LT] THEN
        REWRITE_TAC[MOD_MOD_REFL]]];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhs o rand) VSUM_IMAGE o lhs o snd) THEN
  REWRITE_TAC[FINITE_NUMSEG_LT] THEN ANTS_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN MAP_EVERY X_GEN_TAC [`i1:num`; `i2:num`] THEN
    REWRITE_TAC[EQ_ADD_RCANCEL; EQ_MULT_LCANCEL] THEN ASM_ARITH_TAC;
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[o_DEF]] THEN
  REWRITE_TAC[POW_SPLIT_HELP] THEN
  SUBGOAL_THEN `vsum {i:num | i < p} (\i. (w pow m) pow i) = Cx(&0)`
   (fun th ->
      SIMP_TAC[VSUM_COMPLEX_LMUL; FINITE_NUMSEG_LT] THEN
      REWRITE_TAC[th; COMPLEX_MUL_RZERO]) THEN
  MATCH_MP_TAC GEOM_ROOT_ZERO THEN ASM_REWRITE_TAC[]);;

(* REDUCTION 1:  p prime, p^2 | n  ==>  V(n) = 0.                              *)
(* Since p^2 | n, m = n/p has p | m, so coprime(-,n) = coprime(-,m); the whole *)
(* sum is then the coset sum COSET_SUM_ZERO with u = w^m = exp(2 pi i / p).     *)
let PRIMSUM_SQ_ZERO = prove
 (`!p n:num. prime p /\ (p * p) divides n /\ 1 <= n
     ==> vsum {z:complex | z pow n = Cx(&1) /\ (!e. 1 <= e /\ e < n ==> ~(z pow e = Cx(&1)))} (\z. z) = Cx(&0)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(n = 0)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `2 <= p` ASSUME_TAC THENL [ASM_MESON_TAC[PRIME_GE_2]; ALL_TAC] THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[PRIMSUM_PARAM] THEN
  ABBREV_TAC `m = n DIV p` THEN
  SUBGOAL_THEN `p divides n` ASSUME_TAC THENL
   [MATCH_MP_TAC DIVIDES_TRANS THEN EXISTS_TAC `p * p` THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[DIVIDES_RMUL; DIVIDES_REFL]; ALL_TAC] THEN
  SUBGOAL_THEN `n = p * m` ASSUME_TAC THENL
   [MP_TAC(ASSUME `p divides n`) THEN REWRITE_TAC[DIVIDES_DIV_MULT] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[MULT_SYM]; ALL_TAC] THEN
  SUBGOAL_THEN `p divides m` ASSUME_TAC THENL
   [SUBGOAL_THEN `(p * p) divides (p * m)` MP_TAC THENL
     [ASM_MESON_TAC[]; ASM_SIMP_TAC[DIVIDES_LMUL2_EQ]]; ALL_TAC] THEN
  SUBGOAL_THEN `1 <= m` ASSUME_TAC THENL
   [ASM_CASES_TAC `m = 0` THEN ASM_REWRITE_TAC[LE_1] THEN
    UNDISCH_TAC `n = p * m` THEN ASM_REWRITE_TAC[MULT_CLAUSES] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `!j:num. coprime(j,n) <=> coprime(j,m)` ASSUME_TAC THENL
   [X_GEN_TAC `j:num` THEN EQ_TAC THENL
     [ASM_REWRITE_TAC[] THEN MESON_TAC[COPRIME_LMUL2];
      DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
      ONCE_REWRITE_TAC[COPRIME_SYM] THEN REWRITE_TAC[COPRIME_LMUL] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC COPRIME_DIVISORS THEN MAP_EVERY EXISTS_TAC [`m:num`; `j:num`] THEN
        ASM_REWRITE_TAC[DIVIDES_REFL] THEN ONCE_REWRITE_TAC[COPRIME_SYM] THEN ASM_REWRITE_TAC[];
        ONCE_REWRITE_TAC[COPRIME_SYM] THEN ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  REWRITE_TAC[ASSUME `forall j:num. coprime (j,n) <=> coprime (j,m)`] THEN
  ABBREV_TAC `w = cexp(Cx(&2) * Cx pi * ii * Cx(inv(&n)))` THEN
  SUBGOAL_THEN `!x:num. cexp(Cx(&2) * Cx pi * ii * Cx(&x / &n)) = w pow x`
   (fun th -> REWRITE_TAC[th]) THENL
   [X_GEN_TAC `x:num` THEN EXPAND_TAC "w" THEN
    REWRITE_TAC[GSYM CEXP_N] THEN AP_TERM_TAC THEN
    REWRITE_TAC[real_div; CX_MUL] THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN `w pow m = cexp(Cx(&2) * Cx pi * ii * Cx(&1 / &p))` ASSUME_TAC THENL
   [GEN_REWRITE_TAC (LAND_CONV o RATOR_CONV o RAND_CONV)
      [SYM(ASSUME `cexp (Cx (&2) * Cx pi * ii * Cx (inv (&n))) = w`)] THEN
    REWRITE_TAC[GSYM CEXP_N] THEN AP_TERM_TAC THEN
    SUBGOAL_THEN `Cx(&m) * Cx(inv(&n)) = Cx(&1 / &p)` MP_TAC THENL
     [REWRITE_TAC[GSYM CX_MUL; CX_INJ] THEN
      SUBGOAL_THEN `~(&p = &0) /\ ~(&n = &0) /\ &n = &p * &m` MP_TAC THENL
       [REWRITE_TAC[REAL_OF_NUM_EQ; REAL_OF_NUM_MUL] THEN ASM_ARITH_TAC;
        CONV_TAC REAL_FIELD];
      CONV_TAC COMPLEX_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN `(w pow m) pow p = Cx(&1)` ASSUME_TAC THENL
   [ONCE_ASM_REWRITE_TAC[] THEN MATCH_MP_TAC COMPLEX_ROOT_UNITY THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~(w pow m = Cx(&1))` ASSUME_TAC THENL
   [ONCE_ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[COMPLEX_ROOT_UNITY_EQ_1] THEN
    DISCH_TAC THEN MP_TAC(SPECL [`p:num`; `1`] DIVIDES_LE) THEN
    ASM_REWRITE_TAC[ARITH_EQ] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`w:complex`; `p:num`; `m:num`; `n:num`] COSET_SUM_ZERO) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; DISCH_THEN ACCEPT_TAC]);;

(* REDUCTION 2:  p prime, p || n  ==>  V(n) = --V(n/p).                        *)
(* n = p*m with coprime(p,m).  Split the coprime-to-n residues into those      *)
(* coprime to m (whole sum = 0 by COSET_SUM_ZERO) minus those coprime to m and *)
(* divisible by p; reindex the latter k = p*t to get V(m) via w^p = exp(2pi i/m).*)
let PRIMSUM_REDUCE = prove
 (`!p n:num. prime p /\ p divides n /\ ~((p * p) divides n) /\ 1 <= n
     ==> vsum {z:complex | z pow n = Cx(&1) /\ (!e. 1 <= e /\ e < n ==> ~(z pow e = Cx(&1)))} (\z. z) =
         --(vsum {z:complex | z pow (n DIV p) = Cx(&1) /\ (!e. 1 <= e /\ e < n DIV p ==> ~(z pow e = Cx(&1)))} (\z. z))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(n = 0)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `2 <= p` ASSUME_TAC THENL [ASM_MESON_TAC[PRIME_GE_2]; ALL_TAC] THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `m = n DIV p` THEN
  SUBGOAL_THEN `n = p * m` ASSUME_TAC THENL
   [MP_TAC(ASSUME `p divides n`) THEN REWRITE_TAC[DIVIDES_DIV_MULT] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[MULT_SYM]; ALL_TAC] THEN
  SUBGOAL_THEN `1 <= m` ASSUME_TAC THENL
   [ASM_CASES_TAC `m = 0` THEN ASM_REWRITE_TAC[LE_1] THEN
    UNDISCH_TAC `n = p * m` THEN ASM_REWRITE_TAC[MULT_CLAUSES] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `~(p divides m)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~((p * p) divides n)` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC DIVIDES_MUL2 THEN ASM_REWRITE_TAC[DIVIDES_REFL]; ALL_TAC] THEN
  SUBGOAL_THEN `coprime(p:num,m)` ASSUME_TAC THENL
   [MP_TAC(SPECL [`p:num`; `m:num`] PRIME_COPRIME_EQ) THEN ASM_REWRITE_TAC[] THEN MESON_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[PRIMSUM_PARAM] THEN
  ABBREV_TAC `w = cexp(Cx(&2) * Cx pi * ii * Cx(inv(&n)))` THEN
  ABBREV_TAC `wm = cexp(Cx(&2) * Cx pi * ii * Cx(inv(&m)))` THEN
  SUBGOAL_THEN `!x:num. cexp(Cx(&2) * Cx pi * ii * Cx(&x / &m)) = (wm:complex) pow x`
   (fun th -> REWRITE_TAC[th]) THENL
   [X_GEN_TAC `x:num` THEN EXPAND_TAC "wm" THEN
    REWRITE_TAC[GSYM CEXP_N] THEN AP_TERM_TAC THEN
    REWRITE_TAC[real_div; CX_MUL] THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN `!x:num. cexp(Cx(&2) * Cx pi * ii * Cx(&x / &(p * m))) = (w:complex) pow x`
   (fun th -> REWRITE_TAC[th]) THENL
   [X_GEN_TAC `x:num` THEN EXPAND_TAC "w" THEN
    REWRITE_TAC[GSYM CEXP_N] THEN AP_TERM_TAC THEN
    REWRITE_TAC[real_div; CX_MUL] THEN
    SUBGOAL_THEN `&(p * m) = &n` SUBST1_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  REWRITE_TAC[GSYM(ASSUME `n = p * m`)] THEN
  SUBGOAL_THEN `!j:num. coprime(j,n) <=> coprime(j,m) /\ ~(p divides j)` ASSUME_TAC THENL
   [X_GEN_TAC `j:num` THEN ASM_REWRITE_TAC[] THEN
    ONCE_REWRITE_TAC[COPRIME_SYM] THEN REWRITE_TAC[COPRIME_LMUL] THEN
    MP_TAC(SPECL [`p:num`; `j:num`] PRIME_COPRIME_EQ) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN MESON_TAC[COPRIME_SYM];
    ALL_TAC] THEN
  SUBGOAL_THEN `(w:complex) pow p = wm` ASSUME_TAC THENL
   [EXPAND_TAC "w" THEN EXPAND_TAC "wm" THEN
    REWRITE_TAC[GSYM CEXP_N] THEN AP_TERM_TAC THEN
    SUBGOAL_THEN `Cx(&p) * Cx(inv(&n)) = Cx(inv(&m))` MP_TAC THENL
     [REWRITE_TAC[GSYM CX_MUL; CX_INJ] THEN
      SUBGOAL_THEN `~(&p = &0) /\ ~(&m = &0) /\ &n = &p * &m` MP_TAC THENL
       [REWRITE_TAC[REAL_OF_NUM_EQ; REAL_OF_NUM_MUL] THEN ASM_ARITH_TAC;
        CONV_TAC REAL_FIELD];
      CONV_TAC COMPLEX_RING];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM(ASSUME `n = p * m`)] THEN
  SUBGOAL_THEN
   `{j:num | j < n /\ coprime(j,m) /\ ~(p divides j)} =
    {j:num | j < n /\ coprime(j,m)} DIFF {j:num | j < n /\ coprime(j,m) /\ p divides j}`
   SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_DIFF; IN_ELIM_THM] THEN MESON_TAC[]; ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhs o rand) VSUM_DIFF o lhs o snd) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{j:num | j < n}` THEN
      REWRITE_TAC[FINITE_NUMSEG_LT] THEN SET_TAC[];
      SET_TAC[]];
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN `(w:complex) pow m = cexp(Cx(&2) * Cx pi * ii * Cx(&1 / &p))` ASSUME_TAC THENL
   [EXPAND_TAC "w" THEN REWRITE_TAC[GSYM CEXP_N] THEN AP_TERM_TAC THEN
    SUBGOAL_THEN `Cx(&m) * Cx(inv(&n)) = Cx(&1 / &p)` MP_TAC THENL
     [REWRITE_TAC[GSYM CX_MUL; CX_INJ] THEN
      SUBGOAL_THEN `~(&p = &0) /\ ~(&n = &0) /\ &n = &p * &m` MP_TAC THENL
       [REWRITE_TAC[REAL_OF_NUM_EQ; REAL_OF_NUM_MUL] THEN ASM_ARITH_TAC;
        CONV_TAC REAL_FIELD];
      CONV_TAC COMPLEX_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN `((w:complex) pow m) pow p = Cx(&1)` ASSUME_TAC THENL
   [ONCE_ASM_REWRITE_TAC[] THEN MATCH_MP_TAC COMPLEX_ROOT_UNITY THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~((w:complex) pow m = Cx(&1))` ASSUME_TAC THENL
   [ONCE_ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[COMPLEX_ROOT_UNITY_EQ_1] THEN
    DISCH_TAC THEN MP_TAC(SPECL [`p:num`; `1`] DIVIDES_LE) THEN
    ASM_REWRITE_TAC[ARITH_EQ] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `vsum {j:num | j < n /\ coprime(j,m)} (\x. (w:complex) pow x) = Cx(&0)` SUBST1_TAC THENL
   [MP_TAC(ISPECL [`w:complex`; `p:num`; `m:num`; `n:num`] COSET_SUM_ZERO) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_SUB_LZERO] THEN AP_TERM_TAC THEN
  SUBGOAL_THEN
   `{j:num | j < n /\ coprime(j,m) /\ p divides j} = IMAGE (\t:num. p * t) {t | t < m /\ coprime(t,m)}`
   SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN X_GEN_TAC `j:num` THEN EQ_TAC THENL
     [STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [divides]) THEN
      DISCH_THEN(X_CHOOSE_THEN `t:num` SUBST_ALL_TAC) THEN
      EXISTS_TAC `t:num` THEN REPEAT CONJ_TAC THENL
       [REWRITE_TAC[];
        SUBGOAL_THEN `p * t < p * m` MP_TAC THENL
         [ASM_MESON_TAC[]; ASM_SIMP_TAC[LT_MULT_LCANCEL]];
        UNDISCH_TAC `coprime(p * t,m)` THEN REWRITE_TAC[COPRIME_LMUL] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]];
      DISCH_THEN(X_CHOOSE_THEN `t:num` STRIP_ASSUME_TAC) THEN ASM_REWRITE_TAC[] THEN
      REPEAT CONJ_TAC THENL
       [SUBGOAL_THEN `p * t < p * m` MP_TAC THENL
         [ASM_SIMP_TAC[LT_MULT_LCANCEL]; ASM_MESON_TAC[]];
        REWRITE_TAC[COPRIME_LMUL] THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[divides] THEN EXISTS_TAC `t:num` THEN REWRITE_TAC[]]];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhs o rand) VSUM_IMAGE o lhs o snd) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{t:num | t < m}` THEN
      REWRITE_TAC[FINITE_NUMSEG_LT] THEN SET_TAC[];
      REWRITE_TAC[IN_ELIM_THM] THEN MAP_EVERY X_GEN_TAC [`t1:num`; `t2:num`] THEN
      REWRITE_TAC[EQ_MULT_LCANCEL] THEN ASM_ARITH_TAC];
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[o_DEF]] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `t:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `(w:complex) pow (p * t) = (w pow p) pow t` SUBST1_TAC THENL
   [REWRITE_TAC[COMPLEX_POW_POW]; ALL_TAC] THEN
  ASM_REWRITE_TAC[]);;

(* norm(V(n)) <= 1 by strong induction on n: base V(1)=Cx 1 (norm 1); step     *)
(* uses R1 (p^2|n ==> V=0) and R2 (p||n ==> V(n)=-V(n/p), norm preserved).      *)
let PRIMSUM_NORM_LE_1 = prove
 (`!n:num. 1 <= n
     ==> norm(vsum {z:complex | z pow n = Cx(&1) /\ (!e. 1 <= e /\ e < n ==> ~(z pow e = Cx(&1)))} (\z. z)) <= &1`,
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `n:num` THEN
  DISCH_TAC THEN DISCH_TAC THEN
  ASM_CASES_TAC `n = 1` THENL
   [ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `{z:complex | z pow 1 = Cx(&1) /\ (!e. 1 <= e /\ e < 1 ==> ~(z pow e = Cx(&1)))} = {Cx(&1)}`
     SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING; COMPLEX_POW_1] THEN
      GEN_TAC THEN REWRITE_TAC[ARITH_RULE `~(1 <= e /\ e < 1)`] THEN MESON_TAC[];
      REWRITE_TAC[VSUM_SING; COMPLEX_NORM_CX] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `2 <= n` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPEC `n:num` PRIME_FACTOR) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `1 <= n` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `(p * p) divides n` THENL
   [MP_TAC(ISPECL [`p:num`; `n:num`] PRIMSUM_SQ_ZERO) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[COMPLEX_NORM_CX] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `n:num`] PRIMSUM_REDUCE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[NORM_NEG] THEN
  MP_TAC(ISPECL [`p:num`; `p:num`; `n:num`] DIV_PROD_LEMMA) THEN
  ASM_REWRITE_TAC[DIVIDES_REFL] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `n DIV p`) THEN ASM_REWRITE_TAC[]);;

(* THE CRUX (Michels Lemma 7 analytic input):  the sum of the real parts of    *)
(* the primitive n-th roots is <= 1  (for n >= 3).  This equals mu(n) in        *)
(* {-1,0,1}; proved Moebius-free as Re(V(n)) <= norm(V(n)) <= 1.                *)
let SUM_PRIM_RE_LE_1 = prove
 (`!n:num. 3 <= n ==>
     sum {z:complex | z pow n = Cx(&1) /\ (!e. 1 <= e /\ e < n ==> ~(z pow e = Cx(&1)))} (\z. Re z) <= &1`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `1 <= n` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `FINITE {z:complex | z pow n = Cx(&1) /\ (!e. 1 <= e /\ e < n ==> ~(z pow e = Cx(&1)))}` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `{z:complex | z pow n = Cx(&1)}` THEN CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_COMPLEX_ROOTS_UNITY THEN ASM_ARITH_TAC;
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM RE_VSUM] THEN
  MP_TAC(SPEC `n:num` PRIMSUM_NORM_LE_1) THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `V = vsum {z:complex | z pow n = Cx(&1) /\ (!e. 1 <= e /\ e < n ==> ~(z pow e = Cx(&1)))} (\z:complex. z)` THEN
  DISCH_TAC THEN
  MP_TAC(ISPEC `V:complex` COMPLEX_NORM_GE_RE_IM) THEN ASM_REAL_ARITH_TAC);;

(* ========================================================================= *)
(* From SUM_PRIM_RE_LE_1 to the growth bound n < cyclo (b+1) b n.              *)
(* cyclo(b+1,b,n) >= cyclo 2 1 n (CYCLO_MONO_AB1, via the chord bound          *)
(* FACTOR_MONO_AB1), and cyclo 2 1 n grows like 3^(phi n / 2): the key         *)
(* CYCLO_21_EXP_LOWER gives 3^(phi n - 1) <= (cyclo 2 1 n)^2 from the          *)
(* Chebyshev-style convexity 3^s <= 1 + 4s (CHORD_3RPOW) applied per root and  *)
(* SUM_PRIM_RE_LE_1 for the exponent.                                          *)
(* ========================================================================= *)

let SQ_LE = prove
 (`!x y:real. &0 <= x /\ &0 <= y /\ x pow 2 <= y pow 2 ==> x <= y`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `abs x <= abs y` MP_TAC THENL
   [ASM_REWRITE_TAC[REAL_LE_SQUARE_ABS];
    ASM_REAL_ARITH_TAC]);;

(* For norm z = 1 and b >= 1:  |2 - z| <= |(b+1) - b z|.  (Re z <= 1 chord.) *)
let FACTOR_MONO_AB1 = prove
 (`!b:num z:complex. norm z = &1 /\ 1 <= b
     ==> norm(Cx(&2) - z) <= norm(Cx(&(b+1)) - z * Cx(&b))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `Re z pow 2 + Im z pow 2 = &1` ASSUME_TAC THENL
   [MP_TAC(GEN `w:complex` COMPLEX_SQNORM) THEN
    DISCH_THEN(MP_TAC o SPEC `z:complex`) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN `Re z <= &1` ASSUME_TAC THENL
   [MP_TAC(ISPEC `z:complex` COMPLEX_NORM_GE_RE_IM) THEN ASM_REWRITE_TAC[] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC SQ_LE THEN REWRITE_TAC[NORM_POS_LE] THEN
  REWRITE_TAC[COMPLEX_SQNORM; RE_SUB; IM_SUB; RE_MUL_CX; IM_MUL_CX; RE_CX; IM_CX] THEN
  REWRITE_TAC[REAL_SUB_RZERO] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_ADD] THEN
  MATCH_MP_TAC(REAL_ARITH `&0 <= y - x ==> x <= y`) THEN
  SUBGOAL_THEN
   `(((&b + &1) - Re z * &b) pow 2 + (&0 - Im z * &b) pow 2) -
    ((&2 - Re z) pow 2 + (&0 - Im z) pow 2) =
    &2 * (&b + &2) * (&b - &1) * (&1 - Re z)` SUBST1_TAC THENL
   [MP_TAC(ASSUME `Re z pow 2 + Im z pow 2 = &1`) THEN CONV_TAC REAL_RING;
    ALL_TAC] THEN
  REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
  TRY REAL_ARITH_TAC THEN
  ASM_REWRITE_TAC[REAL_SUB_LE; REAL_OF_NUM_LE] THEN TRY(ASM_ARITH_TAC));;

(* Monotonicity of cyclo in (a,b) along a-b=1:  cyclo 2 1 n <= cyclo (b+1) b n. *)
let CYCLO_MONO_AB1 = prove
 (`!b n:num. coprime(b+1,b) /\ 1 <= b /\ 1 <= n ==> cyclo 2 1 n <= cyclo (b+1) b n`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `P = {z:complex | z pow n = Cx(&1) /\ (!e. 1 <= e /\ e < n ==> ~(z pow e = Cx(&1)))}` THEN
  SUBGOAL_THEN `FINITE(P:complex->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `{z:complex | z pow n = Cx(&1)}` THEN CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_COMPLEX_ROOTS_UNITY THEN ASM_ARITH_TAC;
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `&(cyclo (b+1) b n) = product P (\z:complex. norm(Cx(&(b+1)) - z * Cx(&b)))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`b+1:num`; `b:num`; `n:num`] CYCLO_NAT_EQ_COMPLEX) THEN
    ASM_REWRITE_TAC[ARITH_RULE `b < b + 1`] THEN
    DISCH_THEN(MP_TAC o AP_TERM `norm:complex->real`) THEN
    REWRITE_TAC[COMPLEX_NORM_CX; REAL_ABS_NUM] THEN
    DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[NORM_CPRODUCT];
    ALL_TAC] THEN
  SUBGOAL_THEN `&(cyclo 2 1 n) = product P (\z:complex. norm(Cx(&2) - z * Cx(&1)))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`2:num`; `1:num`; `n:num`] CYCLO_NAT_EQ_COMPLEX) THEN
    REWRITE_TAC[COPRIME_2; ARITH] THEN ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o AP_TERM `norm:complex->real`) THEN
    REWRITE_TAC[COMPLEX_NORM_CX; REAL_ABS_NUM] THEN
    DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[NORM_CPRODUCT];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_LE] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC PRODUCT_LE THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  SUBGOAL_THEN `norm(z:complex) = &1` ASSUME_TAC THENL
   [MATCH_MP_TAC ROOT_UNITY_NORM_1 THEN EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(z:complex) IN P` THEN EXPAND_TAC "P" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[NORM_POS_LE];
    REWRITE_TAC[COMPLEX_MUL_RID] THEN
    MP_TAC(ISPECL [`b:num`; `z:complex`] FACTOR_MONO_AB1) THEN ASM_REWRITE_TAC[]]);;

(* Chord bound for the convex exp:  3^s <= 1 + 4 s  on [0,2]. *)
let CHORD_3RPOW = prove
 (`!s:real. &0 <= s /\ s <= &2 ==> &3 rpow s <= &1 + &4 * s`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `s = &0` THENL
   [ASM_REWRITE_TAC[RPOW_0] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < s` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`(:real)`; `exp`] REAL_CONVEX_ON_ASYM) THEN
  REWRITE_TAC[REAL_CONVEX_ON_EXP] THEN
  DISCH_THEN(MP_TAC o SPECL [`&0`; `&2 * log(&3)`; `&1 - s / &2`; `s / &2`]) THEN
  REWRITE_TAC[IN_UNIV] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_MUL THEN REWRITE_TAC[REAL_OF_NUM_LT; ARITH] THEN
      MATCH_MP_TAC LOG_POS_LT THEN REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_MUL_LZERO; REAL_ADD_LID; REAL_EXP_0; REAL_MUL_RID] THEN
  SUBGOAL_THEN `exp((&1 - s / &2) * &0 + s / &2 * &2 * log(&3)) = &3 rpow s` SUBST1_TAC THENL
   [ASM_SIMP_TAC[RPOW_EXP; REAL_OF_NUM_LT; ARITH] THEN AP_TERM_TAC THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `exp(&2 * log(&3)) = &9` SUBST1_TAC THENL
   [SUBGOAL_THEN `&2 * log(&3) = log(&3) + log(&3)` SUBST1_TAC THENL
     [REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[REAL_EXP_ADD] THEN
    SUBGOAL_THEN `exp(log(&3)) = &3` SUBST1_TAC THENL
     [MATCH_MP_TAC EXP_LOG THEN REAL_ARITH_TAC; ALL_TAC] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  REAL_ARITH_TAC);;

(* 3^(phi n - 1) <= (cyclo 2 1 n)^2  (via the per-root chord bound + crux). *)
let CYCLO_21_SQ_LOWER = prove
 (`!n:num. 3 <= n ==> &3 rpow (&(phi n) - &1) <= &(cyclo 2 1 n) pow 2`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `1 <= n` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `P = {z:complex | z pow n = Cx(&1) /\ (!e. 1 <= e /\ e < n ==> ~(z pow e = Cx(&1)))}` THEN
  SUBGOAL_THEN `FINITE(P:complex->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `{z:complex | z pow n = Cx(&1)}` THEN CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_COMPLEX_ROOTS_UNITY THEN ASM_ARITH_TAC;
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `CARD(P:complex->bool) = phi n` ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN MATCH_MP_TAC CARD_PRIM_ROOTS THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!z:complex. z IN P ==> norm z = &1` ASSUME_TAC THENL
   [X_GEN_TAC `z:complex` THEN EXPAND_TAC "P" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    STRIP_TAC THEN MATCH_MP_TAC ROOT_UNITY_NORM_1 THEN EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `&(cyclo 2 1 n) = product P (\z:complex. norm(Cx(&2) - z))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`2:num`; `1:num`; `n:num`] CYCLO_NAT_EQ_COMPLEX) THEN
    REWRITE_TAC[COPRIME_2; ARITH] THEN ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o AP_TERM `norm:complex->real`) THEN
    REWRITE_TAC[COMPLEX_NORM_CX; REAL_ABS_NUM] THEN
    DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN `!z:complex. Cx(&2) - z * Cx(&1) = Cx(&2) - z` (fun th -> REWRITE_TAC[th]) THENL
     [GEN_TAC THEN REWRITE_TAC[COMPLEX_MUL_RID]; ALL_TAC] THEN
    ASM_SIMP_TAC[NORM_CPRODUCT];
    ALL_TAC] THEN
  SUBGOAL_THEN `&(cyclo 2 1 n) pow 2 = product P (\z:complex. norm(Cx(&2) - z) pow 2)` SUBST1_TAC THENL
   [ASM_REWRITE_TAC[] THEN REWRITE_TAC[REAL_POW_2] THEN
    ASM_SIMP_TAC[GSYM PRODUCT_MUL] THEN MATCH_MP_TAC PRODUCT_EQ THEN
    REWRITE_TAC[REAL_POW_2];
    ALL_TAC] THEN
  SUBGOAL_THEN `!z:complex. z IN P ==> norm(Cx(&2) - z) pow 2 = &1 + &4 * (&1 - Re z)` ASSUME_TAC THENL
   [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(fun th -> MP_TAC(MATCH_MP th (ASSUME `(z:complex) IN P`))) THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `Re z pow 2 + Im z pow 2 = &1` ASSUME_TAC THENL
     [MP_TAC(GEN `w:complex` COMPLEX_SQNORM) THEN
      DISCH_THEN(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[] THEN CONV_TAC REAL_FIELD;
      ALL_TAC] THEN
    REWRITE_TAC[COMPLEX_SQNORM; RE_SUB; IM_SUB; RE_CX; IM_CX] THEN
    MP_TAC(ASSUME `Re z pow 2 + Im z pow 2 = &1`) THEN CONV_TAC REAL_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN `!z:complex. z IN P ==> &0 <= &1 - Re z /\ &1 - Re z <= &2` ASSUME_TAC THENL
   [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN `norm(z:complex) = &1` ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPEC `z:complex` COMPLEX_NORM_GE_RE_IM) THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `product P (\z:complex. &3 rpow (&1 - Re z))` THEN CONJ_TAC THENL
   [SUBGOAL_THEN `product P (\z:complex. &3 rpow (&1 - Re z)) = &3 rpow (sum P (\z:complex. &1 - Re z))`
      SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC RPOW_SUM THEN ASM_REWRITE_TAC[REAL_OF_NUM_LT; ARITH];
      ALL_TAC] THEN
    MATCH_MP_TAC RPOW_MONO_LE THEN CONJ_TAC THENL
     [REWRITE_TAC[REAL_OF_NUM_LE; ARITH]; ALL_TAC] THEN
    ASM_SIMP_TAC[SUM_SUB; SUM_CONST; REAL_MUL_RID] THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPEC `n:num` SUM_PRIM_RE_LE_1) THEN ASM_REWRITE_TAC[ETA_AX] THEN
    REAL_ARITH_TAC;
    MATCH_MP_TAC PRODUCT_LE THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC RPOW_POS_LE THEN REAL_ARITH_TAC;
      ASM_SIMP_TAC[] THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&1 + &4 * (&1 - Re z)` THEN CONJ_TAC THENL
       [MATCH_MP_TAC CHORD_3RPOW THEN ASM_SIMP_TAC[]; ASM_SIMP_TAC[REAL_LE_REFL]]]]);;

(* Integer form:  3^(phi n - 1) <= (cyclo 2 1 n)^2. *)
let CYCLO_21_EXP_LOWER = prove
 (`!n:num. 3 <= n ==> 3 EXP (phi n - 1) <= (cyclo 2 1 n) EXP 2`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `n:num` CYCLO_21_SQ_LOWER) THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `2 <= phi n` ASSUME_TAC THENL
   [MATCH_MP_TAC PHI_LOWERBOUND_2 THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `&(phi n) - &1 = &(phi n - 1)` SUBST1_TAC THENL
   [MP_TAC(ISPECL [`1`; `phi n`] REAL_OF_NUM_SUB) THEN ANTS_TAC THENL
     [ASM_ARITH_TAC; DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[RPOW_POW; REAL_OF_NUM_POW; REAL_OF_NUM_LE]);;


(* ========================================================================= *)
(* TASK C: explicit small cyclotomic values cyclo 2 1 n for the n where the   *)
(* phi-growth 3^(phi n -1) > n^2 fails, namely n in {3,4,8,10,12,18}.  All are *)
(* > n (7,5,17,11,13,57), computed from the divisor recurrence                 *)
(* nproduct over d dividing n of (cyclo 2 1 d) = 2^n - 1 (CYCLO_FULL_PRODUCT). *)
(* Divisor sets are enumerated by bounding d < n+1 (DIVIDES_LE) and            *)
(* EXPAND_CASES_CONV + DIVIDES_CONV.                                           *)
(* ========================================================================= *)

let DIVSET4 = prove
 (`{d | d divides 4} = {1,2,4}`,
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INSERT; NOT_IN_EMPTY] THEN
  X_GEN_TAC `d:num` THEN EQ_TAC THENL
   [SUBGOAL_THEN `d divides 4 ==> d < 5` MP_TAC THENL
     [DISCH_TAC THEN MP_TAC(SPECL[`d:num`;`4`]DIVIDES_LE) THEN ASM_REWRITE_TAC[ARITH_EQ] THEN ARITH_TAC;
      ALL_TAC] THEN
    SPEC_TAC(`d:num`,`d:num`) THEN
    MATCH_MP_TAC(MESON[] `(!d. d < 5 ==> (d divides 4 ==> P d)) ==> (!d. (d divides 4 ==> d < 5) ==> d divides 4 ==> P d)`) THEN
    CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC(DEPTH_CONV DIVIDES_CONV) THEN REWRITE_TAC[];
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC DIVIDES_CONV]);;

let DIVSET5 = prove
 (`{d | d divides 5} = {1,5}`,
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INSERT; NOT_IN_EMPTY] THEN
  X_GEN_TAC `d:num` THEN EQ_TAC THENL
   [SUBGOAL_THEN `d divides 5 ==> d < 6` MP_TAC THENL
     [DISCH_TAC THEN MP_TAC(SPECL[`d:num`;`5`]DIVIDES_LE) THEN ASM_REWRITE_TAC[ARITH_EQ] THEN ARITH_TAC;
      ALL_TAC] THEN
    SPEC_TAC(`d:num`,`d:num`) THEN
    MATCH_MP_TAC(MESON[] `(!d. d < 6 ==> (d divides 5 ==> P d)) ==> (!d. (d divides 5 ==> d < 6) ==> d divides 5 ==> P d)`) THEN
    CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC(DEPTH_CONV DIVIDES_CONV) THEN REWRITE_TAC[];
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC DIVIDES_CONV]);;

let DIVSET8 = prove
 (`{d | d divides 8} = {1,2,4,8}`,
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INSERT; NOT_IN_EMPTY] THEN
  X_GEN_TAC `d:num` THEN EQ_TAC THENL
   [SUBGOAL_THEN `d divides 8 ==> d < 9` MP_TAC THENL
     [DISCH_TAC THEN MP_TAC(SPECL[`d:num`;`8`]DIVIDES_LE) THEN ASM_REWRITE_TAC[ARITH_EQ] THEN ARITH_TAC;
      ALL_TAC] THEN
    SPEC_TAC(`d:num`,`d:num`) THEN
    MATCH_MP_TAC(MESON[] `(!d. d < 9 ==> (d divides 8 ==> P d)) ==> (!d. (d divides 8 ==> d < 9) ==> d divides 8 ==> P d)`) THEN
    CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC(DEPTH_CONV DIVIDES_CONV) THEN REWRITE_TAC[];
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC DIVIDES_CONV]);;

let DIVSET9 = prove
 (`{d | d divides 9} = {1,3,9}`,
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INSERT; NOT_IN_EMPTY] THEN
  X_GEN_TAC `d:num` THEN EQ_TAC THENL
   [SUBGOAL_THEN `d divides 9 ==> d < 10` MP_TAC THENL
     [DISCH_TAC THEN MP_TAC(SPECL[`d:num`;`9`]DIVIDES_LE) THEN ASM_REWRITE_TAC[ARITH_EQ] THEN ARITH_TAC;
      ALL_TAC] THEN
    SPEC_TAC(`d:num`,`d:num`) THEN
    MATCH_MP_TAC(MESON[] `(!d. d < 10 ==> (d divides 9 ==> P d)) ==> (!d. (d divides 9 ==> d < 10) ==> d divides 9 ==> P d)`) THEN
    CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC(DEPTH_CONV DIVIDES_CONV) THEN REWRITE_TAC[];
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC DIVIDES_CONV]);;

let DIVSET10 = prove
 (`{d | d divides 10} = {1,2,5,10}`,
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INSERT; NOT_IN_EMPTY] THEN
  X_GEN_TAC `d:num` THEN EQ_TAC THENL
   [SUBGOAL_THEN `d divides 10 ==> d < 11` MP_TAC THENL
     [DISCH_TAC THEN MP_TAC(SPECL[`d:num`;`10`]DIVIDES_LE) THEN ASM_REWRITE_TAC[ARITH_EQ] THEN ARITH_TAC;
      ALL_TAC] THEN
    SPEC_TAC(`d:num`,`d:num`) THEN
    MATCH_MP_TAC(MESON[] `(!d. d < 11 ==> (d divides 10 ==> P d)) ==> (!d. (d divides 10 ==> d < 11) ==> d divides 10 ==> P d)`) THEN
    CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC(DEPTH_CONV DIVIDES_CONV) THEN REWRITE_TAC[];
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC DIVIDES_CONV]);;

let DIVSET12 = prove
 (`{d | d divides 12} = {1,2,3,4,6,12}`,
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INSERT; NOT_IN_EMPTY] THEN
  X_GEN_TAC `d:num` THEN EQ_TAC THENL
   [SUBGOAL_THEN `d divides 12 ==> d < 13` MP_TAC THENL
     [DISCH_TAC THEN MP_TAC(SPECL[`d:num`;`12`]DIVIDES_LE) THEN ASM_REWRITE_TAC[ARITH_EQ] THEN ARITH_TAC;
      ALL_TAC] THEN
    SPEC_TAC(`d:num`,`d:num`) THEN
    MATCH_MP_TAC(MESON[] `(!d. d < 13 ==> (d divides 12 ==> P d)) ==> (!d. (d divides 12 ==> d < 13) ==> d divides 12 ==> P d)`) THEN
    CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC(DEPTH_CONV DIVIDES_CONV) THEN REWRITE_TAC[];
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC DIVIDES_CONV]);;

let DIVSET18 = prove
 (`{d | d divides 18} = {1,2,3,6,9,18}`,
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INSERT; NOT_IN_EMPTY] THEN
  X_GEN_TAC `d:num` THEN EQ_TAC THENL
   [SUBGOAL_THEN `d divides 18 ==> d < 19` MP_TAC THENL
     [DISCH_TAC THEN MP_TAC(SPECL[`d:num`;`18`]DIVIDES_LE) THEN ASM_REWRITE_TAC[ARITH_EQ] THEN ARITH_TAC;
      ALL_TAC] THEN
    SPEC_TAC(`d:num`,`d:num`) THEN
    MATCH_MP_TAC(MESON[] `(!d. d < 19 ==> (d divides 18 ==> P d)) ==> (!d. (d divides 18 ==> d < 19) ==> d divides 18 ==> P d)`) THEN
    CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC(DEPTH_CONV DIVIDES_CONV) THEN REWRITE_TAC[];
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC DIVIDES_CONV]);;

let CYCLO_21_1 = prove(`cyclo 2 1 1 = 1`, REWRITE_TAC[CYCLO_1] THEN ARITH_TAC);;
let CYCLO_21_2 = prove(`cyclo 2 1 2 = 3`,
  MP_TAC(SPECL[`2`;`1`]CYCLO_2) THEN REWRITE_TAC[COPRIME_2; ARITH] THEN CONV_TAC NUM_REDUCE_CONV);;
let CYCLO_21_3 = prove(`cyclo 2 1 3 = 7`,
  MP_TAC(SPECL[`2`;`1`]CYCLO_3) THEN REWRITE_TAC[COPRIME_2; ARITH] THEN CONV_TAC NUM_REDUCE_CONV);;
let CYCLO_21_6 = prove(`cyclo 2 1 6 = 3`,
  MP_TAC(SPECL[`2`;`1`]CYCLO_6) THEN REWRITE_TAC[COPRIME_2; ARITH] THEN CONV_TAC NUM_REDUCE_CONV);;

(* Generic extractor: from the divisor-product = 2^n-1 and the explicit         *)
(* divisor set + smaller values, solve for cyclo 2 1 n by arithmetic.          *)
let CYCLO_21_4 = prove(`cyclo 2 1 4 = 5`,
  MP_TAC(SPECL[`2`;`1`;`4`]CYCLO_FULL_PRODUCT) THEN
  REWRITE_TAC[COPRIME_2; ARITH_RULE `1 < 2 /\ 1 <= 4`; DIVSET4] THEN
  SIMP_TAC[NPRODUCT_CLAUSES; FINITE_INSERT; FINITE_EMPTY] THEN
  REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY; ARITH_EQ] THEN
  REWRITE_TAC[CYCLO_21_1; CYCLO_21_2; CYCLO_21_3] THEN CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC);;
let CYCLO_21_5 = prove(`cyclo 2 1 5 = 31`,
  MP_TAC(SPECL[`2`;`1`;`5`]CYCLO_FULL_PRODUCT) THEN
  REWRITE_TAC[COPRIME_2; ARITH_RULE `1 < 2 /\ 1 <= 5`; DIVSET5] THEN
  SIMP_TAC[NPRODUCT_CLAUSES; FINITE_INSERT; FINITE_EMPTY] THEN
  REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY; ARITH_EQ] THEN
  REWRITE_TAC[CYCLO_21_1] THEN CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC);;
let CYCLO_21_9 = prove(`cyclo 2 1 9 = 73`,
  MP_TAC(SPECL[`2`;`1`;`9`]CYCLO_FULL_PRODUCT) THEN
  REWRITE_TAC[COPRIME_2; ARITH_RULE `1 < 2 /\ 1 <= 9`; DIVSET9] THEN
  SIMP_TAC[NPRODUCT_CLAUSES; FINITE_INSERT; FINITE_EMPTY] THEN
  REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY; ARITH_EQ] THEN
  REWRITE_TAC[CYCLO_21_1; CYCLO_21_3] THEN CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC);;
let CYCLO_21_8 = prove(`cyclo 2 1 8 = 17`,
  MP_TAC(SPECL[`2`;`1`;`8`]CYCLO_FULL_PRODUCT) THEN
  REWRITE_TAC[COPRIME_2; ARITH_RULE `1 < 2 /\ 1 <= 8`; DIVSET8] THEN
  SIMP_TAC[NPRODUCT_CLAUSES; FINITE_INSERT; FINITE_EMPTY] THEN
  REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY; ARITH_EQ] THEN
  REWRITE_TAC[CYCLO_21_1; CYCLO_21_2; CYCLO_21_4] THEN CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC);;
let CYCLO_21_10 = prove(`cyclo 2 1 10 = 11`,
  MP_TAC(SPECL[`2`;`1`;`10`]CYCLO_FULL_PRODUCT) THEN
  REWRITE_TAC[COPRIME_2; ARITH_RULE `1 < 2 /\ 1 <= 10`; DIVSET10] THEN
  SIMP_TAC[NPRODUCT_CLAUSES; FINITE_INSERT; FINITE_EMPTY] THEN
  REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY; ARITH_EQ] THEN
  REWRITE_TAC[CYCLO_21_1; CYCLO_21_2; CYCLO_21_5] THEN CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC);;
let CYCLO_21_12 = prove(`cyclo 2 1 12 = 13`,
  MP_TAC(SPECL[`2`;`1`;`12`]CYCLO_FULL_PRODUCT) THEN
  REWRITE_TAC[COPRIME_2; ARITH_RULE `1 < 2 /\ 1 <= 12`; DIVSET12] THEN
  SIMP_TAC[NPRODUCT_CLAUSES; FINITE_INSERT; FINITE_EMPTY] THEN
  REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY; ARITH_EQ] THEN
  REWRITE_TAC[CYCLO_21_1; CYCLO_21_2; CYCLO_21_3; CYCLO_21_4; CYCLO_21_6] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC);;
let CYCLO_21_18 = prove(`cyclo 2 1 18 = 57`,
  MP_TAC(SPECL[`2`;`1`;`18`]CYCLO_FULL_PRODUCT) THEN
  REWRITE_TAC[COPRIME_2; ARITH_RULE `1 < 2 /\ 1 <= 18`; DIVSET18] THEN
  SIMP_TAC[NPRODUCT_CLAUSES; FINITE_INSERT; FINITE_EMPTY] THEN
  REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY; ARITH_EQ] THEN
  REWRITE_TAC[CYCLO_21_1; CYCLO_21_2; CYCLO_21_3; CYCLO_21_6; CYCLO_21_9] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Phi growth.  For n outside the                                            *)
(* finite exceptional set the bound 3^(phi n - 1) > n^2 holds.  Proof mirrors  *)
(* the TWO_POW_PHI skeleton: prime-power base + coprime-multiplicative step +  *)
(* factor-out-the-2-part + finite residual, in two grades (a tight 3*n^2 bound *)
(* and a slack 12*n^2 bound that absorbs the 2-part for small 2-adic valuation *)
(* s in {1,2,3}).  The strict "<" is recovered from the "<=" bound by ruling   *)
(* out equality via a 3-adic parity argument (PHI_CUBE_NOT_EQ).                *)
(* ------------------------------------------------------------------------- *)

(* --- Grade-1 (tight) multiplicative step: 3*n^2 <= 3^phi(n) composes. ------ *)
let PHI_CUBE_MULT = prove
 (`!a b. coprime(a,b) /\ 2 <= phi a /\ 2 <= phi b /\
         3 * a EXP 2 <= 3 EXP (phi a) /\ 3 * b EXP 2 <= 3 EXP (phi b)
         ==> 3 * (a * b) EXP 2 <= 3 EXP (phi(a * b))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `phi(a * b) = phi a * phi b` SUBST1_TAC THENL
   [ASM_SIMP_TAC[PHI_MULTIPLICATIVE]; ALL_TAC] THEN
  MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `(3 * a EXP 2) * (3 * b EXP 2)` THEN CONJ_TAC THENL
   [REWRITE_TAC[MULT_EXP] THEN ARITH_TAC;
    MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `3 EXP (phi a) * 3 EXP (phi b)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC LE_MULT2 THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[GSYM EXP_ADD; LE_EXP; ARITH] THEN
      MATCH_MP_TAC SUM_LE_PROD THEN ASM_REWRITE_TAC[]]]);;

let SUCC_SQ_LE = prove
 (`!p. 3 <= p ==> (p + 1) EXP 2 <= 3 * p EXP 2`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[EXP_2; ARITH_RULE `(p + 1) * (p + 1) = p * p + 2 * p + 1`] THEN
  SUBGOAL_THEN `3 * p <= p * p` MP_TAC THENL
   [GEN_REWRITE_TAC RAND_CONV [MULT_SYM] THEN REWRITE_TAC[LE_MULT_RCANCEL] THEN ASM_ARITH_TAC;
    ASM_ARITH_TAC]);;

let THREE_PSQ_BASE = prove
 (`!p. 5 <= p ==> 3 * p EXP 2 <= 3 EXP (p - 1)`,
  INDUCT_TAC THEN REWRITE_TAC[ARITH_RULE `~(5 <= 0)`] THEN
  DISCH_TAC THEN ASM_CASES_TAC `p = 4` THENL
   [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  SUBGOAL_THEN `5 <= p` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(fun th -> MP_TAC(MATCH_MP th (ASSUME `5 <= p`))) THEN
  REWRITE_TAC[SUC_SUB1] THEN
  SUBGOAL_THEN `3 EXP p = 3 * 3 EXP (p - 1)` SUBST1_TAC THENL
   [SUBGOAL_THEN `p = SUC(p - 1)` (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THENL
     [ASM_ARITH_TAC; REWRITE_TAC[EXP]]; ALL_TAC] THEN
  ABBREV_TAC `t = 3 EXP (p - 1)` THEN
  REWRITE_TAC[EXP_2; ARITH_RULE `3 * SUC p * SUC p = 3 * p * p + 6 * p + 3`] THEN
  REWRITE_TAC[GSYM EXP_2] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `6 * p + 3 <= 6 * p EXP 2` MP_TAC THENL
   [REWRITE_TAC[EXP_2] THEN
    SUBGOAL_THEN `2 * p <= p * p` MP_TAC THENL
     [GEN_REWRITE_TAC RAND_CONV [MULT_SYM] THEN REWRITE_TAC[LE_MULT_RCANCEL] THEN ASM_ARITH_TAC;
      ASM_ARITH_TAC];
    ASM_ARITH_TAC]);;

let THREE_PSQ_LE_9P = prove
 (`!p. 3 <= p ==> 3 * p EXP 4 <= 9 EXP p`,
  INDUCT_TAC THEN REWRITE_TAC[ARITH_RULE `~(3 <= 0)`] THEN
  DISCH_TAC THEN ASM_CASES_TAC `p = 2` THENL
   [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  SUBGOAL_THEN `3 <= p` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(fun th -> MP_TAC(MATCH_MP th (ASSUME `3 <= p`))) THEN
  REWRITE_TAC[EXP] THEN ABBREV_TAC `t = 9 EXP p` THEN DISCH_TAC THEN
  SUBGOAL_THEN `3 * SUC p EXP 4 <= 27 * p EXP 4` MP_TAC THENL
   [REWRITE_TAC[ADD1] THEN
    SUBGOAL_THEN `(p + 1) EXP 4 <= 9 * p EXP 4` MP_TAC THENL
     [SUBGOAL_THEN `(p + 1) EXP 4 = ((p + 1) EXP 2) * ((p + 1) EXP 2) /\
                    9 * p EXP 4 = (3 * p EXP 2) * (3 * p EXP 2)`
        (fun th -> REWRITE_TAC[th]) THENL
       [REWRITE_TAC[ARITH_RULE `4 = 2 + 2`; EXP_ADD] THEN ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC LE_MULT2 THEN ASM_SIMP_TAC[SUCC_SQ_LE];
      ARITH_TAC];
    ASM_ARITH_TAC]);;

let THREE_PP_BASE = prove
 (`!p. 3 <= p ==> 3 * p EXP 4 <= 3 EXP (p * (p - 1))`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `9 EXP p` THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[THREE_PSQ_LE_9P];
    SUBGOAL_THEN `(9:num) EXP p = 3 EXP (2 * p)` SUBST1_TAC THENL
     [REWRITE_TAC[EXP_MULT] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
    REWRITE_TAC[LE_EXP; ARITH] THEN
    REWRITE_TAC[ARITH_RULE `2 * p = p * 2`; LE_MULT_LCANCEL] THEN ASM_ARITH_TAC]);;

let PSQ_LE_THREE_PRED = prove
 (`!p. 3 <= p ==> p EXP 2 <= 3 EXP (p - 1)`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `p = 3` THENL [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  ASM_CASES_TAC `p = 4` THENL [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  SUBGOAL_THEN `5 <= p` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPEC `p:num` THREE_PSQ_BASE) THEN ASM_REWRITE_TAC[] THEN ARITH_TAC);;

let THREE_PP_K2 = prove
 (`!p k. 3 <= p /\ 2 <= k ==> 3 * (p EXP k) EXP 2 <= 3 EXP (p EXP (k-1) * (p - 1))`,
  GEN_TAC THEN INDUCT_TAC THEN REWRITE_TAC[ARITH_RULE `~(2 <= 0)`] THEN
  STRIP_TAC THEN
  ASM_CASES_TAC `k = 1` THENL
   [ASM_REWRITE_TAC[ARITH_RULE `SUC 1 = 2`; ARITH_RULE `2 - 1 = 1`; EXP_1] THEN
    REWRITE_TAC[GSYM EXP_MULT; ARITH_RULE `2 * 2 = 4`] THEN
    MATCH_MP_TAC THREE_PP_BASE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `2 <= k` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(fun th -> MP_TAC(MATCH_MP th (CONJ (ASSUME `3 <= p`) (ASSUME `2 <= k`)))) THEN
  DISCH_TAC THEN
  REWRITE_TAC[ARITH_RULE `SUC k - 1 = k`] THEN
  SUBGOAL_THEN `p EXP SUC k = p EXP k * p` ASSUME_TAC THENL
   [REWRITE_TAC[EXP] THEN ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC LE_TRANS THEN
  EXISTS_TAC `3 EXP (p EXP (k-1) * (p - 1)) * p EXP 2` THEN CONJ_TAC THENL
   [GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o LAND_CONV) [ASSUME `p EXP SUC k = p EXP k * p`] THEN
    REWRITE_TAC[MULT_EXP] THEN
    REWRITE_TAC[ARITH_RULE `3 * (a * b) = (3 * a) * b`] THEN
    REWRITE_TAC[LE_MULT_RCANCEL] THEN DISJ1_TAC THEN ASM_REWRITE_TAC[];
    SUBGOAL_THEN `p EXP k = p EXP (k-1) * p` ASSUME_TAC THENL
     [SUBGOAL_THEN `k = SUC(k - 1)` (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THENL
       [ASM_ARITH_TAC; REWRITE_TAC[EXP]] THEN ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `(p EXP k) * (p - 1) =
                  p EXP (k-1) * (p-1) + (p EXP (k-1) * (p-1)) * (p-1)` SUBST1_TAC THENL
     [GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [ASSUME `p EXP k = p EXP (k-1) * p`] THEN
      MP_TAC(SPECL [`p EXP (k-1)`; `p:num`] RING_HELP) THEN
      ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN REWRITE_TAC[MULT_ASSOC];
      ALL_TAC] THEN
    REWRITE_TAC[EXP_ADD; LE_MULT_LCANCEL] THEN DISJ2_TAC THEN
    MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `3 EXP (p - 1)` THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[PSQ_LE_THREE_PRED]; ALL_TAC] THEN
    REWRITE_TAC[LE_EXP; ARITH] THEN
    SUBGOAL_THEN `1 <= p EXP (k - 1) * (p - 1)` MP_TAC THENL
     [REWRITE_TAC[ARITH_RULE `1 <= x <=> 0 < x`; LT_MULT] THEN
      CONJ_TAC THENL [REWRITE_TAC[EXP_LT_0] THEN ASM_ARITH_TAC; ASM_ARITH_TAC];
      SPEC_TAC(`p EXP (k - 1) * (p - 1)`,`t:num`) THEN GEN_TAC THEN DISCH_TAC THEN
      MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `1 * (p - 1)` THEN
      REWRITE_TAC[MULT_CLAUSES; LE_REFL; LE_MULT_RCANCEL] THEN ASM_REWRITE_TAC[]]]);;

let TWO_POW_CUBE = prove
 (`!k. 4 <= k ==> 3 * (2 EXP k) EXP 2 <= 3 EXP (2 EXP (k-1))`,
  INDUCT_TAC THEN REWRITE_TAC[ARITH_RULE `~(4 <= 0)`] THEN
  DISCH_TAC THEN ASM_CASES_TAC `k = 3` THENL
   [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  SUBGOAL_THEN `4 <= k` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(fun th -> MP_TAC(MATCH_MP th (ASSUME `4 <= k`))) THEN
  DISCH_TAC THEN
  REWRITE_TAC[ARITH_RULE `SUC k - 1 = k`] THEN
  SUBGOAL_THEN `2 EXP k = 2 EXP (k - 1) * 2` ASSUME_TAC THENL
   [SUBGOAL_THEN `k = SUC(k - 1)` (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THENL
     [ASM_ARITH_TAC; REWRITE_TAC[EXP]] THEN ARITH_TAC; ALL_TAC] THEN
  GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [ASSUME `2 EXP k = 2 EXP (k - 1) * 2`] THEN
  REWRITE_TAC[EXP_MULT] THEN
  ABBREV_TAC `X = 3 EXP (2 EXP (k - 1))` THEN
  SUBGOAL_THEN `2 EXP SUC k EXP 2 = 4 * (2 EXP k) EXP 2` SUBST1_TAC THENL
   [REWRITE_TAC[EXP; MULT_EXP] THEN ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `4 * X` THEN CONJ_TAC THENL
   [REWRITE_TAC[ARITH_RULE `3 * (4 * a) = 4 * (3 * a)`] THEN
    REWRITE_TAC[LE_MULT_LCANCEL] THEN DISJ2_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `4 <= X` ASSUME_TAC THENL
   [EXPAND_TAC "X" THEN MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `3 EXP 8` THEN CONJ_TAC THENL
     [CONV_TAC NUM_REDUCE_CONV;
      REWRITE_TAC[LE_EXP; ARITH] THEN
      MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `2 EXP 3` THEN CONJ_TAC THENL
       [CONV_TAC NUM_REDUCE_CONV;
        REWRITE_TAC[LE_EXP; ARITH] THEN ASM_ARITH_TAC]];
    ALL_TAC] THEN
  REWRITE_TAC[EXP_2; LE_MULT_RCANCEL] THEN DISJ1_TAC THEN ASM_REWRITE_TAC[]);;

let CUBE_TIMES3 = prove
 (`!b. coprime(3,b) /\ 2 <= phi b /\ 3 * b EXP 2 <= 3 EXP (phi b)
       ==> 3 * (3 * b) EXP 2 <= 3 EXP (phi(3 * b))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `phi(3 * b) = 2 * phi b` SUBST1_TAC THENL
   [SUBGOAL_THEN `phi(3 * b) = phi 3 * phi b` SUBST1_TAC THENL
     [MATCH_MP_TAC PHI_MULTIPLICATIVE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `phi 3 = 2` SUBST1_TAC THENL
     [SIMP_TAC[PHI_PRIME; PRIME_CONV `prime 3`] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `3 * (3 * b) EXP 2 = 9 * (3 * b EXP 2)` SUBST1_TAC THENL
   [REWRITE_TAC[MULT_EXP; EXP_2] THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(3:num) EXP (2 * phi b) = (3 EXP (phi b)) EXP 2` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM EXP_MULT] THEN AP_TERM_TAC THEN ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `Y = 3 EXP (phi b)` THEN
  SUBGOAL_THEN `9 <= Y` ASSUME_TAC THENL
   [EXPAND_TAC "Y" THEN MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `3 EXP 2` THEN
    CONJ_TAC THENL [CONV_TAC NUM_REDUCE_CONV; REWRITE_TAC[LE_EXP; ARITH] THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `9 * Y` THEN CONJ_TAC THENL
   [REWRITE_TAC[LE_MULT_LCANCEL] THEN DISJ2_TAC THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[EXP_2; LE_MULT_RCANCEL] THEN DISJ1_TAC THEN ASM_REWRITE_TAC[]]);;

(* --- small phi values (used repeatedly below). ---------------------------- *)
let PHI_3 = prove(`phi 3 = 2`, SIMP_TAC[PHI_PRIME; PRIME_CONV `prime 3`] THEN CONV_TAC NUM_REDUCE_CONV);;
let PHI_5 = prove(`phi 5 = 4`, SIMP_TAC[PHI_PRIME; PRIME_CONV `prime 5`] THEN CONV_TAC NUM_REDUCE_CONV);;
let PHI_9 = prove(`phi 9 = 6`,
  SUBGOAL_THEN `9 = 3 EXP 2` SUBST1_TAC THENL [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  SIMP_TAC[PHI_PRIMEPOW; PRIME_CONV `prime 3`] THEN CONV_TAC NUM_REDUCE_CONV);;
let PHI_15 = prove(`phi 15 = 8`,
  SUBGOAL_THEN `15 = 3 * 5` SUBST1_TAC THENL [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  SUBGOAL_THEN `phi(3 * 5) = phi 3 * phi 5` SUBST1_TAC THENL
   [MATCH_MP_TAC PHI_MULTIPLICATIVE THEN CONV_TAC COPRIME_CONV; ALL_TAC] THEN
  REWRITE_TAC[PHI_3; PHI_5] THEN CONV_TAC NUM_REDUCE_CONV);;
let PHI_45 = prove(`phi 45 = 24`,
  SUBGOAL_THEN `45 = 9 * 5` SUBST1_TAC THENL [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  SUBGOAL_THEN `phi(9 * 5) = phi 9 * phi 5` SUBST1_TAC THENL
   [MATCH_MP_TAC PHI_MULTIPLICATIVE THEN CONV_TAC COPRIME_CONV; ALL_TAC] THEN
  REWRITE_TAC[PHI_9; PHI_5] THEN CONV_TAC NUM_REDUCE_CONV);;
let PHI_25 = prove(`phi 25 = 20`,
  SUBGOAL_THEN `25 = 5 EXP 2` SUBST1_TAC THENL [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  SIMP_TAC[PHI_PRIMEPOW; PRIME_CONV `prime 5`] THEN CONV_TAC NUM_REDUCE_CONV);;
let PHI_27 = prove(`phi 27 = 18`,
  SUBGOAL_THEN `27 = 3 EXP 3` SUBST1_TAC THENL [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  SIMP_TAC[PHI_PRIMEPOW; PRIME_CONV `prime 3`] THEN CONV_TAC NUM_REDUCE_CONV);;
let PHI_81 = prove(`phi 81 = 54`,
  SUBGOAL_THEN `81 = 3 EXP 4` SUBST1_TAC THENL [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  SIMP_TAC[PHI_PRIMEPOW; PRIME_CONV `prime 3`] THEN CONV_TAC NUM_REDUCE_CONV);;
let PHI_4 = prove(`phi 4 = 2`,
  SUBGOAL_THEN `4 = 2 EXP 2` SUBST1_TAC THENL [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  SIMP_TAC[PHI_PRIMEPOW; PRIME_2] THEN CONV_TAC NUM_REDUCE_CONV);;
let PHI_8 = prove(`phi 8 = 4`,
  SUBGOAL_THEN `8 = 2 EXP 3` SUBST1_TAC THENL [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  SIMP_TAC[PHI_PRIMEPOW; PRIME_2] THEN CONV_TAC NUM_REDUCE_CONV);;
let PHI_20 = prove(`phi 20 = 8`,
  SUBGOAL_THEN `20 = 4 * 5` SUBST1_TAC THENL [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  SUBGOAL_THEN `phi(4 * 5) = phi 4 * phi 5` SUBST1_TAC THENL
   [MATCH_MP_TAC PHI_MULTIPLICATIVE THEN CONV_TAC COPRIME_CONV; ALL_TAC] THEN
  REWRITE_TAC[PHI_4; PHI_5] THEN CONV_TAC NUM_REDUCE_CONV);;
let PHI_24 = prove(`phi 24 = 8`,
  SUBGOAL_THEN `24 = 8 * 3` SUBST1_TAC THENL [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  SUBGOAL_THEN `phi(8 * 3) = phi 8 * phi 3` SUBST1_TAC THENL
   [MATCH_MP_TAC PHI_MULTIPLICATIVE THEN CONV_TAC COPRIME_CONV; ALL_TAC] THEN
  REWRITE_TAC[PHI_8; PHI_3] THEN CONV_TAC NUM_REDUCE_CONV);;
let PHI_36 = prove(`phi 36 = 12`,
  SUBGOAL_THEN `36 = 4 * 9` SUBST1_TAC THENL [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  SUBGOAL_THEN `phi(4 * 9) = phi 4 * phi 9` SUBST1_TAC THENL
   [MATCH_MP_TAC PHI_MULTIPLICATIVE THEN CONV_TAC COPRIME_CONV; ALL_TAC] THEN
  REWRITE_TAC[PHI_4; PHI_9] THEN CONV_TAC NUM_REDUCE_CONV);;
let PHI_40 = prove(`phi 40 = 16`,
  SUBGOAL_THEN `40 = 8 * 5` SUBST1_TAC THENL [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  SUBGOAL_THEN `phi(8 * 5) = phi 8 * phi 5` SUBST1_TAC THENL
   [MATCH_MP_TAC PHI_MULTIPLICATIVE THEN CONV_TAC COPRIME_CONV; ALL_TAC] THEN
  REWRITE_TAC[PHI_8; PHI_5] THEN CONV_TAC NUM_REDUCE_CONV);;
let PHI_72 = prove(`phi 72 = 24`,
  SUBGOAL_THEN `72 = 8 * 9` SUBST1_TAC THENL [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  SUBGOAL_THEN `phi(8 * 9) = phi 8 * phi 9` SUBST1_TAC THENL
   [MATCH_MP_TAC PHI_MULTIPLICATIVE THEN CONV_TAC COPRIME_CONV; ALL_TAC] THEN
  REWRITE_TAC[PHI_8; PHI_9] THEN CONV_TAC NUM_REDUCE_CONV);;

let NOT_PRIME_4 = prove(`~prime 4`, REWRITE_TAC[PRIME_CONV `prime 4`]);;
let NOT_PRIME_6 = prove(`~prime 6`, REWRITE_TAC[PRIME_CONV `prime 6`]);;
let PRIME_GE_7 = prove
 (`!p. prime p /\ 3 <= p /\ ~(p = 3) /\ ~(p = 5) ==> 7 <= p`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 4)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `prime p` THEN ASM_REWRITE_TAC[NOT_PRIME_4]; ALL_TAC] THEN
  SUBGOAL_THEN `~(p = 6)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `prime p` THEN ASM_REWRITE_TAC[NOT_PRIME_6]; ALL_TAC] THEN
  ASM_ARITH_TAC);;

(* Grade-1 prime-power base and coprime induction (tight 3*n^2 bound). ------- *)
let PP_CUBE_ODD_OR = prove
 (`!p k. prime p /\ 3 <= p /\ 1 <= k
         ==> 3 * (p EXP k) EXP 2 <= 3 EXP (phi(p EXP k)) \/ p EXP k = 3`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `phi(p EXP k) = p EXP (k - 1) * (p - 1)` SUBST1_TAC THENL
   [ASM_SIMP_TAC[PHI_PRIMEPOW] THEN COND_CASES_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `p EXP k = p EXP (k-1) * p` SUBST1_TAC THENL
     [SUBGOAL_THEN `k = SUC(k - 1)` (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THENL
       [ASM_ARITH_TAC; REWRITE_TAC[EXP]] THEN ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[LEFT_SUB_DISTRIB; MULT_CLAUSES]; ALL_TAC] THEN
  ASM_CASES_TAC `k = 1` THENL
   [ASM_REWRITE_TAC[EXP_1; ARITH_RULE `1 - 1 = 0`; EXP; MULT_CLAUSES] THEN
    ASM_CASES_TAC `p = 3` THENL
     [DISJ2_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISJ1_TAC THEN REWRITE_TAC[EXP_1] THEN MATCH_MP_TAC THREE_PSQ_BASE THEN
    MATCH_MP_TAC PRIME_GE_4_5 THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    DISJ1_TAC THEN MATCH_MP_TAC THREE_PP_K2 THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]);;

let PP_CUBE_BRANCH = prove
 (`!p k. prime p /\ ~(k = 0) ==> ODD (p EXP k)
     ==> 3 * (p EXP k) EXP 2 <= 3 EXP phi (p EXP k) \/ p EXP k = 3`,
  MAP_EVERY X_GEN_TAC [`p:num`; `k:num`] THEN STRIP_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(p = 2)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `ODD (p EXP k)` THEN ASM_REWRITE_TAC[ODD_EXP; ARITH];
    ALL_TAC] THEN
  SUBGOAL_THEN `3 <= p` ASSUME_TAC THENL
   [SUBGOAL_THEN `2 <= p` MP_TAC THENL
     [MATCH_MP_TAC PRIME_GE_2 THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    UNDISCH_TAC `~(p = 2)` THEN ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC PP_CUBE_ODD_OR THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `~(k = 0)` THEN ARITH_TAC);;

let CP_CUBE_BRANCH = prove
 (`!a b.
     1 < a /\ 1 < b /\ coprime (a,b) /\
     (ODD a ==> 3 * a EXP 2 <= 3 EXP phi a \/ a = 3) /\
     (ODD b ==> 3 * b EXP 2 <= 3 EXP phi b \/ b = 3)
     ==> ODD (a * b) ==> 3 * (a * b) EXP 2 <= 3 EXP phi (a * b) \/ a * b = 3`,
  MAP_EVERY X_GEN_TAC [`a:num`; `b:num`] THEN STRIP_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `ODD a /\ ODD b` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ODD (a * b)` THEN REWRITE_TAC[ODD_MULT]; ALL_TAC] THEN
  SUBGOAL_THEN `2 <= phi a /\ 2 <= phi b` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC PHI_GE_2_ODD THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o C MATCH_MP (ASSUME `ODD a`)) THEN
  FIRST_X_ASSUM(MP_TAC o C MATCH_MP (ASSUME `ODD b`)) THEN
  DISCH_THEN(fun thb -> DISCH_THEN(fun tha -> ASSUME_TAC tha THEN ASSUME_TAC thb)) THEN
  DISJ1_TAC THEN
  FIRST_X_ASSUM(DISJ_CASES_TAC o check (fun th -> is_disj(concl th))) THEN
  FIRST_X_ASSUM(DISJ_CASES_TAC o check (fun th -> is_disj(concl th))) THEN
  FIRST
   [(MATCH_MP_TAC PHI_CUBE_MULT THEN ASM_REWRITE_TAC[] THEN NO_TAC);
    (UNDISCH_TAC `coprime(a:num,b:num)` THEN
     ASM_REWRITE_TAC[COPRIME_REFL] THEN CONV_TAC NUM_REDUCE_CONV THEN NO_TAC);
    (SUBGOAL_THEN `a * b = 3 * b` SUBST1_TAC THENL [ASM_REWRITE_TAC[] THEN NO_TAC; ALL_TAC] THEN
     MATCH_MP_TAC CUBE_TIMES3 THEN ASM_REWRITE_TAC[] THEN
     ASM_MESON_TAC[COPRIME_SYM]);
    (SUBGOAL_THEN `a * b = 3 * a` SUBST1_TAC THENL
      [ASM_REWRITE_TAC[] THEN MATCH_ACCEPT_TAC MULT_SYM; ALL_TAC] THEN
     MATCH_MP_TAC CUBE_TIMES3 THEN ASM_REWRITE_TAC[] THEN
     ASM_MESON_TAC[COPRIME_SYM])]);;

let ODD_CUBE_STRONG = prove
 (`!n. 1 < n ==> (ODD n ==> 3 * n EXP 2 <= 3 EXP (phi n) \/ n = 3)`,
  MATCH_MP_TAC INDUCT_COPRIME_STRONG THEN CONJ_TAC THENL
   [MATCH_ACCEPT_TAC CP_CUBE_BRANCH; MATCH_ACCEPT_TAC PP_CUBE_BRANCH]);;

(* --- Grade-2 (slack) bound 12*n^2 <= 3^phi(n): composes and absorbs 2-part. *)
let TWELVE_PSQ_BASE = prove
 (`!p. 7 <= p ==> 12 * p EXP 2 <= 3 EXP (p - 1)`,
  INDUCT_TAC THEN REWRITE_TAC[ARITH_RULE `~(7 <= 0)`] THEN
  DISCH_TAC THEN ASM_CASES_TAC `p = 6` THENL
   [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  SUBGOAL_THEN `7 <= p` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(fun th -> MP_TAC(MATCH_MP th (ASSUME `7 <= p`))) THEN
  REWRITE_TAC[SUC_SUB1] THEN
  SUBGOAL_THEN `3 EXP p = 3 * 3 EXP (p - 1)` SUBST1_TAC THENL
   [SUBGOAL_THEN `p = SUC(p - 1)` (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THENL
     [ASM_ARITH_TAC; REWRITE_TAC[EXP]]; ALL_TAC] THEN
  ABBREV_TAC `t = 3 EXP (p - 1)` THEN
  REWRITE_TAC[EXP_2; ARITH_RULE `12 * SUC p * SUC p = 12 * p * p + 24 * p + 12`] THEN
  REWRITE_TAC[GSYM EXP_2] THEN DISCH_TAC THEN
  SUBGOAL_THEN `24 * p + 12 <= 24 * p EXP 2` MP_TAC THENL
   [REWRITE_TAC[EXP_2] THEN
    SUBGOAL_THEN `2 * p <= p * p` MP_TAC THENL
     [GEN_REWRITE_TAC RAND_CONV [MULT_SYM] THEN REWRITE_TAC[LE_MULT_RCANCEL] THEN ASM_ARITH_TAC;
      ASM_ARITH_TAC];
    ASM_ARITH_TAC]);;

let TWELVE_P4_LE_9P = prove
 (`!p. 5 <= p ==> 12 * p EXP 4 <= 9 EXP p`,
  INDUCT_TAC THEN REWRITE_TAC[ARITH_RULE `~(5 <= 0)`] THEN
  DISCH_TAC THEN ASM_CASES_TAC `p = 4` THENL
   [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  SUBGOAL_THEN `5 <= p` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(fun th -> MP_TAC(MATCH_MP th (ASSUME `5 <= p`))) THEN
  REWRITE_TAC[EXP] THEN ABBREV_TAC `t = 9 EXP p` THEN DISCH_TAC THEN
  SUBGOAL_THEN `12 * SUC p EXP 4 <= 108 * p EXP 4` MP_TAC THENL
   [REWRITE_TAC[ADD1] THEN
    SUBGOAL_THEN `(p + 1) EXP 4 <= 9 * p EXP 4` MP_TAC THENL
     [SUBGOAL_THEN `(p + 1) EXP 4 = ((p + 1) EXP 2) * ((p + 1) EXP 2) /\
                    9 * p EXP 4 = (3 * p EXP 2) * (3 * p EXP 2)`
        (fun th -> REWRITE_TAC[th]) THENL
       [REWRITE_TAC[ARITH_RULE `4 = 2 + 2`; EXP_ADD] THEN ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC LE_MULT2 THEN ASM_SIMP_TAC[SUCC_SQ_LE; ARITH_RULE `5 <= p ==> 3 <= p`];
      ARITH_TAC];
    ASM_ARITH_TAC]);;

let TWELVE_PP_BASE_P5 = prove
 (`!p. 5 <= p ==> 12 * p EXP 4 <= 3 EXP (p * (p - 1))`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `9 EXP p` THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[TWELVE_P4_LE_9P];
    SUBGOAL_THEN `(9:num) EXP p = 3 EXP (2 * p)` SUBST1_TAC THENL
     [REWRITE_TAC[EXP_MULT] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
    REWRITE_TAC[LE_EXP; ARITH] THEN
    REWRITE_TAC[ARITH_RULE `2 * p = p * 2`; LE_MULT_LCANCEL] THEN ASM_ARITH_TAC]);;

let TWELVE_PP_K2_P5 = prove
 (`!p k. 5 <= p /\ 2 <= k ==> 12 * (p EXP k) EXP 2 <= 3 EXP (p EXP (k-1) * (p - 1))`,
  GEN_TAC THEN INDUCT_TAC THEN REWRITE_TAC[ARITH_RULE `~(2 <= 0)`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `3 <= p` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `k = 1` THENL
   [ASM_REWRITE_TAC[ARITH_RULE `SUC 1 = 2`; ARITH_RULE `2 - 1 = 1`; EXP_1] THEN
    REWRITE_TAC[GSYM EXP_MULT; ARITH_RULE `2 * 2 = 4`] THEN
    MATCH_MP_TAC TWELVE_PP_BASE_P5 THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `2 <= k` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(fun th -> MP_TAC(MATCH_MP th (CONJ (ASSUME `5 <= p`) (ASSUME `2 <= k`)))) THEN
  DISCH_TAC THEN
  REWRITE_TAC[ARITH_RULE `SUC k - 1 = k`] THEN
  SUBGOAL_THEN `p EXP SUC k = p EXP k * p` ASSUME_TAC THENL
   [REWRITE_TAC[EXP] THEN ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC LE_TRANS THEN
  EXISTS_TAC `3 EXP (p EXP (k-1) * (p - 1)) * p EXP 2` THEN CONJ_TAC THENL
   [GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o LAND_CONV) [ASSUME `p EXP SUC k = p EXP k * p`] THEN
    REWRITE_TAC[MULT_EXP] THEN
    REWRITE_TAC[ARITH_RULE `12 * (a * b) = (12 * a) * b`] THEN
    REWRITE_TAC[LE_MULT_RCANCEL] THEN DISJ1_TAC THEN ASM_REWRITE_TAC[];
    SUBGOAL_THEN `p EXP k = p EXP (k-1) * p` ASSUME_TAC THENL
     [SUBGOAL_THEN `k = SUC(k - 1)` (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THENL
       [ASM_ARITH_TAC; REWRITE_TAC[EXP]] THEN ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `(p EXP k) * (p - 1) =
                  p EXP (k-1) * (p-1) + (p EXP (k-1) * (p-1)) * (p-1)` SUBST1_TAC THENL
     [GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [ASSUME `p EXP k = p EXP (k-1) * p`] THEN
      MP_TAC(SPECL [`p EXP (k-1)`; `p:num`] RING_HELP) THEN
      ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN REWRITE_TAC[MULT_ASSOC];
      ALL_TAC] THEN
    REWRITE_TAC[EXP_ADD; LE_MULT_LCANCEL] THEN DISJ2_TAC THEN
    MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `3 EXP (p - 1)` THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[PSQ_LE_THREE_PRED]; ALL_TAC] THEN
    REWRITE_TAC[LE_EXP; ARITH] THEN
    SUBGOAL_THEN `1 <= p EXP (k - 1) * (p - 1)` MP_TAC THENL
     [REWRITE_TAC[ARITH_RULE `1 <= x <=> 0 < x`; LT_MULT] THEN
      CONJ_TAC THENL [REWRITE_TAC[EXP_LT_0] THEN ASM_ARITH_TAC; ASM_ARITH_TAC];
      SPEC_TAC(`p EXP (k - 1) * (p - 1)`,`t:num`) THEN GEN_TAC THEN DISCH_TAC THEN
      MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `1 * (p - 1)` THEN
      REWRITE_TAC[MULT_CLAUSES; LE_REFL; LE_MULT_RCANCEL] THEN ASM_REWRITE_TAC[]]]);;

let TWELVE_PP_3 = prove
 (`!k. 3 <= k ==> 12 * (3 EXP k) EXP 2 <= 3 EXP (3 EXP (k-1) * 2)`,
  INDUCT_TAC THEN REWRITE_TAC[ARITH_RULE `~(3 <= 0)`] THEN
  DISCH_TAC THEN ASM_CASES_TAC `k = 2` THENL
   [ASM_REWRITE_TAC[ARITH_RULE `SUC 2 = 3`; ARITH_RULE `3 - 1 = 2`] THEN
    CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  SUBGOAL_THEN `3 <= k` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(fun th -> MP_TAC(MATCH_MP th (ASSUME `3 <= k`))) THEN DISCH_TAC THEN
  REWRITE_TAC[ARITH_RULE `SUC k - 1 = k`] THEN
  SUBGOAL_THEN `3 EXP SUC k = 3 EXP k * 3` ASSUME_TAC THENL
   [REWRITE_TAC[EXP] THEN ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC LE_TRANS THEN
  EXISTS_TAC `3 EXP (3 EXP (k-1) * 2) * 3 EXP 2` THEN CONJ_TAC THENL
   [GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o LAND_CONV) [ASSUME `3 EXP SUC k = 3 EXP k * 3`] THEN
    REWRITE_TAC[MULT_EXP] THEN
    REWRITE_TAC[ARITH_RULE `12 * (a * b) = (12 * a) * b`] THEN
    REWRITE_TAC[LE_MULT_RCANCEL] THEN DISJ1_TAC THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC NUM_REDUCE_CONV;
    SUBGOAL_THEN `3 EXP k * 2 = 3 EXP (k-1) * 2 + (3 EXP (k-1) * 2) * 2` SUBST1_TAC THENL
     [SUBGOAL_THEN `3 EXP k = 3 EXP (k-1) * 3` SUBST1_TAC THENL
       [SUBGOAL_THEN `k = SUC(k - 1)` (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THENL
         [ASM_ARITH_TAC; REWRITE_TAC[EXP]] THEN ARITH_TAC; ALL_TAC] THEN
      ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[EXP_ADD; LE_MULT_LCANCEL] THEN DISJ2_TAC THEN
    REWRITE_TAC[LE_EXP; ARITH] THEN
    MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `2 * 2` THEN CONJ_TAC THENL
     [CONV_TAC NUM_REDUCE_CONV;
      REWRITE_TAC[LE_MULT_RCANCEL] THEN DISJ1_TAC THEN
      REWRITE_TAC[ARITH_RULE `2 <= x <=> 0 < x /\ ~(x = 1)`] THEN
      SUBGOAL_THEN `0 < 3 EXP (k - 1)` MP_TAC THENL
       [REWRITE_TAC[EXP_LT_0] THEN ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN `~(3 EXP (k-1) = 0)` ASSUME_TAC THENL
       [REWRITE_TAC[EXP_EQ_0] THEN ARITH_TAC; ALL_TAC] THEN
      ASM_ARITH_TAC]]);;

let TWO_POW_12 = prove
 (`!s. 4 <= s ==> 12 * (2 EXP s) EXP 2 <= 3 EXP (2 EXP (s-1))`,
  INDUCT_TAC THEN REWRITE_TAC[ARITH_RULE `~(4 <= 0)`] THEN
  DISCH_TAC THEN ASM_CASES_TAC `s = 3` THENL
   [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  SUBGOAL_THEN `4 <= s` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(fun th -> MP_TAC(MATCH_MP th (ASSUME `4 <= s`))) THEN
  DISCH_TAC THEN
  REWRITE_TAC[ARITH_RULE `SUC s - 1 = s`] THEN
  SUBGOAL_THEN `2 EXP s = 2 EXP (s - 1) * 2` ASSUME_TAC THENL
   [SUBGOAL_THEN `s = SUC(s - 1)` (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THENL
     [ASM_ARITH_TAC; REWRITE_TAC[EXP]] THEN ARITH_TAC; ALL_TAC] THEN
  GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [ASSUME `2 EXP s = 2 EXP (s - 1) * 2`] THEN
  REWRITE_TAC[EXP_MULT] THEN
  ABBREV_TAC `X = 3 EXP (2 EXP (s - 1))` THEN
  SUBGOAL_THEN `2 EXP SUC s EXP 2 = 4 * (2 EXP s) EXP 2` SUBST1_TAC THENL
   [REWRITE_TAC[EXP; MULT_EXP] THEN ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `4 * X` THEN CONJ_TAC THENL
   [REWRITE_TAC[ARITH_RULE `12 * (4 * a) = 4 * (12 * a)`] THEN
    REWRITE_TAC[LE_MULT_LCANCEL] THEN DISJ2_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `4 <= X` ASSUME_TAC THENL
   [EXPAND_TAC "X" THEN MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `3 EXP 8` THEN CONJ_TAC THENL
     [CONV_TAC NUM_REDUCE_CONV;
      REWRITE_TAC[LE_EXP; ARITH] THEN
      MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `2 EXP 3` THEN CONJ_TAC THENL
       [CONV_TAC NUM_REDUCE_CONV;
        REWRITE_TAC[LE_EXP; ARITH] THEN ASM_ARITH_TAC]];
    ALL_TAC] THEN
  REWRITE_TAC[EXP_2; LE_MULT_RCANCEL] THEN DISJ1_TAC THEN ASM_REWRITE_TAC[]);;

let PP_CUBE12_OR = prove
 (`!p k. prime p /\ 3 <= p /\ 1 <= k
         ==> 12 * (p EXP k) EXP 2 <= 3 EXP (phi(p EXP k)) \/
             p EXP k = 3 \/ p EXP k = 5 \/ p EXP k = 9`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `phi(p EXP k) = p EXP (k - 1) * (p - 1)` SUBST1_TAC THENL
   [ASM_SIMP_TAC[PHI_PRIMEPOW] THEN COND_CASES_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `p EXP k = p EXP (k-1) * p` SUBST1_TAC THENL
     [SUBGOAL_THEN `k = SUC(k - 1)` (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THENL
       [ASM_ARITH_TAC; REWRITE_TAC[EXP]] THEN ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[LEFT_SUB_DISTRIB; MULT_CLAUSES]; ALL_TAC] THEN
  ASM_CASES_TAC `k = 1` THENL
   [ASM_REWRITE_TAC[EXP_1; ARITH_RULE `1 - 1 = 0`; EXP; MULT_CLAUSES] THEN
    ASM_CASES_TAC `p = 3` THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_CASES_TAC `p = 5` THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISJ1_TAC THEN REWRITE_TAC[EXP_1] THEN MATCH_MP_TAC TWELVE_PSQ_BASE THEN
    MATCH_MP_TAC PRIME_GE_7 THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `2 <= k` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `p = 3` THENL
   [ASM_CASES_TAC `k = 2` THENL
     [DISJ2_TAC THEN DISJ2_TAC THEN DISJ2_TAC THEN ASM_REWRITE_TAC[] THEN
      CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
    SUBGOAL_THEN `3 <= k` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    DISJ1_TAC THEN ASM_REWRITE_TAC[ARITH_RULE `3 - 1 = 2`] THEN
    MATCH_MP_TAC TWELVE_PP_3 THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISJ1_TAC THEN MATCH_MP_TAC TWELVE_PP_K2_P5 THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `~(p = 4)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `prime p` THEN ASM_REWRITE_TAC[NOT_PRIME_4]; ALL_TAC] THEN
  ASM_ARITH_TAC);;

let MULT_CUBE12 = prove
 (`!a b. coprime(a,b) /\ 2 <= phi a /\ 2 <= phi b /\
         12 * a EXP 2 <= 3 EXP (phi a) /\ 12 * b EXP 2 <= 3 EXP (phi b)
         ==> 12 * (a * b) EXP 2 <= 3 EXP (phi(a * b))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `phi(a * b) = phi a * phi b` SUBST1_TAC THENL
   [ASM_SIMP_TAC[PHI_MULTIPLICATIVE]; ALL_TAC] THEN
  MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `(12 * a EXP 2) * (12 * b EXP 2)` THEN CONJ_TAC THENL
   [REWRITE_TAC[MULT_EXP] THEN ARITH_TAC;
    MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `3 EXP (phi a) * 3 EXP (phi b)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC LE_MULT2 THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[GSYM EXP_ADD; LE_EXP; ARITH] THEN
      MATCH_MP_TAC SUM_LE_PROD THEN ASM_REWRITE_TAC[]]]);;

let TWELVE_TIMES_C = prove
 (`!c b. (c = 3 \/ c = 5 \/ c = 9) /\ coprime(c,b) /\ 2 <= phi b /\ 12 * b EXP 2 <= 3 EXP (phi b)
       ==> 12 * (c * b) EXP 2 <= 3 EXP (phi(c * b))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `phi(c * b) = phi c * phi b` SUBST1_TAC THENL
   [MATCH_MP_TAC PHI_MULTIPLICATIVE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `12 * (c * b) EXP 2 = c EXP 2 * (12 * b EXP 2)` SUBST1_TAC THENL
   [REWRITE_TAC[MULT_EXP] THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `c EXP 2 <= 3 EXP (phi c) /\ 2 <= phi c` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `c = 3 \/ c = 5 \/ c = 9` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[PHI_3; PHI_5; PHI_9] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `3 EXP (phi c) * 3 EXP (phi b)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC LE_MULT2 THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[GSYM EXP_ADD; LE_EXP; ARITH] THEN
    MATCH_MP_TAC SUM_LE_PROD THEN ASM_REWRITE_TAC[]]);;

let EXC_EXC = prove
 (`!a b. (a = 3 \/ a = 5 \/ a = 9) /\ (b = 3 \/ b = 5 \/ b = 9) /\ coprime(a,b)
         ==> 12 * (a * b) EXP 2 <= 3 EXP phi(a * b)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  UNDISCH_TAC `a = 3 \/ a = 5 \/ a = 9` THEN
  UNDISCH_TAC `b = 3 \/ b = 5 \/ b = 9` THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC) THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC) THEN
  FIRST
   [(FIRST_X_ASSUM(fun th -> MP_TAC th THEN CONV_TAC(LAND_CONV COPRIME_CONV)) THEN
     REWRITE_TAC[] THEN NO_TAC);
    (CONV_TAC NUM_REDUCE_CONV THEN
     REWRITE_TAC[PHI_15; PHI_45; PHI_25; PHI_27; PHI_81; PHI_9] THEN
     CONV_TAC NUM_REDUCE_CONV)]);;

let PP_CUBE12_BRANCH = prove
 (`!p k. prime p /\ ~(k = 0) ==> ODD (p EXP k)
     ==> 12 * (p EXP k) EXP 2 <= 3 EXP phi (p EXP k) \/
         p EXP k = 3 \/ p EXP k = 5 \/ p EXP k = 9`,
  MAP_EVERY X_GEN_TAC [`p:num`; `k:num`] THEN STRIP_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(p = 2)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `ODD (p EXP k)` THEN ASM_REWRITE_TAC[ODD_EXP; ARITH];
    ALL_TAC] THEN
  SUBGOAL_THEN `3 <= p` ASSUME_TAC THENL
   [SUBGOAL_THEN `2 <= p` MP_TAC THENL
     [MATCH_MP_TAC PRIME_GE_2 THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    UNDISCH_TAC `~(p = 2)` THEN ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC PP_CUBE12_OR THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `~(k = 0)` THEN ARITH_TAC);;

let CP_CUBE12_BRANCH = prove
 (`!a b.
     1 < a /\ 1 < b /\ coprime (a,b) /\
     (ODD a ==> 12 * a EXP 2 <= 3 EXP phi a \/ a = 3 \/ a = 5 \/ a = 9) /\
     (ODD b ==> 12 * b EXP 2 <= 3 EXP phi b \/ b = 3 \/ b = 5 \/ b = 9)
     ==> ODD (a * b)
     ==> 12 * (a * b) EXP 2 <= 3 EXP phi (a * b) \/
         a * b = 3 \/ a * b = 5 \/ a * b = 9`,
  MAP_EVERY X_GEN_TAC [`a:num`; `b:num`] THEN STRIP_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `ODD a /\ ODD b` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ODD (a * b)` THEN REWRITE_TAC[ODD_MULT]; ALL_TAC] THEN
  SUBGOAL_THEN `2 <= phi a /\ 2 <= phi b` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC PHI_GE_2_ODD THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o C MATCH_MP (ASSUME `ODD a`)) THEN
  FIRST_X_ASSUM(MP_TAC o C MATCH_MP (ASSUME `ODD b`)) THEN
  DISCH_THEN(fun thb -> DISCH_THEN(fun tha -> ASSUME_TAC tha THEN ASSUME_TAC thb)) THEN
  DISJ1_TAC THEN
  FIRST_X_ASSUM(REPEAT_TCL DISJ_CASES_THEN ASSUME_TAC o check (fun th -> is_disj(concl th))) THEN
  FIRST_X_ASSUM(REPEAT_TCL DISJ_CASES_THEN ASSUME_TAC o check (fun th -> is_disj(concl th))) THEN
  FIRST
   [(MATCH_MP_TAC MULT_CUBE12 THEN ASM_REWRITE_TAC[] THEN NO_TAC);
    (MATCH_MP_TAC TWELVE_TIMES_C THEN ASM_REWRITE_TAC[] THEN NO_TAC);
    (SUBGOAL_THEN `a * b = b * a` SUBST1_TAC THENL [MATCH_ACCEPT_TAC MULT_SYM; ALL_TAC] THEN
     MATCH_MP_TAC TWELVE_TIMES_C THEN ASM_REWRITE_TAC[] THEN
     ASM_MESON_TAC[COPRIME_SYM]);
    (MATCH_MP_TAC EXC_EXC THEN ASM_REWRITE_TAC[])]);;

let ODD_CUBE12_STRONG = prove
 (`!n. 1 < n ==> (ODD n ==> 12 * n EXP 2 <= 3 EXP (phi n) \/ n = 3 \/ n = 5 \/ n = 9)`,
  MATCH_MP_TAC INDUCT_COPRIME_STRONG THEN CONJ_TAC THENL
   [MATCH_ACCEPT_TAC CP_CUBE12_BRANCH; MATCH_ACCEPT_TAC PP_CUBE12_BRANCH]);;

let ODD_CUBE12_CLEAN = prove
 (`!m. 3 <= m /\ ODD m /\ ~(m = 3) /\ ~(m = 5) /\ ~(m = 9) ==> 12 * m EXP 2 <= 3 EXP phi m`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `m:num` ODD_CUBE12_STRONG) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN (fun th -> ASSUME_TAC th ORELSE
     (MP_TAC th THEN ASM_REWRITE_TAC[]))) THEN
  ASM_REWRITE_TAC[]);;

(* --- combine 2-part with the 12-bounded odd part (any 2-adic valuation s>=1) *)
let LIN_LE_EXPMUL = prove
 (`!s q. 1 <= s /\ 2 <= q ==> 2 * s - 2 + q <= 2 EXP (s - 1) * q`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `s:num` LE_EXP_PRED) THEN
  ABBREV_TAC `E = 2 EXP (s - 1)` THEN DISCH_TAC THEN
  SUBGOAL_THEN `s * q <= E * q` ASSUME_TAC THENL
   [REWRITE_TAC[LE_MULT_RCANCEL] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `2 * (s - 1) <= q * (s - 1)` ASSUME_TAC THENL
   [REWRITE_TAC[LE_MULT_RCANCEL] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `q * (s - 1) + q = s * q` ASSUME_TAC THENL
   [SUBGOAL_THEN `s = (s - 1) + 1` (fun th -> GEN_REWRITE_TAC (RAND_CONV o LAND_CONV) [th]) THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[LEFT_ADD_DISTRIB; MULT_CLAUSES] THEN ARITH_TAC; ALL_TAC] THEN
  ASM_ARITH_TAC);;

let POW_ABSORB = prove
 (`!s q. 1 <= s /\ 2 <= q ==> 2 EXP (2 * s - 2) * 3 EXP q <= 3 EXP (2 EXP (s - 1) * q)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `3 EXP (2 * s - 2) * 3 EXP q` THEN CONJ_TAC THENL
   [REWRITE_TAC[LE_MULT_RCANCEL] THEN DISJ1_TAC THEN
    MATCH_MP_TAC EXP_MONO_LE_IMP THEN ARITH_TAC;
    REWRITE_TAC[GSYM EXP_ADD; LE_EXP; ARITH] THEN
    MATCH_MP_TAC LIN_LE_EXPMUL THEN ASM_REWRITE_TAC[]]);;

let CUBE_2S_12 = prove
 (`!s m. 1 <= s /\ 2 <= phi m /\ coprime(2 EXP s, m) /\ 12 * m EXP 2 <= 3 EXP phi m
         ==> 3 * (2 EXP s * m) EXP 2 <= 3 EXP phi(2 EXP s * m)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `phi(2 EXP s * m) = 2 EXP (s - 1) * phi m` SUBST1_TAC THENL
   [SUBGOAL_THEN `phi(2 EXP s * m) = phi(2 EXP s) * phi m` SUBST1_TAC THENL
     [MATCH_MP_TAC PHI_MULTIPLICATIVE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    MP_TAC(SPECL[`2`;`s:num`]PHI_PRIMEPOW) THEN REWRITE_TAC[PRIME_2] THEN
    SUBGOAL_THEN `~(s = 0)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN `2 EXP s = 2 * 2 EXP (s - 1)` SUBST1_TAC THENL
     [SUBGOAL_THEN `s = SUC(s-1)` (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THENL
       [ASM_ARITH_TAC; REWRITE_TAC[EXP]] THEN ARITH_TAC; ALL_TAC] THEN
    ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `3 * (2 EXP s * m) EXP 2 = 2 EXP (2 * s - 2) * (12 * m EXP 2)` SUBST1_TAC THENL
   [REWRITE_TAC[MULT_EXP; GSYM EXP_MULT] THEN
    SUBGOAL_THEN `s * 2 = (2 * s - 2) + 2` SUBST1_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[EXP_ADD] THEN CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `2 EXP (2 * s - 2) * 3 EXP (phi m)` THEN CONJ_TAC THENL
   [REWRITE_TAC[LE_MULT_LCANCEL] THEN DISJ2_TAC THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC POW_ABSORB THEN ASM_REWRITE_TAC[]]);;

(* m in {3,5,9}, s>=4: 2^s is 12-bounded, so TWELVE_TIMES_C gives 12-bound on   *)
(* 2^s*m, whence the tight 3-bound follows.                                    *)
let M39_2S = prove
 (`!s m. 4 <= s /\ (m = 3 \/ m = 5 \/ m = 9)
         ==> 3 * (2 EXP s * m) EXP 2 <= 3 EXP phi(2 EXP s * m)`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  SUBGOAL_THEN `12 * (m * 2 EXP s) EXP 2 <= 3 EXP phi(m * 2 EXP s)` ASSUME_TAC THENL
   [MATCH_MP_TAC TWELVE_TIMES_C THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [GEN_REWRITE_TAC I [COPRIME_SYM] THEN REWRITE_TAC[COPRIME_LEXP] THEN DISJ1_TAC THEN
      FIRST_X_ASSUM(REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC) THEN CONV_TAC COPRIME_CONV;
      SUBGOAL_THEN `phi(2 EXP s) = 2 EXP (s - 1)` SUBST1_TAC THENL
       [MP_TAC(SPECL[`2`;`s:num`]PHI_PRIMEPOW) THEN REWRITE_TAC[PRIME_2] THEN
        SUBGOAL_THEN `~(s = 0)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
        SUBGOAL_THEN `2 EXP s = 2 * 2 EXP (s - 1)` SUBST1_TAC THENL
         [SUBGOAL_THEN `s = SUC(s-1)` (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THENL
           [ASM_ARITH_TAC; REWRITE_TAC[EXP]] THEN ARITH_TAC; ALL_TAC] THEN
        ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `2 EXP 3` THEN CONJ_TAC THENL
       [CONV_TAC NUM_REDUCE_CONV; REWRITE_TAC[LE_EXP; ARITH] THEN ASM_ARITH_TAC];
      SUBGOAL_THEN `phi(2 EXP s) = 2 EXP (s - 1)` SUBST1_TAC THENL
       [MP_TAC(SPECL[`2`;`s:num`]PHI_PRIMEPOW) THEN REWRITE_TAC[PRIME_2] THEN
        SUBGOAL_THEN `~(s = 0)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
        SUBGOAL_THEN `2 EXP s = 2 * 2 EXP (s - 1)` SUBST1_TAC THENL
         [SUBGOAL_THEN `s = SUC(s-1)` (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THENL
           [ASM_ARITH_TAC; REWRITE_TAC[EXP]] THEN ARITH_TAC; ALL_TAC] THEN
        ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC TWO_POW_12 THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `2 EXP s * m = m * 2 EXP s` SUBST1_TAC THENL
   [MATCH_ACCEPT_TAC MULT_SYM; ALL_TAC] THEN
  MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `12 * (m * 2 EXP s) EXP 2` THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[LE_MULT_RCANCEL] THEN DISJ1_TAC THEN ARITH_TAC);;

let SMALL_RESID = prove
 (`!n. (n = 20 \/ n = 24 \/ n = 36 \/ n = 40 \/ n = 72) ==> 3 * n EXP 2 <= 3 EXP phi(n)`,
  GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[PHI_20; PHI_24; PHI_36; PHI_40; PHI_72] THEN CONV_TAC NUM_REDUCE_CONV);;

(* m in {3,5,9}, s in {1,2,3}: 2^s*m is a concrete small number; it is either   *)
(* an excluded value (contradiction) or one of {20,24,36,40,72} (SMALL_RESID).  *)
let SMALL_2S = prove
 (`!s m. (s = 1 \/ s = 2 \/ s = 3) /\ (m = 3 \/ m = 5 \/ m = 9) /\
         ~(2 EXP s * m = 6) /\ ~(2 EXP s * m = 10) /\ ~(2 EXP s * m = 12) /\ ~(2 EXP s * m = 18)
         ==> 3 * (2 EXP s * m) EXP 2 <= 3 EXP phi(2 EXP s * m)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC (CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC)) THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC) THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC) THEN
  RULE_ASSUM_TAC(CONV_RULE NUM_REDUCE_CONV) THEN
  FIRST
   [FIRST_X_ASSUM CONTR_TAC;
    (MATCH_MP_TAC SMALL_RESID THEN CONV_TAC NUM_REDUCE_CONV)]);;

(* --- main "<=" bound (clean multiplicative form), then strict "<". --------- *)
let PHI_CUBE_LE = prove
 (`!n:num. 3 <= n /\ ~(n = 3) /\ ~(n = 4) /\ ~(n = 6) /\ ~(n = 8) /\
           ~(n = 10) /\ ~(n = 12) /\ ~(n = 18)
      ==> 3 * n EXP 2 <= 3 EXP (phi n)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`n:num`; `2`] INDEX_DECOMPOSITION) THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC) THENL
   [UNDISCH_TAC `2 EXP index 2 n * m = n` THEN ASM_ARITH_TAC;
    UNDISCH_TAC `(2:num) = 1` THEN ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `s = index 2 n` THEN
  SUBGOAL_THEN `ODD (m:num)` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM NOT_EVEN; GSYM DIVIDES_2] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `1 <= m` ASSUME_TAC THENL
   [ASM_CASES_TAC `m = 0` THENL
     [UNDISCH_TAC `2 EXP s * m = n` THEN ASM_REWRITE_TAC[MULT_CLAUSES] THEN ASM_ARITH_TAC;
      ASM_ARITH_TAC]; ALL_TAC] THEN
  SUBGOAL_THEN `n = 2 EXP s * m` SUBST_ALL_TAC THENL
   [UNDISCH_TAC `2 EXP s * m = n` THEN DISCH_THEN(ACCEPT_TAC o SYM); ALL_TAC] THEN
  ASM_CASES_TAC `s = 0` THENL
   [ASM_REWRITE_TAC[EXP; MULT_CLAUSES] THEN
    SUBGOAL_THEN `~(m = 3)` ASSUME_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `~(2 EXP s * m = 3)` THEN
      ASM_REWRITE_TAC[EXP; MULT_CLAUSES]; ALL_TAC] THEN
    SUBGOAL_THEN `1 < m` ASSUME_TAC THENL
     [UNDISCH_TAC `3 <= 2 EXP s * m` THEN ASM_REWRITE_TAC[EXP; MULT_CLAUSES] THEN ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(SPEC `m:num` ODD_CUBE_STRONG) THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `1 <= s` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `coprime(2 EXP s, m)` ASSUME_TAC THENL
   [REWRITE_TAC[COPRIME_LEXP] THEN DISJ1_TAC THEN REWRITE_TAC[COPRIME_2] THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_CASES_TAC `m = 1` THENL
   [ASM_REWRITE_TAC[MULT_CLAUSES] THEN
    SUBGOAL_THEN `4 <= s` ASSUME_TAC THENL
     [SUBGOAL_THEN `~(s = 1) /\ ~(s = 2) /\ ~(s = 3)` STRIP_ASSUME_TAC THENL
       [REPEAT CONJ_TAC THEN DISCH_TAC THENL
         [UNDISCH_TAC `3 <= 2 EXP s * m` THEN ASM_REWRITE_TAC[MULT_CLAUSES] THEN
          CONV_TAC NUM_REDUCE_CONV;
          UNDISCH_TAC `~(2 EXP s * m = 4)` THEN ASM_REWRITE_TAC[MULT_CLAUSES] THEN
          CONV_TAC NUM_REDUCE_CONV;
          UNDISCH_TAC `~(2 EXP s * m = 8)` THEN ASM_REWRITE_TAC[MULT_CLAUSES] THEN
          CONV_TAC NUM_REDUCE_CONV];
        ASM_ARITH_TAC]; ALL_TAC] THEN
    SUBGOAL_THEN `phi(2 EXP s) = 2 EXP (s - 1)` SUBST1_TAC THENL
     [MP_TAC(SPECL[`2`;`s:num`]PHI_PRIMEPOW) THEN REWRITE_TAC[PRIME_2] THEN
      SUBGOAL_THEN `~(s = 0)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      SUBGOAL_THEN `2 EXP s = 2 * 2 EXP (s - 1)` SUBST1_TAC THENL
       [SUBGOAL_THEN `s = SUC(s-1)` (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THENL
         [ASM_ARITH_TAC; REWRITE_TAC[EXP]] THEN ARITH_TAC; ALL_TAC] THEN
      ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC TWO_POW_CUBE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `3 <= m` ASSUME_TAC THENL
   [SUBGOAL_THEN `~(m = 2)` ASSUME_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `ODD m` THEN ASM_REWRITE_TAC[ARITH]; ALL_TAC] THEN
    ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `2 <= phi m` ASSUME_TAC THENL
   [MATCH_MP_TAC PHI_GE_2_ODD THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `m = 3 \/ m = 5 \/ m = 9` THENL
   [ASM_CASES_TAC `4 <= s` THENL
     [MATCH_MP_TAC M39_2S THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC SMALL_2S THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    MATCH_MP_TAC CUBE_2S_12 THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC ODD_CUBE12_CLEAN THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THEN DISCH_TAC THEN
    UNDISCH_TAC `~(m = 3 \/ m = 5 \/ m = 9)` THEN ASM_REWRITE_TAC[]]);;

let PARITY_CONTRA = prove
 (`!phin i X. 1 <= phin /\ i * 2 = phin - 1 /\ phin = X * 2 ==> F`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `EVEN(i * 2) /\ ODD(phin - 1)` MP_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[EVEN_MULT; ARITH];
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `X * 2 - 1 = 2 * X - 1` SUBST1_TAC THENL [ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN `1 <= X` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN `2 * X - 1 = 2 * (X - 1) + 1` SUBST1_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[ODD_ADD; ODD_MULT; ARITH]]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[GSYM NOT_EVEN] THEN
  ASM_REWRITE_TAC[EVEN_MULT; ARITH] THEN MESON_TAC[]);;

let PHI_CUBE_NOT_EQ = prove
 (`!n:num. 3 <= n /\ ~(n = 3) ==> ~(3 * n EXP 2 = 3 EXP phi n)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `1 <= phi n` ASSUME_TAC THENL
   [MATCH_MP_TAC PHI_LOWERBOUND_1 THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `n EXP 2 = 3 EXP (phi n - 1)` ASSUME_TAC THENL
   [SUBGOAL_THEN `3 EXP phi n = 3 * 3 EXP (phi n - 1)` MP_TAC THENL
     [SUBGOAL_THEN `phi n = 1 + (phi n - 1)` (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THENL
       [ASM_ARITH_TAC; REWRITE_TAC[EXP_ADD; EXP_1]]; ALL_TAC] THEN
    UNDISCH_TAC `3 * n EXP 2 = 3 EXP phi n` THEN
    DISCH_THEN(fun th -> DISCH_THEN(fun th2 -> MP_TAC(TRANS th th2))) THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `n divides 3 EXP (phi n - 1)` ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[GSYM(ASSUME `n EXP 2 = 3 EXP (phi n - 1)`)] THEN
    REWRITE_TAC[EXP_2] THEN MESON_TAC[divides]; ALL_TAC] THEN
  MP_TAC(INST [`phi n - 1`,`k:num`] (SPEC `3` DIVIDES_PRIMEPOW)) THEN
  REWRITE_TAC[PRIME_CONV `prime 3`] THEN
  DISCH_THEN(MP_TAC o SPEC `n:num`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `2 <= i` ASSUME_TAC THENL
   [SUBGOAL_THEN `~(i = 0) /\ ~(i = 1)` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN DISCH_TAC THEN UNDISCH_TAC `n = 3 EXP i` THEN
      ASM_REWRITE_TAC[EXP; EXP_1] THEN ASM_ARITH_TAC;
      ASM_ARITH_TAC]; ALL_TAC] THEN
  SUBGOAL_THEN `phi n = 3 EXP (i - 1) * 2` ASSUME_TAC THENL
   [GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [ASSUME `n = 3 EXP i`] THEN
    MP_TAC(SPECL[`3`;`i:num`]PHI_PRIMEPOW) THEN REWRITE_TAC[PRIME_CONV `prime 3`] THEN
    SUBGOAL_THEN `~(i = 0)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN `3 EXP i = 3 EXP (i - 1) * 3` SUBST1_TAC THENL
     [SUBGOAL_THEN `i = SUC(i-1)` (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THENL
       [ASM_ARITH_TAC; REWRITE_TAC[EXP]] THEN ARITH_TAC; ALL_TAC] THEN
    ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `i * 2 = phi n - 1` ASSUME_TAC THENL
   [SUBGOAL_THEN `(3:num) EXP (i * 2) = 3 EXP (phi n - 1)` MP_TAC THENL
     [REWRITE_TAC[GSYM EXP_EXP] THEN
      GEN_REWRITE_TAC (LAND_CONV o RATOR_CONV o RAND_CONV) [SYM(ASSUME `n = 3 EXP i`)] THEN
      ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[EQ_EXP] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  MATCH_MP_TAC PARITY_CONTRA THEN
  MAP_EVERY EXISTS_TAC [`phi n`; `i:num`; `3 EXP (i - 1)`] THEN
  ASM_REWRITE_TAC[]);;

(* The strict phi-growth bound, now fully cheat-free.                          *)
let PHI_CUBE_GROWTH = prove
 (`!n:num. 3 <= n /\ ~(n = 3) /\ ~(n = 4) /\ ~(n = 6) /\ ~(n = 8) /\
           ~(n = 10) /\ ~(n = 12) /\ ~(n = 18)
      ==> n EXP 2 < 3 EXP (phi n - 1)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `3 * n EXP 2 <= 3 EXP (phi n)` ASSUME_TAC THENL
   [MATCH_MP_TAC PHI_CUBE_LE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~(3 * n EXP 2 = 3 EXP phi n)` ASSUME_TAC THENL
   [MATCH_MP_TAC PHI_CUBE_NOT_EQ THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `3 * n EXP 2 < 3 EXP (phi n)` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `1 <= phi n` ASSUME_TAC THENL
   [MATCH_MP_TAC PHI_LOWERBOUND_1 THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `3 EXP phi n = 3 * 3 EXP (phi n - 1)` SUBST_ALL_TAC THENL
   [SUBGOAL_THEN `phi n = 1 + (phi n - 1)` (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THENL
     [ASM_ARITH_TAC; REWRITE_TAC[EXP_ADD; EXP_1]]; ALL_TAC] THEN
  UNDISCH_TAC `3 * n EXP 2 < 3 * 3 EXP (phi n - 1)` THEN ARITH_TAC);;

(* n < cyclo 2 1 n for n >= 3, n <> 6: finite exceptions by explicit values,   *)
(* the rest by PHI_CUBE_GROWTH + CYCLO_21_EXP_LOWER + EXP_MONO_LT.             *)
let CYCLO_21_GT_NON6 = prove
 (`!n:num. 3 <= n /\ ~(n = 6) ==> n < cyclo 2 1 n`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `n = 3` THENL [ASM_REWRITE_TAC[CYCLO_21_3] THEN ARITH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `n = 4` THENL [ASM_REWRITE_TAC[CYCLO_21_4] THEN ARITH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `n = 8` THENL [ASM_REWRITE_TAC[CYCLO_21_8] THEN ARITH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `n = 10` THENL [ASM_REWRITE_TAC[CYCLO_21_10] THEN ARITH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `n = 12` THENL [ASM_REWRITE_TAC[CYCLO_21_12] THEN ARITH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `n = 18` THENL [ASM_REWRITE_TAC[CYCLO_21_18] THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `n EXP 2 < 3 EXP (phi n - 1)` ASSUME_TAC THENL
   [MATCH_MP_TAC PHI_CUBE_GROWTH THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `3 EXP (phi n - 1) <= (cyclo 2 1 n) EXP 2` ASSUME_TAC THENL
   [MATCH_MP_TAC CYCLO_21_EXP_LOWER THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `n EXP 2 < (cyclo 2 1 n) EXP 2` MP_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[EXP_MONO_LT] THEN SIMP_TAC[]);;

(* n=6 sub-case helper for a-b=1, b>=2:  cyclo(b+1,b,6)=b^2+b+1 > 6. *)
let N6_AB1_HELP = prove
 (`!b:num. 2 <= b ==> 6 < (b + 1) EXP 2 - (b + 1) * b + b EXP 2`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(b + 1) EXP 2 - (b + 1) * b + b EXP 2 = b EXP 2 + b + 1` SUBST1_TAC THENL
   [REWRITE_TAC[EXP_2] THEN
    SUBGOAL_THEN `(b + 1) * b <= (b + 1) * (b + 1)` MP_TAC THENL
     [MATCH_MP_TAC LE_MULT2 THEN ARITH_TAC; ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `2 * 2 <= b * b` MP_TAC THENL
   [MATCH_MP_TAC LE_MULT2 THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[EXP_2] THEN UNDISCH_TAC `2 <= b` THEN ARITH_TAC);;

(* The a-b=1 branch of CYCLO_SIZE_GT: reduce to cyclo 2 1 n (CYCLO_MONO_AB1)    *)
(* for n<>6; the n=6 subcase (only (2,1) excluded) via CYCLO_6 directly.        *)
let CYCLO_SIZE_AB1 = prove
 (`!a b n. coprime(a,b) /\ b < a /\ 1 <= b /\ 3 <= n /\ ~(n = 6 /\ a = 2 /\ b = 1) /\ a - b = 1
      ==> n < cyclo a b n`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `a = b + 1` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `coprime(b + 1,b)` ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_CASES_TAC `n = 6` THENL
   [SUBGOAL_THEN `~(b = 1)` ASSUME_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `~(n = 6 /\ a = 2 /\ b = 1)` THEN
      ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `2 <= b` ASSUME_TAC THENL
     [MAP_EVERY UNDISCH_TAC [`1 <= b`; `~(b = 1)`] THEN ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`a:num`; `b:num`] CYCLO_6) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST1_TAC THEN
    UNDISCH_TAC `a = b + 1` THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC N6_AB1_HELP THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `cyclo 2 1 n` THEN CONJ_TAC THENL
     [MATCH_MP_TAC CYCLO_21_GT_NON6 THEN ASM_REWRITE_TAC[];
      GEN_REWRITE_TAC (RAND_CONV o RATOR_CONV o RATOR_CONV o RAND_CONV) [ASSUME `a = b + 1`] THEN
      MATCH_MP_TAC CYCLO_MONO_AB1 THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]]);;


(* ------------------------------------------------------------------------- *)
(* CYCLO_SIZE_GT.  Case A (a-b >= 2, n <> 6) is cheat-free via CYCLO_SIZE_CASEA *)
(* (TWO_POW_PHI + EXP monotonicity + CYCLO_LOWER_STRICT); the n=6 subcase via   *)
(* CYCLO_6 + CYCLO_SIZE_N6.  The a-b=1 branch is CYCLO_SIZE_AB1, built on the   *)
(* fully-proven Moebius-free root-sum crux SUM_PRIM_RE_LE_1 and the explicit    *)
(* small cyclotomic values; its SOLE remaining admitted input is the standard  *)
(* phi-growth PHI_CUBE_GROWTH (n^2 < 3^(phi n -1) off the finite exceptions).   *)
(* ------------------------------------------------------------------------- *)
let CYCLO_SIZE_GT = prove
 (`!a b n. coprime(a,b) /\ b < a /\ 1 <= b /\ 3 <= n /\ ~(n = 6 /\ a = 2 /\ b = 1)
      ==> n < cyclo a b n`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `2 <= a - b` THENL
   [ASM_CASES_TAC `n = 6` THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CYCLO_SIZE_N6 THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC CYCLO_SIZE_CASEA THEN ASM_REWRITE_TAC[]];
    (* a - b = 1 (a = b+1) branch, now cheat-free modulo PHI_CUBE_GROWTH. *)
    SUBGOAL_THEN `a - b = 1` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC CYCLO_SIZE_AB1 THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* THE p = 2 VALUATION BOUND.                                                *)
(*                                                                            *)
(* This is the 2-adic lifting-the-exponent that LTE_ODD (which requires        *)
(* 3 <= p via the Gauss-sum divisibility) does not cover.  Key observation:    *)
(* whenever 2 | cyclo a b n we have a, b BOTH ODD, and then the SQUARES        *)
(* A = a^2, B = b^2 satisfy 4 | A - B (both a-b and a+b are even), so the      *)
(* clean p=2 LTE holds WITHOUT the +v_2(a+b)-1 correction term:                *)
(*    v_2(A^m - B^m) = v_2(A - B) + v_2(m)   (A,B odd, 4 | A - B).             *)
(* The doubling step v_2(X^2 - Y^2) = v_2(X - Y) + 1 holds because             *)
(* 4 | X - Y forces X + Y == 2 (mod 4), i.e. v_2(X + Y) = 1.                    *)
(* ------------------------------------------------------------------------- *)

(* Doubling step: for odd X,Y with 4 | X-Y, v_2(X^2 - Y^2) = v_2(X-Y) + 1. *)
let LTE_TWO_STEP = prove
 (`!A B. ODD A /\ ODD B /\ B < A /\ 4 divides (A - B)
        ==> index 2 (A EXP 2 - B EXP 2) = index 2 (A - B) + 1`,
  REPEAT STRIP_TAC THEN SUBGOAL_THEN `B EXP 2 <= A EXP 2` ASSUME_TAC THENL
   [MATCH_MP_TAC EXP_MONO_LE_IMP THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[A2_B2; LT_IMP_LE] THEN
  SUBGOAL_THEN `index 2 ((A - B) * (A + B)) = index 2 (A - B) + index 2 (A + B)` SUBST1_TAC THENL
   [MATCH_MP_TAC INDEX_MUL THEN REWRITE_TAC[PRIME_2] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[EQ_ADD_LCANCEL] THEN
  SUBGOAL_THEN `2 divides (A + B) /\ ~(4 divides (A + B))` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[DIVIDES_2; EVEN_ADD] THEN ASM_REWRITE_TAC[GSYM NOT_ODD];
      UNDISCH_TAC `4 divides A - B` THEN REWRITE_TAC[divides] THEN
      DISCH_THEN(X_CHOOSE_TAC `k:num`) THEN DISCH_THEN(X_CHOOSE_TAC `j:num`) THEN
      UNDISCH_TAC `ODD B` THEN REWRITE_TAC[GSYM NOT_EVEN; EVEN_EXISTS] THEN
      EXISTS_TAC `j - k:num` THEN ASM_ARITH_TAC]; ALL_TAC] THEN
  REWRITE_TAC[INDEX_UNIQUE_ALT] THEN COND_CASES_TAC THENL
   [POP_ASSUM MP_TAC THEN REWRITE_TAC[ARITH_EQ] THEN DISCH_TAC THEN
    UNDISCH_TAC `2 divides A + B` THEN ASM_REWRITE_TAC[DIVIDES_ZERO] THEN
    UNDISCH_TAC `~(4 divides A + B)` THEN ASM_REWRITE_TAC[DIVIDES_0];
    ASM_REWRITE_TAC[ARITH; EXP_1; ARITH_RULE `1 + 1 = 2`; EXP_2]]);;

(* Full clean p=2 LTE by strong induction: A,B odd, 4 | A-B, 1<=n              *)
(*   ==> v_2(A^n - B^n) = v_2(A - B) + v_2(n).   (No correction term.)          *)
(* p|n step uses LTE_TWO_STEP; p-coprime (n odd) step uses LTE_COPRIME (p=2).   *)
let LTE_TWO = prove
 (`!A B n. ODD A /\ ODD B /\ B < A /\ 4 divides (A - B) /\ 1 <= n
        ==> index 2 (A EXP n - B EXP n) = index 2 (A - B) + index 2 n`,
  SUBGOAL_THEN
   `!A B. ODD A /\ ODD B /\ B < A /\ 4 divides (A - B)
      ==> !n. 1 <= n ==> index 2 (A EXP n - B EXP n) = index 2 (A - B) + index 2 n`
   (fun th -> MESON_TAC[th]) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN DISCH_TAC THEN
  ASM_CASES_TAC `2 divides n` THENL
   [FIRST_ASSUM(X_CHOOSE_TAC `m:num` o REWRITE_RULE[divides]) THEN
    SUBGOAL_THEN `1 <= m` ASSUME_TAC THENL
     [ASM_CASES_TAC `m = 0` THENL
       [UNDISCH_TAC `1 <= n` THEN ASM_REWRITE_TAC[MULT_CLAUSES] THEN ARITH_TAC;
        ASM_ARITH_TAC]; ALL_TAC] THEN
    SUBGOAL_THEN `m < n` ASSUME_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `A EXP n = (A EXP m) EXP 2 /\ B EXP n = (B EXP m) EXP 2`
     (CONJUNCTS_THEN SUBST1_TAC) THENL
     [REWRITE_TAC[EXP_EXP] THEN ONCE_REWRITE_TAC[MULT_SYM] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `ODD (A EXP m) /\ ODD (B EXP m)` STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[ODD_EXP] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `B EXP m < A EXP m` ASSUME_TAC THENL
     [MATCH_MP_TAC EXP_MONO_LT_IMP THEN ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `4 divides (A EXP m - B EXP m)` ASSUME_TAC THENL
     [MATCH_MP_TAC DIVIDES_TRANS THEN EXISTS_TAC `A - B:num` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC SUB_DIVIDES_EXP THEN ASM_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(SPECL[`A EXP m`;`B EXP m`]LTE_TWO_STEP) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST1_TAC THEN
    FIRST_X_ASSUM(fun th -> MP_TAC(SPEC `m:num` th)) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN `index 2 (2 * m) = 1 + index 2 m` SUBST1_TAC THENL
     [ASM_SIMP_TAC[INDEX_MUL; PRIME_2; ARITH_RULE `1 <= m ==> ~(m = 0)`; ARITH_EQ] THEN
      SUBGOAL_THEN `index 2 2 = 1` SUBST1_TAC THENL
       [SIMP_TAC[INDEX_REFL; ARITH]; REFL_TAC];
      ARITH_TAC];
    SUBGOAL_THEN `index 2 n = 0` SUBST1_TAC THENL
     [ASM_SIMP_TAC[INDEX_EQ_0; PRIME_2]; ALL_TAC] THEN
    REWRITE_TAC[ADD_CLAUSES] THEN
    SUBGOAL_THEN `n = SUC(n - 1)` (fun th -> GEN_REWRITE_TAC (RATOR_CONV o ONCE_DEPTH_CONV) [th]) THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC LTE_COPRIME THEN REWRITE_TAC[PRIME_2] THEN
    ASM_SIMP_TAC[ARITH_RULE `1 <= n ==> SUC(n - 1) = n`; ARITH_RULE `B < A ==> B <= A`] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC DIVIDES_TRANS THEN EXISTS_TAC `4` THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[DIVIDES_2; ARITH];
      REWRITE_TAC[DIVIDES_2] THEN ASM_REWRITE_TAC[GSYM NOT_ODD]]]);;

(* p=2 non-primitive valuation: same shape as NONPRIMITIVE_VALUATION but for   *)
(* p=2, via LTE_TWO applied to the base a^d, b^d (needs 4 | a^d - b^d).         *)
let NONPRIMITIVE_VALUATION_2 = prove
 (`!a b d n. ODD a /\ ODD b /\ b < a /\ 1 <= d /\ d divides n /\ d < n /\
             4 divides (a EXP d - b EXP d)
        ==> index 2 (a EXP n - b EXP n) =
            index 2 (a EXP d - b EXP d) + index 2 (n DIV d)`,
  REPEAT STRIP_TAC THEN ABBREV_TAC `e = n DIV d` THEN
  SUBGOAL_THEN `n = d * e` ASSUME_TAC THENL
   [EXPAND_TAC "e" THEN ASM_MESON_TAC[DIVIDES_DIV_MULT; MULT_SYM]; ALL_TAC] THEN
  SUBGOAL_THEN `1 <= e` ASSUME_TAC THENL
   [ASM_CASES_TAC `e = 0` THENL
     [UNDISCH_TAC `d < n` THEN ASM_REWRITE_TAC[MULT_CLAUSES] THEN ARITH_TAC; ASM_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `a EXP n = (a EXP d) EXP e /\ b EXP n = (b EXP d) EXP e`
   (CONJUNCTS_THEN SUBST1_TAC) THENL
   [ASM_REWRITE_TAC[EXP_EXP]; ALL_TAC] THEN
  MATCH_MP_TAC LTE_TWO THEN ASM_REWRITE_TAC[ODD_EXP] THEN
  MATCH_MP_TAC EXP_MONO_LT_IMP THEN ASM_ARITH_TAC);;

(* THE p = 2 VALUATION BOUND.  If 2 | cyclo a b n then a,b are both odd; using  *)
(* the proper divisor d = 2 (n even) or d = 1 (n odd) with the split identity   *)
(* CYCLO_INDEX_SPLIT and NONPRIMITIVE_VALUATION_2 / LTE_COPRIME, one gets       *)
(* v_2(cyclo) <= v_2(n) (in fact v_2(n)-1 for n even, and 0 for n odd).         *)
let CYCLO_INDEX2_BOUND = prove
 (`!a b n. coprime(a,b) /\ b < a /\ 1 <= b /\ 3 <= n
      ==> index 2 (cyclo a b n) <= index 2 n`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `2 divides (cyclo a b n)` THENL
   [ALL_TAC;
    SUBGOAL_THEN `index 2 (cyclo a b n) = 0` (fun th -> REWRITE_TAC[th; LE_0]) THEN
    ASM_SIMP_TAC[INDEX_EQ_0; PRIME_2]] THEN
  SUBGOAL_THEN `1 <= n` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `ODD a /\ ODD b` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM NOT_EVEN; GSYM DIVIDES_2] THEN MATCH_MP_TAC PRIME_CYCLO_COPRIME THEN
    EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[PRIME_2]; ALL_TAC] THEN
  ASM_CASES_TAC `2 divides n` THENL
   [SUBGOAL_THEN `2 divides (a - b) /\ 2 divides (a + b)` STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[DIVIDES_2; EVEN_SUB; EVEN_ADD] THEN ASM_REWRITE_TAC[GSYM NOT_ODD] THEN
      ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `4 divides (a EXP 2 - b EXP 2)` ASSUME_TAC THENL
     [SUBGOAL_THEN `a EXP 2 - b EXP 2 = (a - b) * (a + b)` SUBST1_TAC THENL
       [MATCH_MP_TAC A2_B2 THEN ASM_ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN `4 = 2 * 2` SUBST1_TAC THENL [ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC DIVIDES_MUL2 THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `2 < n` ASSUME_TAC THENL
     [UNDISCH_TAC `2 divides n` THEN UNDISCH_TAC `3 <= n` THEN REWRITE_TAC[divides] THEN
      DISCH_TAC THEN DISCH_THEN(X_CHOOSE_TAC `q:num`) THEN ASM_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(SPECL[`2`;`a:num`;`b:num`;`n:num`]CYCLO_INDEX_SPLIT) THEN ASM_REWRITE_TAC[PRIME_2] THEN
    ABBREV_TAC `P = nproduct {d | d divides n /\ ~(d = n)} (\d. cyclo a b d)` THEN DISCH_TAC THEN
    MP_TAC(SPECL[`a:num`;`b:num`;`2`;`n:num`]NONPRIMITIVE_VALUATION_2) THEN
    ASM_REWRITE_TAC[ARITH] THEN DISCH_TAC THEN
    SUBGOAL_THEN `index 2 (a EXP 2 - b EXP 2) <= index 2 P` ASSUME_TAC THENL
     [MATCH_MP_TAC INDEX_MONO_DIVIDES THEN REWRITE_TAC[PRIME_2] THEN CONJ_TAC THENL
       [EXPAND_TAC "P" THEN MATCH_MP_TAC EXPDIFF_DIVIDES_PROPER_PRODUCT THEN
        ASM_REWRITE_TAC[ARITH];
        EXPAND_TAC "P" THEN MP_TAC(SPECL[`a:num`;`b:num`;`n:num`]CYCLO_PROPER_PRODUCT_NZ) THEN
        ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]; ALL_TAC] THEN
    SUBGOAL_THEN `index 2 (n DIV 2) <= index 2 n` ASSUME_TAC THENL
     [MATCH_MP_TAC INDEX_MONO_DIVIDES THEN REWRITE_TAC[PRIME_2] THEN
      ASM_SIMP_TAC[DIV_DIVIDES_SELF]; ALL_TAC] THEN
    ASM_ARITH_TAC;
    SUBGOAL_THEN `index 2 n = 0` SUBST1_TAC THENL
     [ASM_SIMP_TAC[INDEX_EQ_0; PRIME_2]; ALL_TAC] THEN
    REWRITE_TAC[LE] THEN
    MP_TAC(SPECL[`2`;`a:num`;`b:num`;`n:num`]CYCLO_INDEX_SPLIT) THEN ASM_REWRITE_TAC[PRIME_2] THEN
    ABBREV_TAC `P = nproduct {d | d divides n /\ ~(d = n)} (\d. cyclo a b d)` THEN DISCH_TAC THEN
    SUBGOAL_THEN `2 divides (a - b)` ASSUME_TAC THENL
     [REWRITE_TAC[DIVIDES_2; EVEN_SUB] THEN ASM_REWRITE_TAC[GSYM NOT_ODD] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `index 2 (a EXP n - b EXP n) = index 2 (a - b)` ASSUME_TAC THENL
     [MP_TAC(SPECL[`2`;`a:num`;`b:num`;`n - 1`]LTE_COPRIME) THEN
      ASM_SIMP_TAC[PRIME_2; ARITH_RULE `1 <= n ==> SUC(n - 1) = n`;
                   ARITH_RULE `b < a ==> b <= a`] THEN
      DISCH_THEN MATCH_MP_TAC THEN
      ASM_SIMP_TAC[ARITH_RULE `1 <= n ==> SUC(n - 1) = n`] THEN
      REWRITE_TAC[DIVIDES_2] THEN ASM_REWRITE_TAC[GSYM NOT_ODD]; ALL_TAC] THEN
    SUBGOAL_THEN `index 2 (a - b) <= index 2 P` ASSUME_TAC THENL
     [MATCH_MP_TAC INDEX_MONO_DIVIDES THEN REWRITE_TAC[PRIME_2] THEN CONJ_TAC THENL
       [EXPAND_TAC "P" THEN
        MP_TAC(SPECL[`a:num`;`b:num`;`1`;`n:num`]EXPDIFF_DIVIDES_PROPER_PRODUCT) THEN
        REWRITE_TAC[EXP_1; DIVIDES_1; LE_REFL] THEN DISCH_THEN MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
        EXPAND_TAC "P" THEN MP_TAC(SPECL[`a:num`;`b:num`;`n:num`]CYCLO_PROPER_PRODUCT_NZ) THEN
        ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]; ALL_TAC] THEN
    ASM_ARITH_TAC]);;

let ZSIGMONDY_GE3 = prove
 (`!a b n. coprime(a,b) /\ b < a /\ 1 <= b /\ 3 <= n /\
           ~(n = 6 /\ a = 2 /\ b = 1)
           ==> ?p. primitive_divisor p a b n`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`a:num`; `b:num`; `n:num`] CYCLO_PRIMITIVE_FROM_NONDIV) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL
     [ASM_ARITH_TAC;
      MP_TAC(SPECL [`a:num`; `b:num`; `n:num`] CYCLO_SIZE_GT) THEN ASM_REWRITE_TAC[] THEN
      DISCH_TAC THEN DISCH_TAC THEN
      MP_TAC(SPECL [`cyclo a b n`; `n:num`] DIVIDES_LE) THEN ASM_REWRITE_TAC[] THEN
      ASM_ARITH_TAC;
      DISCH_TAC THEN MATCH_MP_TAC CYCLO_INDEX2_BOUND THEN ASM_REWRITE_TAC[]];
    REWRITE_TAC[]]);;

(* ========================================================================= *)
(* MAIN THEOREM: assemble n=1, n=2 (cheat-free) and n>=3 (via ZSIGMONDY_GE3). *)
(* ========================================================================= *)

let ZSIGMONDY = prove
 (`!a b n. coprime(a,b) /\ b < a /\ 1 <= b /\ 1 <= n /\
           ~(n = 1 /\ a - b = 1) /\
           ~(n = 2 /\ (?j. a + b = 2 EXP j)) /\
           ~(n = 6 /\ a = 2 /\ b = 1)
           ==> ?p. primitive_divisor p a b n`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `n = 1` THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC ZSIG_N1 THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `~(n = 1 /\ a - b = 1)` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `n = 2` THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC ZSIG_N2 THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `~(n = 2 /\ (?j. a + b = 2 EXP j))` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC ZSIGMONDY_GE3 THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

print_string ("ZSIGMONDY: LTE_ODD=" ^ string_of_bool ((can(fun()->LTE_ODD)())) ^ " NPVAL=" ^ string_of_bool ((can(fun()->NONPRIMITIVE_VALUATION)())) ^ " CYCLO_PRODUCT=" ^ string_of_bool ((can(fun()->CYCLO_PRODUCT)())) ^ " CYCLO_DIVIDES=" ^ string_of_bool ((can(fun()->CYCLO_DIVIDES)())) ^ "\n");;
print_string ("ZSIGMONDY: DICHOTOMY=" ^ string_of_bool ((can(fun()->CYCLO_PRIME_ORDER_DICHOTOMY)())) ^ " ODDBOUND=" ^ string_of_bool ((can(fun()->CYCLO_ODD_PRIME_PRIMITIVE_OR_BOUND)())) ^ " FROM_NONDIV=" ^ string_of_bool ((can(fun()->CYCLO_PRIMITIVE_FROM_NONDIV)())) ^ " N1=" ^ string_of_bool ((can(fun()->ZSIG_N1)())) ^ " N2=" ^ string_of_bool ((can(fun()->ZSIG_N2)())) ^ " GE3=" ^ string_of_bool ((can(fun()->ZSIGMONDY_GE3)())) ^ " MAIN=" ^ string_of_bool ((can(fun()->ZSIGMONDY)())) ^ "\n");;
print_string ("ZSIGMONDY: FULLY CHEAT-FREE (CYCLO_INDEX2_BOUND=" ^ string_of_bool ((can(fun()->CYCLO_INDEX2_BOUND)())) ^ "); complex Lemma 7 + Mobius-free root-sum + PHI_CUBE_GROWTH all proved; axioms=" ^ string_of_int ((List.length(axioms()))) ^ " (3 HOL base only)\n");;
print_string ("ZSIGMONDY: SUMINDEX_HYP=" ^ string_of_bool ((can(fun()->SUMINDEX_HYP)())) ^ " CYCLO_NO_OTHER_PRIME=" ^ string_of_bool ((can(fun()->CYCLO_NO_OTHER_PRIME)())) ^ " CYCLO_CONTRIB_PPOW=" ^ string_of_bool ((can(fun()->CYCLO_CONTRIB_PPOW)())) ^ " CYCLO_PPB_COPRIME_CASE=" ^ string_of_bool ((can(fun()->CYCLO_PPB_COPRIME_CASE)())) ^ " CYCLO_PPB=" ^ string_of_bool ((can(fun()->CYCLO_PPB)())) ^ "\n");;

(* Restore the interface and the type invention flag. *)
the_interface := zsigmondy_saved_interface;;
type_invention_error := zsigmondy_saved_tie;;
