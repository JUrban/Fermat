(* ========================================================================= *)
(* THE COFACTOR OF x - y IN x^n - y^n OVER THE INTEGERS: ITS CONGRUENCES,    *)
(* ITS PRIME DIVISORS, ITS ORDER AT p, ITS PARITY, ITS SIGN AND ITS SIZE.    *)
(*                                                                           *)
(* The file needs Library/primitive.ml and files of its closure only         *)
(* (Library/integer.ml, Library/prime.ml, Library/pocklington.ml,            *)
(* Library/binomial.ml, Library/iter.ml: the needs lines before the one of   *)
(* Library/primitive.ml only fix the order in which these library files are  *)
(* read).                                                                    *)
(*                                                                           *)
(* For integers x, y and a natural number n the cofactor is the integer N    *)
(* with (x - y) * N = x^n - y^n; it is unique when x and y differ, and the   *)
(* theorems take it in this form (no division in the statements).            *)
(*                                                                           *)
(*   INT_POW_SUB_COFACTOR_CONG, _CONG2    the cofactor exists, and it is     *)
(*        n y^(n-1) modulo x - y; twice the cofactor is                      *)
(*        2 n y^(n-1) + n (n - 1) y^(n-2) (x - y) modulo (x - y)^2           *)
(*        (induction on n; _CONG_EQ, _CONG2_EQ: for a given cofactor).       *)
(*   INT_CONG_POW_INJECTIVE_PRIME    x^k = y^k modulo a prime r with k       *)
(*        prime to r - 1 gives x = y modulo r (INJECTIVE_EXP_MODULO).        *)
(*   INT_POW_SUB_COFACTOR_GCD    for coprime x, y: gcd(N, x - y) divides n.  *)
(*   For a prime exponent p:                                                 *)
(*   INT_POW_SUB_COFACTOR_PRIME_DIVIDES    p | N iff p | x - y.              *)
(*   INT_POW_SUB_COFACTOR_PRIME_DIVISOR    x, y coprime: a prime r other     *)
(*        than p that divides N is 1 modulo p (if r | x - y then N is        *)
(*        p y^(p-1) modulo r; if not, the p-th power is not injective        *)
(*        modulo r, so p is not prime to r - 1).                             *)
(*   INT_POW_SUB_COFACTOR_PRIME_SQUARE     x, y coprime, p odd: p^2 does not *)
(*        divide N (the congruence modulo (x - y)^2).                        *)
(*   For an odd exponent n:                                                  *)
(*   INT_POW_SUB_COFACTOR_ODD      x, y odd: N is odd.                       *)
(*   INT_POW_SUB_COFACTOR_POS, _BOUND   N is positive, and                   *)
(*        2 N >= |x|^(n-1), 2 N >= |y|^(n-1).                                *)
(*   INT_POW_SUB_COFACTOR_GT       N > n if n >= 5 and |x| >= 2 or |y| >= 2. *)
(*   INT_POW_SUB_COFACTOR_PRIMITIVE_PRIME   x, y coprime, p >= 5 prime,      *)
(*        |x| >= 2 or |y| >= 2: N has a prime divisor r other than p, and    *)
(*        r is 1 modulo p.                                                   *)
(*   PRIME_CONG_1_GE   a prime r that is 1 modulo an odd prime p is at       *)
(*        least 2 p + 1.                                                     *)
(*   INT_POW_ADD_DIVIDES_ODD, INT_POW_ADD_COFACTOR_*   the same for the      *)
(*        cofactor of u + w in u^n + w^n, n odd (put y = -w).                *)
(*                                                                           *)
(* No new constant. It pins the numeral priorities after its needs lines and *)
(* restores the interface and the type invention flag at its end.            *)
(* ========================================================================= *)
(* Pruned for this repository: 14 of the 22 theorems of this file are kept.  *)

let mg_frey_endgame_pow_saved_tie = !type_invention_error;;
type_invention_error := false;;
prioritize_int();;
prioritize_real();;
prioritize_num();;
needs "Library/binomial.ml";;
type_invention_error := false;;
needs "Library/iter.ml";;
type_invention_error := false;;
needs "Library/prime.ml";;
type_invention_error := false;;
needs "Library/pocklington.ml";;
type_invention_error := false;;
needs "Library/primitive.ml";;

let mg_frey_endgame_pow_saved_interface = !the_interface;;
prioritize_real();;
prioritize_num();;
prioritize_int();;
type_invention_error := true;;

(* ========================================================================= *)
(* 1. THE COFACTOR AND ITS CONGRUENCES MODULO x - y AND MODULO (x - y)^2.    *)
(* ========================================================================= *)

let INT_POW_SUB_COFACTOR_CONG = prove
 (`!(x:int) y n. ?d. x pow n - y pow n = (x - y) * d /\
                     (d == &n * y pow (n - 1)) (mod (x - y))`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THENL
   [EXISTS_TAC `&0:int` THEN
    REWRITE_TAC[INT_POW; INT_SUB_REFL; INT_MUL_RZERO; INT_MUL_LZERO;
                INT_CONG_REFL];
    ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `d:int` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `x * d + (y:int) pow n` THEN
  REWRITE_TAC[SUC_SUB1; GSYM INT_OF_NUM_SUC] THEN CONJ_TAC THENL
   [REWRITE_TAC[INT_POW] THEN
    UNDISCH_TAC `(x:int) pow n - y pow n = (x - y) * d` THEN
    CONV_TAC INT_RING;
    ALL_TAC] THEN
  POP_ASSUM MP_TAC THEN POP_ASSUM(K ALL_TAC) THEN
  DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_THEN `m:num` SUBST1_TAC)
   (SPEC `n:num` num_CASES) THEN
  REWRITE_TAC[SUC_SUB1; INT_POW; INT_MUL_LZERO; INT_ADD_LID; INT_MUL_LID] THEN
  CONV_TAC INTEGER_RULE);;

let INT_POW_SUB_COFACTOR_CONG2 = prove
 (`!(x:int) y n.
        ?d. x pow n - y pow n = (x - y) * d /\
            (&2 * d == &2 * &n * y pow (n - 1) +
                       (&n * (&n - &1)) * y pow (n - 2) * (x - y))
            (mod ((x - y) pow 2))`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THENL
   [EXISTS_TAC `&0:int` THEN
    REWRITE_TAC[INT_POW; INT_SUB_REFL; INT_MUL_RZERO; INT_MUL_LZERO;
                INT_ADD_LID; INT_CONG_REFL];
    ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `d:int` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `x * d + (y:int) pow n` THEN
  REWRITE_TAC[SUC_SUB1; GSYM INT_OF_NUM_SUC] THEN CONJ_TAC THENL
   [REWRITE_TAC[INT_POW] THEN
    UNDISCH_TAC `(x:int) pow n - y pow n = (x - y) * d` THEN
    CONV_TAC INT_RING;
    ALL_TAC] THEN
  POP_ASSUM MP_TAC THEN POP_ASSUM(K ALL_TAC) THEN
  DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_THEN `k:num` SUBST1_TAC)
   (SPEC `n:num` num_CASES) THENL
   [ALL_TAC;
    DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_THEN `m:num` SUBST1_TAC)
     (SPEC `k:num` num_CASES)] THEN
  REWRITE_TAC[SUC_SUB1; INT_POW; GSYM INT_OF_NUM_SUC;
              ARITH_RULE `0 - 1 = 0 /\ 0 - 2 = 0 /\ SUC 0 - 2 = 0 /\
                          SUC(SUC m) - 2 = m`] THEN
  CONV_TAC INTEGER_RULE);;

(* The same for a cofactor that is given by its equation.                    *)

let INT_POW_SUB_COFACTOR_CONG_EQ = prove
 (`!n (x:int) y N.
        (x - y) * N = x pow n - y pow n /\ ~(x = y)
        ==> (N == &n * y pow (n - 1)) (mod (x - y))`,
  REPEAT STRIP_TAC THEN
  X_CHOOSE_THEN `d:int` STRIP_ASSUME_TAC
   (SPECL [`x:int`; `y:int`; `n:num`] INT_POW_SUB_COFACTOR_CONG) THEN
  SUBGOAL_THEN `N:int = d` (fun th -> ASM_REWRITE_TAC[th]) THEN
  MATCH_MP_TAC(INT_RING
   `~(x:int = y) /\ (x - y) * N = (x - y) * d ==> N = d`) THEN
  ASM_REWRITE_TAC[]);;

let INT_POW_SUB_COFACTOR_CONG2_EQ = prove
 (`!n (x:int) y N.
        (x - y) * N = x pow n - y pow n /\ ~(x = y)
        ==> (&2 * N == &2 * &n * y pow (n - 1) +
                       (&n * (&n - &1)) * y pow (n - 2) * (x - y))
            (mod ((x - y) pow 2))`,
  REPEAT STRIP_TAC THEN
  X_CHOOSE_THEN `d:int` STRIP_ASSUME_TAC
   (SPECL [`x:int`; `y:int`; `n:num`] INT_POW_SUB_COFACTOR_CONG2) THEN
  SUBGOAL_THEN `N:int = d` (fun th -> ASM_REWRITE_TAC[th]) THEN
  MATCH_MP_TAC(INT_RING
   `~(x:int = y) /\ (x - y) * N = (x - y) * d ==> N = d`) THEN
  ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* 2. POWERS WITH AN EXPONENT PRIME TO r - 1 ARE INJECTIVE MODULO A PRIME r. *)
(* ========================================================================= *)

let INT_CONG_POW_INJECTIVE_PRIME = prove
 (`!r k (x:int) y.
        prime r /\ ~(k = 0) /\ coprime(k,r - 1) /\
        (x pow k == y pow k) (mod &r)
        ==> (x == y) (mod &r)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(&r:int = &0)` ASSUME_TAC THENL
   [REWRITE_TAC[INT_OF_NUM_EQ] THEN ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  SUBGOAL_THEN
   `?a b. ((x:int) == &a) (mod &r) /\ ((y:int) == &b) (mod &r)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXISTS_TAC
     [`num_of_int((x:int) rem &r)`; `num_of_int((y:int) rem &r)`] THEN
    ASM_SIMP_TAC[INT_OF_NUM_OF_INT; INT_REM_POS; INT_CONG_RREM;
                 INT_CONG_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN `(a EXP k == b EXP k) (mod r)` ASSUME_TAC THENL
   [REWRITE_TAC[num_congruent; GSYM INT_OF_NUM_POW] THEN
    MATCH_MP_TAC(INTEGER_RULE
     `!u v:int. (u == v) (mod n) /\ (u == s) (mod n) /\ (v == t) (mod n)
                ==> (s == t) (mod n)`) THEN
    MAP_EVERY EXISTS_TAC [`(x:int) pow k`; `(y:int) pow k`] THEN
    ASM_SIMP_TAC[INT_CONG_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN `(r:num) divides a <=> r divides b` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_DIVEXP; DIVIDES_REXP; CONG_DIVIDES]; ALL_TAC] THEN
  SUBGOAL_THEN `((a:num) == b) (mod r)` MP_TAC THENL
   [ASM_CASES_TAC `(r:num) divides b` THENL
     [MATCH_MP_TAC(NUMBER_RULE
       `!r a b:num. r divides a /\ r divides b ==> (a == b) (mod r)`) THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC INJECTIVE_EXP_MODULO THEN EXISTS_TAC `k:num` THEN
      ASM_SIMP_TAC[PHI_PRIME; PRIME_COPRIME_EQ]];
    REWRITE_TAC[num_congruent] THEN
    MAP_EVERY UNDISCH_TAC
     [`((x:int) == &a) (mod &r)`; `((y:int) == &b) (mod &r)`] THEN
    CONV_TAC INTEGER_RULE]);;

(* ========================================================================= *)
(* 3. THE COMMON DIVISORS OF THE COFACTOR AND x - y; A PRIME EXPONENT.       *)
(* ========================================================================= *)

let INT_POW_SUB_COFACTOR_PRIME_DIVIDES = prove
 (`!p (x:int) y N.
        prime p /\ (x - y) * N = x pow p - y pow p /\ ~(x = y)
        ==> (&p divides N <=> &p divides (x - y))`,
  REPEAT STRIP_TAC THEN EQ_TAC THEN DISCH_TAC THENL
   [MATCH_MP_TAC(INTEGER_RULE
     `(x:int == y) (mod n) ==> n divides (x - y)`) THEN
    MATCH_MP_TAC INT_CONG_POW_INJECTIVE_PRIME THEN EXISTS_TAC `p:num` THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[PRIME_0];
      SUBGOAL_THEN `p = (p - 1) + 1`
       (fun th -> GEN_REWRITE_TAC (RAND_CONV o LAND_CONV) [th])
      THENL
       [FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN ARITH_TAC;
        SPEC_TAC(`p - 1`,`m:num`) THEN CONV_TAC NUMBER_RULE];
      MATCH_MP_TAC(INTEGER_RULE
       `!h N:int. h * N = a - b /\ n divides N ==> (a == b) (mod n)`) THEN
      MAP_EVERY EXISTS_TAC [`x - y:int`; `N:int`] THEN ASM_REWRITE_TAC[]];
    MP_TAC(SPECL [`p:num`; `x:int`; `y:int`; `N:int`]
      INT_POW_SUB_COFACTOR_CONG_EQ) THEN
    ASM_REWRITE_TAC[] THEN UNDISCH_TAC `&p divides (x - y:int)` THEN
    CONV_TAC INTEGER_RULE]);;

let INT_POW_SUB_COFACTOR_PRIME_DIVISOR = prove
 (`!p r (x:int) y N.
        prime p /\ prime r /\ ~(r = p) /\ coprime(x,y) /\
        (x - y) * N = x pow p - y pow p /\ ~(x = y) /\ &r divides N
        ==> (r == 1) (mod p)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `int_prime(&r)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[INT_PRIME]; ALL_TAC] THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  SUBGOAL_THEN `~(&r divides (y:int))` ASSUME_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(SPECL [`&r:int`; `x:int`; `y:int`] INT_COPRIME_PRIME) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC INT_PRIME_DIVPOW THEN EXISTS_TAC `p:num` THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(INTEGER_RULE
     `!h N b:int. h * N = a - b /\ r divides N /\ r divides b
                  ==> r divides a`) THEN
    MAP_EVERY EXISTS_TAC [`x - y:int`; `N:int`; `(y:int) pow p`] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC INT_DIVIDES_RPOW THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `&r divides (x - y:int)` THENL
   [MP_TAC(SPECL [`p:num`; `x:int`; `y:int`; `N:int`]
      INT_POW_SUB_COFACTOR_CONG_EQ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `&r divides (&p * (y:int) pow (p - 1))` ASSUME_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`(N:int == &p * y pow (p - 1)) (mod (x - y))`;
        `&r divides (x - y:int)`; `&r divides (N:int)`] THEN
      CONV_TAC INTEGER_RULE;
      ALL_TAC] THEN
    MP_TAC(SPECL [`&r:int`; `&p:int`; `(y:int) pow (p - 1)`]
      INT_PRIME_DIVPROD) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[GSYM num_divides] THEN
    ASM_SIMP_TAC[DIVIDES_PRIME_PRIME] THEN
    ASM_MESON_TAC[INT_PRIME_DIVPOW];
    ALL_TAC] THEN
  SUBGOAL_THEN `(p:num) divides (r - 1)` MP_TAC THENL
   [ASM_CASES_TAC `coprime(p,r - 1)` THENL
     [ALL_TAC; ASM_MESON_TAC[PRIME_COPRIME_EQ]] THEN
    UNDISCH_TAC `~(&r divides (x - y:int))` THEN
    MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN
    MATCH_MP_TAC(INTEGER_RULE
     `(x:int == y) (mod n) ==> n divides (x - y)`) THEN
    MATCH_MP_TAC INT_CONG_POW_INJECTIVE_PRIME THEN EXISTS_TAC `p:num` THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(INTEGER_RULE
     `!h N:int. h * N = a - b /\ n divides N ==> (a == b) (mod n)`) THEN
    MAP_EVERY EXISTS_TAC [`x - y:int`; `N:int`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `r = (r - 1) + 1` SUBST1_TAC THENL
   [MP_TAC(SPEC `r:num` PRIME_GE_2) THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[ADD_SUB] THEN SPEC_TAC(`r - 1`,`m:num`) THEN
  SPEC_TAC(`p:num`,`p:num`) THEN CONV_TAC NUMBER_RULE);;

let INT_POW_SUB_COFACTOR_PRIME_SQUARE = prove
 (`!p (x:int) y N.
        prime p /\ ODD p /\ coprime(x,y) /\
        (x - y) * N = x pow p - y pow p /\ ~(x = y)
        ==> ~(&p pow 2 divides N)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `int_prime(&p)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[INT_PRIME]; ALL_TAC] THEN
  SUBGOAL_THEN `~(&p:int = &0)` ASSUME_TAC THENL
   [REWRITE_TAC[INT_OF_NUM_EQ] THEN ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  SUBGOAL_THEN `&p divides (x - y:int)` ASSUME_TAC THENL
   [MP_TAC(SPECL [`p:num`; `x:int`; `y:int`; `N:int`]
      INT_POW_SUB_COFACTOR_PRIME_DIVIDES) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    UNDISCH_TAC `&p pow 2 divides (N:int)` THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(&p divides (y:int))` ASSUME_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(SPECL [`&p:int`; `x:int`; `y:int`] INT_COPRIME_PRIME) THEN
    ASM_REWRITE_TAC[] THEN
    MAP_EVERY UNDISCH_TAC
     [`&p divides (x - y:int)`; `&p divides (y:int)`] THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN `(&p:int) pow 2 divides &p * (&2 * y pow (p - 1))` MP_TAC
  THENL
   [MP_TAC(SPECL [`p:num`; `x:int`; `y:int`; `N:int`]
      INT_POW_SUB_COFACTOR_CONG2_EQ) THEN
    ASM_REWRITE_TAC[] THEN
    MAP_EVERY UNDISCH_TAC
     [`&p divides (x - y:int)`; `&p pow 2 divides (N:int)`] THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  ASM_SIMP_TAC[INT_POW_2; INT_DIVIDES_LMUL2_EQ] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`&p:int`; `&2:int`; `(y:int) pow (p - 1)`]
    INT_PRIME_DIVPROD) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[GSYM num_divides] THEN
  ASM_SIMP_TAC[DIVIDES_PRIME_PRIME; PRIME_2] THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC MP_TAC) THENL
   [UNDISCH_TAC `ODD 2` THEN REWRITE_TAC[ARITH];
    ASM_MESON_TAC[INT_PRIME_DIVPOW]]);;

(* ========================================================================= *)
(* 4. AN ODD EXPONENT: THE PARITY, THE SIGN AND THE SIZE OF THE COFACTOR.    *)
(* ========================================================================= *)

let INT_POW_SUB_COFACTOR_ODD = prove
 (`!n (x:int) y N.
        ODD n /\ ~(&2 divides x) /\ ~(&2 divides y) /\
        (x - y) * N = x pow n - y pow n /\ ~(x = y)
        ==> ~(&2 divides N)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`n:num`; `x:int`; `y:int`; `N:int`]
    INT_POW_SUB_COFACTOR_CONG_EQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `&2 divides (x - y:int)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[INT_2_DIVIDES_SUB]; ALL_TAC] THEN
  SUBGOAL_THEN `~(&2 divides (&n * (y:int) pow (n - 1)))` MP_TAC THENL
   [ASM_REWRITE_TAC[INT_2_DIVIDES_MUL; INT_2_DIVIDES_POW; DE_MORGAN_THM] THEN
    REWRITE_TAC[GSYM num_divides; DIVIDES_2] THEN
    ASM_REWRITE_TAC[NOT_EVEN];
    ALL_TAC] THEN
  REWRITE_TAC[CONTRAPOS_THM] THEN DISCH_TAC THEN
  MATCH_MP_TAC(INTEGER_RULE
   `!h N:int. (N == m) (mod h) /\ d divides h /\ d divides N
              ==> d divides m`) THEN
  MAP_EVERY EXISTS_TAC [`x - y:int`; `N:int`] THEN ASM_REWRITE_TAC[]);;

let INT_POW_SUB_COFACTOR_POS = prove
 (`!n (x:int) y N.
        ODD n /\ (x - y) * N = x pow n - y pow n /\ ~(x = y)
        ==> &0 < N`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(DISJ_CASES_TAC o MATCH_MP
   (INT_ARITH `~(x:int = y) ==> x < y \/ y < x`))
  THENL
   [MP_TAC(SPECL [`n:num`; `x:int`; `y:int`] INT_POW_LT2_ODD) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(SPECL [`y - x:int`; `N:int`] INT_MUL_POS_LT) THEN
    SUBGOAL_THEN `(y - x) * N:int = y pow n - x pow n` SUBST1_TAC THENL
     [UNDISCH_TAC `(x - y) * N:int = x pow n - y pow n` THEN
      INT_ARITH_TAC;
      ALL_TAC] THEN
    MAP_EVERY UNDISCH_TAC
     [`(x:int) pow n < y pow n`; `(x:int) < y`] THEN
    INT_ARITH_TAC;
    MP_TAC(SPECL [`n:num`; `y:int`; `x:int`] INT_POW_LT2_ODD) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(SPECL [`x - y:int`; `N:int`] INT_MUL_POS_LT) THEN
    ASM_REWRITE_TAC[] THEN
    MAP_EVERY UNDISCH_TAC
     [`(y:int) pow n < x pow n`; `(y:int) < x`] THEN
    INT_ARITH_TAC]);;

(* The size: with P = x^(2k) and Q = y^(2k), 0 <= Q <= P for |y| <= |x|, and *)
(* P |x - y| <= 2 |x P - y Q| by the four cases of the signs of x and y.     *)

let INT_POW_SUB_COFACTOR_BOUND = prove
 (`!n (x:int) y N.
        ODD n /\ (x - y) * N = x pow n - y pow n /\ ~(x = y)
        ==> &0 < N /\ abs x pow (n - 1) <= &2 * N /\
            abs y pow (n - 1) <= &2 * N`,
  let lemma0 = prove
   (`!k (x:int) y.
        abs y <= abs x
        ==> abs x pow (2 * k) * abs(x - y) <=
            &2 * abs(x * x pow (2 * k) - y * y pow (2 * k))`,
    let tac e a b =
      SUBGOAL_THEN e SUBST1_TAC THENL [ASM_INT_ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN (mk_conj(a,b)) MP_TAC THENL
       [CONJ_TAC THEN MATCH_MP_TAC INT_LE_MUL THEN ASM_INT_ARITH_TAC;
        ALL_TAC] THEN
      ASM_INT_ARITH_TAC in
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `abs(x:int) pow (2 * k) = x pow (2 * k)` SUBST1_TAC THENL
     [REWRITE_TAC[GSYM INT_POW_POW; INT_POW2_ABS]; ALL_TAC] THEN
    SUBGOAL_THEN
     `&0 <= (y:int) pow (2 * k) /\ y pow (2 * k) <= (x:int) pow (2 * k)`
    MP_TAC THENL
     [REWRITE_TAC[GSYM INT_POW_POW] THEN CONJ_TAC THENL
       [MATCH_MP_TAC INT_POW_LE THEN REWRITE_TAC[INT_LE_POW_2];
        MATCH_MP_TAC INT_POW_LE2 THEN REWRITE_TAC[INT_LE_POW_2] THEN
        ASM_REWRITE_TAC[GSYM INT_LE_SQUARE_ABS]];
      ALL_TAC] THEN
    POP_ASSUM MP_TAC THEN
    SPEC_TAC(`(y:int) pow (2 * k)`,`q:int`) THEN
    SPEC_TAC(`(x:int) pow (2 * k)`,`p:int`) THEN
    REPEAT GEN_TAC THEN REPEAT STRIP_TAC THEN
    DISJ_CASES_TAC(INT_ARITH `&0 <= (x:int) \/ x <= &0`) THEN
    DISJ_CASES_TAC(INT_ARITH `&0 <= (y:int) \/ y <= &0`) THENL
     [tac `abs(x - y:int) = x - y`
          `&0 <= p * (x - y:int)` `&0 <= y * (p - q:int)`;
      tac `abs(x - y:int) = x - y`
          `&0 <= p * (x + y:int)` `&0 <= --y * (q:int)`;
      tac `abs(x - y:int) = y - x`
          `&0 <= p * (--x - y:int)` `&0 <= y * (q:int)`;
      tac `abs(x - y:int) = y - x`
          `&0 <= p * (y - x:int)` `&0 <= --y * (p - q:int)`])
  and lemma1 = prove
   (`!a h m:int. &0 < h /\ a * h <= &2 * (h * m) ==> a <= &2 * m`,
    REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`a:int`; `&2 * m:int`; `h:int`] INT_LE_RMUL_EQ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    POP_ASSUM MP_TAC THEN INT_ARITH_TAC) in
  let lemma2 = prove
   (`!k (x:int) y N.
        abs y <= abs x /\ ~(x = y) /\
        (x - y) * N = x * x pow (2 * k) - y * y pow (2 * k)
        ==> abs x pow (2 * k) <= &2 * abs N`,
    REPEAT STRIP_TAC THEN MATCH_MP_TAC lemma1 THEN
    EXISTS_TAC `abs(x - y:int)` THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[GSYM INT_ABS_NZ; INT_SUB_0]; ALL_TAC] THEN
    REWRITE_TAC[GSYM INT_ABS_MUL] THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC lemma0 THEN ASM_REWRITE_TAC[]) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`n:num`; `x:int`; `y:int`; `N:int`]
    INT_POW_SUB_COFACTOR_POS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `abs x pow (n - 1) <= &2 * abs(N:int) /\
    abs y pow (n - 1) <= &2 * abs N`
  MP_TAC THENL
   [ALL_TAC;
    SUBGOAL_THEN `abs(N:int) = N` SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < (N:int)` THEN INT_ARITH_TAC; REWRITE_TAC[]]] THEN
  UNDISCH_TAC `(x - y) * N:int = x pow n - y pow n` THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `k:num` SUBST1_TAC o
    GEN_REWRITE_RULE I [ODD_EXISTS]) THEN
  REWRITE_TAC[SUC_SUB1; INT_POW] THEN DISCH_TAC THEN
  DISJ_CASES_TAC(SPECL [`abs(y:int)`; `abs(x:int)`] INT_LE_TOTAL) THENL
   [MATCH_MP_TAC(INT_ARITH
     `a <= c /\ b <= a ==> a <= c /\ b <= (c:int)`) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC lemma2 THEN EXISTS_TAC `y:int` THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC INT_POW_LE2 THEN ASM_REWRITE_TAC[INT_ABS_POS]];
    MATCH_MP_TAC(INT_ARITH
     `b <= c /\ a <= b ==> a <= c /\ b <= (c:int)`) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC lemma2 THEN EXISTS_TAC `x:int` THEN
      REPEAT CONJ_TAC THENL
       [ASM_REWRITE_TAC[];
        ASM_MESON_TAC[];
        UNDISCH_TAC
         `(x - y) * N:int = x * x pow (2 * k) - y * y pow (2 * k)` THEN
        INT_ARITH_TAC];
      MATCH_MP_TAC INT_POW_LE2 THEN ASM_REWRITE_TAC[INT_ABS_POS]]]);;

let INT_POW_SUB_COFACTOR_GT = prove
 (`!n (x:int) y N.
        ODD n /\ 5 <= n /\ (x - y) * N = x pow n - y pow n /\ ~(x = y) /\
        (&2 <= abs x \/ &2 <= abs y)
        ==> &n < N`,
  let lemma = prove
   (`!n. 5 <= n ==> 2 * n < 2 EXP (n - 1)`,
    SUBGOAL_THEN `!m. 2 * (m + 5) < 2 EXP (m + 4)` ASSUME_TAC THENL
     [INDUCT_TAC THEN REWRITE_TAC[ADD_CLAUSES; EXP] THENL
       [CONV_TAC NUM_REDUCE_CONV; POP_ASSUM MP_TAC THEN ARITH_TAC];
      GEN_TAC THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `n - 5`) THEN
      ASM_SIMP_TAC[ARITH_RULE
       `5 <= n ==> n - 5 + 5 = n /\ n - 5 + 4 = n - 1`]]) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(SPECL [`n:num`; `x:int`; `y:int`; `N:int`]
    INT_POW_SUB_COFACTOR_BOUND) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `?m:int. &2 <= abs m /\ abs m pow (n - 1) <= &2 * N`
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(DISJ_CASES_TAC o check (is_disj o concl)) THENL
     [EXISTS_TAC `x:int`; EXISTS_TAC `y:int`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `&2 pow (n - 1) <= abs(m:int) pow (n - 1)` MP_TAC THENL
   [MATCH_MP_TAC INT_POW_LE2 THEN ASM_REWRITE_TAC[INT_POS]; ALL_TAC] THEN
  MP_TAC(SPEC `n:num` lemma) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_LT; GSYM INT_OF_NUM_MUL;
              GSYM INT_OF_NUM_POW] THEN
  UNDISCH_TAC `abs(m:int) pow (n - 1) <= &2 * N` THEN INT_ARITH_TAC);;

(* ========================================================================= *)
(* 5. A PRIME DIVISOR OF THE COFACTOR THAT IS 1 MODULO THE PRIME EXPONENT.   *)
(* ========================================================================= *)

let INT_POW_SUB_COFACTOR_PRIMITIVE_PRIME = prove
 (`!p (x:int) y N.
        prime p /\ 5 <= p /\ coprime(x,y) /\
        (x - y) * N = x pow p - y pow p /\ ~(x = y) /\
        (&2 <= abs x \/ &2 <= abs y)
        ==> ?r. prime r /\ ~(r = p) /\ &r divides N /\ (r == 1) (mod p)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `ODD p` ASSUME_TAC THENL
   [MP_TAC(SPEC `p:num` PRIME_ODD) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC ACCEPT_TAC) THEN
    UNDISCH_TAC `5 <= 2` THEN REWRITE_TAC[ARITH];
    ALL_TAC] THEN
  MP_TAC(SPECL [`p:num`; `x:int`; `y:int`; `N:int`]
    INT_POW_SUB_COFACTOR_GT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`p:num`; `x:int`; `y:int`; `N:int`]
    INT_POW_SUB_COFACTOR_PRIME_SQUARE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `?n. N:int = &n` (X_CHOOSE_THEN `n:num` SUBST_ALL_TAC) THENL
   [EXISTS_TAC `num_of_int N` THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC INT_OF_NUM_OF_INT THEN
    MP_TAC(SPEC `p:num` INT_POS) THEN UNDISCH_TAC `&p < (N:int)` THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE
   [INT_OF_NUM_LT; INT_OF_NUM_POW; GSYM num_divides]) THEN
  SUBGOAL_THEN `?r. prime r /\ ~(r = p) /\ r divides n` STRIP_ASSUME_TAC
  THENL
   [ASM_CASES_TAC `(p:num) divides n` THENL
     [FIRST_X_ASSUM(X_CHOOSE_THEN `m:num` SUBST_ALL_TAC o
        GEN_REWRITE_RULE I [divides]) THEN
      MP_TAC(SPEC `m:num` PRIME_FACTOR) THEN ANTS_TAC THENL
       [DISCH_THEN SUBST_ALL_TAC THEN UNDISCH_TAC `p < p * 1` THEN
        ARITH_TAC;
        ALL_TAC] THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `r:num` THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [DISCH_THEN SUBST_ALL_TAC THEN
        UNDISCH_TAC `~(p EXP 2 divides p * m)` THEN
        REWRITE_TAC[EXP_2] THEN
        MATCH_MP_TAC(NUMBER_RULE
         `!p m:num. p divides m ==> (p * p) divides (p * m)`) THEN
        FIRST_ASSUM ACCEPT_TAC;
        MATCH_MP_TAC(NUMBER_RULE
         `!r p m:num. r divides m ==> r divides (p * m)`) THEN
        FIRST_ASSUM ACCEPT_TAC];
      MP_TAC(SPEC `n:num` PRIME_FACTOR) THEN ANTS_TAC THENL
       [DISCH_THEN SUBST_ALL_TAC THEN
        MAP_EVERY UNDISCH_TAC [`p < 1`; `5 <= p`] THEN ARITH_TAC;
        ALL_TAC] THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `r:num` THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST_ALL_TAC THEN
      ASM_MESON_TAC[]];
    ALL_TAC] THEN
  EXISTS_TAC `r:num` THEN ASM_REWRITE_TAC[GSYM num_divides] THEN
  MATCH_MP_TAC INT_POW_SUB_COFACTOR_PRIME_DIVISOR THEN
  MAP_EVERY EXISTS_TAC [`x:int`; `y:int`; `&n:int`] THEN
  ASM_REWRITE_TAC[GSYM num_divides]);;

let PRIME_CONG_1_GE = prove
 (`!p r. prime p /\ ODD p /\ prime r /\ (r == 1) (mod p)
         ==> 2 * p + 1 <= r`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [CONG_TO_1]) THEN
  DISCH_THEN(DISJ_CASES_THEN2
   (fun th -> ASM_MESON_TAC[th; PRIME_0])
   (X_CHOOSE_THEN `m:num` SUBST_ALL_TAC)) THEN
  ASM_CASES_TAC `m = 0` THENL
   [UNDISCH_TAC `prime(1 + m * p)` THEN
    ASM_REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES; PRIME_1];
    ALL_TAC] THEN
  ASM_CASES_TAC `m = 1` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    MP_TAC(SPEC `1 + 1 * p` PRIME_ODD) THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[MULT_CLAUSES; ODD_ADD; ARITH] THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN UNDISCH_TAC `prime p` THEN
    SUBGOAL_THEN `p = 1` SUBST1_TAC THENL
     [UNDISCH_TAC `1 + p = 2` THEN ARITH_TAC; REWRITE_TAC[PRIME_1]];
    MATCH_MP_TAC(ARITH_RULE
     `2 * p <= m * p ==> 2 * p + 1 <= 1 + m * p`) THEN
    REWRITE_TAC[LE_MULT_RCANCEL] THEN DISJ1_TAC THEN
    MAP_EVERY UNDISCH_TAC [`~(m = 0)`; `~(m = 1)`] THEN ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Restore the interface of the parser and the type invention flag.          *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_frey_endgame_pow_saved_interface;;
type_invention_error := mg_frey_endgame_pow_saved_tie;;
