(* ========================================================================= *)
(* The Nagell-Lutz theorem (Silverman and Tate, II.4-5): on                  *)
(* y^2 = x^3 + a x^2 + b x + c with integer coefficients and Delta <> 0, a   *)
(* rational point of finite order has integer coordinates, and y = 0 or y    *)
(* divides the discriminant of the cubic. The proof is via the subgroups     *)
(* C(p^nu) of points with p^(2 nu) in the denominator of x, and the          *)
(* congruence t(P1 + P2) == t(P1) + t(P2) mod p^(3 nu) for t = x / y.        *)
(* ========================================================================= *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/ecqheight.ml";;
needs "Elliptic/ecmorph.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_nagell_iface = !the_interface;;
let ellport_nagell_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Rationals with denominator prime to p (the local ring R_p), as reals.     *)
(* ------------------------------------------------------------------------- *)

let rat_pint = new_definition
 `rat_pint p x <=>
  ?m n. ~(&p divides n) /\ x = real_of_int m / real_of_int n`;;

let RAT_PINT_RATIONAL = prove
 (`!p x. rat_pint p x ==> rational x`,
  REWRITE_TAC[rat_pint; RATIONAL_INT_FRAC] THEN
  MESON_TAC[INT_DIVIDES_0]);;

let RAT_PINT_LOWEST = prove
 (`!p m n. prime p /\ coprime(m,n) /\ ~(n = &0)
           ==> (rat_pint p (real_of_int m / real_of_int n) <=>
                ~(&p divides n))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rat_pint] THEN EQ_TAC THENL
   [ALL_TAC; MESON_TAC[]] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`m':int`; `n':int`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(n':int = &0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[INT_DIVIDES_0]; ALL_TAC] THEN
  SUBGOAL_THEN `(m:int) * n' = m' * n` ASSUME_TAC THENL
   [UNDISCH_TAC `real_of_int m / real_of_int n =
                 real_of_int m' / real_of_int n'` THEN
    REWRITE_TAC[int_eq; int_mul_th] THEN
    SUBGOAL_THEN `~(real_of_int n = &0) /\ ~(real_of_int n' = &0)` MP_TAC THENL
     [ASM_REWRITE_TAC[GSYM int_of_num_th; GSYM int_eq]; CONV_TAC REAL_FIELD];
    ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `(&p:int) divides m` ASSUME_TAC THENL
   [MP_TAC(SPECL [`p:num`; `m:int`; `n':int`] PRIME_INT_DIVPROD_EQ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[INT_DIVIDES_LMUL];
    ALL_TAC] THEN
  UNDISCH_TAC `coprime(m:int,n)` THEN REWRITE_TAC[INT_COPRIME] THEN
  DISCH_THEN(MP_TAC o SPEC `&p:int`) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[INT_DIVIDES_ONE; INT_OF_NUM_EQ] THEN
  REWRITE_TAC[INT_ARITH `~(&p:int = -- &1)`] THEN
  ASM_MESON_TAC[PRIME_1]);;

let RAT_PINT_INT = prove
 (`!p n. ~(p = 1) ==> rat_pint p (real_of_int n)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rat_pint] THEN
  MAP_EVERY EXISTS_TAC [`n:int`; `&1:int`] THEN
  ASM_REWRITE_TAC[INT_DIVIDES_ONE; INT_OF_NUM_EQ; int_of_num_th] THEN
  REWRITE_TAC[REAL_DIV_1] THEN INT_ARITH_TAC);;

let RAT_PINT_NUM = prove
 (`!p n. ~(p = 1) ==> rat_pint p (&n)`,
  MESON_TAC[RAT_PINT_INT; int_of_num_th]);;

let RAT_PINT_NEG = prove
 (`!p x. rat_pint p x ==> rat_pint p (--x)`,
  REWRITE_TAC[rat_pint] THEN REPEAT STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`--m:int`; `n:int`] THEN
  ASM_REWRITE_TAC[int_neg_th; real_div; REAL_MUL_LNEG]);;

let RAT_PINT_ADD = prove
 (`!p x y. prime p /\ rat_pint p x /\ rat_pint p y ==> rat_pint p (x + y)`,
  REWRITE_TAC[rat_pint] THEN REPEAT STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`m * n' + m' * n:int`; `n * n':int`] THEN
  ASM_SIMP_TAC[PRIME_INT_DIVPROD_EQ] THEN
  SUBGOAL_THEN `~(real_of_int n = &0) /\ ~(real_of_int n' = &0)` MP_TAC THENL
   [ASM_MESON_TAC[INT_DIVIDES_0; int_of_num_th; int_eq]; ALL_TAC] THEN
  REWRITE_TAC[int_add_th; int_mul_th] THEN CONV_TAC REAL_FIELD);;

let RAT_PINT_SUB = prove
 (`!p x y. prime p /\ rat_pint p x /\ rat_pint p y ==> rat_pint p (x - y)`,
  SIMP_TAC[real_sub; RAT_PINT_ADD; RAT_PINT_NEG]);;

let RAT_PINT_MUL = prove
 (`!p x y. prime p /\ rat_pint p x /\ rat_pint p y ==> rat_pint p (x * y)`,
  REWRITE_TAC[rat_pint] THEN REPEAT STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`m * m':int`; `n * n':int`] THEN
  ASM_SIMP_TAC[PRIME_INT_DIVPROD_EQ] THEN
  REWRITE_TAC[int_mul_th; real_div; REAL_INV_MUL] THEN REAL_ARITH_TAC);;

let RAT_PINT_POW = prove
 (`!p x n. prime p /\ rat_pint p x ==> rat_pint p (x pow n)`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  ASM_SIMP_TAC[real_pow; RAT_PINT_MUL; RAT_PINT_NUM; PRIME_1] THEN
  MESON_TAC[RAT_PINT_NUM; PRIME_1]);;

let RAT_PINT_PMUL = prove
 (`!p x y j k.
        prime p /\ rat_pint p (x / &p pow j) /\ rat_pint p (y / &p pow k)
        ==> rat_pint p ((x * y) / &p pow (j + k))`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP RAT_PINT_MUL o
    CONJ (ASSUME `prime p`) o CONJ (ASSUME `rat_pint p (x / &p pow j)`)) THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  REWRITE_TAC[REAL_POW_ADD; real_div; REAL_INV_MUL] THEN REAL_ARITH_TAC);;

let RAT_PINT_PMONO = prove
 (`!p x j k. prime p /\ j <= k /\ rat_pint p (x / &p pow k)
             ==> rat_pint p (x / &p pow j)`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(CHOOSE_THEN SUBST_ALL_TAC o
    GEN_REWRITE_RULE I [LE_EXISTS]) THEN
  SUBGOAL_THEN `~(p = 1)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_1]; ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `x / &p pow (j + d)`; `&p pow d`]
    RAT_PINT_MUL) THEN
  ASM_SIMP_TAC[RAT_PINT_POW; RAT_PINT_NUM] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  SUBGOAL_THEN `~(&p:real = &0)` MP_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_EQ] THEN ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  REWRITE_TAC[REAL_POW_ADD] THEN CONV_TAC REAL_FIELD);;

let RAT_PINT_UNIT_1 = prove
 (`!p x. prime p /\ rat_pint p (x / &p)
         ==> ~(&1 + x = &0) /\ rat_pint p (inv(&1 + x))`,
  REWRITE_TAC[rat_pint] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `m:int` (X_CHOOSE_THEN `n:int` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `~(&p:real = &0) /\ ~(real_of_int n = &0)` STRIP_ASSUME_TAC
  THENL
   [REWRITE_TAC[REAL_OF_NUM_EQ] THEN
    ASM_MESON_TAC[PRIME_0; INT_DIVIDES_0; int_of_num_th; int_eq];
    ALL_TAC] THEN
  SUBGOAL_THEN `x = real_of_int(&p * m) / real_of_int n` SUBST1_TAC THENL
   [REWRITE_TAC[int_mul_th; int_of_num_th] THEN
    UNDISCH_TAC `x / &p = real_of_int m / real_of_int n` THEN
    UNDISCH_TAC `~(&p:real = &0)` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN `~((&p:int) divides (n + &p * m))` ASSUME_TAC THENL
   [UNDISCH_TAC `~((&p:int) divides n)` THEN
    REWRITE_TAC[CONTRAPOS_THM] THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(real_of_int(n + &p * m) = &0)` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM int_of_num_th; GSYM int_eq] THEN
    ASM_MESON_TAC[INT_DIVIDES_0];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [UNDISCH_TAC `~(real_of_int(n + &p * m) = &0)` THEN
    UNDISCH_TAC `~(real_of_int n = &0)` THEN
    REWRITE_TAC[int_add_th; int_mul_th; int_of_num_th] THEN
    CONV_TAC REAL_FIELD;
    MAP_EVERY EXISTS_TAC [`n:int`; `n + &p * m:int`] THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `~(real_of_int(n + &p * m) = &0)` THEN
    UNDISCH_TAC `~(real_of_int n = &0)` THEN
    REWRITE_TAC[int_add_th; int_mul_th; int_of_num_th] THEN
    CONV_TAC REAL_FIELD]);;

let RAT_PINT_INV = prove
 (`!p x. prime p /\ rat_pint p x /\ ~rat_pint p (x / &p)
         ==> ~(x = &0) /\ rat_pint p (inv x)`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REWRITE_TAC[rat_pint] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `m:int` (X_CHOOSE_THEN `n:int` STRIP_ASSUME_TAC))
   MP_TAC) THEN
  ASM_REWRITE_TAC[NOT_EXISTS_THM] THEN DISCH_TAC THEN
  SUBGOAL_THEN `~((&p:int) divides m)` ASSUME_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `k:int` SUBST_ALL_TAC o
      REWRITE_RULE[int_divides]) THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`k:int`; `n:int`]) THEN
    ASM_REWRITE_TAC[int_mul_th; int_of_num_th] THEN
    SUBGOAL_THEN `~(&p:real = &0)` MP_TAC THENL
     [REWRITE_TAC[REAL_OF_NUM_EQ] THEN ASM_MESON_TAC[PRIME_0];
      CONV_TAC REAL_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(real_of_int m = &0) /\ ~(real_of_int n = &0)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM int_of_num_th; GSYM int_eq] THEN
    ASM_MESON_TAC[INT_DIVIDES_0];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[real_div; REAL_ENTIRE; REAL_INV_EQ_0]; ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`n:int`; `m:int`] THEN
  ASM_REWRITE_TAC[REAL_INV_DIV]);;

let RAT_PINT_NONINT = prove
 (`!p x. prime p /\ rational x /\ ~rat_pint p x
         ==> rat_pint p (inv x / &p)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 MP_TAC MP_TAC)) THEN
  REWRITE_TAC[IMP_IMP] THEN ONCE_REWRITE_TAC[CONJ_SYM] THEN
  REWRITE_TAC[GSYM IMP_IMP] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:int` (X_CHOOSE_THEN `n:int`
    STRIP_ASSUME_TAC) o MATCH_MP RAT_HEIGHT_LOWEST_TERMS) THEN
  ASM_SIMP_TAC[RAT_PINT_LOWEST; INT_ARITH `&0:int < n ==> ~(n = &0)`] THEN
  REWRITE_TAC[int_divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:int` SUBST_ALL_TAC) THEN
  SUBGOAL_THEN `~((&p:int) divides m)` ASSUME_TAC THENL
   [DISCH_TAC THEN SUBGOAL_THEN `(&p:int) divides &1` MP_TAC THENL
     [UNDISCH_TAC `coprime(m:int,&p * k)` THEN
      UNDISCH_TAC `(&p:int) divides m` THEN CONV_TAC INTEGER_RULE;
      REWRITE_TAC[INT_DIVIDES_ONE; INT_OF_NUM_EQ;
                  INT_ARITH `~(&p:int = -- &1)`] THEN
      ASM_MESON_TAC[PRIME_1]];
    ALL_TAC] THEN
  REWRITE_TAC[rat_pint] THEN MAP_EVERY EXISTS_TAC [`k:int`; `m:int`] THEN
  ASM_REWRITE_TAC[int_mul_th; int_of_num_th] THEN
  SUBGOAL_THEN `~(&p:real = &0) /\ ~(real_of_int m = &0) /\
                ~(real_of_int k = &0)` MP_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_EQ; GSYM int_of_num_th; GSYM int_eq] THEN
    REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[PRIME_0];
      ASM_MESON_TAC[INT_DIVIDES_0];
      DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `&0 < &p * &0:int` THEN INT_ARITH_TAC];
    CONV_TAC REAL_FIELD]);;

let RAT_PINT_BOUND = prove
 (`!p x. prime p /\ rational x /\ ~(x = &0)
         ==> ?k. ~rat_pint p (x / &p pow k)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 MP_TAC MP_TAC)) THEN
  DISCH_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `m:int` (X_CHOOSE_THEN `n:int`
    STRIP_ASSUME_TAC) o MATCH_MP RAT_HEIGHT_LOWEST_TERMS) THEN
  SUBGOAL_THEN `~(m:int = &0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `~(x = &0)` THEN ASM_REWRITE_TAC[int_of_num_th] THEN
    REWRITE_TAC[real_div; REAL_MUL_LZERO];
    ALL_TAC] THEN
  EXISTS_TAC `num_of_int(abs m)` THEN
  ABBREV_TAC `k = num_of_int(abs m)` THEN
  SUBGOAL_THEN `abs m = &k:int` ASSUME_TAC THENL
   [EXPAND_TAC "k" THEN SIMP_TAC[INT_OF_NUM_OF_INT; INT_ABS_POS];
    ALL_TAC] THEN
  REWRITE_TAC[rat_pint; NOT_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`m':int`; `n':int`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(&p:real = &0) /\ ~(real_of_int n = &0) /\
                ~(real_of_int n' = &0)` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_EQ; GSYM int_of_num_th; GSYM int_eq] THEN
    REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[PRIME_0]; ASM_INT_ARITH_TAC;
      ASM_MESON_TAC[INT_DIVIDES_0]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(m:int) * n' = m' * n * &p pow k` ASSUME_TAC THENL
   [UNDISCH_TAC `x / &p pow k = real_of_int m' / real_of_int n'` THEN
    ASM_REWRITE_TAC[int_eq; int_mul_th; int_pow_th; int_of_num_th] THEN
    UNDISCH_TAC `~(&p:real = &0)` THEN
    UNDISCH_TAC `~(real_of_int n = &0)` THEN
    UNDISCH_TAC `~(real_of_int n' = &0)` THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN `(&p:int) pow k divides m` MP_TAC THENL
   [SUBGOAL_THEN `coprime((&p:int) pow k,n')` MP_TAC THENL
     [REWRITE_TAC[INT_COPRIME_LPOW] THEN DISJ1_TAC THEN
      ASM_SIMP_TAC[INT_PRIME_COPRIME_EQ; INT_PRIME];
      UNDISCH_TAC `(m:int) * n' = m' * n * &p pow k` THEN
      CONV_TAC INTEGER_RULE];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP INT_DIVIDES_LE) THEN
  ASM_REWRITE_TAC[INT_ABS_POW; INT_ABS_NUM; INT_OF_NUM_POW; INT_OF_NUM_LE] THEN
  REWRITE_TAC[NOT_LE] THEN MATCH_MP_TAC LTE_TRANS THEN
  EXISTS_TAC `2 EXP k` THEN REWRITE_TAC[LT_POW2_REFL] THEN
  MATCH_MP_TAC EXP_MONO_LE_IMP THEN ASM_MESON_TAC[PRIME_GE_2]);;

let RAT_PINT_INTEGER = prove
 (`!x. rational x /\ (!p. prime p ==> rat_pint p x) ==> integer x`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `m:int` (X_CHOOSE_THEN `n:int`
    STRIP_ASSUME_TAC) o MATCH_MP RAT_HEIGHT_LOWEST_TERMS) THEN
  ASM_CASES_TAC `n:int = &1` THENL
   [ASM_REWRITE_TAC[int_of_num_th; REAL_DIV_1; INTEGER_REAL_OF_INT];
    ALL_TAC] THEN
  MP_TAC(SPEC `num_of_int n` PRIME_FACTOR) THEN ANTS_TAC THENL
   [REWRITE_TAC[GSYM INT_OF_NUM_EQ] THEN
    ASM_SIMP_TAC[INT_OF_NUM_OF_INT; INT_LT_IMP_LE];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:num` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `p:num`) THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[RAT_PINT_LOWEST; INT_ARITH `&0:int < n ==> ~(n = &0)`] THEN
  UNDISCH_TAC `p divides num_of_int n` THEN
  ASM_SIMP_TAC[num_divides; INT_OF_NUM_OF_INT; INT_LT_IMP_LE]);;

let RAT_PINT_LOWEST_P = prove
 (`!p m n. prime p /\ coprime(m,n) /\ ~(n = &0)
           ==> (rat_pint p (real_of_int m / real_of_int n / &p) <=>
                ~(&p divides n) /\ &p divides m)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(&p:real = &0) /\ ~(real_of_int n = &0)` STRIP_ASSUME_TAC
  THENL
   [REWRITE_TAC[REAL_OF_NUM_EQ; GSYM int_of_num_th; GSYM int_eq] THEN
    ASM_MESON_TAC[PRIME_0];
    ALL_TAC] THEN
  EQ_TAC THENL
   [DISCH_TAC THEN CONJ_TAC THENL
     [MP_TAC(SPECL [`p:num`; `m:int`; `n:int`] RAT_PINT_LOWEST) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      MP_TAC(SPECL [`p:num`; `real_of_int m / real_of_int n / &p`;
                    `&p:real`] RAT_PINT_MUL) THEN
      ASM_SIMP_TAC[RAT_PINT_NUM; PRIME_1; REAL_DIV_RMUL] THEN
      ASM_MESON_TAC[RAT_PINT_NUM; PRIME_1];
      UNDISCH_TAC `rat_pint p (real_of_int m / real_of_int n / &p)` THEN
      REWRITE_TAC[rat_pint; LEFT_IMP_EXISTS_THM] THEN
      MAP_EVERY X_GEN_TAC [`m':int`; `n':int`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `~(real_of_int n' = &0)` ASSUME_TAC THENL
       [REWRITE_TAC[GSYM int_of_num_th; GSYM int_eq] THEN
        ASM_MESON_TAC[INT_DIVIDES_0];
        ALL_TAC] THEN
      SUBGOAL_THEN `(m:int) * n' = &p * m' * n` ASSUME_TAC THENL
       [UNDISCH_TAC `real_of_int m / real_of_int n / &p =
                     real_of_int m' / real_of_int n'` THEN
        REWRITE_TAC[int_eq; int_mul_th; int_of_num_th] THEN
        UNDISCH_TAC `~(&p:real = &0)` THEN
        UNDISCH_TAC `~(real_of_int n = &0)` THEN
        UNDISCH_TAC `~(real_of_int n' = &0)` THEN CONV_TAC REAL_FIELD;
        ALL_TAC] THEN
      MP_TAC(SPECL [`p:num`; `m:int`; `n':int`] PRIME_INT_DIVPROD_EQ) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      REWRITE_TAC[int_divides] THEN EXISTS_TAC `m' * n:int` THEN
      ASM_REWRITE_TAC[INT_MUL_ASSOC]];
    REWRITE_TAC[int_divides] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `k:int` SUBST_ALL_TAC)) THEN
    REWRITE_TAC[rat_pint] THEN MAP_EVERY EXISTS_TAC [`k:int`; `n:int`] THEN
    ASM_REWRITE_TAC[int_divides; int_mul_th; int_of_num_th] THEN
    UNDISCH_TAC `~(&p:real = &0)` THEN
    UNDISCH_TAC `~(real_of_int n = &0)` THEN CONV_TAC REAL_FIELD]);;

let PRIME_INT_DIVIDES_POW_EQ = prove
 (`!p x k. prime p /\ ~(k = 0)
           ==> ((&p:int) divides x pow k <=> &p divides x)`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [ASM_MESON_TAC[INT_PRIME_DIVPOW; INT_PRIME];
    FIRST_X_ASSUM(SUBST1_TAC o MATCH_MP
     (ARITH_RULE `~(k = 0) ==> k = SUC(k - 1)`)) THEN
    REWRITE_TAC[INT_POW] THEN CONV_TAC INTEGER_RULE]);;

let RAT_PINT_POW_REV = prove
 (`!p x k. prime p /\ rational x /\ ~(k = 0)
           ==> (rat_pint p (x pow k) <=> rat_pint p x) /\
               (rat_pint p (x pow k / &p) <=> rat_pint p (x / &p))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `m:int` (X_CHOOSE_THEN `n:int`
    STRIP_ASSUME_TAC) o MATCH_MP RAT_HEIGHT_LOWEST_TERMS) THEN
  ASM_REWRITE_TAC[REAL_POW_DIV; GSYM int_pow_th] THEN
  SUBGOAL_THEN `~(n:int = &0) /\ ~(n pow k = &0) /\ coprime(m pow k,n pow k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[INT_POW_EQ_0; INT_COPRIME_POW_IMP] THEN ASM_INT_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[RAT_PINT_LOWEST; RAT_PINT_LOWEST_P] THEN
  ASM_SIMP_TAC[PRIME_INT_DIVIDES_POW_EQ]);;

let INTEGER_AS_REAL_OF_INT = prove
 (`!x. integer x <=> ?n. x = real_of_int n`,
  MESON_TAC[int_tybij]);;

let RAT_PINT_INTEGER_IMP = prove
 (`!p x. ~(p = 1) /\ integer x ==> rat_pint p x`,
  MESON_TAC[INTEGER_AS_REAL_OF_INT; RAT_PINT_INT]);;

let RAT_PINT_INV_NUM = prove
 (`!p m. prime p /\ ~(p divides m) ==> rat_pint p (inv(&m))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 1)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_1]; ALL_TAC] THEN
  MP_TAC(SPECL [`p:num`; `&m:real`] RAT_PINT_INV) THEN
  ASM_SIMP_TAC[RAT_PINT_NUM] THEN
  DISCH_THEN(fun th -> MATCH_MP_TAC(MESON[th]
    `~rat_pint p (&m / &p) ==> rat_pint p (inv(&m))`)) THEN
  MP_TAC(SPECL [`p:num`; `&m:int`; `&1:int`] RAT_PINT_LOWEST_P) THEN
  ASM_REWRITE_TAC[INT_COPRIME_1; INT_OF_NUM_EQ; ARITH_EQ] THEN
  REWRITE_TAC[int_of_num_th; REAL_DIV_1] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_REWRITE_TAC[GSYM num_divides; DIVIDES_ONE]);;

(* ------------------------------------------------------------------------- *)
(* The ideals p^k R_p: rat_pmult p k x means x / p^k is in R_p.             *)
(* RAT_PMULT_RULE and RAT_PMULT_TAC decide membership of polynomials.       *)
(* and RAT_PMULT_TAC decide membership of polynomial expressions.            *)
(* ------------------------------------------------------------------------- *)

let rat_pmult = new_definition
 `rat_pmult p k x <=> rat_pint p (x / &p pow k)`;;

let RAT_PMULT_0 = prove
 (`!p x. rat_pmult p 0 x <=> rat_pint p x`,
  REWRITE_TAC[rat_pmult; real_pow; REAL_DIV_1]);;

let RAT_PMULT_ADD = prove
 (`!p k x y. prime p /\ rat_pmult p k x /\ rat_pmult p k y
             ==> rat_pmult p k (x + y)`,
  REWRITE_TAC[rat_pmult; real_div; REAL_ADD_RDISTRIB] THEN
  REWRITE_TAC[GSYM real_div] THEN MESON_TAC[RAT_PINT_ADD]);;

let RAT_PMULT_NEG = prove
 (`!p k x. rat_pmult p k x ==> rat_pmult p k (--x)`,
  REWRITE_TAC[rat_pmult; real_div; REAL_MUL_LNEG] THEN
  REWRITE_TAC[GSYM real_div] THEN MESON_TAC[RAT_PINT_NEG]);;

let RAT_PMULT_SUB = prove
 (`!p k x y. prime p /\ rat_pmult p k x /\ rat_pmult p k y
             ==> rat_pmult p k (x - y)`,
  SIMP_TAC[real_sub; RAT_PMULT_ADD; RAT_PMULT_NEG]);;

let RAT_PMULT_MUL = prove
 (`!p j k x y. prime p /\ rat_pmult p j x /\ rat_pmult p k y
               ==> rat_pmult p (j + k) (x * y)`,
  REWRITE_TAC[rat_pmult] THEN MESON_TAC[RAT_PINT_PMUL]);;

let RAT_PMULT_MONO = prove
 (`!p j k x. prime p /\ j <= k /\ rat_pmult p k x ==> rat_pmult p j x`,
  REWRITE_TAC[rat_pmult] THEN MESON_TAC[RAT_PINT_PMONO]);;

let RAT_PMULT_POW = prove
 (`!p k x n. prime p /\ rat_pmult p k x ==> rat_pmult p (n * k) (x pow n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN SPEC_TAC(`n:num`,`n:num`) THEN
  INDUCT_TAC THEN REWRITE_TAC[real_pow; MULT_CLAUSES; RAT_PMULT_0] THENL
   [ASM_MESON_TAC[RAT_PINT_NUM; PRIME_1];
    ONCE_REWRITE_TAC[ADD_SYM] THEN MATCH_MP_TAC RAT_PMULT_MUL THEN
    ASM_REWRITE_TAC[]]);;

let RAT_PMULT_NUM = prove
 (`!p n. prime p ==> rat_pmult p 0 (&n)`,
  MESON_TAC[RAT_PMULT_0; RAT_PINT_NUM; PRIME_1]);;

let RAT_PMULT_UNIT = prove
 (`!p x. prime p /\ rat_pmult p 1 x
         ==> ~(&1 + x = &0) /\ rat_pint p (inv(&1 + x))`,
  REWRITE_TAC[rat_pmult; REAL_POW_1; RAT_PINT_UNIT_1]);;

(* ------------------------------------------------------------------------- *)
(* RAT_PMULT_RULE nu pth ths tm proves |- rat_pmult p (c * nu) tm for a      *)
(* polynomial expression tm, given pth = |- prime p and facts ths of the     *)
(* form |- rat_pmult p k v (with k = nu, c * nu or 0) or |- rat_pint p v for *)
(* the atoms; the coefficient c is the best the facts give. RAT_PMULT_TAC    *)
(* proves a goal rat_pmult p k tm from that by lowering the level.           *)
(* ------------------------------------------------------------------------- *)

let RAT_PMULT_RULE =
  let pmult_0 = SYM(SPEC_ALL RAT_PMULT_0) in
  let lev th = rand(rator(concl th)) in
  fun nu pth ths ->
    let p = rand(concl pth) in
    let symb = is_var nu in
    let coeff t = dest_small_numeral(if symb then lhand t else t) in
    let mk_lvl c = if symb then mk_binop `( * ):num->num->num`
                                  (mk_small_numeral c) nu
                   else mk_small_numeral c in
    let canon th =
      if not symb then CONV_RULE(RATOR_CONV(RAND_CONV NUM_REDUCE_CONV)) th
      else
      let k = lev th in
      let c = if k = nu then 1
              else if is_numeral k && dest_small_numeral k = 0 then 0
              else if is_binop `( * ):num->num->num` k && rand k = nu
              then dest_small_numeral(lhand k)
              else failwith "RAT_PMULT_RULE: bad level" in
      let k' = mk_lvl c in
      let eq = ARITH_RULE(mk_eq(k,k')) in
      CONV_RULE(RATOR_CONV(RAND_CONV(K eq))) th in
    let ths' = map (fun th ->
      if can (term_match [] `rat_pint p (x:real)`) (concl th)
      then EQ_MP (INST [p,`p:num`; rand(concl th),`x:real`] pmult_0) th
      else th) ths in
    let ths'' = map canon ths' in
    let reduce = CONV_RULE(RATOR_CONV(RAND_CONV
      (REWRITE_CONV[GSYM RIGHT_ADD_DISTRIB; MULT_ASSOC] THENC
       NUM_REDUCE_CONV))) in
    let lower th c =
      let c0 = coeff(lev th) in
      if c0 = c then th else
      let k = mk_lvl c in
      let le = EQT_ELIM((REWRITE_CONV[LE_MULT_RCANCEL] THENC
                         NUM_REDUCE_CONV)
                        (mk_binop `(<=):num->num->bool` k (lev th))) in
      MP (ISPECL [p; k; lev th; rand(concl th)] RAT_PMULT_MONO)
         (end_itlist CONJ [pth; le; th]) in
    let rec rule tm =
      try find (fun th -> rand(concl th) = tm) ths'' with Failure _ ->
      match tm with
        Comb(Const("real_of_num",_),n) when is_numeral n ->
          canon(MP (ISPECL [p; n] RAT_PMULT_NUM) pth)
      | Comb(Comb(Const("real_add",_),x),y) -> binop RAT_PMULT_ADD x y
      | Comb(Comb(Const("real_sub",_),x),y) -> binop RAT_PMULT_SUB x y
      | Comb(Const("real_neg",_),x) ->
          MATCH_MP RAT_PMULT_NEG (rule x)
      | Comb(Comb(Const("real_mul",_),x),y) ->
          let thx = rule x and thy = rule y in
          reduce(MP (ISPECL [p; lev thx; lev thy; x; y] RAT_PMULT_MUL)
                    (end_itlist CONJ [pth; thx; thy]))
      | Comb(Comb(Const("real_pow",_),x),n) when is_numeral n ->
          let thx = rule x in
          reduce(MP (ISPECL [p; lev thx; x; n] RAT_PMULT_POW)
                    (CONJ pth thx))
      | _ -> failwith ("RAT_PMULT_RULE: no fact for "^string_of_term tm)
    and binop pth2 x y =
      let thx = rule x and thy = rule y in
      let c = min (coeff(lev thx)) (coeff(lev thy)) in
      let thx' = lower thx c and thy' = lower thy c in
      MP (ISPECL [p; lev thx'; x; y] pth2)
         (end_itlist CONJ [pth; thx'; thy']) in
    fun tm -> rule tm;;

let RAT_PMULT_TAC nu pth ths : tactic =
  fun (asl,w as gl) ->
    let k = rand(rator w) and tm = rand w in
    let th = RAT_PMULT_RULE nu pth ths tm in
    let k0 = rand(rator(concl th)) in
    (MATCH_MP_TAC RAT_PMULT_MONO THEN EXISTS_TAC k0 THEN
     REWRITE_TAC[pth; th] THEN
     REWRITE_TAC[LE_MULT_RCANCEL] THEN ARITH_TAC) gl;;

let RAT_PMULT_1 = prove
 (`!p x. rat_pmult p 1 x <=> rat_pint p (x / &p)`,
  REWRITE_TAC[rat_pmult; REAL_POW_1]);;

let RAT_PMULT_ZERO = prove
 (`!p k. ~(p = 1) ==> rat_pmult p k (&0)`,
  SIMP_TAC[rat_pmult; real_div; REAL_MUL_LZERO; RAT_PINT_NUM]);;

let RAT_PMULT_P_MUL = prove
 (`!p k x. prime p /\ rat_pmult p (k + 1) (&p * x) ==> rat_pmult p k x`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rat_pmult] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_comb o concl)) THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  SUBGOAL_THEN `~(&p:real = &0)` MP_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_EQ] THEN ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  REWRITE_TAC[REAL_POW_ADD; REAL_POW_1] THEN CONV_TAC REAL_FIELD);;

(* ------------------------------------------------------------------------- *)
(* The third intersection of the line y = l x + n with the curve, given the  *)
(* Vieta relations for the x-coordinates: in (t,s) coordinates this is the   *)
(* third root of the cubic in t obtained from s = al t + be.                 *)
(* ------------------------------------------------------------------------- *)

let EC_TS_THIRD_A = prove
 (`!a b c l n:real.
     ~(n = &0)
     ==> n pow 3 * (&1 + a * --(l / n) + b * --(l / n) pow 2 +
                    c * --(l / n) pow 3) =
         n pow 3 - a * l * n pow 2 + b * l pow 2 * n - c * l pow 3 /\
         n pow 3 * (inv n * (a + &2 * b * --(l / n) +
                             &3 * c * --(l / n) pow 2)) =
         a * n pow 2 - &2 * b * l * n + &3 * c * l pow 2`,
  CONV_TAC REAL_FIELD);;

let EC_TS_THIRD_B = prove
 (`!a b c l n x1 y1 x2 y2 x3 y3:real.
     y1 = l * x1 + n /\ y2 = l * x2 + n /\ y3 = --(l * x3 + n) /\
     x1 + x2 + x3 = l pow 2 - a /\
     x1 * x2 + x1 * x3 + x2 * x3 = b - &2 * l * n /\
     x1 * x2 * x3 = n pow 2 - c
     ==> n pow 3 - a * l * n pow 2 + b * l pow 2 * n - c * l pow 3 =
         --(y1 * y2 * y3) /\
         a * n pow 2 - &2 * b * l * n + &3 * c * l pow 2 =
         x1 * y2 * y3 + x2 * y1 * y3 - x3 * y1 * y2`,
  CONV_TAC REAL_RING);;

let EC_TS_THIRD_C = prove
 (`!A B n x1 y1 x2 y2 x3 y3:real.
     ~(n = &0) /\ ~(y1 = &0) /\ ~(y2 = &0) /\ ~(y3 = &0) /\
     n pow 3 * A = --(y1 * y2 * y3) /\
     n pow 3 * B = x1 * y2 * y3 + x2 * y1 * y3 - x3 * y1 * y2
     ==> A * (x3 / y3 - x1 / y1 - x2 / y2) = B`,
  CONV_TAC REAL_FIELD);;

let EC_TS_THIRD = prove
 (`!a b c l n x1 y1 x2 y2 x3 y3:real.
     ~(n = &0) /\ ~(y1 = &0) /\ ~(y2 = &0) /\
     y1 = l * x1 + n /\ y2 = l * x2 + n /\ y3 = --(l * x3 + n) /\
     x1 + x2 + x3 = l pow 2 - a /\
     x1 * x2 + x1 * x3 + x2 * x3 = b - &2 * l * n /\
     x1 * x2 * x3 = n pow 2 - c /\
     ~(&1 + a * --(l / n) + b * --(l / n) pow 2 + c * --(l / n) pow 3 = &0)
     ==> ~(y3 = &0) /\
         (&1 + a * --(l / n) + b * --(l / n) pow 2 + c * --(l / n) pow 3) *
         (x3 / y3 - x1 / y1 - x2 / y2) =
         inv n * (a + &2 * b * --(l / n) + &3 * c * --(l / n) pow 2) /\
         inv y3 = --(l / n) * (x3 / y3) - inv n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `n pow 3 * (&1 + a * --(l / n) + b * --(l / n) pow 2 +
               c * --(l / n) pow 3) = --(y1 * y2 * y3) /\
    n pow 3 * (inv n * (a + &2 * b * --(l / n) +
                        &3 * c * --(l / n) pow 2)) =
    x1 * y2 * y3 + x2 * y1 * y3 - x3 * y1 * y2`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`a:real`; `b:real`; `c:real`; `l:real`; `n:real`;
                  `x1:real`; `y1:real`; `x2:real`; `y2:real`; `x3:real`;
                  `y3:real`] EC_TS_THIRD_B) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(SPECL [`a:real`; `b:real`; `c:real`; `l:real`; `n:real`]
      EC_TS_THIRD_A) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REPEAT(DISCH_THEN(fun th -> REWRITE_TAC[th]));
    ALL_TAC] THEN
  SUBGOAL_THEN `~(y3 = &0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN UNDISCH_TAC
     `n pow 3 * (&1 + a * --(l / n) + b * --(l / n) pow 2 +
                 c * --(l / n) pow 3) = --(y1 * y2 * &0)` THEN
    REWRITE_TAC[REAL_MUL_RZERO; REAL_NEG_0; REAL_ENTIRE; REAL_POW_EQ_0] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN CONJ_TAC THENL
   [MATCH_MP_TAC EC_TS_THIRD_C THEN EXISTS_TAC `n:real` THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    MAP_EVERY UNDISCH_TAC
     [`y3 = --(l * x3 + n)`; `~(n = &0)`; `~(y3 = &0)`] THEN
    CONV_TAC REAL_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* The curve equation over Q in real form, the chord identity in (t,s)       *)
(* coordinates, and the sum P1 + P2 from the slope of the line.              *)
(* ------------------------------------------------------------------------- *)

let EC_TS_CURVE_REAL = prove
 (`!a b c x y.
        ec_curve(rational_field,&0,a,&0,b,c) (SOME(x,y)) <=>
        rational x /\ rational y /\
        y pow 2 = x pow 3 + a * x pow 2 + b * x + c`,
  REWRITE_TAC[ec_curve; RATIONAL_FIELD_CLAUSES; RATIONAL_FIELD_OPS;
              IN_ELIM_THM; REAL_MUL_LZERO; REAL_ADD_RID]);;

let EC_TS_CHORD_ALPHA = prove
 (`!a b c al be t1 t2 s1 s2:real.
     s1 = t1 pow 3 + a * t1 pow 2 * s1 + b * t1 * s1 pow 2 + c * s1 pow 3 /\
     s2 = t2 pow 3 + a * t2 pow 2 * s2 + b * t2 * s2 pow 2 + c * s2 pow 3 /\
     s1 = al * t1 + be /\ s2 = al * t2 + be /\ ~(t1 = t2)
     ==> al * (&1 - a * t1 pow 2 - b * t1 * (s1 + s2) -
               c * (s1 pow 2 + s1 * s2 + s2 pow 2)) =
         t1 pow 2 + t1 * t2 + t2 pow 2 + a * (t1 + t2) * s2 + b * s2 pow 2`,
  CONV_TAC REAL_RING);;

let EC_TS_ADD_CHORD = prove
 (`!a b c x1 y1 x2 y2 l.
     rational a /\ rational b /\ rational c /\
     ec_curve(rational_field,&0,a,&0,b,c) (SOME(x1,y1)) /\
     ec_curve(rational_field,&0,a,&0,b,c) (SOME(x2,y2)) /\
     ~(x1 = x2) /\ rational l /\ l * (x2 - x1) = y2 - y1
     ==> ec_add(rational_field,&0,a,&0,b,c) (SOME(x1,y1)) (SOME(x2,y2)) =
         SOME(l pow 2 - a - x1 - x2,
              --(l * (l pow 2 - a - x1 - x2) + (y1 - l * x1)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`rational_field`; `&0`; `a:real`; `&0`; `b:real`; `c:real`;
                 `x1:real`; `y1:real`; `x2:real`; `y2:real`; `l:real`]
   EC_ADD_BY_SLOPE) THEN
  ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD; IN_RATIONAL_FIELD; RATIONAL_CLOSED;
                  RATIONAL_FIELD_CLAUSES; RATIONAL_FIELD_OPS; IN_ELIM_THM] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[option_INJ; PAIR_EQ] THEN
  CONV_TAC REAL_RING);;

let EC_TS_ADD_TANGENT = prove
 (`!a b c x1 y1 l.
     rational a /\ rational b /\ rational c /\
     ec_curve(rational_field,&0,a,&0,b,c) (SOME(x1,y1)) /\ ~(y1 = &0) /\
     rational l /\ l * (&2 * y1) = &3 * x1 pow 2 + &2 * a * x1 + b
     ==> ec_add(rational_field,&0,a,&0,b,c) (SOME(x1,y1)) (SOME(x1,y1)) =
         SOME(l pow 2 - a - x1 - x1,
              --(l * (l pow 2 - a - x1 - x1) + (y1 - l * x1)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`rational_field`; `&0`; `a:real`; `&0`; `b:real`; `c:real`;
                 `x1:real`; `y1:real`; `x1:real`; `y1:real`; `l:real`]
   EC_ADD_BY_SLOPE) THEN
  ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD; IN_RATIONAL_FIELD; RATIONAL_CLOSED;
                  RATIONAL_FIELD_CLAUSES; RATIONAL_FIELD_OPS; IN_ELIM_THM;
                  REAL_MUL_LZERO; REAL_ADD_RID; REAL_SUB_RZERO] THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[option_INJ; PAIR_EQ] THEN CONV_TAC REAL_RING);;

(* ------------------------------------------------------------------------- *)
(* The main results.                                                         *)
(* ------------------------------------------------------------------------- *)

let EC_TS_CURVE = prove
 (`!a b c x y.
   rational a /\ rational b /\ rational c /\
   ec_curve(rational_field,&0,a,&0,b,c) (SOME(x,y)) /\ ~(y = &0)
   ==> inv y = (x / y) pow 3 + a * (x / y) pow 2 * inv y +
               b * (x / y) * inv y pow 2 + c * inv y pow 3`,
  REWRITE_TAC[EC_TS_CURVE_REAL] THEN REPEAT STRIP_TAC THEN
  MAP_EVERY UNDISCH_TAC
   [`y pow 2 = x pow 3 + a * x pow 2 + b * x + c`; `~(y = &0)`] THEN
  CONV_TAC REAL_FIELD);;

let EC_TS_SAME_T = prove
 (`!a b c x1 y1 x2 y2.
   rational a /\ rational b /\ rational c /\
   ec_curve(rational_field,&0,a,&0,b,c) (SOME(x1,y1)) /\
   ec_curve(rational_field,&0,a,&0,b,c) (SOME(x2,y2)) /\
   ~(y1 = &0) /\ ~(y2 = &0) /\ x1 / y1 = x2 / y2
   ==> (inv y1 - inv y2) *
       (&1 - a * (x1 / y1) pow 2 - b * (x1 / y1) * (inv y1 + inv y2) -
        c * (inv y1 pow 2 + inv y1 * inv y2 + inv y2 pow 2)) = &0`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`a:real`; `b:real`; `c:real`; `x2:real`; `y2:real`]
    EC_TS_CURVE) THEN
  MP_TAC(SPECL [`a:real`; `b:real`; `c:real`; `x1:real`; `y1:real`]
    EC_TS_CURVE) THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`x2 / y2`,`t:real`) THEN SPEC_TAC(`inv y1`,`s1:real`) THEN
  SPEC_TAC(`inv y2`,`s2:real`) THEN CONV_TAC REAL_RING);;

let EC_TS_CHORD = prove
 (`!a b c x1 y1 x2 y2 l.
   rational a /\ rational b /\ rational c /\
   ec_curve(rational_field,&0,a,&0,b,c) (SOME(x1,y1)) /\
   ec_curve(rational_field,&0,a,&0,b,c) (SOME(x2,y2)) /\
   ~(y1 = &0) /\ ~(y2 = &0) /\ ~(x1 = x2) /\ rational l /\
   l * (x2 - x1) = y2 - y1
   ==> (y1 - l * x1 = &0 ==> x1 / y1 = x2 / y2) /\
       (~(y1 - l * x1 = &0)
        ==> let al = --(l / (y1 - l * x1)) and be = inv(y1 - l * x1)
            and t1 = x1 / y1 and t2 = x2 / y2
            and s1 = inv y1 and s2 = inv y2 in
            s1 = al * t1 + be /\ s2 = al * t2 + be /\
            al * (&1 - a * t1 pow 2 - b * t1 * (s1 + s2) -
                  c * (s1 pow 2 + s1 * s2 + s2 pow 2)) =
            t1 pow 2 + t1 * t2 + t2 pow 2 + a * (t1 + t2) * s2 +
            b * s2 pow 2 /\
            (~(&1 + a * al + b * al pow 2 + c * al pow 3 = &0)
             ==> ?x3 y3.
                   ec_add(rational_field,&0,a,&0,b,c)
                         (SOME(x1,y1)) (SOME(x2,y2)) = SOME(x3,y3) /\
                   ~(y3 = &0) /\
                   (&1 + a * al + b * al pow 2 + c * al pow 3) *
                   (x3 / y3 - t1 - t2) =
                   be * (a + &2 * b * al + &3 * c * al pow 2) /\
                   inv y3 = al * (x3 / y3) - be))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`a:real`; `b:real`; `c:real`; `x1:real`; `y1:real`;
                `x2:real`; `y2:real`; `l:real`] EC_TS_ADD_CHORD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  MP_TAC(SPECL [`a:real`; `b:real`; `c:real`; `x2:real`; `y2:real`]
    EC_TS_CURVE) THEN
  MP_TAC(SPECL [`a:real`; `b:real`; `c:real`; `x1:real`; `y1:real`]
    EC_TS_CURVE) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `y1 pow 2 = x1 pow 3 + a * x1 pow 2 + b * x1 + c /\
    y2 pow 2 = x2 pow 3 + a * x2 pow 2 + b * x2 + c`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[EC_TS_CURVE_REAL]; ALL_TAC] THEN
  CONJ_TAC THENL
   [DISCH_TAC THEN MAP_EVERY UNDISCH_TAC
     [`~(y1 = &0)`; `~(y2 = &0)`; `y1 - l * x1 = &0`;
      `l * (x2 - x1) = y2 - y1`] THEN
    CONV_TAC REAL_FIELD;
    DISCH_TAC THEN ABBREV_TAC `n = y1 - l * x1`] THEN
  SUBGOAL_THEN `y1 = l * x1 + n /\ y2 = l * x2 + n` STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`l * (x2 - x1) = y2 - y1`; `y1 - l * x1 = n`] THEN
    CONV_TAC REAL_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(x1 / y1 = x2 / y2)` ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`y1 = l * x1 + n`; `y2 = l * x2 + n`; `~(n = &0)`; `~(x1:real = x2)`;
      `~(y1 = &0)`; `~(y2 = &0)`] THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN `inv y1 = --(l / n) * x1 / y1 + inv n /\
                inv y2 = --(l / n) * x2 / y2 + inv n` STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`y1 = l * x1 + n`; `y2 = l * x2 + n`; `~(n = &0)`;
      `~(y1 = &0)`; `~(y2 = &0)`] THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC EC_TS_CHORD_ALPHA THEN EXISTS_TAC `inv n` THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_TAC] THEN
  SUBGOAL_THEN
   `x1 * x2 + x1 * (l pow 2 - a - x1 - x2) + x2 * (l pow 2 - a - x1 - x2) =
    b - &2 * l * n`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `(x1 - x2) *
      ((x1 * x2 + x1 * (l pow 2 - a - x1 - x2) +
        x2 * (l pow 2 - a - x1 - x2)) - (b - &2 * l * n)) = &0`
    MP_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`y1 pow 2 = x1 pow 3 + a * x1 pow 2 + b * x1 + c`;
        `y2 pow 2 = x2 pow 3 + a * x2 pow 2 + b * x2 + c`;
        `y1 = l * x1 + n`; `y2 = l * x2 + n`] THEN
      CONV_TAC REAL_RING;
      REWRITE_TAC[REAL_ENTIRE; REAL_SUB_0; ASSUME `~(x1:real = x2)`]];
    ALL_TAC] THEN
  SUBGOAL_THEN `x1 * x2 * (l pow 2 - a - x1 - x2) = n pow 2 - c`
  ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`y1 pow 2 = x1 pow 3 + a * x1 pow 2 + b * x1 + c`;
      `y1 = l * x1 + n`;
      `x1 * x2 + x1 * (l pow 2 - a - x1 - x2) +
       x2 * (l pow 2 - a - x1 - x2) = b - &2 * l * n`] THEN
    CONV_TAC REAL_RING;
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`l pow 2 - a - x1 - x2`; `--(l * (l pow 2 - a - x1 - x2) + n)`] THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC EC_TS_THIRD THEN
  ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC);;

let EC_TS_TANGENT = prove
 (`!a b c x1 y1 l.
   rational a /\ rational b /\ rational c /\
   ec_curve(rational_field,&0,a,&0,b,c) (SOME(x1,y1)) /\ ~(y1 = &0) /\
   rational l /\ l * (&2 * y1) = &3 * x1 pow 2 + &2 * a * x1 + b
   ==> let t1 = x1 / y1 and s1 = inv y1 in
       (y1 - l * x1 = &0
        ==> &1 - a * t1 pow 2 - &2 * b * t1 * s1 - &3 * c * s1 pow 2 = &0) /\
       (~(y1 - l * x1 = &0)
        ==> let al = --(l / (y1 - l * x1)) and be = inv(y1 - l * x1) in
            s1 = al * t1 + be /\
            al * (&1 - a * t1 pow 2 - &2 * b * t1 * s1 - &3 * c * s1 pow 2) =
            &3 * t1 pow 2 + &2 * a * t1 * s1 + b * s1 pow 2 /\
            (~(&1 + a * al + b * al pow 2 + c * al pow 3 = &0)
             ==> ?x3 y3.
                   ec_add(rational_field,&0,a,&0,b,c)
                         (SOME(x1,y1)) (SOME(x1,y1)) = SOME(x3,y3) /\
                   ~(y3 = &0) /\
                   (&1 + a * al + b * al pow 2 + c * al pow 3) *
                   (x3 / y3 - &2 * t1) =
                   be * (a + &2 * b * al + &3 * c * al pow 2) /\
                   inv y3 = al * (x3 / y3) - be))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`a:real`; `b:real`; `c:real`; `x1:real`; `y1:real`;
                `l:real`] EC_TS_ADD_TANGENT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  SUBGOAL_THEN `y1 pow 2 = x1 pow 3 + a * x1 pow 2 + b * x1 + c`
  ASSUME_TAC THENL [ASM_MESON_TAC[EC_TS_CURVE_REAL]; ALL_TAC] THEN
  CONJ_TAC THENL
   [DISCH_TAC THEN MAP_EVERY UNDISCH_TAC
     [`~(y1 = &0)`; `y1 - l * x1 = &0`;
      `l * (&2 * y1) = &3 * x1 pow 2 + &2 * a * x1 + b`;
      `y1 pow 2 = x1 pow 3 + a * x1 pow 2 + b * x1 + c`] THEN
    CONV_TAC REAL_FIELD;
    DISCH_TAC THEN ABBREV_TAC `n = y1 - l * x1`] THEN
  SUBGOAL_THEN `y1 = l * x1 + n` ASSUME_TAC THENL
   [UNDISCH_TAC `y1 - l * x1 = n` THEN REAL_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`y1 = l * x1 + n`; `~(n = &0)`; `~(y1 = &0)`] THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`y1 = l * x1 + n`; `~(n = &0)`; `~(y1 = &0)`;
      `l * (&2 * y1) = &3 * x1 pow 2 + &2 * a * x1 + b`;
      `y1 pow 2 = x1 pow 3 + a * x1 pow 2 + b * x1 + c`] THEN
    CONV_TAC REAL_FIELD;
    DISCH_TAC] THEN
  SUBGOAL_THEN
   `x1 * x1 + x1 * (l pow 2 - a - x1 - x1) + x1 * (l pow 2 - a - x1 - x1) =
    b - &2 * l * n`
  ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`l * (&2 * y1) = &3 * x1 pow 2 + &2 * a * x1 + b`;
      `y1 = l * x1 + n`] THEN
    CONV_TAC REAL_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN `x1 * x1 * (l pow 2 - a - x1 - x1) = n pow 2 - c`
  ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`y1 pow 2 = x1 pow 3 + a * x1 pow 2 + b * x1 + c`;
      `y1 = l * x1 + n`;
      `x1 * x1 + x1 * (l pow 2 - a - x1 - x1) +
       x1 * (l pow 2 - a - x1 - x1) = b - &2 * l * n`] THEN
    CONV_TAC REAL_RING;
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`l pow 2 - a - x1 - x1`; `--(l * (l pow 2 - a - x1 - x1) + n)`] THEN
  REWRITE_TAC[REAL_ARITH `x - &2 * y = x - y - y`] THEN
  MATCH_MP_TAC EC_TS_THIRD THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The filtration C(p^nu): points with t = x / y in p^nu R and s = 1 / y in  *)
(* p^(3 nu) R, and the congruence for t on addition.                         *)
(* ------------------------------------------------------------------------- *)

let ec_tcoord = define
 `(ec_tcoord NONE = &0) /\
  (ec_tcoord (SOME(x:real,y:real)) = x / y)`;;

let ec_pfilt = define
 `(ec_pfilt p nu NONE <=> T) /\
  (ec_pfilt p nu (SOME(x:real,y:real)) <=>
        ~(y = &0) /\ rat_pint p (x / y / &p pow nu) /\
        rat_pint p (inv y / &p pow (3 * nu)))`;;

let EC_PFILT_NEG = prove
 (`!p nu a b c P.
        ec_pfilt p nu P
        ==> ec_pfilt p nu (ec_neg(rational_field,&0,a,&0,b,c) P) /\
            ec_tcoord(ec_neg(rational_field,&0,a,&0,b,c) P) =
            --(ec_tcoord P)`,
  GEN_TAC THEN GEN_TAC THEN REPLICATE_TAC 3 GEN_TAC THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_neg; ec_pfilt;
              ec_tcoord; RATIONAL_FIELD_CLAUSES] THEN
  REWRITE_TAC[REAL_MUL_LZERO; REAL_ADD_RID; REAL_NEG_EQ_0; REAL_NEG_0] THEN
  REWRITE_TAC[real_div; REAL_INV_NEG; REAL_MUL_RNEG; REAL_MUL_LNEG] THEN
  MESON_TAC[RAT_PINT_NEG]);;

let EC_PFILT_RATIONAL = prove
 (`!p a b c. rat_pint p a /\ rat_pint p b /\ rat_pint p c
             ==> rational a /\ rational b /\ rational c`,
  MESON_TAC[RAT_PINT_RATIONAL]);;

let EC_PFILT_S_FROM_T = prove
 (`!p k a b c x y.
        prime p /\ rat_pint p a /\ rat_pint p b /\ rat_pint p c /\
        ec_curve(rational_field,&0,a,&0,b,c) (SOME(x,y)) /\ ~(y = &0) /\
        rat_pmult p 1 (x / y) /\ rat_pmult p 1 (inv y) /\
        rat_pmult p k (x / y)
        ==> rat_pmult p (3 * k) (inv y)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`p:num`; `a:real`; `b:real`; `c:real`] EC_PFILT_RATIONAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`a:real`; `b:real`; `c:real`; `x:real`; `y:real`]
    EC_TS_CURVE) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `t = x / y` THEN ABBREV_TAC `s = inv y` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`p:num`; `--(a * t pow 2 + b * t * s + c * s pow 2)`]
    RAT_PMULT_UNIT) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(RAT_PMULT_RULE `1` (ASSUME `prime p`)
     [ASSUME `rat_pmult p 1 t`; ASSUME `rat_pmult p 1 s`;
      ASSUME `rat_pint p a`; ASSUME `rat_pint p b`; ASSUME `rat_pint p c`]
     `--(a * t pow 2 + b * t * s + c * s pow 2)`) THEN
    ASM_MESON_TAC[RAT_PMULT_MONO; ARITH_RULE `1 <= 2`];
    STRIP_TAC] THEN
  SUBGOAL_THEN
   `s = t pow 3 * inv(&1 + --(a * t pow 2 + b * t * s + c * s pow 2))`
  SUBST1_TAC THENL
   [UNDISCH_TAC `~(&1 + --(a * t pow 2 + b * t * s + c * s pow 2) = &0)` THEN
    UNDISCH_TAC `s = t pow 3 + a * t pow 2 * s + b * t * s pow 2 +
                     c * s pow 3` THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  ACCEPT_TAC(RAT_PMULT_RULE `k:num` (ASSUME `prime p`)
   [ASSUME `rat_pmult p k t`;
    ASSUME `rat_pint p
             (inv(&1 + --(a * t pow 2 + b * t * s + c * s pow 2)))`]
   `t pow 3 * inv(&1 + --(a * t pow 2 + b * t * s + c * s pow 2))`));;

let EC_PFILT_PMULT = prove
 (`!p nu x y. ec_pfilt p nu (SOME(x,y)) <=>
              ~(y = &0) /\ rat_pmult p nu (x / y) /\
              rat_pmult p (3 * nu) (inv y)`,
  REWRITE_TAC[ec_pfilt; rat_pmult]);;
let EC_PFILT_LEVEL = prove
 (`!p k a b c x y.
        prime p /\ rat_pint p a /\ rat_pint p b /\ rat_pint p c /\
        ec_curve(rational_field,&0,a,&0,b,c) (SOME(x,y)) /\
        ec_pfilt p 1 (SOME(x,y)) /\ rat_pmult p k (x / y)
        ==> ec_pfilt p k (SOME(x,y))`,
  REWRITE_TAC[EC_PFILT_PMULT] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EC_PFILT_S_FROM_T THEN
  MAP_EVERY EXISTS_TAC [`a:real`; `b:real`; `c:real`; `x:real`] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC RAT_PMULT_MONO THEN EXISTS_TAC `3 * 1` THEN
  ASM_REWRITE_TAC[] THEN ARITH_TAC);;

let EC_PFILT_DENOMINATOR = prove
 (`!p a b c x y.
        prime p /\ rat_pint p a /\ rat_pint p b /\ rat_pint p c /\
        ec_curve(rational_field,&0,a,&0,b,c) (SOME(x,y)) /\
        (~rat_pint p x \/ ~rat_pint p y)
        ==> ec_pfilt p 1 (SOME(x,y))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN REPEAT DISCH_TAC THEN
  MP_TAC(SPECL [`p:num`; `a:real`; `b:real`; `c:real`] EC_PFILT_RATIONAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [EC_TS_CURVE_REAL]) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `~rat_pint p x` ASSUME_TAC THENL
   [FIRST_X_ASSUM(DISJ_CASES_THEN MP_TAC) THEN REWRITE_TAC[] THEN
    REWRITE_TAC[CONTRAPOS_THM] THEN DISCH_TAC THEN
    MP_TAC(SPECL [`p:num`; `y:real`; `2`] RAT_PINT_POW_REV) THEN
    ASM_REWRITE_TAC[ARITH_EQ] THEN
    DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RAT_PINT_ADD THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[RAT_PINT_POW]; ALL_TAC] THEN
    MATCH_MP_TAC RAT_PINT_ADD THEN
    ASM_SIMP_TAC[RAT_PINT_MUL; RAT_PINT_POW] THEN
    MATCH_MP_TAC RAT_PINT_ADD THEN ASM_SIMP_TAC[RAT_PINT_MUL];
    ALL_TAC] THEN
  MP_TAC(SPECL [`p:num`; `x:real`] RAT_PINT_NONINT) THEN
  ASM_REWRITE_TAC[GSYM RAT_PMULT_1] THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(x = &0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN ASM_MESON_TAC[RAT_PINT_NUM; PRIME_1];
    ALL_TAC] THEN
  ABBREV_TAC `u = inv x` THEN
  MP_TAC(SPECL [`p:num`; `a * u + b * u pow 2 + c * u pow 3`]
    RAT_PMULT_UNIT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(RAT_PMULT_RULE `1` (ASSUME `prime p`)
     [ASSUME `rat_pmult p 1 u`; ASSUME `rat_pint p a`;
      ASSUME `rat_pint p b`; ASSUME `rat_pint p c`]
     `a * u + b * u pow 2 + c * u pow 3`) THEN
    REWRITE_TAC[];
    STRIP_TAC] THEN
  SUBGOAL_THEN `~(y = &0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `~(&1 + a * u + b * u pow 2 + c * u pow 3 = &0)` THEN
    REWRITE_TAC[] THEN EXPAND_TAC "u" THEN
    UNDISCH_TAC `&0 pow 2 = x pow 3 + a * x pow 2 + b * x + c` THEN
    UNDISCH_TAC `~(x = &0)` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  ABBREV_TAC `w = inv(&1 + a * u + b * u pow 2 + c * u pow 3)` THEN
  SUBGOAL_THEN `inv y pow 2 = u pow 3 * w /\ (x / y) pow 2 = u * w`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["w"; "u"] THEN
    UNDISCH_TAC `y pow 2 = x pow 3 + a * x pow 2 + b * x + c` THEN
    UNDISCH_TAC `~(x = &0)` THEN UNDISCH_TAC `~(y = &0)` THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN `rat_pmult p 1 (x / y) /\ rat_pmult p 1 (inv y)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[RAT_PMULT_1] THEN
    MAP_EVERY (fun t ->
      MP_TAC(SPECL [`p:num`; t; `2`] RAT_PINT_POW_REV) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[ARITH_EQ] THEN ASM_SMT_TAC[RATIONAL_CLOSED];
        DISCH_THEN(fun th -> REWRITE_TAC[GSYM th])])
     [`x / y`; `inv y`] THEN
    ASM_REWRITE_TAC[] THEN
    CONJ_TAC THEN MATCH_MP_TAC(MESON[RAT_PMULT_MONO; RAT_PMULT_1]
     `!k. prime p /\ 1 <= k /\ rat_pmult p k z ==> rat_pint p (z / &p)`) THEN
    REWRITE_TAC[RIGHT_EXISTS_AND_THM] THEN ASM_REWRITE_TAC[] THENL
     [EXISTS_TAC `1` THEN CONV_TAC NUM_REDUCE_CONV THEN
      ACCEPT_TAC(RAT_PMULT_RULE `1` (ASSUME `prime p`)
        [ASSUME `rat_pmult p 1 u`; ASSUME `rat_pint p w`] `u * w`);
      EXISTS_TAC `3` THEN CONV_TAC NUM_REDUCE_CONV THEN
      ACCEPT_TAC(RAT_PMULT_RULE `1` (ASSUME `prime p`)
        [ASSUME `rat_pmult p 1 u`; ASSUME `rat_pint p w`]
        `u pow 3 * w`)];
    ALL_TAC] THEN
  REWRITE_TAC[EC_PFILT_PMULT] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC EC_PFILT_S_FROM_T THEN
  MAP_EVERY EXISTS_TAC [`a:real`; `b:real`; `c:real`; `x:real`] THEN
  ASM_REWRITE_TAC[]);;

let EC_PFILT_UNIQUE = prove
 (`!p a b c x1 y1 x2 y2.
        prime p /\ rat_pint p a /\ rat_pint p b /\ rat_pint p c /\
        ec_curve(rational_field,&0,a,&0,b,c) (SOME(x1,y1)) /\
        ec_curve(rational_field,&0,a,&0,b,c) (SOME(x2,y2)) /\
        ec_pfilt p 1 (SOME(x1,y1)) /\ ec_pfilt p 1 (SOME(x2,y2)) /\
        x1 / y1 = x2 / y2
        ==> x1 = x2 /\ y1 = y2`,
  REWRITE_TAC[EC_PFILT_PMULT] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`p:num`; `a:real`; `b:real`; `c:real`] EC_PFILT_RATIONAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`a:real`; `b:real`; `c:real`; `x1:real`; `y1:real`;
                `x2:real`; `y2:real`] EC_TS_SAME_T) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `t = x2 / y2` THEN
  ABBREV_TAC `s1 = inv y1` THEN ABBREV_TAC `s2 = inv y2` THEN
  MP_TAC(SPECL [`p:num`;
    `--(a * t pow 2) - b * t * (s1 + s2) -
     c * (s1 pow 2 + s1 * s2 + s2 pow 2)`]
    RAT_PMULT_UNIT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RAT_PMULT_MONO THEN EXISTS_TAC `2` THEN
    ASM_REWRITE_TAC[ARITH] THEN
    MP_TAC(RAT_PMULT_RULE `1` (ASSUME `prime p`)
     [ASSUME `rat_pmult p 1 t`;
      MATCH_MP RAT_PMULT_MONO (CONJ (ASSUME `prime p`)
        (CONJ (ARITH_RULE `1 <= 3 * 1`) (ASSUME `rat_pmult p (3 * 1) s1`)));
      MATCH_MP RAT_PMULT_MONO (CONJ (ASSUME `prime p`)
        (CONJ (ARITH_RULE `1 <= 3 * 1`) (ASSUME `rat_pmult p (3 * 1) s2`)));
      ASSUME `rat_pint p a`; ASSUME `rat_pint p b`; ASSUME `rat_pint p c`]
     `--(a * t pow 2) - b * t * (s1 + s2) -
      c * (s1 pow 2 + s1 * s2 + s2 pow 2)`) THEN
    REWRITE_TAC[];
    STRIP_TAC] THEN
  REWRITE_TAC[REAL_ENTIRE; REAL_SUB_0] THEN
  MATCH_MP_TAC(TAUT `~q /\ (p ==> r) ==> p \/ q ==> r`) THEN CONJ_TAC THENL
   [UNDISCH_TAC `~(&1 + (--(a * t pow 2) - b * t * (s1 + s2) -
                   c * (s1 pow 2 + s1 * s2 + s2 pow 2)) = &0)` THEN
    REAL_ARITH_TAC;
    MAP_EVERY EXPAND_TAC ["s1"; "s2"] THEN REWRITE_TAC[REAL_EQ_INV2] THEN
    DISCH_THEN SUBST_ALL_TAC THEN REWRITE_TAC[] THEN
    UNDISCH_TAC `x1 / y2 = t` THEN UNDISCH_TAC `x2 / y2 = t` THEN
    UNDISCH_TAC `~(y2 = &0)` THEN CONV_TAC REAL_FIELD]);;

let EC_PFILT_CORE = prove
 (`!p nu a b c t1 t2 s1 al Q.
        prime p /\ 1 <= nu /\ rat_pint p a /\ rat_pint p b /\ rat_pint p c /\
        rat_pmult p nu t1 /\ rat_pmult p nu t2 /\ rat_pmult p (3 * nu) s1 /\
        rat_pmult p (2 * nu) al /\
        (~(&1 + a * al + b * al pow 2 + c * al pow 3 = &0)
         ==> ?x3 y3. Q = SOME(x3,y3) /\ ~(y3 = &0) /\
                     (&1 + a * al + b * al pow 2 + c * al pow 3) *
                     (x3 / y3 - t1 - t2) =
                     (s1 - al * t1) * (a + &2 * b * al + &3 * c * al pow 2) /\
                     inv y3 = al * (x3 / y3) - (s1 - al * t1))
        ==> ec_pfilt p nu Q /\ rat_pmult p (3 * nu) (ec_tcoord Q - t1 - t2)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN REPEAT DISCH_TAC THEN
  MP_TAC(SPECL [`p:num`; `a * al + b * al pow 2 + c * al pow 3`]
    RAT_PMULT_UNIT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RAT_PMULT_MONO THEN
    EXISTS_TAC `2 * nu` THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(RAT_PMULT_RULE `nu:num` (ASSUME `prime p`)
     [ASSUME `rat_pmult p (2 * nu) al`; ASSUME `rat_pint p a`;
      ASSUME `rat_pint p b`; ASSUME `rat_pint p c`]
     `a * al + b * al pow 2 + c * al pow 3`) THEN
    MESON_TAC[RAT_PMULT_MONO; ASSUME `prime p`; ARITH_RULE `2 * nu <= 2 * nu`];
    REWRITE_TAC[GSYM REAL_ADD_ASSOC] THEN STRIP_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `x3:real` (X_CHOOSE_THEN `y3:real`
    STRIP_ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[EC_PFILT_PMULT; ec_tcoord] THEN
  ABBREV_TAC `u = inv(&1 + a * al + b * al pow 2 + c * al pow 3)` THEN
  SUBGOAL_THEN
   `x3 / y3 - t1 - t2 =
    u * (s1 - al * t1) * (a + &2 * b * al + &3 * c * al pow 2)`
  ASSUME_TAC THENL
   [EXPAND_TAC "u" THEN
    UNDISCH_TAC `(&1 + a * al + b * al pow 2 + c * al pow 3) *
                 (x3 / y3 - t1 - t2) =
                 (s1 - al * t1) * (a + &2 * b * al + &3 * c * al pow 2)` THEN
    UNDISCH_TAC `~(&1 + a * al + b * al pow 2 + c * al pow 3 = &0)` THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN `rat_pmult p (3 * nu) (x3 / y3 - t1 - t2)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(RAT_PMULT_RULE `nu:num` (ASSUME `prime p`)
     [ASSUME `rat_pmult p (2 * nu) al`; ASSUME `rat_pint p a`;
      ASSUME `rat_pint p b`; ASSUME `rat_pint p c`; ASSUME `rat_pint p u`;
      ASSUME `rat_pmult p nu t1`; ASSUME `rat_pmult p (3 * nu) s1`]
     `u * (s1 - al * t1) * (a + &2 * b * al + &3 * c * al pow 2)`) THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `rat_pmult p nu (x3 / y3)` ASSUME_TAC THENL
   [SUBGOAL_THEN `x3 / y3 = (x3 / y3 - t1 - t2) + t1 + t2` SUBST1_TAC THENL
     [REAL_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(RAT_PMULT_RULE `nu:num` (ASSUME `prime p`)
     [ASSUME `rat_pmult p (3 * nu) (x3 / y3 - t1 - t2)`;
      ASSUME `rat_pmult p nu t1`; ASSUME `rat_pmult p nu t2`]
     `(x3 / y3 - t1 - t2) + t1 + t2`) THEN
    REWRITE_TAC[MULT_CLAUSES];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(RAT_PMULT_RULE `nu:num` (ASSUME `prime p`)
   [ASSUME `rat_pmult p (2 * nu) al`; ASSUME `rat_pmult p nu (x3 / y3)`;
    ASSUME `rat_pmult p nu t1`; ASSUME `rat_pmult p (3 * nu) s1`]
   `al * (x3 / y3) - (s1 - al * t1)`) THEN
  REWRITE_TAC[]);;

let EC_PFILT_MONO = prove
 (`!p nu P. prime p /\ 1 <= nu /\ ec_pfilt p nu P ==> ec_pfilt p 1 P`,
  GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; EC_PFILT_PMULT;
              CONJUNCT1 ec_pfilt] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
  MATCH_MP_TAC RAT_PMULT_MONO THENL
   [EXISTS_TAC `nu:num`; EXISTS_TAC `3 * nu`] THEN
  ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let EC_PFILT_ADD = prove
 (`!p nu a b c P1 P2.
        prime p /\ 1 <= nu /\ rat_pint p a /\ rat_pint p b /\ rat_pint p c /\
        ec_curve(rational_field,&0,a,&0,b,c) P1 /\
        ec_curve(rational_field,&0,a,&0,b,c) P2 /\
        ec_pfilt p nu P1 /\ ec_pfilt p nu P2
        ==> ec_pfilt p nu (ec_add(rational_field,&0,a,&0,b,c) P1 P2) /\
            rat_pmult p (3 * nu)
             (ec_tcoord(ec_add(rational_field,&0,a,&0,b,c) P1 P2) -
              ec_tcoord P1 - ec_tcoord P2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `P1:(real#real)option = NONE` THENL
   [ASM_REWRITE_TAC[ec_add; ec_tcoord; REAL_ARITH `x - &0 - x = &0`] THEN
    ASM_MESON_TAC[RAT_PMULT_ZERO; PRIME_1];
    ALL_TAC] THEN
  ASM_CASES_TAC `P2:(real#real)option = NONE` THENL
   [ASM_REWRITE_TAC[ec_add; ec_tcoord; REAL_ARITH `x - x - &0 = &0`] THEN
    ASM_MESON_TAC[RAT_PMULT_ZERO; PRIME_1];
    ALL_TAC] THEN
  MP_TAC(ISPEC `P2:(real#real)option` (cases "option")) THEN
  MP_TAC(ISPEC `P1:(real#real)option` (cases "option")) THEN
  ASM_REWRITE_TAC[EXISTS_PAIR_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `x1:real` (X_CHOOSE_THEN `y1:real`
    SUBST_ALL_TAC)) THEN
  DISCH_THEN(X_CHOOSE_THEN `x2:real` (X_CHOOSE_THEN `y2:real`
    SUBST_ALL_TAC)) THEN
  REWRITE_TAC[ec_tcoord] THEN
  MP_TAC(SPECL [`p:num`; `a:real`; `b:real`; `c:real`] EC_PFILT_RATIONAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ec_pfilt p 1 (SOME(x1,y1)) /\ ec_pfilt p 1 (SOME(x2,y2))`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[EC_PFILT_MONO]; ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[EC_PFILT_PMULT]) THEN
  SPLIT_ASSUM_TAC THEN
  ASM_CASES_TAC `(x1:real) = x2 /\ y1 + y2 = &0` THENL
   [FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC) THEN
    SUBGOAL_THEN `ec_add(rational_field,&0,a,&0,b,c)
                   (SOME(x1,y1)) (SOME(x2,y2)) = NONE` SUBST1_TAC THENL
     [ASM_REWRITE_TAC[EC_ADD_EQ_NONE; RATIONAL_FIELD_CLAUSES] THEN
      ASM_REWRITE_TAC[REAL_MUL_LZERO; REAL_ADD_RID];
      ALL_TAC] THEN
    REWRITE_TAC[ec_pfilt; ec_tcoord] THEN
    SUBGOAL_THEN `&0 - x1 / y1 - x2 / y2 = &0` SUBST1_TAC THENL
     [UNDISCH_TAC `y1 + y2 = &0` THEN UNDISCH_TAC `x1:real = x2` THEN
      UNDISCH_TAC `~(y1 = &0)` THEN CONV_TAC REAL_FIELD;
      ASM_MESON_TAC[RAT_PMULT_ZERO; PRIME_1]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`rational_field`; `&0`; `a:real`; `&0`; `b:real`; `c:real`;
                 `x1:real`; `y1:real`; `x2:real`; `y2:real`]
    EC_ADD_EXPLICIT) THEN
  ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD; IN_RATIONAL_FIELD; RATIONAL_NUM] THEN
  REWRITE_TAC[RATIONAL_FIELD_CLAUSES; RATIONAL_FIELD_OPS] THEN
  REWRITE_TAC[REAL_MUL_LZERO; REAL_ADD_RID; REAL_SUB_RZERO] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `l:real` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 MP_TAC (K ALL_TAC)))) THEN
  ASM_CASES_TAC `x1:real = x2` THEN ASM_REWRITE_TAC[] THENL
   [FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
    DISCH_THEN(CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC) THEN
    MP_TAC(SPECL [`a:real`; `b:real`; `c:real`; `x1:real`; `y1:real`;
                  `l:real`] EC_TS_TANGENT) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
    ABBREV_TAC `t1 = x1 / y1` THEN ABBREV_TAC `s1 = inv y1` THEN
    MP_TAC(SPECL [`p:num`;
      `--(a * t1 pow 2) - &2 * b * t1 * s1 - &3 * c * s1 pow 2`]
      RAT_PMULT_UNIT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      RAT_PMULT_TAC `1` (ASSUME `prime p`)
       [ASSUME `rat_pmult p 1 t1`; ASSUME `rat_pmult p (3 * 1) s1`;
        ASSUME `rat_pint p a`; ASSUME `rat_pint p b`; ASSUME `rat_pint p c`];
      STRIP_TAC] THEN
    ASM_CASES_TAC `y1 - l * x1 = &0` THEN ASM_REWRITE_TAC[] THENL
     [MATCH_MP_TAC(TAUT `~p ==> p ==> q`) THEN
      UNDISCH_TAC `~(&1 + (--(a * t1 pow 2) - &2 * b * t1 * s1 -
                    &3 * c * s1 pow 2) = &0)` THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    ABBREV_TAC `al = --(l / (y1 - l * x1))` THEN
    ABBREV_TAC `be = inv(y1 - l * x1)` THEN STRIP_TAC THEN
    UNDISCH_TAC `s1 = al * t1 + be` THEN
    DISCH_THEN(ASSUME_TAC o MATCH_MP
     (REAL_ARITH `s = a * t + b ==> b = s - a * t:real`)) THEN
    MATCH_MP_TAC EC_PFILT_CORE THEN
    MAP_EVERY EXISTS_TAC [`a:real`; `b:real`; `c:real`; `s1:real`; `al:real`]
    THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [SUBGOAL_THEN
       `al = (&3 * t1 pow 2 + &2 * a * t1 * s1 + b * s1 pow 2) *
             inv(&1 + (--(a * t1 pow 2) - &2 * b * t1 * s1 -
                       &3 * c * s1 pow 2))`
      SUBST1_TAC THENL
       [UNDISCH_TAC `~(&1 + (--(a * t1 pow 2) - &2 * b * t1 * s1 -
                      &3 * c * s1 pow 2) = &0)` THEN
        UNDISCH_TAC
         `al * (&1 - a * t1 pow 2 - &2 * b * t1 * s1 - &3 * c * s1 pow 2) =
          &3 * t1 pow 2 + &2 * a * t1 * s1 + b * s1 pow 2` THEN
        CONV_TAC REAL_FIELD;
        RAT_PMULT_TAC `nu:num` (ASSUME `prime p`)
         [ASSUME `rat_pmult p nu t1`; ASSUME `rat_pmult p (3 * nu) s1`;
          ASSUME `rat_pint p a`; ASSUME `rat_pint p b`;
          ASSUME `rat_pint p (inv(&1 + (--(a * t1 pow 2) -
                    &2 * b * t1 * s1 - &3 * c * s1 pow 2)))`]];
      REWRITE_TAC[REAL_ARITH `x - t - t:real = x - &2 * t`] THEN
      FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_TAC THEN
  MP_TAC(SPECL [`a:real`; `b:real`; `c:real`; `x1:real`; `y1:real`;
                `x2:real`; `y2:real`; `l:real`] EC_TS_CHORD) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  ASM_CASES_TAC `y1 - l * x1 = &0` THEN ASM_REWRITE_TAC[] THENL
   [DISCH_TAC THEN
    MP_TAC(SPECL [`p:num`; `a:real`; `b:real`; `c:real`; `x1:real`;
                  `y1:real`; `x2:real`; `y2:real`] EC_PFILT_UNIQUE) THEN
    ASM_REWRITE_TAC[EC_PFILT_PMULT];
    ALL_TAC] THEN
  ABBREV_TAC `t1 = x1 / y1` THEN ABBREV_TAC `s1 = inv y1` THEN
  ABBREV_TAC `t2 = x2 / y2` THEN ABBREV_TAC `s2 = inv y2` THEN
  ABBREV_TAC `al = --(l / (y1 - l * x1))` THEN
  ABBREV_TAC `be = inv(y1 - l * x1)` THEN STRIP_TAC THEN
  UNDISCH_TAC `s2 = al * t2 + be` THEN DISCH_THEN(K ALL_TAC) THEN
  UNDISCH_TAC `s1 = al * t1 + be` THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP
   (REAL_ARITH `s = a * t + b ==> b = s - a * t:real`)) THEN
  MP_TAC(SPECL [`p:num`;
    `--(a * t1 pow 2) - b * t1 * (s1 + s2) -
     c * (s1 pow 2 + s1 * s2 + s2 pow 2)`] RAT_PMULT_UNIT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    RAT_PMULT_TAC `1` (ASSUME `prime p`)
     [ASSUME `rat_pmult p 1 t1`; ASSUME `rat_pmult p (3 * 1) s1`;
      ASSUME `rat_pmult p (3 * 1) s2`;
      ASSUME `rat_pint p a`; ASSUME `rat_pint p b`; ASSUME `rat_pint p c`];
    STRIP_TAC] THEN
  MATCH_MP_TAC EC_PFILT_CORE THEN
  MAP_EVERY EXISTS_TAC [`a:real`; `b:real`; `c:real`; `s1:real`; `al:real`]
  THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [SUBGOAL_THEN
     `al = (t1 pow 2 + t1 * t2 + t2 pow 2 + a * (t1 + t2) * s2 +
            b * s2 pow 2) *
           inv(&1 + (--(a * t1 pow 2) - b * t1 * (s1 + s2) -
                     c * (s1 pow 2 + s1 * s2 + s2 pow 2)))`
    SUBST1_TAC THENL
     [UNDISCH_TAC `~(&1 + (--(a * t1 pow 2) - b * t1 * (s1 + s2) -
                    c * (s1 pow 2 + s1 * s2 + s2 pow 2)) = &0)` THEN
      UNDISCH_TAC
       `al * (&1 - a * t1 pow 2 - b * t1 * (s1 + s2) -
              c * (s1 pow 2 + s1 * s2 + s2 pow 2)) =
        t1 pow 2 + t1 * t2 + t2 pow 2 + a * (t1 + t2) * s2 + b * s2 pow 2` THEN
      CONV_TAC REAL_FIELD;
      RAT_PMULT_TAC `nu:num` (ASSUME `prime p`)
       [ASSUME `rat_pmult p nu t1`; ASSUME `rat_pmult p nu t2`;
        ASSUME `rat_pmult p (3 * nu) s2`;
        ASSUME `rat_pint p a`; ASSUME `rat_pint p b`;
        ASSUME `rat_pint p (inv(&1 + (--(a * t1 pow 2) - b * t1 * (s1 + s2) -
                     c * (s1 pow 2 + s1 * s2 + s2 pow 2))))`]];
    FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Multiples of a point of C(p^nu); C(p) has no nonzero point of finite      *)
(* order.                                                                    *)
(* ------------------------------------------------------------------------- *)

let EC_PFILT_GROUP = prove
 (`!a b c. rational a /\ rational b /\ rational c
           ==> group_id(ec_group(rational_field,&0,a,&0,b,c)) = NONE /\
               group_mul(ec_group(rational_field,&0,a,&0,b,c)) =
               ec_add(rational_field,&0,a,&0,b,c)`,
  SIMP_TAC[EC_GROUP; FIELD_RATIONAL_FIELD; IN_RATIONAL_FIELD; RATIONAL_NUM]);;

let EC_PFILT_MUL = prove
 (`!p nu a b c P n.
        prime p /\ 1 <= nu /\ rat_pint p a /\ rat_pint p b /\ rat_pint p c /\
        ec_curve(rational_field,&0,a,&0,b,c) P /\ ec_pfilt p nu P
        ==> ec_curve(rational_field,&0,a,&0,b,c)
             (group_pow (ec_group(rational_field,&0,a,&0,b,c)) P n) /\
            ec_pfilt p nu
             (group_pow (ec_group(rational_field,&0,a,&0,b,c)) P n) /\
            rat_pmult p (3 * nu)
             (ec_tcoord
               (group_pow (ec_group(rational_field,&0,a,&0,b,c)) P n) -
              &n * ec_tcoord P)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`p:num`; `a:real`; `b:real`; `c:real`] EC_PFILT_RATIONAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`a:real`; `b:real`; `c:real`] EC_PFILT_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SPEC_TAC(`n:num`,`n:num`) THEN INDUCT_TAC THEN
  ASM_REWRITE_TAC[group_pow] THENL
   [REWRITE_TAC[ec_curve; ec_pfilt; ec_tcoord; REAL_MUL_LZERO;
                 REAL_SUB_REFL] THEN
    ASM_MESON_TAC[RAT_PMULT_ZERO; PRIME_1];
    ALL_TAC] THEN
  ABBREV_TAC `Q = group_pow (ec_group(rational_field,&0,a,&0,b,c)) P n` THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (is_conj o concl)) THEN
  MP_TAC(SPECL [`p:num`; `nu:num`; `a:real`; `b:real`; `c:real`;
                `P:(real#real)option`; `Q:(real#real)option`]
    EC_PFILT_ADD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC EC_CURVE_ADD THEN
    ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD; IN_RATIONAL_FIELD; RATIONAL_NUM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_tcoord(ec_add(rational_field,&0,a,&0,b,c) P Q) -
    &(SUC n) * ec_tcoord P =
    (ec_tcoord(ec_add(rational_field,&0,a,&0,b,c) P Q) - ec_tcoord P -
     ec_tcoord Q) + (ec_tcoord Q - &n * ec_tcoord P)`
  SUBST1_TAC THENL [REWRITE_TAC[GSYM REAL_OF_NUM_SUC] THEN REAL_ARITH_TAC;
                    ASM_SIMP_TAC[RAT_PMULT_ADD]]);;

let EC_PFILT_T_NONZERO = prove
 (`!p a b c x y.
        prime p /\ rat_pint p a /\ rat_pint p b /\ rat_pint p c /\
        ec_curve(rational_field,&0,a,&0,b,c) (SOME(x,y)) /\
        ec_pfilt p 1 (SOME(x,y))
        ==> ~(x / y = &0)`,
  REWRITE_TAC[EC_PFILT_PMULT] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`p:num`; `a:real`; `b:real`; `c:real`] EC_PFILT_RATIONAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`a:real`; `b:real`; `c:real`; `x:real`; `y:real`]
    EC_TS_CURVE) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `t = x / y` THEN ABBREV_TAC `s = inv y` THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `s = c * s pow 3` ASSUME_TAC THENL
   [UNDISCH_TAC `s = t pow 3 + a * t pow 2 * s + b * t * s pow 2 +
                     c * s pow 3` THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC REAL_RING;
    ALL_TAC] THEN
  MP_TAC(SPECL [`p:num`; `--(c * s pow 2)`] RAT_PMULT_UNIT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    RAT_PMULT_TAC `1` (ASSUME `prime p`)
     [ASSUME `rat_pmult p (3 * 1) s`; ASSUME `rat_pint p c`];
    STRIP_TAC] THEN
  SUBGOAL_THEN `s = &0` ASSUME_TAC THENL
   [UNDISCH_TAC `~(&1 + --(c * s pow 2) = &0)` THEN
    UNDISCH_TAC `s = c * s pow 3` THEN CONV_TAC REAL_FIELD;
    UNDISCH_TAC `inv y = s` THEN ASM_REWRITE_TAC[REAL_INV_EQ_0]]);;

let EC_PFILT_MAXLEVEL = prove
 (`!p a b c x y.
        prime p /\ rat_pint p a /\ rat_pint p b /\ rat_pint p c /\
        ec_curve(rational_field,&0,a,&0,b,c) (SOME(x,y)) /\
        ec_pfilt p 1 (SOME(x,y))
        ==> ?nu. 1 <= nu /\ ec_pfilt p nu (SOME(x,y)) /\
                 ~rat_pmult p (nu + 1) (x / y)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`p:num`; `a:real`; `b:real`; `c:real`; `x:real`; `y:real`]
    EC_PFILT_T_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [EC_PFILT_PMULT] o
    check (fun th -> concl th = `ec_pfilt p 1 (SOME(x,y))`)) THEN
  MP_TAC(SPECL [`p:num`; `x / y`] RAT_PINT_BOUND) THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [EC_TS_CURVE_REAL] o
      check (fun th -> concl th =
        `ec_curve(rational_field,&0,a,&0,b,c) (SOME(x,y))`)) THEN
    SIMP_TAC[RATIONAL_CLOSED];
    REWRITE_TAC[GSYM rat_pmult]] THEN
  GEN_REWRITE_TAC LAND_CONV [num_WOP] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `2 <= k` ASSUME_TAC THENL
   [REWRITE_TAC[ARITH_RULE `2 <= k <=> ~(k = 0) /\ ~(k = 1)`] THEN
    CONJ_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
    REWRITE_TAC[] THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RAT_PMULT_MONO THEN EXISTS_TAC `1` THEN
    ASM_REWRITE_TAC[ARITH];
    ALL_TAC] THEN
  EXISTS_TAC `k - 1` THEN
  ASM_SIMP_TAC[ARITH_RULE `2 <= k ==> k - 1 + 1 = k /\ 1 <= k - 1`] THEN
  MATCH_MP_TAC EC_PFILT_LEVEL THEN
  MAP_EVERY EXISTS_TAC [`a:real`; `b:real`; `c:real`] THEN
  ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[]) THEN
  ASM_ARITH_TAC);;

let EC_PFILT_COPRIME_MULT = prove
 (`!p a b c P m.
        prime p /\ rat_pint p a /\ rat_pint p b /\ rat_pint p c /\
        ec_curve(rational_field,&0,a,&0,b,c) P /\ ec_pfilt p 1 P /\
        ~(P = NONE) /\ ~(p divides m)
        ==> ~(group_pow (ec_group(rational_field,&0,a,&0,b,c)) P m = NONE)`,
  REPEAT GEN_TAC THEN
  SPEC_TAC(`P:(real#real)option`,`P:(real#real)option`) THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`x:real`; `y:real`] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`p:num`; `a:real`; `b:real`; `c:real`; `x:real`; `y:real`]
    EC_PFILT_MAXLEVEL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `nu:num` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`p:num`; `nu:num`; `a:real`; `b:real`; `c:real`;
                `SOME(x:real,y:real)`; `m:num`] EC_PFILT_MUL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
  DISCH_TAC THEN DISCH_THEN(fun th ->
    FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[th; ec_tcoord])) THEN
  REWRITE_TAC[REAL_SUB_LZERO; ec_tcoord] THEN DISCH_TAC THEN
  UNDISCH_TAC `~rat_pmult p (nu + 1) (x / y)` THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC RAT_PMULT_MONO THEN EXISTS_TAC `3 * nu` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `x / y = inv(&m) * --(--(&m * x / y))` SUBST1_TAC THENL
   [REWRITE_TAC[REAL_NEG_NEG] THEN
    SUBGOAL_THEN `~(&m:real = &0)` MP_TAC THENL
     [REWRITE_TAC[REAL_OF_NUM_EQ] THEN DISCH_THEN SUBST_ALL_TAC THEN
      ASM_MESON_TAC[DIVIDES_0];
      CONV_TAC REAL_FIELD];
    ALL_TAC] THEN
  MP_TAC(SPECL [`p:num`; `m:num`] RAT_PINT_INV_NUM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`p:num`; `3 * nu`; `--(&m * x / y)`] RAT_PMULT_NEG) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  RAT_PMULT_TAC `nu:num` (ASSUME `prime p`)
   [ASSUME `rat_pint p (inv(&m))`;
    ASSUME `rat_pmult p (3 * nu) (--(--(&m * x / y)))`]);;

let EC_PFILT_PRIME_MULT = prove
 (`!p a b c P.
        prime p /\ rat_pint p a /\ rat_pint p b /\ rat_pint p c /\
        ec_curve(rational_field,&0,a,&0,b,c) P /\ ec_pfilt p 1 P /\
        ~(P = NONE)
        ==> ~(group_pow (ec_group(rational_field,&0,a,&0,b,c)) P p = NONE)`,
  REPEAT GEN_TAC THEN
  SPEC_TAC(`P:(real#real)option`,`P:(real#real)option`) THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`x:real`; `y:real`] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`p:num`; `a:real`; `b:real`; `c:real`; `x:real`; `y:real`]
    EC_PFILT_MAXLEVEL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `nu:num` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`p:num`; `nu:num`; `a:real`; `b:real`; `c:real`;
                `SOME(x:real,y:real)`; `p:num`] EC_PFILT_MUL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
  DISCH_TAC THEN DISCH_THEN(fun th ->
    FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[th; ec_tcoord])) THEN
  REWRITE_TAC[REAL_SUB_LZERO; ec_tcoord] THEN
  DISCH_THEN(MP_TAC o MATCH_MP RAT_PMULT_NEG) THEN
  REWRITE_TAC[REAL_NEG_NEG] THEN
  SUBGOAL_THEN `3 * nu = (3 * nu - 1) + 1` SUBST1_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_TAC THEN
  MP_TAC(SPECL [`p:num`; `3 * nu - 1`; `x / y`] RAT_PMULT_P_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  UNDISCH_TAC `~rat_pmult p (nu + 1) (x / y)` THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC RAT_PMULT_MONO THEN EXISTS_TAC `3 * nu - 1` THEN
  ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let EC_PFILT_TORSION = prove
 (`!p a b c P n.
        prime p /\ rat_pint p a /\ rat_pint p b /\ rat_pint p c /\
        ~(ec_disc(rational_field,&0,a,&0,b,c) = &0) /\
        ec_curve(rational_field,&0,a,&0,b,c) P /\ ec_pfilt p 1 P /\
        ~(n = 0) /\
        group_pow (ec_group(rational_field,&0,a,&0,b,c)) P n = NONE
        ==> P = NONE`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`p:num`; `a:real`; `b:real`; `c:real`] EC_PFILT_RATIONAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`&0`; `a:real`; `&0`; `b:real`; `c:real`]
    EC_RATIONAL_GROUP) THEN
  ASM_REWRITE_TAC[RATIONAL_NUM] THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  MP_TAC(ISPEC `\m. ~(m = 0) /\
          group_pow (ec_group(rational_field,&0,a,&0,b,c)) P m = NONE`
    num_WOP) THEN
  REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `p /\ ~q ==> ~(p <=> q)`) THEN CONJ_TAC THENL
   [EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[NOT_EXISTS_THM] THEN X_GEN_TAC `m:num` THEN
  REWRITE_TAC[TAUT `~((p /\ q) /\ r) <=> p /\ q ==> ~r`] THEN STRIP_TAC THEN
  REWRITE_TAC[NOT_FORALL_THM; NOT_IMP] THEN
  ASM_CASES_TAC `p divides m` THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `m':num` SUBST_ALL_TAC o
      GEN_REWRITE_RULE I [divides]) THEN
    EXISTS_TAC `m':num` THEN
    SUBGOAL_THEN `~(m' = 0) /\ 2 <= p` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[MULT_CLAUSES; PRIME_GE_2]; ALL_TAC] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[ARITH_RULE `m' < p * m' <=> 1 * m' < p * m'`] THEN
      ASM_REWRITE_TAC[LT_MULT_RCANCEL] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    MP_TAC(SPECL [`p:num`; `1`; `a:real`; `b:real`; `c:real`;
                  `P:(real#real)option`; `m':num`] EC_PFILT_MUL) THEN
    ASM_REWRITE_TAC[ARITH_LE] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`p:num`; `a:real`; `b:real`; `c:real`;
      `group_pow (ec_group(rational_field,&0,a,&0,b,c)) P m'`]
      EC_PFILT_PRIME_MULT) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`ec_group(rational_field,&0,a,&0,b,c)`;
                   `P:(real#real)option`; `m':num`; `p:num`]
      GROUP_POW_MUL) THEN
    ASM_REWRITE_TAC[IN] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ONCE_REWRITE_TAC[MULT_SYM] THEN ASM_REWRITE_TAC[];
    MP_TAC(SPECL [`p:num`; `a:real`; `b:real`; `c:real`;
                  `P:(real#real)option`; `m:num`] EC_PFILT_COPRIME_MULT) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The Nagell-Lutz theorem.                                                  *)
(* ------------------------------------------------------------------------- *)

let INTEGER_CLOSED_TAC : tactic =
  let ths = CONJUNCTS INTEGER_CLOSED in
  let tac th = if is_imp(snd(strip_forall(concl th)))
               then MATCH_MP_TAC th THEN REPEAT CONJ_TAC
               else MATCH_ACCEPT_TAC th in
  REPEAT(FIRST (FIRST_ASSUM ACCEPT_TAC :: map tac ths));;

let RATIONAL_SQUARE_INTEGER = prove
 (`!x. rational x /\ integer(x pow 2) ==> integer x`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RAT_PINT_INTEGER THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `p:num` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`p:num`; `x:real`; `2`] RAT_PINT_POW_REV) THEN
  ASM_REWRITE_TAC[ARITH_EQ] THEN DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1) THEN
  MATCH_MP_TAC RAT_PINT_INTEGER_IMP THEN ASM_MESON_TAC[PRIME_1]);;

let NAGELL_LUTZ_DIVIDES = prove
 (`!a b c x y X Y.
        integer a /\ integer b /\ integer c /\
        ec_curve(rational_field,&0,a,&0,b,c) (SOME(x,y)) /\
        ec_add(rational_field,&0,a,&0,b,c) (SOME(x,y)) (SOME(x,y)) =
        SOME(X,Y) /\
        integer x /\ integer y /\ integer X
        ==> ?k. integer k /\
                y * k = --(&4) * a pow 3 * c + a pow 2 * b pow 2 +
                        &18 * a * b * c - &4 * b pow 3 - &27 * c pow 2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `rational a /\ rational b /\ rational c` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RATIONAL_INTEGER]; ALL_TAC] THEN
  SUBGOAL_THEN `~(y + y = &0)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`rational_field`; `&0`; `a:real`; `&0`; `b:real`;
                   `c:real`; `x:real`; `y:real`; `x:real`; `y:real`]
      EC_ADD_EQ_NONE) THEN
    ASM_REWRITE_TAC[RATIONAL_FIELD_CLAUSES; REAL_MUL_LZERO; REAL_ADD_RID;
                    option_DISTINCT];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`rational_field`; `&0`; `a:real`; `&0`; `b:real`; `c:real`;
                 `x:real`; `y:real`; `x:real`; `y:real`] EC_ADD_EXPLICIT) THEN
  ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD; IN_RATIONAL_FIELD; RATIONAL_NUM] THEN
  REWRITE_TAC[RATIONAL_FIELD_CLAUSES; RATIONAL_FIELD_OPS] THEN
  ASM_REWRITE_TAC[REAL_MUL_LZERO; REAL_ADD_RID; REAL_SUB_RZERO] THEN
  REWRITE_TAC[option_INJ; PAIR_EQ] THEN
  DISCH_THEN(X_CHOOSE_THEN `l:real` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `integer l` ASSUME_TAC THENL
   [MATCH_MP_TAC RATIONAL_SQUARE_INTEGER THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `l pow 2 = X + a + &2 * x` SUBST1_TAC THENL
     [ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC; INTEGER_CLOSED_TAC];
    ALL_TAC] THEN
  UNDISCH_TAC `ec_curve(rational_field,&0,a,&0,b,c) (SOME(x,y))` THEN
  REWRITE_TAC[ec_curve; RATIONAL_FIELD_CLAUSES; RATIONAL_FIELD_OPS] THEN
  REWRITE_TAC[REAL_MUL_LZERO; REAL_ADD_RID] THEN STRIP_TAC THEN
  EXISTS_TAC
   `((&18 * b - &6 * a pow 2) * x - (&4 * a pow 3 - &15 * a * b + &27 * c)) *
    y +
    ((&2 * a pow 2 - &6 * b) * x pow 2 + (&2 * a pow 3 - &7 * a * b + &9 * c) *
     x + (a pow 2 * b + &3 * a * c - &4 * b pow 2)) * (&2 * l)` THEN
  CONJ_TAC THENL [INTEGER_CLOSED_TAC; ALL_TAC] THEN
  UNDISCH_TAC `y pow 2 = x pow 3 + a * x pow 2 + b * x + c` THEN
  UNDISCH_TAC `l * &2 * y = &3 * x pow 2 + &2 * a * x + b` THEN
  CONV_TAC REAL_RING);;

let NAGELL_LUTZ_INTEGRAL = prove
 (`!a b c x y n.
        integer a /\ integer b /\ integer c /\
        ~(ec_disc(rational_field,&0,a,&0,b,c) = &0) /\
        ec_curve(rational_field,&0,a,&0,b,c) (SOME(x,y)) /\ ~(n = 0) /\
        group_pow (ec_group(rational_field,&0,a,&0,b,c)) (SOME(x,y)) n = NONE
        ==> integer x /\ integer y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `rational x /\ rational y` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[EC_TS_CURVE_REAL]; ALL_TAC] THEN
  SUBGOAL_THEN `!p. prime p ==> rat_pint p x /\ rat_pint p y` ASSUME_TAC THENL
   [X_GEN_TAC `p:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `~(p = 1)` ASSUME_TAC THENL
     [ASM_MESON_TAC[PRIME_1]; ALL_TAC] THEN
    REWRITE_TAC[TAUT `p /\ q <=> ~(~p \/ ~q)`] THEN DISCH_TAC THEN
    MP_TAC(SPECL [`p:num`; `a:real`; `b:real`; `c:real`; `x:real`; `y:real`]
      EC_PFILT_DENOMINATOR) THEN
    ASM_SIMP_TAC[RAT_PINT_INTEGER_IMP] THEN DISCH_TAC THEN
    MP_TAC(SPECL [`p:num`; `a:real`; `b:real`; `c:real`;
                  `SOME(x:real,y:real)`; `n:num`] EC_PFILT_TORSION) THEN
    ASM_SIMP_TAC[RAT_PINT_INTEGER_IMP; option_DISTINCT];
    ASM_MESON_TAC[RAT_PINT_INTEGER]]);;

let NAGELL_LUTZ = prove
 (`!a b c x y n.
        integer a /\ integer b /\ integer c /\
        ~(ec_disc(rational_field,&0,a,&0,b,c) = &0) /\
        ec_curve(rational_field,&0,a,&0,b,c) (SOME(x,y)) /\ ~(n = 0) /\
        group_pow (ec_group(rational_field,&0,a,&0,b,c)) (SOME(x,y)) n = NONE
        ==> integer x /\ integer y /\
            (y = &0 \/
             ?k. integer k /\
                 y * k = --(&4) * a pow 3 * c + a pow 2 * b pow 2 +
                         &18 * a * b * c - &4 * b pow 3 - &27 * c pow 2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`a:real`; `b:real`; `c:real`; `x:real`; `y:real`; `n:num`]
    NAGELL_LUTZ_INTEGRAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `y = &0` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `rational a /\ rational b /\ rational c` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RATIONAL_INTEGER]; ALL_TAC] THEN
  MP_TAC(SPECL [`&0`; `a:real`; `&0`; `b:real`; `c:real`]
    EC_RATIONAL_GROUP) THEN
  ASM_REWRITE_TAC[RATIONAL_NUM] THEN STRIP_TAC THEN
  MP_TAC(ISPEC `ec_add(rational_field,&0,a,&0,b,c)
                 (SOME(x,y)) (SOME(x,y))` (cases "option")) THEN
  REWRITE_TAC[EXISTS_PAIR_THM] THEN
  DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `X:real` (X_CHOOSE_TAC `Y:real`))) THENL
   [UNDISCH_TAC `~(y = &0)` THEN REWRITE_TAC[] THEN
    UNDISCH_TAC `ec_add(rational_field,&0,a,&0,b,c)
                  (SOME(x,y)) (SOME(x,y)) = NONE` THEN
    REWRITE_TAC[EC_ADD_EQ_NONE; RATIONAL_FIELD_CLAUSES] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC NAGELL_LUTZ_DIVIDES THEN
  MAP_EVERY EXISTS_TAC [`x:real`; `X:real`; `Y:real`] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`a:real`; `b:real`; `c:real`; `X:real`; `Y:real`; `n:num`]
    NAGELL_LUTZ_INTEGRAL) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  CONJ_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rand(concl th) = `SOME(X:real,Y:real)`)) THEN
    MATCH_MP_TAC EC_CURVE_ADD THEN
    ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD; IN_RATIONAL_FIELD; RATIONAL_NUM];
    ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && rand(concl th) = `SOME(X:real,Y:real)`)) THEN
  SUBGOAL_THEN
   `ec_add(rational_field,&0,a,&0,b,c) (SOME(x,y)) (SOME(x,y)) =
    group_pow (ec_group(rational_field,&0,a,&0,b,c)) (SOME(x,y)) 2`
  SUBST1_TAC THENL
   [ASM_REWRITE_TAC[num_CONV `2`; num_CONV `1`; group_pow; ec_add];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ec_group(rational_field,&0,a,&0,b,c)`;
                 `SOME(x:real,y:real)`; `2`; `n:num`] GROUP_POW_MUL) THEN
  MP_TAC(ISPECL [`ec_group(rational_field,&0,a,&0,b,c)`;
                 `SOME(x:real,y:real)`; `n:num`; `2`] GROUP_POW_MUL) THEN
  ASM_REWRITE_TAC[IN] THEN
  REWRITE_TAC[ARITH_RULE `n * 2 = 2 * n`] THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_REWRITE_TAC[num_CONV `2`; num_CONV `1`; group_pow; ec_add]);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_nagell_iface;;
type_invention_error := ellport_nagell_tie;;
