(* ========================================================================= *)
(* Elliptic divisibility sequences. Let P be a rational point on             *)
(* y^2 = x^3 + a x^2 + b x + c with integer coefficients and Delta <> 0.     *)
(* Write x(nP) = m/B_n^2 in lowest terms, with B_n = 0 if nP = O. Then       *)
(* gcd(B_m,B_n) = B_gcd(m,n), so the denominators form a strong              *)
(* divisibility sequence. The proof: p^k divides B_n iff nP lies in the      *)
(* subgroup C(p^k) of the p-adic filtration, and the n with nP in C(p^k)     *)
(* are closed under Bezout combinations.                                     *)
(* ========================================================================= *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/euler.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_eds_iface = !the_interface;;
let ellport_eds_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Rational points in lowest terms: x = m/e^2, y = n/e^3.                    *)
(* ------------------------------------------------------------------------- *)

let RATIONAL_POINT_CUBIC_E2E3 = prove
 (`!a b c x y.
        integer a /\ integer b /\ integer c /\ rational x /\ rational y /\
        y pow 2 = x pow 3 + a * x pow 2 + b * x + c
        ==> ?m n e:int. &0 < e /\ coprime(m,e) /\ coprime(n,e) /\
                        x = real_of_int m / real_of_int e pow 2 /\
                        y = real_of_int n / real_of_int e pow 3`,
  REPEAT GEN_TAC THEN REWRITE_TAC[INTEGER_AS_REAL_OF_INT] THEN
  REWRITE_TAC[IMP_CONJ; LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `a':int` THEN DISCH_THEN SUBST1_TAC THEN
  X_GEN_TAC `b':int` THEN DISCH_THEN SUBST1_TAC THEN
  X_GEN_TAC `c':int` THEN DISCH_THEN SUBST1_TAC THEN
  REPEAT DISCH_TAC THEN
  MP_TAC(SPEC `y:real` RAT_HEIGHT_LOWEST_TERMS) THEN
  MP_TAC(SPEC `x:real` RAT_HEIGHT_LOWEST_TERMS) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`p:int`; `q:int`] THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`r:int`; `s:int`] THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
  SUBGOAL_THEN
   `(r:int) pow 2 * q pow 3 =
    s pow 2 * (p pow 3 + a' * p pow 2 * q + b' * p * q pow 2 + c' * q pow 3)`
  ASSUME_TAC THENL
   [REWRITE_TAC[int_eq; int_pow_th; int_mul_th; int_add_th] THEN
    FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
    MAP_EVERY UNDISCH_TAC [`&0:int < q`; `&0:int < s`] THEN
    REWRITE_TAC[int_lt; int_of_num_th] THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN `(q:int) pow 3 = s pow 2` ASSUME_TAC THENL
   [SUBGOAL_THEN `(q:int) pow 3 divides s pow 2 /\ s pow 2 divides q pow 3`
    MP_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC INT_COPRIME_DIVPROD THENL
       [EXISTS_TAC `(p:int) pow 3 + a' * p pow 2 * q + b' * p * q pow 2 +
                    c' * q pow 3` THEN
        CONJ_TAC THENL
         [FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
          CONV_TAC INTEGER_RULE;
          UNDISCH_TAC `coprime(p:int,q)` THEN CONV_TAC INTEGER_RULE];
        EXISTS_TAC `(r:int) pow 2` THEN CONJ_TAC THENL
         [FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
          CONV_TAC INTEGER_RULE;
          UNDISCH_TAC `coprime(r:int,s)` THEN CONV_TAC INTEGER_RULE]];
      DISCH_THEN(MP_TAC o REWRITE_RULE[INT_DIVIDES_ANTISYM]) THEN
      MP_TAC(SPECL [`q:int`; `3`] INT_POW_LT) THEN
      MP_TAC(SPECL [`s:int`; `2`] INT_POW_LT) THEN
      ASM_REWRITE_TAC[] THEN INT_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(SPECL [`q:int`; `s:int`] INT_CUBE_EQ_SQUARE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:int` STRIP_ASSUME_TAC) THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
  MAP_EVERY EXISTS_TAC [`p:int`; `r:int`; `e:int`] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[INT_COPRIME_RPOW; ARITH_EQ]) THEN
  ASM_REWRITE_TAC[int_pow_th]);;

let E2_LOWEST_UNIQUE = prove
 (`!m e m' e':int.
        &0 < e /\ &0 < e' /\ coprime(m,e) /\ coprime(m',e') /\
        real_of_int m / real_of_int e pow 2 =
        real_of_int m' / real_of_int e' pow 2
        ==> e = e' /\ m = m'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(m:int) * e' pow 2 = m' * e pow 2` ASSUME_TAC THENL
   [UNDISCH_TAC `real_of_int m / real_of_int e pow 2 =
                 real_of_int m' / real_of_int e' pow 2` THEN
    SUBGOAL_THEN `~(real_of_int e = &0) /\ ~(real_of_int e' = &0)` MP_TAC
    THENL
     [REWRITE_TAC[GSYM int_of_num_th; GSYM int_eq] THEN ASM_INT_ARITH_TAC;
      REWRITE_TAC[int_eq; int_mul_th; int_pow_th] THEN CONV_TAC REAL_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN `(e:int) pow 2 divides e' pow 2 /\ e' pow 2 divides e pow 2`
  MP_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`coprime(m:int,e)`; `coprime(m':int,e')`;
      `(m:int) * e' pow 2 = m' * e pow 2`] THEN
    CONV_TAC INTEGER_RULE;
    SIMP_TAC[INT_DIVIDES_POW2_EQ; ARITH_EQ] THEN
    REWRITE_TAC[INT_DIVIDES_ANTISYM]] THEN
  STRIP_TAC THENL [ALL_TAC; ASM_INT_ARITH_TAC] THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN REWRITE_TAC[] THEN
  UNDISCH_TAC `(m:int) * e' pow 2 = m' * e' pow 2` THEN
  ASM_SIMP_TAC[INT_EQ_MUL_RCANCEL; INT_POW_EQ_0; INT_LT_IMP_NE]);;

let ec_denom = define
 `(ec_denom NONE = 0) /\
  (ec_denom (SOME(x:real,y:real)) =
     num_of_int(@e. &0 < e /\
                    ?m. coprime(m,e) /\
                        x = real_of_int m / real_of_int e pow 2))`;;

let EC_DENOM = prove
 (`!a b c x y.
        integer a /\ integer b /\ integer c /\
        ec_curve(rational_field,&0,a,&0,b,c) (SOME(x,y))
        ==> ?m n. coprime(m,&(ec_denom(SOME(x,y)))) /\
                  coprime(n,&(ec_denom(SOME(x,y)))) /\
                  &0:int < &(ec_denom(SOME(x,y))) /\
                  x = real_of_int m / &(ec_denom(SOME(x,y))) pow 2 /\
                  y = real_of_int n / &(ec_denom(SOME(x,y))) pow 3`,
  REPEAT GEN_TAC THEN REWRITE_TAC[EC_CURVE_RATIONAL_SOME] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`a:real`; `b:real`; `c:real`; `x:real`; `y:real`]
    RATIONAL_POINT_CUBIC_E2E3) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`m:int`; `n:int`; `e:int`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&(ec_denom(SOME(x,y))):int = e` ASSUME_TAC THENL
   [REWRITE_TAC[ec_denom] THEN
    SUBGOAL_THEN
     `(@e. &0 < e /\
           ?m. coprime(m,e) /\ x = real_of_int m / real_of_int e pow 2) = e`
    SUBST1_TAC THENL
     [MATCH_MP_TAC SELECT_UNIQUE THEN X_GEN_TAC `e':int` THEN BETA_TAC THEN
      EQ_TAC THENL
       [DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
          (X_CHOOSE_THEN `m':int` STRIP_ASSUME_TAC)) THEN
        MP_TAC(SPECL [`m':int`; `e':int`; `m:int`; `e:int`]
          E2_LOWEST_UNIQUE) THEN
        ASM_SMT_TAC[];
        DISCH_THEN SUBST1_TAC THEN ASM_MESON_TAC[]];
      ASM_SIMP_TAC[INT_OF_NUM_OF_INT; INT_LT_IMP_LE]];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`m:int`; `n:int`] THEN
  REWRITE_TAC[GSYM int_of_num_th] THEN ASM_REWRITE_TAC[]);;

let EC_DENOM_EQ_0 = prove
 (`!a b c P.
        integer a /\ integer b /\ integer c /\
        ec_curve(rational_field,&0,a,&0,b,c) P
        ==> (ec_denom P = 0 <=> P = NONE)`,
  REPLICATE_TAC 3 GEN_TAC THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM] THEN
  REWRITE_TAC[CONJUNCT1 ec_denom; option_DISTINCT] THEN
  MAP_EVERY X_GEN_TAC [`x:real`; `y:real`] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`a:real`; `b:real`; `c:real`; `x:real`; `y:real`]
    EC_DENOM) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN
  REWRITE_TAC[INT_OF_NUM_LT] THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The denominator and the p-adic filtration.                                *)
(* ------------------------------------------------------------------------- *)

let EC_PFILT_E2E3 = prove
 (`!p k m n e:int x y.
        prime p /\ 1 <= k /\ &0 < e /\ coprime(m,e) /\ coprime(n,e) /\
        x = real_of_int m / real_of_int e pow 2 /\
        y = real_of_int n / real_of_int e pow 3
        ==> (ec_pfilt p k (SOME(x,y)) <=> (&p:int) pow k divides e)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
  SUBGOAL_THEN `~((&p:real) pow k = &0) /\ ~(real_of_int e = &0)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[REAL_POW_EQ_0; REAL_OF_NUM_EQ; GSYM int_of_num_th;
                GSYM int_eq] THEN
    ASM_MESON_TAC[PRIME_0; INT_LT_REFL];
    ALL_TAC] THEN
  REWRITE_TAC[ec_pfilt; ARITH_RULE `3 * (k:num) = k * 3`] THEN
  REWRITE_TAC[GSYM REAL_POW_POW] THEN EQ_TAC THENL
   [REWRITE_TAC[rat_pint] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `M:int` (X_CHOOSE_THEN `N:int` STRIP_ASSUME_TAC) o
      CONJUNCT2)) THEN
    SUBGOAL_THEN `~(real_of_int n = &0) /\ ~(real_of_int N = &0)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [DISCH_TAC THEN
        UNDISCH_TAC `~(real_of_int n / real_of_int e pow 3 = &0)` THEN
        ASM_REWRITE_TAC[real_div; REAL_MUL_LZERO];
        REWRITE_TAC[GSYM int_of_num_th; GSYM int_eq] THEN
        ASM_MESON_TAC[INT_DIVIDES_0]];
      ALL_TAC] THEN
    SUBGOAL_THEN `(e:int) pow 3 * N = M * n * (&p pow k) pow 3`
    ASSUME_TAC THENL
     [REWRITE_TAC[int_eq; int_mul_th; int_pow_th; int_of_num_th] THEN
      FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
      MAP_EVERY UNDISCH_TAC
       [`~((&p:real) pow k = &0)`; `~(real_of_int e = &0)`;
        `~(real_of_int n = &0)`; `~(real_of_int N = &0)`] THEN
      CONV_TAC REAL_FIELD;
      ALL_TAC] THEN
    MP_TAC(SPECL [`3`; `(&p:int) pow k`; `e:int`] INT_DIVIDES_POW2_EQ) THEN
    REWRITE_TAC[ARITH_EQ] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC INT_COPRIME_DIVPROD THEN EXISTS_TAC `N:int` THEN
    CONJ_TAC THENL
     [UNDISCH_TAC `(e:int) pow 3 * N = M * n * (&p pow k) pow 3` THEN
      CONV_TAC INTEGER_RULE;
      ASM_SIMP_TAC[INT_COPRIME_LPOW; INT_PRIME_COPRIME_EQ; INT_PRIME]];
    DISCH_TAC] THEN
  SUBGOAL_THEN `~((&p:int) divides n)` ASSUME_TAC THENL
   [DISCH_TAC THEN SUBGOAL_THEN `(&p:int) divides &1` MP_TAC THENL
     [SUBGOAL_THEN `(&p:int) divides e` MP_TAC THENL
       [MATCH_MP_TAC INT_DIVIDES_TRANS THEN EXISTS_TAC `(&p:int) pow k` THEN
        ASM_SIMP_TAC[PRIME_INT_DIVIDES_POW_EQ; INT_DIVIDES_REFL; LE_1];
        MAP_EVERY UNDISCH_TAC [`coprime(n:int,e)`; `(&p:int) divides n`] THEN
        CONV_TAC INTEGER_RULE];
      REWRITE_TAC[INT_DIVIDES_ONE; INT_OF_NUM_EQ;
                  INT_ARITH `~(&p:int = -- &1)`] THEN
      ASM_MESON_TAC[PRIME_1]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(real_of_int n = &0)` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM int_of_num_th; GSYM int_eq] THEN
    ASM_MESON_TAC[INT_DIVIDES_0];
    ALL_TAC] THEN
  UNDISCH_TAC `(&p:int) pow k divides e` THEN REWRITE_TAC[int_divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:int` SUBST_ALL_TAC) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[int_mul_th; int_pow_th; int_of_num_th]) THEN
  REWRITE_TAC[int_mul_th; int_pow_th; int_of_num_th] THEN
  SUBGOAL_THEN `~(real_of_int f = &0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[REAL_MUL_RZERO]; ALL_TAC] THEN
  REWRITE_TAC[rat_pint] THEN REPEAT CONJ_TAC THENL
   [ALL_TAC;
    MAP_EVERY EXISTS_TAC [`(m:int) * f`; `n:int`] THEN
    ASM_REWRITE_TAC[int_mul_th];
    MAP_EVERY EXISTS_TAC [`(f:int) pow 3`; `n:int`] THEN
    ASM_REWRITE_TAC[int_pow_th]] THEN
  MAP_EVERY UNDISCH_TAC
   [`~((&p:real) pow k = &0)`; `~(real_of_int f = &0)`;
    `~(real_of_int n = &0)`] THEN
  CONV_TAC REAL_FIELD);;

let EC_DENOM_PFILT = prove
 (`!p k a b c P.
        prime p /\ 1 <= k /\ integer a /\ integer b /\ integer c /\
        ec_curve(rational_field,&0,a,&0,b,c) P
        ==> (p EXP k divides ec_denom P <=> ec_pfilt p k P)`,
  GEN_TAC THEN GEN_TAC THEN REPLICATE_TAC 3 GEN_TAC THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM] THEN
  REWRITE_TAC[CONJUNCT1 ec_denom; CONJUNCT1 ec_pfilt; DIVIDES_0] THEN
  MAP_EVERY X_GEN_TAC [`x:real`; `y:real`] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`a:real`; `b:real`; `c:real`; `x:real`; `y:real`]
    EC_DENOM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:int` (X_CHOOSE_THEN `n:int`
    STRIP_ASSUME_TAC)) THEN
  MP_TAC(SPECL [`p:num`; `k:num`; `m:int`; `n:int`;
                `&(ec_denom(SOME(x,y))):int`; `x:real`; `y:real`]
    EC_PFILT_E2E3) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[int_of_num_th] THEN REPEAT CONJ_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[num_divides; INT_OF_NUM_POW]);;

(* ------------------------------------------------------------------------- *)
(* Strong divisibility.                                                      *)
(* ------------------------------------------------------------------------- *)

let GROUP_POW_BEZOUT = prove
 (`!G x:A m n u v d.
        x IN group_carrier G /\ m * u = n * v + d
        ==> group_pow G x d =
            group_mul G (group_inv G (group_pow G (group_pow G x n) v))
                        (group_pow G (group_pow G x m) u)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GSYM GROUP_POW_MUL] THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[GROUP_POW_ADD; GROUP_MUL_ASSOC; GROUP_POW; GROUP_INV;
               GROUP_MUL_LINV; GROUP_MUL_LID]);;

let EC_PFILT_GCD = prove
 (`!p k a b c P m n.
        prime p /\ 1 <= k /\ rat_pint p a /\ rat_pint p b /\ rat_pint p c /\
        ~(ec_disc(rational_field,&0,a,&0,b,c) = &0) /\
        ec_curve(rational_field,&0,a,&0,b,c) P
        ==> (ec_pfilt p k
              (group_pow (ec_group(rational_field,&0,a,&0,b,c)) P
                 (gcd(m,n))) <=>
             ec_pfilt p k
              (group_pow (ec_group(rational_field,&0,a,&0,b,c)) P m) /\
             ec_pfilt p k
              (group_pow (ec_group(rational_field,&0,a,&0,b,c)) P n))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`p:num`; `a:real`; `b:real`; `c:real`] EC_PFILT_RATIONAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`&0`; `a:real`; `&0`; `b:real`; `c:real`]
    EC_RATIONAL_GROUP) THEN
  ASM_REWRITE_TAC[RATIONAL_NUM] THEN
  ABBREV_TAC `G = ec_group(rational_field,&0,a,&0,b,c)` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!Q j. ec_curve(rational_field,&0,a,&0,b,c) Q
          ==> ec_curve(rational_field,&0,a,&0,b,c)
                (group_pow (G:((real#real)option)group) Q j) /\
              (ec_pfilt p k Q ==> ec_pfilt p k (group_pow G Q j))`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`G:((real#real)option)group`; `Q:(real#real)option`;
                     `j:num`] GROUP_POW) THEN
      ASM_REWRITE_TAC[IN];
      DISCH_TAC THEN EXPAND_TAC "G" THEN
      MP_TAC(SPECL [`p:num`; `k:num`; `a:real`; `b:real`; `c:real`;
                    `Q:(real#real)option`; `j:num`] EC_PFILT_MUL) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x d q. ec_curve(rational_field,&0,a,&0,b,c) x
                      ==> group_pow (G:((real#real)option)group) x (d * q) =
                          group_pow G (group_pow G x d) q`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC GROUP_POW_MUL THEN ASM_REWRITE_TAC[IN];
    ALL_TAC] THEN
  EQ_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(SPECL [`m:num`; `n:num`] GCD) THEN
    UNDISCH_TAC `ec_pfilt p k (group_pow (G:((real#real)option)group) P
                   (gcd(m,n)))` THEN
    ABBREV_TAC `g = gcd(m,n)` THEN DISCH_TAC THEN
    REWRITE_TAC[divides] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `q1:num` SUBST1_TAC)
                               (X_CHOOSE_THEN `q2:num` SUBST1_TAC) o
               CONJUNCT1) THEN
    ASM_SIMP_TAC[] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `m = 0` THENL
   [ASM_REWRITE_TAC[GCD_0] THEN SIMP_TAC[]; ALL_TAC] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`m:num`; `n:num`] BEZOUT_GCD_STRONG) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`u:num`; `v:num`] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`G:((real#real)option)group`; `P:(real#real)option`;
                 `m:num`; `n:num`; `u:num`; `v:num`; `gcd(m,n)`]
    GROUP_POW_BEZOUT) THEN
  ASM_REWRITE_TAC[IN] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPECL [`p:num`; `k:num`; `a:real`; `b:real`; `c:real`;
                `ec_neg(rational_field,&0,a,&0,b,c)
                   (group_pow (G:((real#real)option)group)
                      (group_pow G P n) v)`;
                `group_pow (G:((real#real)option)group) (group_pow G P m) u`]
    EC_PFILT_ADD) THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ec_curve(rational_field,&0,a,&0,b,c)
      (group_pow (G:((real#real)option)group) (group_pow G P n) v) /\
    ec_curve(rational_field,&0,a,&0,b,c)
      (group_pow (G:((real#real)option)group) (group_pow G P m) u) /\
    ec_pfilt p k
      (group_pow (G:((real#real)option)group) (group_pow G P n) v) /\
    ec_pfilt p k
      (group_pow (G:((real#real)option)group) (group_pow G P m) u)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[EC_PFILT_NEG] THEN MATCH_MP_TAC EC_CURVE_NEG THEN
  ASM_REWRITE_TAC[RATIONAL_FIELD_CLAUSES; IN_ELIM_THM; RATIONAL_NUM]);;

let NUM_GCD_PRIMEPOW = prove
 (`!d a b. (!p k. prime p
                  ==> (p EXP k divides d <=>
                       p EXP k divides a /\ p EXP k divides b))
           ==> d = gcd(a,b)`,
  REPEAT STRIP_TAC THEN GEN_REWRITE_TAC I [PRIMEPOW_DIVISORS_EQ] THEN
  ASM_SIMP_TAC[DIVIDES_GCD]);;

let EC_DENOM_GCD = prove
 (`!a b c P m n.
        integer a /\ integer b /\ integer c /\
        ~(ec_disc(rational_field,&0,a,&0,b,c) = &0) /\
        ec_curve(rational_field,&0,a,&0,b,c) P
        ==> ec_denom(group_pow (ec_group(rational_field,&0,a,&0,b,c)) P
                      (gcd(m,n))) =
            gcd(ec_denom(group_pow (ec_group(rational_field,&0,a,&0,b,c))
                           P m),
                ec_denom(group_pow (ec_group(rational_field,&0,a,&0,b,c))
                           P n))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NUM_GCD_PRIMEPOW THEN
  MAP_EVERY X_GEN_TAC [`p:num`; `k:num`] THEN DISCH_TAC THEN
  ASM_CASES_TAC `k = 0` THEN ASM_REWRITE_TAC[EXP; DIVIDES_1] THEN
  SUBGOAL_THEN `1 <= k` ASSUME_TAC THENL
   [UNDISCH_TAC `~(k = 0)` THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `rational a /\ rational b /\ rational c` STRIP_ASSUME_TAC
  THENL [ASM_SIMP_TAC[RATIONAL_INTEGER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. ec_curve(rational_field,&0,a,&0,b,c)
         (group_pow (ec_group(rational_field,&0,a,&0,b,c)) P j)`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(SPECL [`&0`; `a:real`; `&0`; `b:real`; `c:real`]
      EC_RATIONAL_GROUP) THEN
    ASM_REWRITE_TAC[RATIONAL_NUM] THEN
    DISCH_THEN(fun gth ->
      MP_TAC(ISPECL [`ec_group(rational_field,&0,a,&0,b,c)`;
                     `P:(real#real)option`; `j:num`] GROUP_POW) THEN
      REWRITE_TAC[gth; IN] THEN ASM_REWRITE_TAC[]);
    ALL_TAC] THEN
  MAP_EVERY (fun t ->
    MP_TAC(SPECL [`p:num`; `k:num`; `a:real`; `b:real`; `c:real`; t]
      EC_DENOM_PFILT))
   [`group_pow (ec_group(rational_field,&0,a,&0,b,c)) P (gcd(m,n))`;
    `group_pow (ec_group(rational_field,&0,a,&0,b,c)) P m`;
    `group_pow (ec_group(rational_field,&0,a,&0,b,c)) P n`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
  MATCH_MP_TAC EC_PFILT_GCD THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `~(p = 1)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_1]; ALL_TAC] THEN
  ASM_SIMP_TAC[RAT_PINT_INTEGER_IMP]);;

let EC_DENOM_DIVIDES = prove
 (`!a b c P m n.
        integer a /\ integer b /\ integer c /\
        ~(ec_disc(rational_field,&0,a,&0,b,c) = &0) /\
        ec_curve(rational_field,&0,a,&0,b,c) P /\ m divides n
        ==> ec_denom(group_pow (ec_group(rational_field,&0,a,&0,b,c)) P m)
            divides
            ec_denom(group_pow (ec_group(rational_field,&0,a,&0,b,c)) P n)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`a:real`; `b:real`; `c:real`; `P:(real#real)option`;
                `m:num`; `n:num`] EC_DENOM_GCD) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(SUBST1_TAC o GEN_REWRITE_RULE I [DIVIDES_GCD_LEFT]) THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[GCD]);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_eds_iface;;
type_invention_error := ellport_eds_tie;;
