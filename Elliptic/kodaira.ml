(* ========================================================================= *)
(* Reduction types, Kodaira symbols and conductor exponents at p >= 5:       *)
(* Tate's algorithm in valuation form.                                       *)
(* * rat_pord p x is the p-adic valuation of a nonzero p-integral rational.  *)
(* * Minimal models: every curve over Q has a p-minimal model at every       *)
(*   prime (EC_PMINIMAL_EXISTS), and any two differ by a p-unit              *)
(*   (EC_PMINIMAL_UNIT), so v(Delta_min) (ec_mindisc_pord) and the           *)
(*   reduction type are invariants. At p >= 5 a p-integral model is          *)
(*   p-minimal iff not both v(c4) >= 4 and v(c6) >= 6 (EC_PMINIMAL_5), via   *)
(*   the short model y^2 = x^3 - 27 c4 x - 54 c6 (EC_COV_SHORT).             *)
(* * Additive reduction (p divides Delta and c4) reduces to a cusp           *)
(*   (EC_ADDITIVE_REDUCTION). The tame exponent ec_tame_exponent (0, 1, 2    *)
(*   for good, multiplicative, additive reduction) is the conductor          *)
(*   exponent at p >= 5.                                                     *)
(* * EC_KODAIRA_5: on a p-minimal model with additive reduction at p >= 5,   *)
(*   either j is p-integral and v(Delta) is 2, 3, 4, 6, 8, 9 or 10, or       *)
(*   v(c4) = 2, v(c6) = 3 and v(Delta) >= 7. The Kodaira symbol ec_kodaira   *)
(*   follows, and so does Ogg's formula f + m = v(Delta_min) + 1             *)
(*   (EC_OGG_FORMULA_5), with m from Kodaira's table.                        *)
(* * ec_conductor_away6 is the prime-to-6 part of the conductor. Examples:   *)
(*   the Frey curve (the product of the primes >= 5 dividing abc), the       *)
(*   curve y^2 = x^3 - 432 p^2 of Sylvester's theorem (type IV at p, p^2),   *)
(*   y^2 = x^3 - 25x (type I0* at 5, 25) and y^2 = x^3 + 50x + 250 (types    *)
(*   I1* at 5 and I1 at 7, 175).                                             *)
(* ========================================================================= *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/sylvester.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_kodaira_iface = !the_interface;;
let ellport_kodaira_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The p-adic valuation rat_pord of a nonzero p-integral rational: the       *)
(* largest k with rat_pmult p k x, and its basic properties.                 *)
(* ------------------------------------------------------------------------- *)

let rat_pord = new_definition
 `rat_pord p x = @k. rat_pmult p k x /\ ~rat_pmult p (k + 1) x`;;

let KODPORD_PMULT_NEG_EQ = prove
 (`!p k x. rat_pmult p k (--x) <=> rat_pmult p k x`,
  MESON_TAC[RAT_PMULT_NEG; REAL_NEG_NEG]);;

let KODPORD_PMULT_PINT = prove
 (`!p k x. prime p /\ rat_pmult p k x ==> rat_pint p x`,
  MESON_TAC[RAT_PMULT_MONO; RAT_PMULT_0; LE_0]);;

let KODPORD_EXISTS = prove
 (`!p x. prime p /\ rat_pint p x /\ ~(x = &0)
         ==> ?k. rat_pmult p k x /\ ~rat_pmult p (k + 1) x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`p:num`; `x:real`] RAT_PINT_BOUND) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[RAT_PINT_RATIONAL]; ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [num_WOP] THEN REWRITE_TAC[GSYM rat_pmult] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `n - 1` THEN
  SUBGOAL_THEN `~(n = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN ASM_MESON_TAC[RAT_PMULT_0]; ALL_TAC] THEN
  ASM_SIMP_TAC[SUB_ADD; LE_1] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC);;

let KODPORD_UNIQUE = prove
 (`!p j k x. prime p /\ rat_pmult p j x /\ ~rat_pmult p (j + 1) x /\
             rat_pmult p k x /\ ~rat_pmult p (k + 1) x
             ==> j = k`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(ARITH_RULE
   `~((j:num) + 1 <= k) /\ ~(k + 1 <= j) ==> j = k`) THEN
  ASM_MESON_TAC[RAT_PMULT_MONO]);;

let KODPORD_PMULT_PPOW_MUL = prove
 (`!p j k x. prime p
             ==> (rat_pmult p (j + k) (&p pow j * x) <=> rat_pmult p k x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rat_pmult] THEN AP_TERM_TAC THEN
  SUBGOAL_THEN `~(&p pow j = &0)` MP_TAC THENL
   [MATCH_MP_TAC REAL_POW_NZ THEN REWRITE_TAC[REAL_OF_NUM_EQ] THEN
    ASM_MESON_TAC[PRIME_0];
    REWRITE_TAC[REAL_POW_ADD] THEN CONV_TAC REAL_FIELD]);;

let KODPORD_DECOMP = prove
 (`!p x. prime p /\ rat_pint p x /\ ~(x = &0)
         ==> ?k u. rat_pint p u /\ ~rat_pmult p 1 u /\ x = &p pow k * u`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`p:num`; `x:real`] KODPORD_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `k:num` THEN STRIP_TAC THEN EXISTS_TAC `x / &p pow k` THEN
  SUBGOAL_THEN `~(&p pow k = &0)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_NZ THEN REWRITE_TAC[REAL_OF_NUM_EQ] THEN
    ASM_MESON_TAC[PRIME_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `x = &p pow k * x / &p pow k` ASSUME_TAC THENL
   [UNDISCH_TAC `~(&p pow k = &0)` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[GSYM rat_pmult]; ALL_TAC] THEN
  CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM ACCEPT_TAC] THEN
  FIRST_X_ASSUM(fun th ->
   UNDISCH_TAC `~rat_pmult p (k + 1) x` THEN
   GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o RAND_CONV) [th]) THEN
  ASM_SIMP_TAC[KODPORD_PMULT_PPOW_MUL]);;

let KODPORD_UNIT_PROD = prove
 (`!p u v. prime p /\ rat_pint p u /\ ~rat_pmult p 1 u /\
           rat_pint p v /\ ~rat_pmult p 1 v
           ==> rat_pint p (u * v) /\ ~rat_pmult p 1 (u * v)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[RAT_PMULT_1] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RAT_PINT_MUL] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`p:num`; `v:real`] RAT_PINT_INV) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  UNDISCH_TAC `~rat_pint p (u / &p)` THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN `u / &p = (u * v) / &p * inv v` SUBST1_TAC THENL
   [UNDISCH_TAC `~(v = &0)` THEN CONV_TAC REAL_FIELD;
    ASM_SIMP_TAC[RAT_PINT_MUL]]);;

let KODPORD_NUM_UNIT = prove
 (`!p n. prime p /\ ~(p divides n) ==> ~rat_pmult p 1 (&n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[RAT_PMULT_1] THEN
  MP_TAC(SPECL [`p:num`; `&n:int`; `&1:int`] RAT_PINT_LOWEST_P) THEN
  ASM_REWRITE_TAC[INT_COPRIME_1; INT_OF_NUM_EQ; ARITH_EQ] THEN
  REWRITE_TAC[int_of_num_th; REAL_DIV_1] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_REWRITE_TAC[GSYM num_divides]);;

let RAT_PORD = prove
 (`!p x. prime p /\ rat_pint p x /\ ~(x = &0)
        ==> rat_pmult p (rat_pord p x) x /\
            ~rat_pmult p (rat_pord p x + 1) x`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o SELECT_RULE o MATCH_MP KODPORD_EXISTS) THEN
  REWRITE_TAC[rat_pord]);;

let RAT_PORD_UNIQUE = prove
 (`!p k x. prime p /\ rat_pmult p k x /\ ~rat_pmult p (k + 1) x
          ==> rat_pord p x = k`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(SPECL [`p:num`; `rat_pord p x`; `k:num`; `x:real`]
    KODPORD_UNIQUE) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RAT_PORD THEN
  ASM_MESON_TAC[KODPORD_PMULT_PINT; RAT_PMULT_NONZERO; PRIME_1]);;

let RAT_PMULT_PORD = prove
 (`!p k x. prime p /\ rat_pint p x /\ ~(x = &0)
          ==> (rat_pmult p k x <=> k <= rat_pord p x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`p:num`; `x:real`] RAT_PORD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN EQ_TAC THEN DISCH_TAC THENL
   [ASM_MESON_TAC[RAT_PMULT_MONO; ARITH_RULE
     `~((k:num) <= a) ==> a + 1 <= k`];
    ASM_MESON_TAC[RAT_PMULT_MONO]]);;

let RAT_PORD_EQ = prove
 (`!p x n. prime p /\ rat_pint p x /\ ~(x = &0)
           ==> (rat_pord p x = n <=>
                rat_pmult p n x /\ ~rat_pmult p (n + 1) x)`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[RAT_PORD];
    ASM_MESON_TAC[RAT_PORD_UNIQUE]]);;

let RAT_PORD_EQ_0 = prove
 (`!p x. prime p /\ rat_pint p x /\ ~(x = &0)
        ==> (rat_pord p x = 0 <=> ~rat_pmult p 1 x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`p:num`; `1`; `x:real`] RAT_PMULT_PORD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ARITH_TAC);;

let KODPORD_PPOW_UNIT = prove
 (`!p k u. prime p /\ rat_pint p u /\ ~rat_pmult p 1 u
           ==> rat_pord p (&p pow k * u) = k`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RAT_PORD_UNIQUE THEN
  GEN_REWRITE_TAC (RAND_CONV o LAND_CONV o RATOR_CONV o RAND_CONV)
   [ARITH_RULE `(k:num) = k + 0`] THEN
  ASM_SIMP_TAC[KODPORD_PMULT_PPOW_MUL; RAT_PMULT_0]);;

let RAT_PORD_MUL = prove
 (`!p x y. prime p /\ rat_pint p x /\ rat_pint p y /\
          ~(x = &0) /\ ~(y = &0)
          ==> rat_pord p (x * y) = rat_pord p x + rat_pord p y`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`p:num`; `y:real`] KODPORD_DECOMP) THEN
  MP_TAC(SPECL [`p:num`; `x:real`] KODPORD_DECOMP) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`a:num`; `u:real`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
  MAP_EVERY X_GEN_TAC [`b:num`; `v:real`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
  ASM_SIMP_TAC[KODPORD_PPOW_UNIT] THEN
  SUBGOAL_THEN `(&p pow a * u) * &p pow b * v = &p pow (a + b) * (u * v)`
  SUBST1_TAC THENL
   [REWRITE_TAC[REAL_POW_ADD] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[KODPORD_PPOW_UNIT; KODPORD_UNIT_PROD]);;

let RAT_PORD_POW = prove
 (`!p x n. prime p /\ rat_pint p x /\ ~(x = &0)
          ==> rat_pord p (x pow n) = n * rat_pord p x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN SPEC_TAC(`n:num`,`n:num`) THEN
  INDUCT_TAC THEN REWRITE_TAC[real_pow; MULT_CLAUSES] THENL
   [MP_TAC(SPECL [`p:num`; `0`; `&1:real`] KODPORD_PPOW_UNIT) THEN
    REWRITE_TAC[real_pow; REAL_MUL_LID] THEN DISCH_THEN MATCH_MP_TAC THEN
    SUBGOAL_THEN `~(p = 1)` ASSUME_TAC THENL
     [ASM_MESON_TAC[PRIME_1]; ALL_TAC] THEN
    ASM_SIMP_TAC[RAT_PINT_NUM; KODPORD_NUM_UNIT; DIVIDES_ONE];
    ASM_SIMP_TAC[RAT_PORD_MUL; RAT_PINT_POW; REAL_POW_NZ] THEN ARITH_TAC]);;

let RAT_PORD_NEG = prove
 (`!p x. rat_pord p (--x) = rat_pord p x`,
  REWRITE_TAC[rat_pord; KODPORD_PMULT_NEG_EQ]);;

let RAT_PORD_ADD_LT = prove
 (`!p x y. prime p /\ rat_pint p x /\ rat_pint p y /\ ~(x = &0) /\
          (y = &0 \/ rat_pord p x < rat_pord p y)
          ==> ~(x + y = &0) /\ rat_pord p (x + y) = rat_pord p x`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `y = &0` THENL
   [ASM_SIMP_TAC[REAL_ADD_RID]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`p:num`; `x:real`] RAT_PORD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `rat_pmult p (rat_pord p x + 1) y` ASSUME_TAC THENL
   [MP_TAC(SPECL [`p:num`; `rat_pord p x + 1`; `y:real`] RAT_PMULT_PORD) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `a = rat_pord p x` THEN
  SUBGOAL_THEN `~rat_pmult p (a + 1) (x + y)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(SPECL [`p:num`; `(a:num) + 1`; `x + y`; `y:real`]
      RAT_PMULT_SUB) THEN
    ASM_REWRITE_TAC[REAL_ARITH `(x + y) - y = x`];
    ALL_TAC] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[RAT_PMULT_NONZERO; PRIME_1]; ALL_TAC] THEN
  MATCH_MP_TAC RAT_PORD_UNIQUE THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC RAT_PMULT_ADD THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC RAT_PMULT_MONO THEN EXISTS_TAC `(a:num) + 1` THEN
  ASM_REWRITE_TAC[] THEN ARITH_TAC);;

let RAT_PORD_ADD_GE = prove
 (`!p x y. prime p /\ rat_pint p x /\ rat_pint p y /\
          ~(x = &0) /\ ~(y = &0) /\ ~(x + y = &0)
          ==> MIN (rat_pord p x) (rat_pord p y) <= rat_pord p (x + y)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`p:num`; `MIN (rat_pord p x) (rat_pord p y)`; `x + y`]
    RAT_PMULT_PORD) THEN
  ASM_SIMP_TAC[RAT_PINT_ADD] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC RAT_PMULT_ADD THEN ASM_SIMP_TAC[RAT_PMULT_PORD] THEN
  ARITH_TAC);;

let RAT_PORD_NUM = prove
 (`!p n. prime p /\ ~(p divides n) ==> rat_pord p (&n) = 0`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RAT_PORD_UNIQUE THEN
  ASM_SIMP_TAC[RAT_PMULT_NUM; ADD_CLAUSES; KODPORD_NUM_UNIT]);;

let RAT_PORD_PRIME_POW = prove
 (`!p k. prime p ==> rat_pord p (&p pow k) = k`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`p:num`; `k:num`; `&1:real`] KODPORD_PPOW_UNIT) THEN
  REWRITE_TAC[REAL_MUL_RID] THEN DISCH_THEN MATCH_MP_TAC THEN
  SUBGOAL_THEN `~(p = 1)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_1]; ALL_TAC] THEN
  ASM_SIMP_TAC[RAT_PINT_NUM; KODPORD_NUM_UNIT; DIVIDES_ONE]);;

(* Multiplying by a p-unit preserves the valuation. The hypothesis           *)
(* ~(u = &0) is needed, since inv(&0) = &0 is p-integral.                    *)

let RAT_PORD_UNIT_MUL = prove
 (`!p u x. prime p /\ rat_pint p u /\ rat_pint p (inv u) /\ ~(u = &0) /\
           rat_pint p x /\ ~(x = &0)
           ==> rat_pord p (u * x) = rat_pord p x`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RAT_PORD_MUL] THEN
  MATCH_MP_TAC(ARITH_RULE `a = 0 ==> (a:num) + b = b`) THEN
  ASM_SIMP_TAC[RAT_PORD_EQ_0] THEN
  MP_TAC(SPECL [`p:num`; `1`] KODPORD_NUM_UNIT) THEN
  ASM_REWRITE_TAC[DIVIDES_ONE; RAT_PMULT_1] THEN
  ANTS_TAC THENL [ASM_MESON_TAC[PRIME_1]; ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `(b ==> a) ==> ~a ==> ~b`) THEN DISCH_TAC THEN
  SUBGOAL_THEN `&1 / &p = u / &p * inv u` SUBST1_TAC THENL
   [UNDISCH_TAC `~(u = &0)` THEN CONV_TAC REAL_FIELD;
    ASM_SIMP_TAC[RAT_PINT_MUL]]);;

let RAT_PINT_DIV_PORD = prove
 (`!p x y. prime p /\ rat_pint p x /\ rat_pint p y /\
          ~(x = &0) /\ ~(y = &0)
          ==> (rat_pint p (x / y) <=> rat_pord p y <= rat_pord p x)`,
  REPEAT STRIP_TAC THEN EQ_TAC THEN DISCH_TAC THENL
   [MP_TAC(SPECL [`p:num`; `rat_pord p y`; `x:real`] RAT_PMULT_PORD) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN `x = x / y * y` SUBST1_TAC THENL
     [UNDISCH_TAC `~(y = &0)` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    GEN_REWRITE_TAC LAND_CONV [ARITH_RULE `(k:num) = 0 + k`] THEN
    MATCH_MP_TAC RAT_PMULT_MUL THEN ASM_SIMP_TAC[RAT_PMULT_0; RAT_PORD];
    ALL_TAC] THEN
  MP_TAC(SPECL [`p:num`; `y:real`] KODPORD_DECOMP) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`b:num`; `v:real`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
  SUBGOAL_THEN `rat_pmult p b x` MP_TAC THENL
   [ASM_SIMP_TAC[RAT_PMULT_PORD] THEN ASM_MESON_TAC[KODPORD_PPOW_UNIT];
    ALL_TAC] THEN
  MP_TAC(SPECL [`p:num`; `v:real`] RAT_PINT_INV) THEN
  ASM_REWRITE_TAC[GSYM RAT_PMULT_1] THEN
  STRIP_TAC THEN REWRITE_TAC[rat_pmult] THEN DISCH_TAC THEN
  SUBGOAL_THEN `x / (&p pow b * v) = x / &p pow b * inv v` SUBST1_TAC THENL
   [REWRITE_TAC[real_div; REAL_INV_MUL] THEN REAL_ARITH_TAC;
    ASM_SIMP_TAC[RAT_PINT_MUL]]);;

(* ------------------------------------------------------------------------- *)
(* The short model y^2 = x^3 - 27 c4 x - 54 c6 of a rational curve, and      *)
(* minimality criteria: a p-integral model with p^4 not dividing c4 or       *)
(* p^12 not dividing Delta is p-minimal; for p >= 5 these conditions (or     *)
(* the same with p^6 and c6) are also necessary.                             *)
(* ------------------------------------------------------------------------- *)

let KODSHORT_RATIONAL = prove
 (`!a1 a2 a3 a4 a6.
        rational a1 /\ rational a2 /\ rational a3 /\
        rational a4 /\ rational a6
        ==> rational(ec_b2(rational_field,a1,a2,a3,a4,a6)) /\
            rational(ec_c4(rational_field,a1,a2,a3,a4,a6)) /\
            rational(ec_c6(rational_field,a1,a2,a3,a4,a6))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[ec_b2; ec_b4; ec_b6; ec_c4; ec_c6;
              RATIONAL_FIELD_CLAUSES; RATIONAL_FIELD_OPS] THEN
  RATIONAL_TAC);;

let KODSHORT_COV = prove
 (`!a1 a2 a3 a4 a6 u.
        rational a1 /\ rational a2 /\ rational a3 /\
        rational a4 /\ rational a6 /\ rational u /\ ~(u = &0)
        ==> ec_cov(rational_field,a1,a2,a3,a4,a6)
             (u / &6,--(ec_b2(rational_field,a1,a2,a3,a4,a6)) / &12,
              --a1 / &2,(a1 pow 3 + &4 * a1 * a2 - &12 * a3) / &24) =
            (rational_field,&0,&0,&0,
             --(&27) * ec_c4(rational_field,a1,a2,a3,a4,a6) / u pow 4,
             --(&54) * ec_c6(rational_field,a1,a2,a3,a4,a6) / u pow 6)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[ec_cov; ec_b2; ec_c4; ec_c6; ec_b4; ec_b6; PAIR_EQ;
              RATIONAL_FIELD_CLAUSES] THEN
  ASM_SIMP_TAC[RATIONAL_FIELD_OPS; RATIONAL_CLOSED] THEN
  REPEAT CONJ_TAC THEN UNDISCH_TAC `~(u = &0)` THEN CONV_TAC REAL_FIELD);;

let EC_COV_SHORT = prove
 (`!a1 a2 a3 a4 a6.
        rational a1 /\ rational a2 /\ rational a3 /\
        rational a4 /\ rational a6
        ==> ec_cov(rational_field,a1,a2,a3,a4,a6)
             (inv(&6),--(ec_b2(rational_field,a1,a2,a3,a4,a6)) / &12,
              --a1 / &2,(a1 pow 3 + &4 * a1 * a2 - &12 * a3) / &24) =
            (rational_field,&0,&0,&0,
             --(&27) * ec_c4(rational_field,a1,a2,a3,a4,a6),
             --(&54) * ec_c6(rational_field,a1,a2,a3,a4,a6))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[ec_cov; ec_b2; ec_c4; ec_c6; ec_b4; ec_b6; PAIR_EQ;
              RATIONAL_FIELD_CLAUSES] THEN
  SIMP_TAC[RATIONAL_FIELD_OPS; RATIONAL_CLOSED] THEN
  REWRITE_TAC[real_div; REAL_POW_INV; REAL_INV_INV] THEN
  REPEAT CONJ_TAC THEN CONV_TAC REAL_RING);;

let EC_SHORT_MODEL = prove
 (`!a1 a2 a3 a4 a6.
        rational a1 /\ rational a2 /\ rational a3 /\
        rational a4 /\ rational a6
        ==> ec_rational_model (a1,a2,a3,a4,a6)
             (&0,&0,&0,--(&27) * ec_c4(rational_field,a1,a2,a3,a4,a6),
              --(&54) * ec_c6(rational_field,a1,a2,a3,a4,a6))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ec_rational_model] THEN
  MAP_EVERY EXISTS_TAC
   [`inv(&6)`; `--(ec_b2(rational_field,a1,a2,a3,a4,a6)) / &12`;
    `--a1 / &2`; `(a1 pow 3 + &4 * a1 * a2 - &12 * a3) / &24`] THEN
  ASM_SIMP_TAC[EC_COV_SHORT; REAL_INV_EQ_0; REAL_OF_NUM_EQ; ARITH_EQ] THEN
  MP_TAC(SPEC_ALL KODSHORT_RATIONAL) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN RATIONAL_TAC);;

let EC_PMINIMAL_C4_DISC = prove
 (`!p a1 a2 a3 a4 a6.
        prime p /\
        rat_pint p a1 /\ rat_pint p a2 /\ rat_pint p a3 /\
        rat_pint p a4 /\ rat_pint p a6 /\
        ~(rat_pmult p 4 (ec_c4(rational_field,a1,a2,a3,a4,a6)) /\
          rat_pmult p 12 (ec_disc(rational_field,a1,a2,a3,a4,a6)))
        ==> ec_pminimal p (a1,a2,a3,a4,a6)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[ec_pminimal] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `rational a1 /\ rational a2 /\ rational a3 /\
                rational a4 /\ rational a6`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[RAT_PINT_RATIONAL]; ALL_TAC] THEN
  MP_TAC(SPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`;
                `u:real`; `r:real`; `s:real`; `t:real`;
                `b1:real`; `b2:real`; `b3:real`; `b4:real`; `b6:real`]
    EC_RATIONAL_COV_INVARIANTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`p:num`; `b1:real`; `b2:real`; `b3:real`; `b4:real`;
                `b6:real`] EC_REDUCE_C4) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(SPECL [`p:num`; `b1:real`; `b2:real`; `b3:real`; `b4:real`;
                `b6:real`] EC_REDUCE_DISC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(SPECL [`p:num`; `u:real`] RAT_PMULT_UNIT_CASES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THENL
   [UNDISCH_TAC
     `~(rat_pmult p 4 (ec_c4(rational_field,a1,a2,a3,a4,a6)) /\
        rat_pmult p 12 (ec_disc(rational_field,a1,a2,a3,a4,a6)))` THEN
    MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN
    SUBGOAL_THEN
     `ec_c4(rational_field,a1,a2,a3,a4,a6) =
      ec_c4(rational_field,b1,b2,b3,b4,b6) * u pow 4 /\
      ec_disc(rational_field,a1,a2,a3,a4,a6) =
      ec_disc(rational_field,b1,b2,b3,b4,b6) * u pow 12`
    (CONJUNCTS_THEN SUBST1_TAC) THENL
     [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `~(u = &0)` THEN
      CONV_TAC REAL_FIELD;
      ALL_TAC] THEN
    CONJ_TAC THEN MATCH_MP_TAC RAT_PMULT_MONO THENL
     [EXISTS_TAC `0 + 4 * 1`; EXISTS_TAC `0 + 12 * 1`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THEN TRY ARITH_TAC THEN
    MATCH_MP_TAC RAT_PMULT_MUL THEN ASM_REWRITE_TAC[RAT_PMULT_0] THEN
    MATCH_MP_TAC RAT_PMULT_POW THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `k:num` THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `ec_disc(rational_field,a1,a2,a3,a4,a6) / u pow 12 =
                  ec_disc(rational_field,a1,a2,a3,a4,a6) * inv u pow 12`
    SUBST1_TAC THENL [REWRITE_TAC[real_div; REAL_POW_INV]; ALL_TAC] THEN
    GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV) [ARITH_RULE `k = k + 0`] THEN
    MATCH_MP_TAC RAT_PMULT_MUL THEN ASM_REWRITE_TAC[RAT_PMULT_0] THEN
    ASM_SIMP_TAC[RAT_PINT_POW]]);;

let KODSHORT_PRIME_23 = prove
 (`!p m n. prime p /\ 5 <= p ==> ~(p divides 2 EXP m * 3 EXP n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[PRIME_DIVPROD_EQ; PRIME_DIVEXP_EQ] THEN
  SUBGOAL_THEN `~(p divides 2) /\ ~(p divides 3)`
   (fun th -> REWRITE_TAC[th]) THEN
  CONJ_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN
  ASM_ARITH_TAC);;

let KODSHORT_PRIME_NDIV = prove
 (`!p. prime p /\ 5 <= p ==> ~(p divides 1728) /\ ~(p divides 6 EXP 12)`,
  GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `1728 = 2 EXP 6 * 3 EXP 3 /\ 6 EXP 12 = 2 EXP 12 * 3 EXP 12`
   (fun th -> ONCE_REWRITE_TAC[th])
  THENL [CONV_TAC NUM_REDUCE_CONV; ASM_SIMP_TAC[KODSHORT_PRIME_23]]);;

let KODSHORT_C6 = prove
 (`!p a1 a2 a3 a4 a6.
        prime p /\
        rat_pint p a1 /\ rat_pint p a2 /\ rat_pint p a3 /\
        rat_pint p a4 /\ rat_pint p a6 /\
        rat_pmult p 4 (ec_c4(rational_field,a1,a2,a3,a4,a6)) /\
        rat_pmult p 12 (ec_disc(rational_field,a1,a2,a3,a4,a6))
        ==> rat_pmult p 6 (ec_c6(rational_field,a1,a2,a3,a4,a6))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `rational a1 /\ rational a2 /\ rational a3 /\
                rational a4 /\ rational a6`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[RAT_PINT_RATIONAL]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL KODSHORT_RATIONAL) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `rat_pmult p 12 (ec_c6(rational_field,a1,a2,a3,a4,a6) pow 2)`
  MP_TAC THENL
   [MP_TAC(ISPECL [`rational_field`; `a1:real`; `a2:real`; `a3:real`;
                   `a4:real`; `a6:real`] EC_C_RELATION) THEN
    ASM_REWRITE_TAC[IN_RATIONAL_FIELD; RATIONAL_FIELD_CLAUSES;
                    RATIONAL_FIELD_OPS] THEN
    DISCH_THEN(SUBST1_TAC o MATCH_MP (REAL_ARITH
     `a * d = c4 - c6 pow 2 ==> c6 pow 2 = c4 - a * d`)) THEN
    RAT_PMULT_TAC `0` (ASSUME `prime p`)
     [ASSUME `rat_pmult p 4 (ec_c4(rational_field,a1,a2,a3,a4,a6))`;
      ASSUME `rat_pmult p 12 (ec_disc(rational_field,a1,a2,a3,a4,a6))`];
    ALL_TAC] THEN
  REWRITE_TAC[rat_pmult] THEN
  SUBGOAL_THEN `ec_c6(rational_field,a1,a2,a3,a4,a6) pow 2 / &p pow 12 =
                (ec_c6(rational_field,a1,a2,a3,a4,a6) / &p pow 6) pow 2`
  SUBST1_TAC THENL
   [REWRITE_TAC[REAL_POW_DIV; REAL_POW_POW] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  MP_TAC(SPECL [`p:num`; `ec_c6(rational_field,a1,a2,a3,a4,a6) / &p pow 6`;
                `2`] RAT_PINT_POW_REV) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ARITH_EQ] THEN RATIONAL_TAC; MESON_TAC[]]);;

let KODSHORT_DISC = prove
 (`!p a1 a2 a3 a4 a6.
        prime p /\ 5 <= p /\
        rat_pint p a1 /\ rat_pint p a2 /\ rat_pint p a3 /\
        rat_pint p a4 /\ rat_pint p a6 /\
        rat_pmult p 4 (ec_c4(rational_field,a1,a2,a3,a4,a6)) /\
        rat_pmult p 6 (ec_c6(rational_field,a1,a2,a3,a4,a6))
        ==> rat_pmult p 12 (ec_disc(rational_field,a1,a2,a3,a4,a6))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `rational a1 /\ rational a2 /\ rational a3 /\
                rational a4 /\ rational a6`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[RAT_PINT_RATIONAL]; ALL_TAC] THEN
  MP_TAC(SPECL [`p:num`; `12`; `1728`;
                `ec_disc(rational_field,a1,a2,a3,a4,a6)`]
    RAT_PMULT_COPRIME_MUL) THEN
  ASM_SIMP_TAC[KODSHORT_PRIME_NDIV] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`rational_field`; `a1:real`; `a2:real`; `a3:real`;
                 `a4:real`; `a6:real`] EC_C_RELATION) THEN
  ASM_REWRITE_TAC[IN_RATIONAL_FIELD; RATIONAL_FIELD_CLAUSES;
                  RATIONAL_FIELD_OPS] THEN
  DISCH_THEN SUBST1_TAC THEN
  RAT_PMULT_TAC `0` (ASSUME `prime p`)
   [ASSUME `rat_pmult p 4 (ec_c4(rational_field,a1,a2,a3,a4,a6))`;
    ASSUME `rat_pmult p 6 (ec_c6(rational_field,a1,a2,a3,a4,a6))`]);;

let KODSHORT_PMULT_DIV_POW = prove
 (`!p k n x. rat_pmult p k (x / &p pow n) <=> rat_pmult p (k + n) x`,
  REWRITE_TAC[rat_pmult; real_div; REAL_POW_ADD; REAL_INV_MUL] THEN
  REWRITE_TAC[REAL_MUL_AC]);;

let KODSHORT_PMULT_UNBOUNDED = prove
 (`!p x d. prime p /\ rat_pint p x /\ ~(x = &0) /\ ~(d = 0)
           ==> ~(!k. rat_pmult p k x ==> rat_pmult p (k + d) x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `!n. rat_pmult p n x` ASSUME_TAC THENL
   [INDUCT_TAC THEN ASM_REWRITE_TAC[RAT_PMULT_0] THEN
    MATCH_MP_TAC RAT_PMULT_MONO THEN EXISTS_TAC `n + d:num` THEN
    ASM_SIMP_TAC[] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `rational x` ASSUME_TAC THENL
   [ASM_MESON_TAC[RAT_PINT_RATIONAL]; ALL_TAC] THEN
  MP_TAC(SPECL [`p:num`; `x:real`] RAT_PINT_BOUND) THEN
  ASM_SIMP_TAC[GSYM rat_pmult]);;

let EC_PMINIMAL_5 = prove
 (`!p a1 a2 a3 a4 a6.
        prime p /\ 5 <= p /\
        rat_pint p a1 /\ rat_pint p a2 /\ rat_pint p a3 /\
        rat_pint p a4 /\ rat_pint p a6 /\
        ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0)
        ==> (ec_pminimal p (a1,a2,a3,a4,a6) <=>
             ~(rat_pmult p 4 (ec_c4(rational_field,a1,a2,a3,a4,a6)) /\
               rat_pmult p 6 (ec_c6(rational_field,a1,a2,a3,a4,a6))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN EQ_TAC THENL
   [ALL_TAC;
    DISCH_TAC THEN MATCH_MP_TAC EC_PMINIMAL_C4_DISC THEN
    ASM_MESON_TAC[KODSHORT_C6]] THEN
  SUBGOAL_THEN `rational a1 /\ rational a2 /\ rational a3 /\
                rational a4 /\ rational a6`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[RAT_PINT_RATIONAL]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL KODSHORT_RATIONAL) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`p:num`; `a1:real`; `a2:real`; `a3:real`; `a4:real`;
                `a6:real`] EC_REDUCE_DISC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN `~(&p:real = &0) /\ ~(p = 1)` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_EQ] THEN ASM_MESON_TAC[PRIME_0; PRIME_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `rational(&p / &6) /\
    rational(--(ec_b2(rational_field,a1,a2,a3,a4,a6)) / &12) /\
    rational(--a1 / &2) /\
    rational((a1 pow 3 + &4 * a1 * a2 - &12 * a3) / &24) /\
    ~(&p / &6 = &0)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [RATIONAL_TAC; RATIONAL_TAC; RATIONAL_TAC; RATIONAL_TAC;
      ASM_REWRITE_TAC[REAL_DIV_EQ_0; REAL_OF_NUM_EQ; ARITH_EQ]];
    ALL_TAC] THEN
  MP_TAC(SPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`;
                `&p:real`] KODSHORT_COV) THEN
  ASM_REWRITE_TAC[RATIONAL_NUM] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`;
                `&p / &6`;
                `--(ec_b2(rational_field,a1,a2,a3,a4,a6)) / &12`;
                `--a1 / &2`; `(a1 pow 3 + &4 * a1 * a2 - &12 * a3) / &24`;
                `&0`; `&0`; `&0`;
                `--(&27) * ec_c4(rational_field,a1,a2,a3,a4,a6) / &p pow 4`;
                `--(&54) * ec_c6(rational_field,a1,a2,a3,a4,a6) / &p pow 6`]
    EC_RATIONAL_COV_INVARIANTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  REWRITE_TAC[ec_pminimal] THEN DISCH_THEN(MP_TAC o last o CONJUNCTS) THEN
  MATCH_MP_TAC(TAUT `(q ==> ~p) ==> p ==> ~q`) THEN STRIP_TAC THEN
  DISCH_THEN(MP_TAC o SPECL
   [`&p / &6`; `--(ec_b2(rational_field,a1,a2,a3,a4,a6)) / &12`;
    `--a1 / &2`; `(a1 pow 3 + &4 * a1 * a2 - &12 * a3) / &24`;
    `&0`; `&0`; `&0`;
    `--(&27) * ec_c4(rational_field,a1,a2,a3,a4,a6) / &p pow 4`;
    `--(&54) * ec_c6(rational_field,a1,a2,a3,a4,a6) / &p pow 6`]) THEN
  ASM_REWRITE_TAC[NOT_IMP] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[RAT_PINT_NUM] THEN
    CONJ_TAC THEN MATCH_MP_TAC RAT_PINT_MUL THEN
    ASM_SIMP_TAC[RAT_PINT_NEG; RAT_PINT_NUM; GSYM rat_pmult];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!k. rat_pmult p k
         (ec_disc(rational_field,a1,a2,a3,a4,a6) / (&p / &6) pow 12) <=>
        rat_pmult p (k + 12) (ec_disc(rational_field,a1,a2,a3,a4,a6))`
  (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN
    SUBGOAL_THEN
     `ec_disc(rational_field,a1,a2,a3,a4,a6) / (&p / &6) pow 12 =
      &(6 EXP 12) * ec_disc(rational_field,a1,a2,a3,a4,a6) / &p pow 12`
    SUBST1_TAC THENL
     [REWRITE_TAC[GSYM REAL_OF_NUM_POW] THEN
      UNDISCH_TAC `~(&p:real = &0)` THEN CONV_TAC REAL_FIELD;
      ASM_SIMP_TAC[RAT_PMULT_COPRIME_MUL; KODSHORT_PRIME_NDIV;
                   KODSHORT_PMULT_DIV_POW]];
    ALL_TAC] THEN
  MATCH_MP_TAC KODSHORT_PMULT_UNBOUNDED THEN
  ASM_REWRITE_TAC[ARITH_EQ]);;

let EC_PMINIMAL_5_DISC = prove
 (`!p a1 a2 a3 a4 a6.
        prime p /\ 5 <= p /\
        rat_pint p a1 /\ rat_pint p a2 /\ rat_pint p a3 /\
        rat_pint p a4 /\ rat_pint p a6 /\
        ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0)
        ==> (ec_pminimal p (a1,a2,a3,a4,a6) <=>
             ~(rat_pmult p 4 (ec_c4(rational_field,a1,a2,a3,a4,a6)) /\
               rat_pmult p 12 (ec_disc(rational_field,a1,a2,a3,a4,a6))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL EC_PMINIMAL_5) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN
  ASM_MESON_TAC[KODSHORT_C6; KODSHORT_DISC]);;

(* ------------------------------------------------------------------------- *)
(* Existence and uniqueness of p-minimal models; reduction types of a curve  *)
(* read off from a p-minimal model; finiteness of the bad primes.            *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Rational models: nonzero discriminant, symmetry, and the p-minimality     *)
(* conditions of two p-minimal models of the same curve agree.               *)
(* ------------------------------------------------------------------------- *)

let KODMIN_MODEL_DISC = prove
 (`!a1 a2 a3 a4 a6 b1 b2 b3 b4 b6.
        rational a1 /\ rational a2 /\ rational a3 /\
        rational a4 /\ rational a6 /\
        ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0) /\
        ec_rational_model (a1,a2,a3,a4,a6) (b1,b2,b3,b4,b6)
        ==> rational b1 /\ rational b2 /\ rational b3 /\
            rational b4 /\ rational b6 /\
            ~(ec_disc(rational_field,b1,b2,b3,b4,b6) = &0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ec_rational_model] THEN STRIP_TAC THEN
  SUBGOAL_THEN `rational b1 /\ rational b2 /\ rational b3 /\
                rational b4 /\ rational b6`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`;
                  `u:real`; `r:real`; `s:real`; `t:real`]
      EC_COV_RATIONAL) THEN
    ASM_REWRITE_TAC[PAIR_EQ] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`;
                `u:real`; `r:real`; `s:real`; `t:real`;
                `b1:real`; `b2:real`; `b3:real`; `b4:real`; `b6:real`]
    EC_RATIONAL_COV_INVARIANTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  ASM_REWRITE_TAC[REAL_DIV_EQ_0; REAL_POW_EQ_0]);;

let KODMIN_MODEL_SYM = prove
 (`!a1 a2 a3 a4 a6 b1 b2 b3 b4 b6.
        rational a1 /\ rational a2 /\ rational a3 /\
        rational a4 /\ rational a6 /\
        ec_rational_model (a1,a2,a3,a4,a6) (b1,b2,b3,b4,b6)
        ==> ec_rational_model (b1,b2,b3,b4,b6) (a1,a2,a3,a4,a6)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN
    MP_TAC(MATCH_MP EC_RATIONAL_MODEL_TRANS th)) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  MATCH_MP_TAC EC_RATIONAL_MODEL_REFL THEN ASM_REWRITE_TAC[]);;

let KODMIN_PMINIMAL_PINT = prove
 (`!p a1 a2 a3 a4 a6.
        ec_pminimal p (a1,a2,a3,a4,a6)
        ==> rat_pint p a1 /\ rat_pint p a2 /\ rat_pint p a3 /\
            rat_pint p a4 /\ rat_pint p a6`,
  SIMP_TAC[ec_pminimal]);;

let KODMIN_PMINIMAL_PMULT = prove
 (`!p a1 a2 a3 a4 a6 b1 b2 b3 b4 b6.
        ec_pminimal p (a1,a2,a3,a4,a6) /\ ec_pminimal p (b1,b2,b3,b4,b6) /\
        ec_rational_model (a1,a2,a3,a4,a6) (b1,b2,b3,b4,b6)
        ==> !k. rat_pmult p k (ec_disc(rational_field,a1,a2,a3,a4,a6)) <=>
                rat_pmult p k (ec_disc(rational_field,b1,b2,b3,b4,b6))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`;
                `b1:real`; `b2:real`; `b3:real`; `b4:real`; `b6:real`]
    KODMIN_MODEL_SYM) THEN
  MP_TAC(SPECL [`p:num`; `a1:real`; `a2:real`; `a3:real`; `a4:real`;
                `a6:real`] KODMIN_PMINIMAL_PINT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ANTS_TAC THENL [ASM_MESON_TAC[RAT_PINT_RATIONAL]; ALL_TAC] THEN
  UNDISCH_TAC `ec_rational_model (a1,a2,a3,a4,a6) (b1,b2,b3,b4,b6)` THEN
  UNDISCH_TAC `ec_pminimal p (b1,b2,b3,b4,b6)` THEN
  UNDISCH_TAC `ec_pminimal p (a1,a2,a3,a4,a6)` THEN
  REWRITE_TAC[ec_pminimal; ec_rational_model] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "a")))))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "b")))))) THEN
  DISCH_THEN(X_CHOOSE_THEN `u:real` (X_CHOOSE_THEN `r:real`
   (X_CHOOSE_THEN `s:real` (X_CHOOSE_THEN `t:real` STRIP_ASSUME_TAC)))) THEN
  DISCH_THEN(X_CHOOSE_THEN `u':real` (X_CHOOSE_THEN `r':real`
   (X_CHOOSE_THEN `s':real` (X_CHOOSE_THEN `t':real` STRIP_ASSUME_TAC)))) THEN
  X_GEN_TAC `k:num` THEN EQ_TAC THENL
   [USE_THEN "a" (MP_TAC o SPECL
     [`u:real`; `r:real`; `s:real`; `t:real`;
      `b1:real`; `b2:real`; `b3:real`; `b4:real`; `b6:real`]);
    USE_THEN "b" (MP_TAC o SPECL
     [`u':real`; `r':real`; `s':real`; `t':real`;
      `a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`])] THEN
  (ANTS_TAC THENL
    [ASM_REWRITE_TAC[]; DISCH_THEN(MATCH_ACCEPT_TAC o SPEC `k:num`)]));;

(* ------------------------------------------------------------------------- *)
(* A model with good or multiplicative reduction is p-minimal, and a model   *)
(* minimizing the valuation of the discriminant exists.                      *)
(* ------------------------------------------------------------------------- *)

let KODMIN_SEMISTABLE_PMINIMAL = prove
 (`!p a1 a2 a3 a4 a6.
        prime p /\
        (ec_good_reduction p (a1,a2,a3,a4,a6) \/
         ec_multiplicative_reduction p (a1,a2,a3,a4,a6))
        ==> ec_pminimal p (a1,a2,a3,a4,a6)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC DISJ_CASES_TAC) THENL
   [ALL_TAC;
    MATCH_MP_TAC EC_PMINIMAL_C4 THEN
    ASM_MESON_TAC[ec_multiplicative_reduction]] THEN
  POP_ASSUM MP_TAC THEN REWRITE_TAC[ec_good_reduction; ec_pminimal] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `k:num` THEN ASM_CASES_TAC `k:num = 0` THENL
   [ASM_REWRITE_TAC[RAT_PMULT_0] THEN DISCH_TAC THEN
    MP_TAC(SPECL [`p:num`; `b1:real`; `b2:real`; `b3:real`; `b4:real`;
                  `b6:real`] EC_REDUCE_DISC) THEN
    ASM_SIMP_TAC[];
    DISCH_TAC THEN
    UNDISCH_TAC `~rat_pmult p 1 (ec_disc(rational_field,a1,a2,a3,a4,a6))` THEN
    MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN MATCH_MP_TAC RAT_PMULT_MONO THEN
    EXISTS_TAC `k:num` THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]);;

let EC_PMINIMAL_EXISTS = prove
 (`!p a1 a2 a3 a4 a6.
        prime p /\
        rational a1 /\ rational a2 /\ rational a3 /\
        rational a4 /\ rational a6 /\
        ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0)
        ==> ?b1 b2 b3 b4 b6.
                ec_rational_model (a1,a2,a3,a4,a6) (b1,b2,b3,b4,b6) /\
                ec_pminimal p (b1,b2,b3,b4,b6)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(p:num = 1)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_1]; ALL_TAC] THEN
  MP_TAC(ISPEC
   `\n. ?c1 c2 c3 c4 c6.
          ec_rational_model (a1,a2,a3,a4,a6) (c1,c2,c3,c4,c6) /\
          rat_pint p c1 /\ rat_pint p c2 /\ rat_pint p c3 /\
          rat_pint p c4 /\ rat_pint p c6 /\
          rat_pord p (ec_disc(rational_field,c1,c2,c3,c4,c6)) = n`
   num_WOP) THEN
  REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> (p <=> q) ==> r`) THEN CONJ_TAC THENL
   [MP_TAC(SPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`]
      EC_INTEGRAL_MODEL) THEN
    ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC
     [`u:real`; `b1:int`; `b2:int`; `b3:int`; `b4:int`; `b6:int`] THEN
    STRIP_TAC THEN
    MAP_EVERY EXISTS_TAC
     [`rat_pord p (ec_disc(rational_field,real_of_int b1,real_of_int b2,
                           real_of_int b3,real_of_int b4,real_of_int b6))`;
      `real_of_int b1`; `real_of_int b2`; `real_of_int b3`;
      `real_of_int b4`; `real_of_int b6`] THEN
    ASM_SIMP_TAC[RAT_PINT_INT; ec_rational_model] THEN
    MAP_EVERY EXISTS_TAC [`u:real`; `&0`; `&0`; `&0`] THEN
    ASM_REWRITE_TAC[RATIONAL_NUM];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` (CONJUNCTS_THEN2
   (X_CHOOSE_THEN `c1:real` (X_CHOOSE_THEN `c2:real` (X_CHOOSE_THEN `c3:real`
     (X_CHOOSE_THEN `c4:real` (X_CHOOSE_THEN `c6:real` STRIP_ASSUME_TAC)))))
   (LABEL_TAC "min"))) THEN
  MAP_EVERY EXISTS_TAC
   [`c1:real`; `c2:real`; `c3:real`; `c4:real`; `c6:real`] THEN
  ASM_REWRITE_TAC[ec_pminimal] THEN
  MAP_EVERY X_GEN_TAC
   [`u:real`; `r:real`; `s:real`; `t:real`;
    `d1:real`; `d2:real`; `d3:real`; `d4:real`; `d6:real`] THEN
  STRIP_TAC THEN X_GEN_TAC `k:num` THEN
  SUBGOAL_THEN `rational c1 /\ rational c2 /\ rational c3 /\
                rational c4 /\ rational c6`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RAT_PINT_RATIONAL]; ALL_TAC] THEN
  SUBGOAL_THEN `ec_rational_model (a1,a2,a3,a4,a6) (d1,d2,d3,d4,d6)`
  ASSUME_TAC THENL
   [MP_TAC(SPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`;
                  `c1:real`; `c2:real`; `c3:real`; `c4:real`; `c6:real`]
      EC_RATIONAL_MODEL_TRANS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
    REWRITE_TAC[ec_rational_model] THEN
    MAP_EVERY EXISTS_TAC [`u:real`; `r:real`; `s:real`; `t:real`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`;
                `c1:real`; `c2:real`; `c3:real`; `c4:real`; `c6:real`]
    KODMIN_MODEL_DISC) THEN
  MP_TAC(SPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`;
                `d1:real`; `d2:real`; `d3:real`; `d4:real`; `d6:real`]
    KODMIN_MODEL_DISC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`p:num`; `c1:real`; `c2:real`; `c3:real`; `c4:real`;
                `c6:real`] EC_REDUCE_DISC) THEN
  MP_TAC(SPECL [`p:num`; `d1:real`; `d2:real`; `d3:real`; `d4:real`;
                `d6:real`] EC_REDUCE_DISC) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  REMOVE_THEN "min"
   (MP_TAC o SPEC `rat_pord p (ec_disc(rational_field,d1,d2,d3,d4,d6))`) THEN
  MATCH_MP_TAC(TAUT `q /\ (~p ==> r) ==> (p ==> ~q) ==> r`) THEN
  CONJ_TAC THENL
   [MAP_EVERY EXISTS_TAC
     [`d1:real`; `d2:real`; `d3:real`; `d4:real`; `d6:real`] THEN
    ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[RAT_PMULT_PORD] THEN ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Two p-minimal models differ by a p-unit u, so their reduction types       *)
(* agree, and the curve-level notions are those of any p-minimal model.      *)
(* ------------------------------------------------------------------------- *)

let EC_PMINIMAL_UNIT = prove
 (`!p a1 a2 a3 a4 a6 u r s t b1 b2 b3 b4 b6.
        prime p /\
        ec_pminimal p (a1,a2,a3,a4,a6) /\ ec_pminimal p (b1,b2,b3,b4,b6) /\
        ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0) /\
        rational u /\ rational r /\ rational s /\ rational t /\ ~(u = &0) /\
        ec_cov(rational_field,a1,a2,a3,a4,a6) (u,r,s,t) =
        (rational_field,b1,b2,b3,b4,b6)
        ==> rat_pint p u /\ rat_pint p (inv u)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`p:num`; `a1:real`; `a2:real`; `a3:real`; `a4:real`;
                `a6:real`; `b1:real`; `b2:real`; `b3:real`; `b4:real`;
                `b6:real`] KODMIN_PMINIMAL_PMULT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ec_rational_model] THEN
    MAP_EVERY EXISTS_TAC [`u:real`; `r:real`; `s:real`; `t:real`] THEN
    ASM_REWRITE_TAC[];
    DISCH_TAC] THEN
  SUBGOAL_THEN
   `rat_pord p (ec_disc(rational_field,a1,a2,a3,a4,a6)) =
    rat_pord p (ec_disc(rational_field,b1,b2,b3,b4,b6))`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[rat_pord]; ALL_TAC] THEN
  MP_TAC(SPECL [`p:num`; `a1:real`; `a2:real`; `a3:real`; `a4:real`;
                `a6:real`] KODMIN_PMINIMAL_PINT) THEN
  MP_TAC(SPECL [`p:num`; `b1:real`; `b2:real`; `b3:real`; `b4:real`;
                `b6:real`] KODMIN_PMINIMAL_PINT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `rational a1 /\ rational a2 /\ rational a3 /\
                rational a4 /\ rational a6`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RAT_PINT_RATIONAL]; ALL_TAC] THEN
  MP_TAC(SPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`;
                `u:real`; `r:real`; `s:real`; `t:real`;
                `b1:real`; `b2:real`; `b3:real`; `b4:real`; `b6:real`]
    EC_RATIONAL_COV_INVARIANTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(SPECL [`p:num`; `a1:real`; `a2:real`; `a3:real`; `a4:real`;
                `a6:real`] EC_REDUCE_DISC) THEN
  MP_TAC(SPECL [`p:num`; `b1:real`; `b2:real`; `b3:real`; `b4:real`;
                `b6:real`] EC_REDUCE_DISC) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN `~(ec_disc(rational_field,b1,b2,b3,b4,b6) = &0)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_DIV_EQ_0; REAL_POW_EQ_0]; ALL_TAC] THEN
  MP_TAC(SPECL [`p:num`; `u:real`; `12:num`] RAT_PINT_POW_REV) THEN
  MP_TAC(SPECL [`p:num`; `inv u:real`; `12:num`] RAT_PINT_POW_REV) THEN
  ASM_SIMP_TAC[RATIONAL_CLOSED; ARITH_EQ] THEN
  DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1) THEN
  DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1) THEN
  SUBGOAL_THEN
   `u pow 12 = ec_disc(rational_field,a1,a2,a3,a4,a6) /
               ec_disc(rational_field,b1,b2,b3,b4,b6) /\
    inv u pow 12 = ec_disc(rational_field,b1,b2,b3,b4,b6) /
                   ec_disc(rational_field,a1,a2,a3,a4,a6)`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0)` THEN
    UNDISCH_TAC `~(u = &0)` THEN CONV_TAC REAL_FIELD;
    ASM_SIMP_TAC[RAT_PINT_DIV_PORD; LE_REFL]]);;

let KODMIN_PMINIMAL_SAME = prove
 (`!p a1 a2 a3 a4 a6 b1 b2 b3 b4 b6.
        prime p /\
        ec_pminimal p (a1,a2,a3,a4,a6) /\ ec_pminimal p (b1,b2,b3,b4,b6) /\
        ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0) /\
        ec_rational_model (a1,a2,a3,a4,a6) (b1,b2,b3,b4,b6)
        ==> (ec_good_reduction p (a1,a2,a3,a4,a6) <=>
             ec_good_reduction p (b1,b2,b3,b4,b6)) /\
            (ec_multiplicative_reduction p (a1,a2,a3,a4,a6) <=>
             ec_multiplicative_reduction p (b1,b2,b3,b4,b6))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`p:num`; `a1:real`; `a2:real`; `a3:real`; `a4:real`;
                `a6:real`; `b1:real`; `b2:real`; `b3:real`; `b4:real`;
                `b6:real`] KODMIN_PMINIMAL_PMULT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`p:num`; `a1:real`; `a2:real`; `a3:real`; `a4:real`;
                `a6:real`] KODMIN_PMINIMAL_PINT) THEN
  MP_TAC(SPECL [`p:num`; `b1:real`; `b2:real`; `b3:real`; `b4:real`;
                `b6:real`] KODMIN_PMINIMAL_PINT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[ec_good_reduction; ec_multiplicative_reduction] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN
  UNDISCH_TAC `ec_rational_model (a1,a2,a3,a4,a6) (b1,b2,b3,b4,b6)` THEN
  REWRITE_TAC[ec_rational_model] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`p:num`; `a1:real`; `a2:real`; `a3:real`; `a4:real`;
                `a6:real`; `u:real`; `r:real`; `s:real`; `t:real`;
                `b1:real`; `b2:real`; `b3:real`; `b4:real`; `b6:real`]
    EC_PMINIMAL_UNIT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `rational a1 /\ rational a2 /\ rational a3 /\
                rational a4 /\ rational a6`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RAT_PINT_RATIONAL]; ALL_TAC] THEN
  MP_TAC(SPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`;
                `u:real`; `r:real`; `s:real`; `t:real`;
                `b1:real`; `b2:real`; `b3:real`; `b4:real`; `b6:real`]
    EC_RATIONAL_COV_INVARIANTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
  ABBREV_TAC `c = ec_c4(rational_field,a1,a2,a3,a4,a6)` THEN
  GEN_REWRITE_TAC (BINOP_CONV o RATOR_CONV o RAND_CONV)
   [ARITH_RULE `(1:num) = 1 + 0`] THEN
  EQ_TAC THEN DISCH_TAC THENL
   [SUBGOAL_THEN `c / u pow 4 = c * inv u pow 4` SUBST1_TAC THENL
     [REWRITE_TAC[real_div; REAL_POW_INV]; ALL_TAC];
    SUBGOAL_THEN `c = c / u pow 4 * u pow 4` SUBST1_TAC THENL
     [UNDISCH_TAC `~(u = &0)` THEN CONV_TAC REAL_FIELD; ALL_TAC]] THEN
  MATCH_MP_TAC RAT_PMULT_MUL THEN
  ASM_SIMP_TAC[RAT_PMULT_0; RAT_PINT_POW] THEN
  FIRST_X_ASSUM(MATCH_ACCEPT_TAC o REWRITE_RULE[ADD_CLAUSES]));;

let EC_PMINIMAL_REDUCTION = prove
 (`!p a1 a2 a3 a4 a6 b1 b2 b3 b4 b6.
        prime p /\
        rational a1 /\ rational a2 /\ rational a3 /\
        rational a4 /\ rational a6 /\
        ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0) /\
        ec_rational_model (a1,a2,a3,a4,a6) (b1,b2,b3,b4,b6) /\
        ec_pminimal p (b1,b2,b3,b4,b6)
        ==> (ec_good_at p (a1,a2,a3,a4,a6) <=>
             ec_good_reduction p (b1,b2,b3,b4,b6)) /\
            (ec_semistable_at p (a1,a2,a3,a4,a6) <=>
             ec_good_reduction p (b1,b2,b3,b4,b6) \/
             ec_multiplicative_reduction p (b1,b2,b3,b4,b6))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`;
                `b1:real`; `b2:real`; `b3:real`; `b4:real`; `b6:real`]
    KODMIN_MODEL_DISC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!c1 c2 c3 c4 c6.
      ec_rational_model (a1,a2,a3,a4,a6) (c1,c2,c3,c4,c6) /\
      (ec_good_reduction p (c1,c2,c3,c4,c6) \/
       ec_multiplicative_reduction p (c1,c2,c3,c4,c6))
      ==> (ec_good_reduction p (c1,c2,c3,c4,c6) <=>
           ec_good_reduction p (b1,b2,b3,b4,b6)) /\
          (ec_multiplicative_reduction p (c1,c2,c3,c4,c6) <=>
           ec_multiplicative_reduction p (b1,b2,b3,b4,b6))`
  (LABEL_TAC "*") THENL
   [REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (ASSUME_TAC o MATCH_MP KODMIN_SEMISTABLE_PMINIMAL o
      CONJ (ASSUME `prime p`))) THEN
    MATCH_MP_TAC KODMIN_PMINIMAL_SAME THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [MP_TAC(SPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`;
                    `c1:real`; `c2:real`; `c3:real`; `c4:real`; `c6:real`]
        KODMIN_MODEL_DISC) THEN
      ASM_SIMP_TAC[];
      MP_TAC(SPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`;
                    `c1:real`; `c2:real`; `c3:real`; `c4:real`; `c6:real`]
        EC_RATIONAL_MODEL_TRANS) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(SPECL [`p:num`; `a1:real`; `a2:real`; `a3:real`; `a4:real`;
                `a6:real`; `b1:real`; `b2:real`; `b3:real`; `b4:real`;
                `b6:real`] EC_GOOD_AT_MODEL) THEN
  MP_TAC(SPECL [`p:num`; `b1:real`; `b2:real`; `b3:real`; `b4:real`;
                `b6:real`] EC_GOOD_AT_SELF) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT
   `(ga ==> gb) /\ (sa ==> gb \/ mb)
    ==> (gb ==> gab) /\ (gb \/ mb ==> sab)
        ==> (gab <=> ga) /\ (sab <=> sa)
        ==> (ga <=> gb) /\ (sa <=> gb \/ mb)`) THEN
  REWRITE_TAC[ec_good_at; ec_semistable_at; EXISTS_PAIR_THM;
              LEFT_IMP_EXISTS_THM] THEN
  CONJ_TAC THEN
  MAP_EVERY X_GEN_TAC
   [`c1:real`; `c2:real`; `c3:real`; `c4:real`; `c6:real`] THEN
  STRIP_TAC THEN
  REMOVE_THEN "*" (MP_TAC o SPECL
   [`c1:real`; `c2:real`; `c3:real`; `c4:real`; `c6:real`]) THEN
  ASM_REWRITE_TAC[] THEN SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* An integral model has good reduction at every prime not dividing its      *)
(* discriminant, so only finitely many primes are bad.                       *)
(* ------------------------------------------------------------------------- *)

let EC_BAD_PRIMES_FINITE = prove
 (`!a1 a2 a3 a4 a6.
        rational a1 /\ rational a2 /\ rational a3 /\
        rational a4 /\ rational a6 /\
        ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0)
        ==> FINITE {p | prime p /\ ~ec_good_at p (a1,a2,a3,a4,a6)}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`]
    EC_INTEGRAL_MODEL) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`u:real`; `b1:int`; `b2:int`; `b3:int`; `b4:int`; `b6:int`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `ec_rational_model (a1,a2,a3,a4,a6)
      (real_of_int b1,real_of_int b2,real_of_int b3,real_of_int b4,
       real_of_int b6)`
  ASSUME_TAC THENL
   [REWRITE_TAC[ec_rational_model] THEN
    MAP_EVERY EXISTS_TAC [`u:real`; `&0`; `&0`; `&0`] THEN
    ASM_REWRITE_TAC[RATIONAL_NUM];
    ALL_TAC] THEN
  MP_TAC(SPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`;
                `real_of_int b1`; `real_of_int b2`; `real_of_int b3`;
                `real_of_int b4`; `real_of_int b6`] KODMIN_MODEL_DISC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!q. prime q
        ==> rat_pint q
             (ec_disc(rational_field,real_of_int b1,real_of_int b2,
                      real_of_int b3,real_of_int b4,real_of_int b6))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `~(q:num = 1)` ASSUME_TAC THENL
     [ASM_MESON_TAC[PRIME_1]; ALL_TAC] THEN
    MP_TAC(SPECL [`q:num`; `real_of_int b1`; `real_of_int b2`;
                  `real_of_int b3`; `real_of_int b4`; `real_of_int b6`]
      EC_REDUCE_DISC) THEN
    ASM_SIMP_TAC[RAT_PINT_INT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `integer(ec_disc(rational_field,real_of_int b1,real_of_int b2,
                    real_of_int b3,real_of_int b4,real_of_int b6))`
  MP_TAC THENL
   [MATCH_MP_TAC RAT_PINT_INTEGER THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RAT_PINT_RATIONAL THEN EXISTS_TAC `2:num` THEN
    ASM_SIMP_TAC[PRIME_2];
    ALL_TAC] THEN
  REWRITE_TAC[INTEGER_AS_REAL_OF_INT] THEN
  DISCH_THEN(X_CHOOSE_TAC `D:int`) THEN
  SUBGOAL_THEN `~(D:int = &0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC
     `~(ec_disc(rational_field,real_of_int b1,real_of_int b2,
                real_of_int b3,real_of_int b4,real_of_int b6) = &0)` THEN
    ASM_REWRITE_TAC[int_of_num_th];
    ALL_TAC] THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `{q:num | q <= num_of_int(abs D)}` THEN
  REWRITE_TAC[FINITE_NUMSEG_LE; SUBSET; IN_ELIM_THM] THEN
  X_GEN_TAC `q:num` THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(q:num = 1)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_1]; ALL_TAC] THEN
  SUBGOAL_THEN `(&q:int) divides D` MP_TAC THENL
   [MP_TAC(SPECL [`q:num`; `D:int`] RAT_PMULT_INT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rand(concl th) = `real_of_int D`)) THEN
    UNDISCH_TAC `~ec_good_at q (a1,a2,a3,a4,a6)` THEN
    MP_TAC(SPECL [`q:num`; `a1:real`; `a2:real`; `a3:real`; `a4:real`;
                  `a6:real`; `real_of_int b1`; `real_of_int b2`;
                  `real_of_int b3`; `real_of_int b4`; `real_of_int b6`]
      EC_GOOD_AT_MODEL) THEN
    MP_TAC(SPECL [`q:num`; `real_of_int b1`; `real_of_int b2`;
                  `real_of_int b3`; `real_of_int b4`; `real_of_int b6`]
      EC_GOOD_AT_SELF) THEN
    ASM_SIMP_TAC[ec_good_reduction; RAT_PINT_INT] THEN SMT_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP INT_DIVIDES_LE) THEN
  ASM_REWRITE_TAC[INT_ABS_NUM] THEN
  MP_TAC(SPEC `abs D:int` INT_OF_NUM_OF_INT) THEN
  REWRITE_TAC[INT_ABS_POS] THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [GSYM th]) THEN
  REWRITE_TAC[INT_OF_NUM_LE]);;

(* ------------------------------------------------------------------------- *)
(* Tate's algorithm at p >= 5 in valuation form. For a p-minimal model with  *)
(* additive reduction, either v(Delta) is 2,3,4,6,8,9 or 10 (potentially     *)
(* good reduction) or v(c4) = 2, v(c6) = 3 and v(Delta) >= 7 (types I*_n).   *)
(* ------------------------------------------------------------------------- *)

let KODVAL_ARITH = prove
 (`!z4 z6 a b d:num.
     (z4 \/ 1 <= a) /\ 1 <= d /\ ~((z4 \/ 4 <= a) /\ (z6 \/ 6 <= b)) /\
     (z4 ==> d = 2 * b) /\ (z6 ==> d = 3 * a) /\
     (~z4 /\ ~z6
      ==> MIN (3 * a) (2 * b) <= d /\
          (~(3 * a = 2 * b) ==> d = MIN (3 * a) (2 * b)))
     ==> ((z4 \/ d <= 3 * a) ==> d IN {2,3,4,6,8,9,10}) /\
         (~z4 /\ 3 * a < d ==> a = 2 /\ b = 3 /\ 7 <= d)`,
  REPEAT GEN_TAC THEN MAP_EVERY BOOL_CASES_TAC [`z4:bool`; `z6:bool`] THEN
  REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THENL
   [STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
    SUBGOAL_THEN `b = 1 \/ b = 2 \/ b = 3 \/ b = 4 \/ b = 5`
     (REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
    ASM_ARITH_TAC;
    STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
    SUBGOAL_THEN `a = 1 \/ a = 2 \/ a = 3`
     (REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
    ASM_ARITH_TAC;
    ASM_CASES_TAC `3 * a = 2 * b` THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THENL
     [SUBGOAL_THEN `a = 2 /\ b = 3` (CONJUNCTS_THEN SUBST_ALL_TAC) THENL
       [SUBGOAL_THEN `EVEN a /\ (a = 1 \/ a = 2 \/ a = 3)` MP_TAC THENL
         [CONJ_TAC THENL
           [UNDISCH_TAC `3 * a = 2 * b` THEN
            DISCH_THEN(MP_TAC o AP_TERM `EVEN`) THEN
            REWRITE_TAC[EVEN_MULT; ARITH];
            ASM_ARITH_TAC];
          DISCH_THEN(CONJUNCTS_THEN2 MP_TAC
           (REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC)) THEN
          REWRITE_TAC[ARITH] THEN ASM_ARITH_TAC];
        ASM_ARITH_TAC];
      FIRST_X_ASSUM(DISJ_CASES_TAC o MATCH_MP (ARITH_RULE
       `~(m:num = n) ==> m < n \/ n < m`)) THENL
       [SUBGOAL_THEN `a = 1 \/ a = 2 \/ a = 3`
         (REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC) THEN
        ASM_ARITH_TAC;
        SUBGOAL_THEN `b = 1 \/ b = 2 \/ b = 3 \/ b = 4 \/ b = 5`
         (REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC) THEN
        ASM_ARITH_TAC]]]);;

let KODVAL_PMULT = prove
 (`!p k x. prime p /\ rat_pint p x
           ==> (rat_pmult p k x <=> x = &0 \/ k <= rat_pord p x)`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `x = &0` THEN
  ASM_SIMP_TAC[RAT_PMULT_PORD] THEN
  MATCH_MP_TAC RAT_PMULT_ZERO THEN ASM_MESON_TAC[PRIME_1]);;

let KODVAL_1728 = prove
 (`!p x. prime p /\ 5 <= p /\ rat_pint p x /\ ~(x = &0)
         ==> rat_pord p (&1728 * x) = rat_pord p x`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 1)` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `~(p divides 1728)` ASSUME_TAC THENL
   [SUBGOAL_THEN `1728 = 2 EXP 6 * 3 EXP 3` SUBST1_TAC THENL
     [ARITH_TAC; ALL_TAC] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `p divides 2 \/ p divides 3` MP_TAC THENL
     [ASM_MESON_TAC[PRIME_DIVPROD; PRIME_DIVEXP]; ALL_TAC] THEN
    DISCH_THEN(DISJ_CASES_THEN(MP_TAC o MATCH_MP DIVIDES_LE)) THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[RAT_PORD_MUL; RAT_PINT_NUM; REAL_OF_NUM_EQ; ARITH_EQ;
               RAT_PORD_NUM; ADD_CLAUSES]);;

let KODVAL_SUB = prove
 (`!p x y. prime p /\ rat_pint p x /\ rat_pint p y /\
           ~(x = &0) /\ ~(y = &0) /\ ~(x - y = &0)
           ==> MIN (rat_pord p x) (rat_pord p y) <= rat_pord p (x - y) /\
               (~(rat_pord p x = rat_pord p y)
                ==> rat_pord p (x - y) = MIN (rat_pord p x) (rat_pord p y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBST1_TAC(SYM(SPECL [`p:num`; `y:real`] RAT_PORD_NEG)) THEN
  REWRITE_TAC[real_sub] THEN
  SUBGOAL_THEN `rat_pint p (--y) /\ ~(--y = &0) /\ ~(x + --y = &0)`
  MP_TAC THENL
   [ASM_SIMP_TAC[RAT_PINT_NEG; REAL_NEG_EQ_0; GSYM real_sub]; ALL_TAC] THEN
  SPEC_TAC(`--y:real`,`z:real`) THEN GEN_TAC THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RAT_PORD_ADD_GE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(DISJ_CASES_TAC o MATCH_MP (ARITH_RULE
   `~(m:num = n) ==> m < n \/ n < m`)) THENL
   [MP_TAC(SPECL [`p:num`; `x:real`; `z:real`] RAT_PORD_ADD_LT);
    SUBST1_TAC(SPECL [`x:real`; `z:real`] REAL_ADD_SYM) THEN
    MP_TAC(SPECL [`p:num`; `z:real`; `x:real`] RAT_PORD_ADD_LT)] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_ARITH_TAC);;

let KODVAL_CUBE_SQUARE = prove
 (`!p x y. prime p /\ rat_pint p x /\ rat_pint p y /\
           ~(x pow 3 - y pow 2 = &0)
           ==> (x = &0
                ==> rat_pord p (x pow 3 - y pow 2) = 2 * rat_pord p y) /\
               (y = &0
                ==> rat_pord p (x pow 3 - y pow 2) = 3 * rat_pord p x) /\
               (~(x = &0) /\ ~(y = &0)
                ==> MIN (3 * rat_pord p x) (2 * rat_pord p y)
                    <= rat_pord p (x pow 3 - y pow 2) /\
                    (~(3 * rat_pord p x = 2 * rat_pord p y)
                     ==> rat_pord p (x pow 3 - y pow 2) =
                         MIN (3 * rat_pord p x) (2 * rat_pord p y)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THEN STRIP_TAC THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    SUBGOAL_THEN `~(y = &0)` ASSUME_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `~(&0 pow 3 - y pow 2 = &0)` THEN
      ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
      ASM_SIMP_TAC[REAL_ARITH `&0 pow 3 - y pow 2 = --(y pow 2)`;
                   RAT_PORD_NEG; RAT_PORD_POW]];
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    SUBGOAL_THEN `~(x = &0)` ASSUME_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `~(x pow 3 - &0 pow 2 = &0)` THEN
      ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
      ASM_SIMP_TAC[REAL_ARITH `x pow 3 - &0 pow 2 = x pow 3`;
                   RAT_PORD_POW]];
    MP_TAC(SPECL [`p:num`; `x pow 3`; `y pow 2`] KODVAL_SUB) THEN
    ASM_SIMP_TAC[RAT_PINT_POW; REAL_POW_EQ_0; RAT_PORD_POW; ARITH_EQ]]);;

let KODAIRA_VALUATIONS = prove
 (`!p c4 c6 D.
        prime p /\ 5 <= p /\
        rat_pint p c4 /\ rat_pint p c6 /\ rat_pint p D /\ ~(D = &0) /\
        &1728 * D = c4 pow 3 - c6 pow 2 /\
        rat_pmult p 1 c4 /\ rat_pmult p 1 D /\
        ~(rat_pmult p 4 c4 /\ rat_pmult p 6 c6)
        ==> ((c4 = &0 \/ rat_pord p D <= 3 * rat_pord p c4)
             ==> rat_pord p D IN {2,3,4,6,8,9,10}) /\
            (~(c4 = &0) /\ 3 * rat_pord p c4 < rat_pord p D
             ==> rat_pord p c4 = 2 /\ rat_pord p c6 = 3 /\
                 7 <= rat_pord p D)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(c4 pow 3 - c6 pow 2 = &0)` ASSUME_TAC THENL
   [UNDISCH_TAC `~(D = &0)` THEN
    UNDISCH_TAC `&1728 * D = c4 pow 3 - c6 pow 2` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `rat_pord p (c4 pow 3 - c6 pow 2) = rat_pord p D`
  ASSUME_TAC THENL
   [UNDISCH_TAC `&1728 * D = c4 pow 3 - c6 pow 2` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN MATCH_MP_TAC KODVAL_1728 THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`p:num`; `c4:real`; `c6:real`] KODVAL_CUBE_SQUARE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`c4 = &0`; `c6 = &0`; `rat_pord p c4`; `rat_pord p c6`;
                `rat_pord p D`] KODVAL_ARITH) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY UNDISCH_TAC
   [`rat_pmult p 1 c4`; `rat_pmult p 1 D`;
    `~(rat_pmult p 4 c4 /\ rat_pmult p 6 c6)`] THEN
  ASM_SIMP_TAC[KODVAL_PMULT]);;

(* ------------------------------------------------------------------------- *)
(* Additive reduction: p divides Delta and c4. Every singular point of the   *)
(* reduction is then a cusp (b2 + 12 x0 = 0, the tangent cone is a double    *)
(* line), and the three reduction types partition the p-integral models.     *)
(* ------------------------------------------------------------------------- *)

let ec_additive_reduction = new_definition
 `ec_additive_reduction p (a1,a2,a3,a4,a6) <=>
        rat_pint p a1 /\ rat_pint p a2 /\ rat_pint p a3 /\
        rat_pint p a4 /\ rat_pint p a6 /\
        rat_pmult p 1 (ec_disc(rational_field,a1,a2,a3,a4,a6)) /\
        rat_pmult p 1 (ec_c4(rational_field,a1,a2,a3,a4,a6))`;;

let EC_ADDITIVE_REDUCTION = prove
 (`!p a1 a2 a3 a4 a6.
        prime p /\ ec_additive_reduction p (a1,a2,a3,a4,a6)
        ==> ec_disc(integer_mod_ring p,rat_reduce p a1,rat_reduce p a2,
                    rat_reduce p a3,rat_reduce p a4,rat_reduce p a6) =
            ring_0(integer_mod_ring p) /\
            !x0 y0.
              ec_curve(integer_mod_ring p,rat_reduce p a1,rat_reduce p a2,
                       rat_reduce p a3,rat_reduce p a4,rat_reduce p a6)
                      (SOME(x0,y0)) /\
              ~ec_points(integer_mod_ring p,rat_reduce p a1,rat_reduce p a2,
                         rat_reduce p a3,rat_reduce p a4,rat_reduce p a6)
                        (SOME(x0,y0))
              ==> ring_add (integer_mod_ring p)
                    (ec_b2(integer_mod_ring p,rat_reduce p a1,rat_reduce p a2,
                           rat_reduce p a3,rat_reduce p a4,rat_reduce p a6))
                    (ring_mul (integer_mod_ring p)
                       (ring_of_num (integer_mod_ring p) 12) x0) =
                  ring_0 (integer_mod_ring p)`,
  REWRITE_TAC[ec_additive_reduction] THEN REPEAT STRIP_TAC THENL
   [MP_TAC(SPECL [`p:num`; `a1:real`; `a2:real`; `a3:real`; `a4:real`;
                  `a6:real`] EC_REDUCE_DISC) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RAT_REDUCE_EQ_0; INTEGER_MOD_RING_ZERO];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`integer_mod_ring p`; `rat_reduce p a1`; `rat_reduce p a2`;
                 `rat_reduce p a3`; `rat_reduce p a4`; `rat_reduce p a6`;
                 `x0:int`; `y0:int`] EC_SINGULAR_C4) THEN
  ASM_SIMP_TAC[FIELD_INTEGER_MOD_RING; RAT_REDUCE_IN_CARRIER] THEN
  MP_TAC(SPECL [`p:num`; `a1:real`; `a2:real`; `a3:real`; `a4:real`;
                `a6:real`] EC_REDUCE_C4) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`p:num`; `ec_c4(rational_field,a1,a2,a3,a4,a6)`]
    RAT_REDUCE_EQ_0) THEN
  ASM_REWRITE_TAC[INTEGER_MOD_RING_ZERO] THEN DISCH_THEN SUBST1_TAC THEN
  DISCH_THEN(MP_TAC o SYM) THEN
  W(fun (_,w) -> MP_TAC(ISPECL [`integer_mod_ring p`; lhand(lhand(lhand w));
                                `2`] FIELD_POW_EQ_0)) THEN
  ASM_SIMP_TAC[FIELD_INTEGER_MOD_RING; INTEGER_MOD_RING_ZERO; ARITH_EQ] THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC RING_ADD THEN CONJ_TAC THENL
     [REWRITE_TAC[ec_b2] THEN
      ASM_SIMP_TAC[RING_ADD; RING_MUL; RING_POW; RING_OF_NUM;
                   RAT_REDUCE_IN_CARRIER];
      MATCH_MP_TAC RING_MUL THEN REWRITE_TAC[RING_OF_NUM] THEN
      FIRST_X_ASSUM(MP_TAC o check
       (can (term_match [] `ec_curve E (SOME(x:int,y:int))`) o concl)) THEN
      REWRITE_TAC[ec_curve] THEN MESON_TAC[]];
    SIMP_TAC[]]);;

let EC_REDUCTION_CASES = prove
 (`!p a1 a2 a3 a4 a6.
        rat_pint p a1 /\ rat_pint p a2 /\ rat_pint p a3 /\
        rat_pint p a4 /\ rat_pint p a6
        ==> (ec_good_reduction p (a1,a2,a3,a4,a6) \/
             ec_multiplicative_reduction p (a1,a2,a3,a4,a6) \/
             ec_additive_reduction p (a1,a2,a3,a4,a6)) /\
            ~(ec_good_reduction p (a1,a2,a3,a4,a6) /\
              ec_multiplicative_reduction p (a1,a2,a3,a4,a6)) /\
            ~(ec_good_reduction p (a1,a2,a3,a4,a6) /\
              ec_additive_reduction p (a1,a2,a3,a4,a6)) /\
            ~(ec_multiplicative_reduction p (a1,a2,a3,a4,a6) /\
              ec_additive_reduction p (a1,a2,a3,a4,a6))`,
  REWRITE_TAC[ec_good_reduction; ec_multiplicative_reduction;
              ec_additive_reduction] THEN
  SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The tame part of the conductor exponent (Silverman, Advanced Topics,     *)
(* IV.10): 0, 1 or 2 for good, multiplicative or additive reduction. It is   *)
(* an isomorphism invariant and is read off any p-minimal model. For p >= 5  *)
(* there is no wild part, so it is the exponent of p in the conductor.       *)
(* ------------------------------------------------------------------------- *)

let ec_tame_exponent = new_definition
 `ec_tame_exponent p a =
        if ec_good_at p a then 0 else if ec_semistable_at p a then 1 else 2`;;

let EC_TAME_EXPONENT_MODEL = prove
 (`!p a1 a2 a3 a4 a6 b1 b2 b3 b4 b6.
        rational a1 /\ rational a2 /\ rational a3 /\
        rational a4 /\ rational a6 /\
        ec_rational_model (a1,a2,a3,a4,a6) (b1,b2,b3,b4,b6)
        ==> ec_tame_exponent p (b1,b2,b3,b4,b6) =
            ec_tame_exponent p (a1,a2,a3,a4,a6)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`p:num`; `a1:real`; `a2:real`; `a3:real`; `a4:real`;
                `a6:real`; `b1:real`; `b2:real`; `b3:real`; `b4:real`;
                `b6:real`] EC_GOOD_AT_MODEL) THEN
  ASM_SIMP_TAC[ec_tame_exponent]);;

let EC_TAME_EXPONENT_MINIMAL = prove
 (`!p a1 a2 a3 a4 a6 b1 b2 b3 b4 b6.
        prime p /\
        rational a1 /\ rational a2 /\ rational a3 /\
        rational a4 /\ rational a6 /\
        ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0) /\
        ec_rational_model (a1,a2,a3,a4,a6) (b1,b2,b3,b4,b6) /\
        ec_pminimal p (b1,b2,b3,b4,b6)
        ==> (ec_tame_exponent p (a1,a2,a3,a4,a6) = 0 <=>
             ec_good_reduction p (b1,b2,b3,b4,b6)) /\
            (ec_tame_exponent p (a1,a2,a3,a4,a6) = 1 <=>
             ec_multiplicative_reduction p (b1,b2,b3,b4,b6)) /\
            (ec_tame_exponent p (a1,a2,a3,a4,a6) = 2 <=>
             ec_additive_reduction p (b1,b2,b3,b4,b6))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`p:num`; `a1:real`; `a2:real`; `a3:real`; `a4:real`;
                `a6:real`; `b1:real`; `b2:real`; `b3:real`; `b4:real`;
                `b6:real`] EC_PMINIMAL_REDUCTION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`p:num`; `b1:real`; `b2:real`; `b3:real`; `b4:real`;
                `b6:real`] EC_REDUCTION_CASES) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[ec_pminimal]; ALL_TAC] THEN
  ASM_REWRITE_TAC[ec_tame_exponent] THEN
  ASM_CASES_TAC `ec_good_reduction p (b1,b2,b3,b4,b6)` THEN
  ASM_CASES_TAC `ec_multiplicative_reduction p (b1,b2,b3,b4,b6)` THEN
  ASM_REWRITE_TAC[ARITH_EQ] THEN MESON_TAC[]);;

let EC_GOOD_IMP_SEMISTABLE_AT = prove
 (`!p a. ec_good_at p a ==> ec_semistable_at p a`,
  REWRITE_TAC[ec_good_at; ec_semistable_at] THEN MESON_TAC[]);;

let EC_TAME_EXPONENT_CASES = prove
 (`!p a. ec_tame_exponent p a <= 2 /\
         (ec_tame_exponent p a = 0 <=> ec_good_at p a) /\
         (ec_tame_exponent p a <= 1 <=> ec_semistable_at p a)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ec_tame_exponent] THEN
  ASM_CASES_TAC `ec_good_at p a` THEN ASM_REWRITE_TAC[ARITH] THENL
   [ASM_MESON_TAC[EC_GOOD_IMP_SEMISTABLE_AT]; ALL_TAC] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[ARITH]);;

(* ------------------------------------------------------------------------- *)
(* Tate's algorithm at p >= 5 in valuation form. On a p-minimal model with   *)
(* additive reduction, either j is p-integral (potentially good reduction)   *)
(* and v(Delta) is 2, 3, 4, 6, 8, 9 or 10, giving the Kodaira types II, III, *)
(* IV, I0*, IV*, III* and II* in that order; or v(c4) = 2, v(c6) = 3 and     *)
(* v(Delta) = 6 + n with n = -v(j) >= 1, the type I_n*.                      *)
(* ------------------------------------------------------------------------- *)

let EC_PINT_INVARIANTS = prove
 (`!p a1 a2 a3 a4 a6.
        prime p /\
        rat_pint p a1 /\ rat_pint p a2 /\ rat_pint p a3 /\
        rat_pint p a4 /\ rat_pint p a6
        ==> rat_pint p (ec_c4(rational_field,a1,a2,a3,a4,a6)) /\
            rat_pint p (ec_c6(rational_field,a1,a2,a3,a4,a6)) /\
            rat_pint p (ec_disc(rational_field,a1,a2,a3,a4,a6))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[ec_c4; ec_c6; ec_disc; ec_b2; ec_b4; ec_b6; ec_b8;
              RATIONAL_FIELD_CLAUSES; RATIONAL_FIELD_OPS] THEN
  RAT_PINT_TAC);;

let EC_C_RELATION_RATIONAL = prove
 (`!a1 a2 a3 a4 a6.
        &1728 * ec_disc(rational_field,a1,a2,a3,a4,a6) =
        ec_c4(rational_field,a1,a2,a3,a4,a6) pow 3 -
        ec_c6(rational_field,a1,a2,a3,a4,a6) pow 2`,
  REWRITE_TAC[ec_c4; ec_c6; ec_disc; ec_b2; ec_b4; ec_b6; ec_b8;
              RATIONAL_FIELD_CLAUSES; RATIONAL_FIELD_OPS] THEN
  CONV_TAC REAL_RING);;

let EC_JINV_PINT = prove
 (`!p a1 a2 a3 a4 a6.
        prime p /\
        rat_pint p a1 /\ rat_pint p a2 /\ rat_pint p a3 /\
        rat_pint p a4 /\ rat_pint p a6 /\
        ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0)
        ==> (rat_pint p (ec_jinv(rational_field,a1,a2,a3,a4,a6)) <=>
             ec_c4(rational_field,a1,a2,a3,a4,a6) = &0 \/
             rat_pord p (ec_disc(rational_field,a1,a2,a3,a4,a6)) <=
             3 * rat_pord p (ec_c4(rational_field,a1,a2,a3,a4,a6)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`p:num`; `a1:real`; `a2:real`; `a3:real`; `a4:real`;
                `a6:real`] EC_PINT_INVARIANTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `rational(ec_disc(rational_field,a1,a2,a3,a4,a6))`
  ASSUME_TAC THENL [ASM_MESON_TAC[RAT_PINT_RATIONAL]; ALL_TAC] THEN
  ASM_REWRITE_TAC[ec_jinv; NOPAIR_RATIONAL_DIV; RATIONAL_FIELD_OPS] THEN
  ASM_CASES_TAC `ec_c4(rational_field,a1,a2,a3,a4,a6) = &0` THEN
  ASM_REWRITE_TAC[REAL_POW_ZERO; ARITH_EQ; real_div; REAL_MUL_LZERO] THENL
   [ASM_MESON_TAC[RAT_PINT_NUM; PRIME_1]; ALL_TAC] THEN
  REWRITE_TAC[GSYM real_div] THEN
  MP_TAC(SPECL [`p:num`; `ec_c4(rational_field,a1,a2,a3,a4,a6) pow 3`;
                `ec_disc(rational_field,a1,a2,a3,a4,a6)`]
    RAT_PINT_DIV_PORD) THEN
  ASM_SIMP_TAC[RAT_PINT_POW; REAL_POW_EQ_0; RAT_PORD_POW; ARITH_EQ]);;

let EC_KODAIRA_5 = prove
 (`!p a1 a2 a3 a4 a6.
        prime p /\ 5 <= p /\ ec_pminimal p (a1,a2,a3,a4,a6) /\
        ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0) /\
        ec_additive_reduction p (a1,a2,a3,a4,a6)
        ==> (rat_pint p (ec_jinv(rational_field,a1,a2,a3,a4,a6))
             ==> rat_pord p (ec_disc(rational_field,a1,a2,a3,a4,a6)) IN
                 {2,3,4,6,8,9,10}) /\
            (~rat_pint p (ec_jinv(rational_field,a1,a2,a3,a4,a6))
             ==> rat_pord p (ec_c4(rational_field,a1,a2,a3,a4,a6)) = 2 /\
                 rat_pord p (ec_c6(rational_field,a1,a2,a3,a4,a6)) = 3 /\
                 7 <= rat_pord p (ec_disc(rational_field,a1,a2,a3,a4,a6)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `rat_pint p a1 /\ rat_pint p a2 /\ rat_pint p a3 /\
                rat_pint p a4 /\ rat_pint p a6`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[ec_pminimal]; ALL_TAC] THEN
  MP_TAC(SPECL [`p:num`; `a1:real`; `a2:real`; `a3:real`; `a4:real`;
                `a6:real`] EC_JINV_PINT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[DE_MORGAN_THM; NOT_LE] THEN
  MATCH_MP_TAC KODAIRA_VALUATIONS THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`p:num`; `a1:real`; `a2:real`; `a3:real`; `a4:real`;
                `a6:real`] EC_PINT_INVARIANTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ec_additive_reduction]) THEN
  ASM_REWRITE_TAC[EC_C_RELATION_RATIONAL] THEN
  MP_TAC(SPECL [`p:num`; `a1:real`; `a2:real`; `a3:real`; `a4:real`;
                `a6:real`] EC_PMINIMAL_5) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The valuation of the minimal discriminant. All p-minimal models of a      *)
(* curve differ by a p-unit u, so they share v(Delta).                       *)
(* ------------------------------------------------------------------------- *)

let EC_PMINIMAL_SAME_PORD = prove
 (`!p a1 a2 a3 a4 a6 b1 b2 b3 b4 b6 c1 c2 c3 c4 c6.
        prime p /\
        rational a1 /\ rational a2 /\ rational a3 /\
        rational a4 /\ rational a6 /\
        ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0) /\
        ec_rational_model (a1,a2,a3,a4,a6) (b1,b2,b3,b4,b6) /\
        ec_rational_model (a1,a2,a3,a4,a6) (c1,c2,c3,c4,c6) /\
        ec_pminimal p (b1,b2,b3,b4,b6) /\ ec_pminimal p (c1,c2,c3,c4,c6)
        ==> rat_pord p (ec_disc(rational_field,c1,c2,c3,c4,c6)) =
            rat_pord p (ec_disc(rational_field,b1,b2,b3,b4,b6))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`;
                `b1:real`; `b2:real`; `b3:real`; `b4:real`; `b6:real`]
    EC_RATIONAL_MODEL_TRANS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `(c1:real,c2:real,c3:real,c4:real,c6:real)`) THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `ec_rational_model (a1,a2,a3,a4,a6) (b1,b2,b3,b4,b6)` THEN
  REWRITE_TAC[ec_rational_model; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`u0:real`; `r0:real`; `s0:real`; `t0:real`] THEN
  STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`u:real`; `r:real`; `s:real`; `t:real`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `rational b1 /\ rational b2 /\ rational b3 /\
                rational b4 /\ rational b6`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[ec_pminimal; RAT_PINT_RATIONAL];
                          ALL_TAC] THEN
  MP_TAC(SPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`;
                `u0:real`; `r0:real`; `s0:real`; `t0:real`;
                `b1:real`; `b2:real`; `b3:real`; `b4:real`; `b6:real`]
    EC_RATIONAL_COV_INVARIANTS) THEN
  MP_TAC(SPECL [`b1:real`; `b2:real`; `b3:real`; `b4:real`; `b6:real`;
                `u:real`; `r:real`; `s:real`; `t:real`;
                `c1:real`; `c2:real`; `c3:real`; `c4:real`; `c6:real`]
    EC_RATIONAL_COV_INVARIANTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN `~(ec_disc(rational_field,b1,b2,b3,b4,b6) = &0)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[real_div; REAL_ENTIRE; REAL_INV_EQ_0; REAL_POW_EQ_0];
    ALL_TAC] THEN
  MP_TAC(SPECL [`p:num`; `b1:real`; `b2:real`; `b3:real`; `b4:real`;
                `b6:real`; `u:real`; `r:real`; `s:real`; `t:real`;
                `c1:real`; `c2:real`; `c3:real`; `c4:real`; `c6:real`]
    EC_PMINIMAL_UNIT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  REWRITE_TAC[real_div; GSYM REAL_POW_INV] THEN
  ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN
  MATCH_MP_TAC RAT_PORD_UNIT_MUL THEN
  ASM_SIMP_TAC[RAT_PINT_POW; GSYM REAL_POW_INV; REAL_INV_INV;
               REAL_POW_EQ_0; REAL_INV_EQ_0] THEN
  ASM_SMT_TAC[ec_pminimal; EC_PINT_INVARIANTS]);;

let ec_mindisc_pord = new_definition
 `ec_mindisc_pord p a =
        @n. ?b1 b2 b3 b4 b6.
              ec_rational_model a (b1,b2,b3,b4,b6) /\
              ec_pminimal p (b1,b2,b3,b4,b6) /\
              rat_pord p (ec_disc(rational_field,b1,b2,b3,b4,b6)) = n`;;

let EC_MINDISC_PORD = prove
 (`!p a1 a2 a3 a4 a6 b1 b2 b3 b4 b6.
        prime p /\
        rational a1 /\ rational a2 /\ rational a3 /\
        rational a4 /\ rational a6 /\
        ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0) /\
        ec_rational_model (a1,a2,a3,a4,a6) (b1,b2,b3,b4,b6) /\
        ec_pminimal p (b1,b2,b3,b4,b6)
        ==> ec_mindisc_pord p (a1,a2,a3,a4,a6) =
            rat_pord p (ec_disc(rational_field,b1,b2,b3,b4,b6))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ec_mindisc_pord] THEN
  MATCH_MP_TAC SELECT_UNIQUE THEN X_GEN_TAC `n:num` THEN EQ_TAC THENL
   [REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`c1:real`; `c2:real`; `c3:real`; `c4:real`;
                         `c6:real`] THEN
    STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC EC_PMINIMAL_SAME_PORD THEN
    MAP_EVERY EXISTS_TAC [`a1:real`; `a2:real`; `a3:real`; `a4:real`;
                          `a6:real`] THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC THEN BETA_TAC THEN
    MAP_EVERY EXISTS_TAC [`b1:real`; `b2:real`; `b3:real`; `b4:real`;
                          `b6:real`] THEN
    ASM_REWRITE_TAC[]]);;

let EC_MINDISC_PORD_MODEL = prove
 (`!p a1 a2 a3 a4 a6 b1 b2 b3 b4 b6.
        rational a1 /\ rational a2 /\ rational a3 /\
        rational a4 /\ rational a6 /\
        ec_rational_model (a1,a2,a3,a4,a6) (b1,b2,b3,b4,b6)
        ==> ec_mindisc_pord p (b1,b2,b3,b4,b6) =
            ec_mindisc_pord p (a1,a2,a3,a4,a6)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`;
                `b1:real`; `b2:real`; `b3:real`; `b4:real`; `b6:real`]
    EC_RATIONAL_MODEL_TRANS) THEN
  ASM_SIMP_TAC[ec_mindisc_pord]);;

let EC_PMINIMAL_MODEL = prove
 (`!p a1 a2 a3 a4 a6.
        prime p /\
        rational a1 /\ rational a2 /\ rational a3 /\
        rational a4 /\ rational a6 /\
        ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0)
        ==> ?b1 b2 b3 b4 b6.
              ec_rational_model (a1,a2,a3,a4,a6) (b1,b2,b3,b4,b6) /\
              ec_pminimal p (b1,b2,b3,b4,b6) /\
              ~(ec_disc(rational_field,b1,b2,b3,b4,b6) = &0) /\
              ec_jinv(rational_field,b1,b2,b3,b4,b6) =
              ec_jinv(rational_field,a1,a2,a3,a4,a6) /\
              ec_mindisc_pord p (a1,a2,a3,a4,a6) =
              rat_pord p (ec_disc(rational_field,b1,b2,b3,b4,b6)) /\
              (ec_tame_exponent p (a1,a2,a3,a4,a6) = 0 <=>
               ec_good_reduction p (b1,b2,b3,b4,b6)) /\
              (ec_tame_exponent p (a1,a2,a3,a4,a6) = 1 <=>
               ec_multiplicative_reduction p (b1,b2,b3,b4,b6)) /\
              (ec_tame_exponent p (a1,a2,a3,a4,a6) = 2 <=>
               ec_additive_reduction p (b1,b2,b3,b4,b6))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`p:num`; `a1:real`; `a2:real`; `a3:real`; `a4:real`;
                `a6:real`] EC_PMINIMAL_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN STRIP_TAC THEN
  MP_TAC(SPECL [`p:num`; `a1:real`; `a2:real`; `a3:real`; `a4:real`;
                `a6:real`; `b1:real`; `b2:real`; `b3:real`; `b4:real`;
                `b6:real`] EC_TAME_EXPONENT_MINIMAL) THEN
  MP_TAC(SPECL [`p:num`; `a1:real`; `a2:real`; `a3:real`; `a4:real`;
                `a6:real`; `b1:real`; `b2:real`; `b3:real`; `b4:real`;
                `b6:real`] EC_MINDISC_PORD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  FIRST_ASSUM(MP_TAC o REWRITE_RULE[ec_rational_model] o check
   (can (term_match [] `ec_rational_model a b`) o concl)) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`u:real`; `r:real`; `s:real`; `t:real`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`rational_field`; `a1:real`; `a2:real`; `a3:real`;
                 `a4:real`; `a6:real`; `u:real`; `r:real`; `s:real`;
                 `t:real`] EC_COV_JINV) THEN
  MP_TAC(ISPECL [`rational_field`; `a1:real`; `a2:real`; `a3:real`;
                 `a4:real`; `a6:real`; `u:real`; `r:real`; `s:real`;
                 `t:real`] EC_COV_INVARIANTS) THEN
  ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD; IN_RATIONAL_FIELD;
                  RATIONAL_FIELD_CLAUSES] THEN
  STRIP_TAC THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[] THEN
  ASM_SIMP_TAC[RATIONAL_FIELD_OPS; RATIONAL_CLOSED] THEN
  ASM_REWRITE_TAC[real_div; REAL_ENTIRE; REAL_INV_EQ_0; REAL_POW_EQ_0]);;

let EC_KODAIRA_CURVE_5 = prove
 (`!p a1 a2 a3 a4 a6.
        prime p /\ 5 <= p /\
        rational a1 /\ rational a2 /\ rational a3 /\
        rational a4 /\ rational a6 /\
        ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0) /\
        ~ec_semistable_at p (a1,a2,a3,a4,a6)
        ==> (rat_pint p (ec_jinv(rational_field,a1,a2,a3,a4,a6))
             ==> ec_mindisc_pord p (a1,a2,a3,a4,a6) IN {2,3,4,6,8,9,10}) /\
            (~rat_pint p (ec_jinv(rational_field,a1,a2,a3,a4,a6))
             ==> 7 <= ec_mindisc_pord p (a1,a2,a3,a4,a6))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`p:num`; `a1:real`; `a2:real`; `a3:real`; `a4:real`;
                `a6:real`] EC_PMINIMAL_MODEL) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`b1:real`; `b2:real`; `b3:real`; `b4:real`;
                       `b6:real`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `ec_tame_exponent p (a1,a2,a3,a4,a6) = 2` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`p:num`; `(a1:real,a2:real,a3:real,a4:real,a6:real)`]
      EC_TAME_EXPONENT_CASES) THEN
    REWRITE_TAC[ASSUME `~ec_semistable_at p (a1,a2,a3,a4,a6)`] THEN
    DISCH_THEN(fun th -> MP_TAC(CONJUNCT1 th) THEN
                         MP_TAC(CONJUNCT2(CONJUNCT2 th))) THEN
    ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ec_additive_reduction p (b1,b2,b3,b4,b6)` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  MP_TAC(SPECL [`p:num`; `b1:real`; `b2:real`; `b3:real`; `b4:real`;
                `b6:real`] EC_KODAIRA_5) THEN
  ASM_REWRITE_TAC[] THEN SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Kodaira symbols at p >= 5. The symbol is read off v(Delta_min), the       *)
(* reduction type and the integrality of j. The number of components m of   *)
(* the special fibre is taken from Kodaira's table, and Ogg's formula        *)
(* f = v(Delta_min) + 1 - m holds at every p >= 5 (EC_OGG_FORMULA_5). At     *)
(* p = 2 and 3 the symbol needs the full algorithm, and ec_kodaira is not    *)
(* meant to be used there.                                                   *)
(* ------------------------------------------------------------------------- *)

let kodaira_INDUCT,kodaira_RECURSION = define_type
 "kodaira = Kodaira_I num | Kodaira_II | Kodaira_III | Kodaira_IV |
            Kodaira_Istar num | Kodaira_IVstar | Kodaira_IIIstar |
            Kodaira_IIstar";;

let KODAIRA_DISTINCT = distinctness "kodaira";;

let KODAIRA_INJ = injectivity "kodaira";;

(* Generic facts for the case analyses over the Kodaira symbols in tate.ml, *)
(* nftate.ml, tamagawa.ml and nftamagawa.ml.                                *)

let TAS_FORALL_NEQ = prove
 (`!a:num. (!n. ~(a = n)) <=> F`,
  MESON_TAC[]);;

let TNC_EVEN_ODD_CASES = prove
 (`!n. (?k. n = 2 * k) \/ (?k. n = 2 * k + 1)`,
  GEN_TAC THEN MP_TAC(SPEC `n:num` EVEN_OR_ODD) THEN
  REWRITE_TAC[EVEN_EXISTS; ODD_EXISTS; ADD1]);;

let TAM_FIN_TAC =
  REWRITE_TAC[KODAIRA_DISTINCT; GSYM KODAIRA_DISTINCT; KODAIRA_INJ] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
  TRY(GEN_TAC THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST_ALL_TAC o SYM))) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[] o CONV_RULE NUM_REDUCE_CONV) THEN
  TRY(FIRST_ASSUM CONTR_TAC) THEN
  ASM_REWRITE_TAC[];;

let kodaira_components = define
 `(kodaira_components (Kodaira_I n) = if n = 0 then 1 else n) /\
  (kodaira_components Kodaira_II = 1) /\
  (kodaira_components Kodaira_III = 2) /\
  (kodaira_components Kodaira_IV = 3) /\
  (kodaira_components (Kodaira_Istar n) = n + 5) /\
  (kodaira_components Kodaira_IVstar = 7) /\
  (kodaira_components Kodaira_IIIstar = 8) /\
  (kodaira_components Kodaira_IIstar = 9)`;;

let ec_kodaira = new_definition
 `ec_kodaira p a =
        if ec_tame_exponent p a <= 1 then Kodaira_I (ec_mindisc_pord p a)
        else if rat_pint p (ec_jinv(rational_field,a)) then
          (if ec_mindisc_pord p a = 2 then Kodaira_II
           else if ec_mindisc_pord p a = 3 then Kodaira_III
           else if ec_mindisc_pord p a = 4 then Kodaira_IV
           else if ec_mindisc_pord p a = 6 then Kodaira_Istar 0
           else if ec_mindisc_pord p a = 8 then Kodaira_IVstar
           else if ec_mindisc_pord p a = 9 then Kodaira_IIIstar
           else Kodaira_IIstar)
        else Kodaira_Istar (ec_mindisc_pord p a - 6)`;;

let EC_KODAIRA_FACTS_5 = prove
 (`!p a1 a2 a3 a4 a6.
        prime p /\ 5 <= p /\
        rational a1 /\ rational a2 /\ rational a3 /\
        rational a4 /\ rational a6 /\
        ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0)
        ==> (ec_tame_exponent p (a1,a2,a3,a4,a6) = 0 <=>
             ec_mindisc_pord p (a1,a2,a3,a4,a6) = 0) /\
            (ec_tame_exponent p (a1,a2,a3,a4,a6) = 2 /\
             rat_pint p (ec_jinv(rational_field,a1,a2,a3,a4,a6))
             ==> ec_mindisc_pord p (a1,a2,a3,a4,a6) IN {2,3,4,6,8,9,10}) /\
            (ec_tame_exponent p (a1,a2,a3,a4,a6) = 2 /\
             ~rat_pint p (ec_jinv(rational_field,a1,a2,a3,a4,a6))
             ==> 7 <= ec_mindisc_pord p (a1,a2,a3,a4,a6))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ec_tame_exponent p (a1,a2,a3,a4,a6) = 2 <=>
    ~ec_semistable_at p (a1,a2,a3,a4,a6)`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`p:num`; `(a1:real,a2:real,a3:real,a4:real,a6:real)`]
      EC_TAME_EXPONENT_CASES) THEN
    DISCH_THEN(fun th -> MP_TAC(CONJUNCT1 th) THEN
                         MP_TAC(GSYM(CONJUNCT2(CONJUNCT2 th)))) THEN
    DISCH_THEN SUBST1_TAC THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`p:num`; `a1:real`; `a2:real`; `a3:real`; `a4:real`;
                `a6:real`] EC_KODAIRA_CURVE_5) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  CONJ_TAC THENL [ALL_TAC; ASM_SMT_TAC[]] THEN
  MP_TAC(SPECL [`p:num`; `a1:real`; `a2:real`; `a3:real`; `a4:real`;
                `a6:real`] EC_PMINIMAL_MODEL) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`b1:real`; `b2:real`; `b3:real`; `b4:real`;
                       `b6:real`] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[ec_good_reduction] THEN
  SUBGOAL_THEN `rat_pint p b1 /\ rat_pint p b2 /\ rat_pint p b3 /\
                rat_pint p b4 /\ rat_pint p b6`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[ec_pminimal]; ALL_TAC] THEN
  MP_TAC(SPECL [`p:num`; `b1:real`; `b2:real`; `b3:real`; `b4:real`;
                `b6:real`] EC_PINT_INVARIANTS) THEN
  ASM_SIMP_TAC[RAT_PORD_EQ_0]);;

let KODAIRA_TABLE = prove
 (`!f d J.
        f <= 2 /\ (f = 0 <=> d = 0) /\
        (f = 2 /\ J ==> d IN {2,3,4,6,8,9,10}) /\
        (f = 2 /\ ~J ==> 7 <= d)
        ==> let K = if f <= 1 then Kodaira_I d
                    else if J then
                      (if d = 2 then Kodaira_II
                       else if d = 3 then Kodaira_III
                       else if d = 4 then Kodaira_IV
                       else if d = 6 then Kodaira_Istar 0
                       else if d = 8 then Kodaira_IVstar
                       else if d = 9 then Kodaira_IIIstar
                       else Kodaira_IIstar)
                    else Kodaira_Istar (d - 6) in
            f + kodaira_components K = d + 1 /\
            (K = Kodaira_I 0 <=> f = 0) /\
            ((?n. ~(n = 0) /\ K = Kodaira_I n) <=> f = 1) /\
            ((?n. ~(n = 0) /\ K = Kodaira_Istar n) <=> f = 2 /\ ~J)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN
  CONV_TAC(ONCE_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[KODAIRA_DISTINCT; KODAIRA_INJ] THEN
  ASM_CASES_TAC `f = 0` THEN ASM_REWRITE_TAC[ARITH] THENL
   [DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[kodaira_components; KODAIRA_DISTINCT; KODAIRA_INJ; ARITH] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `f = 1` THEN ASM_REWRITE_TAC[ARITH] THENL
   [DISCH_TAC THEN
    ASM_REWRITE_TAC[kodaira_components; KODAIRA_DISTINCT; KODAIRA_INJ] THEN
    ASM_MESON_TAC[ADD_SYM];
    ALL_TAC] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `f = 2` SUBST_ALL_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ARITH]) THEN REWRITE_TAC[ARITH] THEN
  ASM_CASES_TAC `J:bool` THEN ASM_REWRITE_TAC[] THENL
   [FIRST_X_ASSUM(MP_TAC o check (is_disj o concl) o
                  C MATCH_MP (ASSUME `J:bool`)) THEN
    DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC) THEN
    REWRITE_TAC[kodaira_components; KODAIRA_DISTINCT; KODAIRA_INJ; ARITH] THEN
    MESON_TAC[];
    FIRST_X_ASSUM(ASSUME_TAC o C MATCH_MP (ASSUME `~J`)) THEN
    REWRITE_TAC[kodaira_components; KODAIRA_DISTINCT; KODAIRA_INJ] THEN
    CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    EXISTS_TAC `d - 6` THEN ASM_ARITH_TAC]);;

let EC_KODAIRA_TABLE_5 = prove
 (`!p a1 a2 a3 a4 a6.
        prime p /\ 5 <= p /\
        rational a1 /\ rational a2 /\ rational a3 /\
        rational a4 /\ rational a6 /\
        ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0)
        ==> ec_tame_exponent p (a1,a2,a3,a4,a6) +
            kodaira_components(ec_kodaira p (a1,a2,a3,a4,a6)) =
            ec_mindisc_pord p (a1,a2,a3,a4,a6) + 1 /\
            (ec_kodaira p (a1,a2,a3,a4,a6) = Kodaira_I 0 <=>
             ec_tame_exponent p (a1,a2,a3,a4,a6) = 0) /\
            ((?n. ~(n = 0) /\ ec_kodaira p (a1,a2,a3,a4,a6) = Kodaira_I n) <=>
             ec_tame_exponent p (a1,a2,a3,a4,a6) = 1) /\
            ((?n. ~(n = 0) /\
                  ec_kodaira p (a1,a2,a3,a4,a6) = Kodaira_Istar n) <=>
             ec_tame_exponent p (a1,a2,a3,a4,a6) = 2 /\
             ~rat_pint p (ec_jinv(rational_field,a1,a2,a3,a4,a6)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[ec_kodaira] THEN
  MP_TAC(ISPECL [`ec_tame_exponent p (a1,a2,a3,a4,a6)`;
                 `ec_mindisc_pord p (a1,a2,a3,a4,a6)`;
                 `rat_pint p (ec_jinv(rational_field,a1,a2,a3,a4,a6))`]
    KODAIRA_TABLE) THEN
  CONV_TAC(ONCE_DEPTH_CONV let_CONV) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  MP_TAC(SPECL [`p:num`; `a1:real`; `a2:real`; `a3:real`; `a4:real`;
                `a6:real`] EC_KODAIRA_FACTS_5) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[EC_TAME_EXPONENT_CASES]);;

let EC_KODAIRA_SYMBOL_5 = prove
 (`!p a1 a2 a3 a4 a6.
        prime p /\ 5 <= p /\
        rational a1 /\ rational a2 /\ rational a3 /\
        rational a4 /\ rational a6 /\
        ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0)
        ==> (ec_kodaira p (a1,a2,a3,a4,a6) = Kodaira_I 0 <=>
             ec_good_at p (a1,a2,a3,a4,a6)) /\
            ((?n. ~(n = 0) /\ ec_kodaira p (a1,a2,a3,a4,a6) = Kodaira_I n) <=>
             ~ec_good_at p (a1,a2,a3,a4,a6) /\
             ec_semistable_at p (a1,a2,a3,a4,a6)) /\
            ((?n. ~(n = 0) /\
                  ec_kodaira p (a1,a2,a3,a4,a6) = Kodaira_Istar n) <=>
             ~ec_semistable_at p (a1,a2,a3,a4,a6) /\
             ~rat_pint p (ec_jinv(rational_field,a1,a2,a3,a4,a6)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP EC_KODAIRA_TABLE_5) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  MP_TAC(ISPECL [`p:num`; `(a1:real,a2:real,a3:real,a4:real,a6:real)`]
    EC_TAME_EXPONENT_CASES) THEN
  SPEC_TAC(`ec_tame_exponent p (a1,a2,a3,a4,a6)`,`f:num`) THEN
  GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN (SUBST1_TAC o SYM)) THEN
  POP_ASSUM(fun th -> REWRITE_TAC[MATCH_MP (ARITH_RULE
   `f <= 2 ==> (f = 1 <=> ~(f = 0) /\ f <= 1) /\ (f = 2 <=> ~(f <= 1))`)
   th]));;

let EC_OGG_FORMULA_5 = prove
 (`!p a1 a2 a3 a4 a6.
        prime p /\ 5 <= p /\
        rational a1 /\ rational a2 /\ rational a3 /\
        rational a4 /\ rational a6 /\
        ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0)
        ==> ec_tame_exponent p (a1,a2,a3,a4,a6) +
            kodaira_components(ec_kodaira p (a1,a2,a3,a4,a6)) =
            ec_mindisc_pord p (a1,a2,a3,a4,a6) + 1`,
  SIMP_TAC[EC_KODAIRA_TABLE_5]);;

(* ------------------------------------------------------------------------- *)
(* The conductor away from 2 and 3: the product of p^f over the bad primes   *)
(* p >= 5, where f is the tame exponent (the whole conductor exponent at     *)
(* such primes). It is an isomorphism invariant. For a semistable curve it   *)
(* is the product of the bad primes p >= 5; for the Frey curve, the product  *)
(* of the primes p >= 5 dividing abc.                                        *)
(* ------------------------------------------------------------------------- *)

let ec_conductor_away6 = new_definition
 `ec_conductor_away6 a =
        nproduct {p | prime p /\ 5 <= p /\ ~ec_good_at p a}
                 (\p. p EXP ec_tame_exponent p a)`;;

let EC_CONDUCTOR_AWAY6_MODEL = prove
 (`!a1 a2 a3 a4 a6 b1 b2 b3 b4 b6.
        rational a1 /\ rational a2 /\ rational a3 /\
        rational a4 /\ rational a6 /\
        ec_rational_model (a1,a2,a3,a4,a6) (b1,b2,b3,b4,b6)
        ==> ec_conductor_away6 (b1,b2,b3,b4,b6) =
            ec_conductor_away6 (a1,a2,a3,a4,a6)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[ec_conductor_away6] THEN
  ASM_SIMP_TAC[EC_GOOD_AT_MODEL; EC_TAME_EXPONENT_MODEL]);;

let EC_CONDUCTOR_AWAY6_EQ = prove
 (`!a s. (!p. prime p /\ 5 <= p ==> (~ec_good_at p a <=> p IN s)) /\
         (!p. p IN s ==> prime p /\ 5 <= p)
         ==> ec_conductor_away6 a =
             nproduct s (\p. p EXP ec_tame_exponent p a)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ec_conductor_away6] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
  ASM_MESON_TAC[]);;

let EC_CONDUCTOR_AWAY6_SEMISTABLE = prove
 (`!a. (!p. prime p /\ 5 <= p ==> ec_semistable_at p a)
       ==> ec_conductor_away6 a =
           nproduct {p | prime p /\ 5 <= p /\ ~ec_good_at p a} (\p. p)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ec_conductor_away6] THEN
  MATCH_MP_TAC NPRODUCT_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[ec_tame_exponent; EXP_1]);;

let FREY_CONDUCTOR_AWAY6 = prove
 (`!p a b c:int.
        prime p /\ 5 <= p /\ a pow p + b pow p = c pow p /\
        ~(a * b * c = &0) /\ coprime(a,b)
        ==> ?A B:int.
              (A * B * (A + B)) pow 2 = (a * b * c) pow (2 * p) /\
              ec_conductor_away6
               (&0,real_of_int(B - A),&0,real_of_int(--(A * B)),&0) =
              nproduct {l | prime l /\ 5 <= l /\ (&l:int) divides a * b * c}
                       (\l. l)`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP FREY_CONDUCTOR) THEN
  REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) EC_CONDUCTOR_AWAY6_SEMISTABLE o
    lhand o snd) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
  ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Tools for examples: the tame exponent from a model's own reduction type,  *)
(* good reduction of integral models, and divisibility of numerals.          *)
(* ------------------------------------------------------------------------- *)

let EC_TAME_EXPONENT_REDUCTION = prove
 (`!p a1 a2 a3 a4 a6.
        prime p /\
        rational a1 /\ rational a2 /\ rational a3 /\
        rational a4 /\ rational a6 /\
        ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0)
        ==> (ec_good_reduction p (a1,a2,a3,a4,a6)
             ==> ec_tame_exponent p (a1,a2,a3,a4,a6) = 0) /\
            (ec_multiplicative_reduction p (a1,a2,a3,a4,a6)
             ==> ec_tame_exponent p (a1,a2,a3,a4,a6) = 1) /\
            (ec_pminimal p (a1,a2,a3,a4,a6) /\
             ec_additive_reduction p (a1,a2,a3,a4,a6)
             ==> ec_tame_exponent p (a1,a2,a3,a4,a6) = 2 /\
                 ec_mindisc_pord p (a1,a2,a3,a4,a6) =
                 rat_pord p (ec_disc(rational_field,a1,a2,a3,a4,a6)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`p:num`; `a1:real`; `a2:real`; `a3:real`; `a4:real`;
                `a6:real`] EC_GOOD_AT_SELF) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[EC_TAME_EXPONENT_CASES];
    DISCH_TAC THEN REWRITE_TAC[ec_tame_exponent] THEN
    ASM_MESON_TAC[EC_MULTIPLICATIVE_NOT_GOOD_AT];
    STRIP_TAC THEN
    MP_TAC(SPECL [`p:num`; `a1:real`; `a2:real`; `a3:real`; `a4:real`;
                  `a6:real`; `a1:real`; `a2:real`; `a3:real`; `a4:real`;
                  `a6:real`] EC_TAME_EXPONENT_MINIMAL) THEN
    MP_TAC(SPECL [`p:num`; `a1:real`; `a2:real`; `a3:real`; `a4:real`;
                  `a6:real`; `a1:real`; `a2:real`; `a3:real`; `a4:real`;
                  `a6:real`] EC_MINDISC_PORD) THEN
    ASM_SIMP_TAC[EC_RATIONAL_MODEL_REFL]]);;

let EC_GOOD_AT_INTEGRAL = prove
 (`!p a1 a2 a3 a4 a6.
        prime p /\
        integer a1 /\ integer a2 /\ integer a3 /\
        integer a4 /\ integer a6 /\
        ~rat_pmult p 1 (ec_disc(rational_field,a1,a2,a3,a4,a6))
        ==> ec_good_at p (a1,a2,a3,a4,a6)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`p:num`; `a1:real`; `a2:real`; `a3:real`; `a4:real`;
                `a6:real`] EC_GOOD_AT_SELF) THEN
  ASM_SIMP_TAC[RATIONAL_INTEGER] THEN DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN
  ASM_REWRITE_TAC[ec_good_reduction] THEN
  ASM_MESON_TAC[RAT_PINT_INTEGER_IMP; PRIME_1]);;

let RAT_PMULT_1_NUM = prove
 (`!p n. prime p ==> (rat_pmult p 1 (&n) <=> p divides n)`,
  SIMP_TAC[GSYM int_of_num_th; RAT_PMULT_INT; GSYM num_divides]);;

let EC_JINV_J0 = prove
 (`!D. ec_jinv(rational_field,&0,&0,&0,&0,D) = &0`,
  REWRITE_TAC[ec_jinv; ec_c4; ec_b2; ec_b4; RATIONAL_FIELD_CLAUSES;
              RATIONAL_FIELD_OPS; NOPAIR_RATIONAL_DIV] THEN
  CONV_TAC(ONCE_DEPTH_CONV REAL_RAT_REDUCE_CONV) THEN
  REWRITE_TAC[real_div; REAL_MUL_LZERO; COND_ID]);;

(* ------------------------------------------------------------------------- *)
(* Examples. For p >= 5 the curve y^2 = x^3 - 432 p^2 of Sylvester's theorem *)
(* has type IV at p and conductor p^2 away from 6. The congruent number     *)
(* curve y^2 = x^3 - 25x has type I0* at 5, and y^2 = x^3 + 50x + 250 has    *)
(* types I1* at 5 and I1 at 7, so its conductor away from 6 is 175.          *)
(* ------------------------------------------------------------------------- *)

let RAT_PORD_PPOW_NUM = prove
 (`!p k m. prime p /\ ~(p divides m) ==> rat_pord p (&p pow k * &m) = k`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 0) /\ ~(p = 1) /\ ~(m = 0)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0; PRIME_1; DIVIDES_0]; ALL_TAC] THEN
  ASM_SIMP_TAC[RAT_PORD_MUL; RAT_PINT_POW; RAT_PINT_NUM; REAL_POW_EQ_0;
               REAL_OF_NUM_EQ; RAT_PORD_PRIME_POW; RAT_PORD_NUM;
               ADD_CLAUSES]);;

let SYLV_CURVE_KODAIRA = prove
 (`!p. prime p /\ 5 <= p
       ==> ec_kodaira p (&0,&0,&0,&0,--(&432 * &p pow 2)) = Kodaira_IV /\
           ec_conductor_away6 (&0,&0,&0,&0,--(&432 * &p pow 2)) = p EXP 2`,
  GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `D = --(&432 * &p pow 2)` THEN
  SUBGOAL_THEN `~(p divides 80621568)` ASSUME_TAC THENL
   [MP_TAC(SPECL [`p:num`; `12`; `9`] KODSHORT_PRIME_23) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_disc(rational_field,&0,&0,&0,&0,D) = --(&p pow 4 * &80621568)`
  ASSUME_TAC THENL
   [EXPAND_TAC "D" THEN REWRITE_TAC[EC_DISC_J0] THEN CONV_TAC REAL_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN `integer D /\ rational D` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "D" THEN
    REWRITE_TAC[INTEGER_NEG; REAL_OF_NUM_MUL; REAL_OF_NUM_POW;
                INTEGER_CLOSED] THEN
    MESON_TAC[RATIONAL_INTEGER; INTEGER_CLOSED];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(p = 0) /\ ~(p = 1)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0; PRIME_1]; ALL_TAC] THEN
  SUBGOAL_THEN
   `rat_pord p (ec_disc(rational_field,&0,&0,&0,&0,D)) = 4 /\
    ~(ec_disc(rational_field,&0,&0,&0,&0,D) = &0)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RAT_PORD_NEG; RAT_PORD_PPOW_NUM] THEN
    REWRITE_TAC[REAL_NEG_EQ_0; REAL_ENTIRE; REAL_POW_EQ_0; REAL_OF_NUM_EQ] THEN
    ASM_REWRITE_TAC[ARITH_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `rat_pint p (ec_disc(rational_field,&0,&0,&0,&0,D))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RAT_PINT_NEG THEN
    ASM_SIMP_TAC[RAT_PINT_MUL; RAT_PINT_POW; RAT_PINT_NUM];
    ALL_TAC] THEN
  SUBGOAL_THEN `rat_pint p D` ASSUME_TAC THENL
   [ASM_MESON_TAC[RAT_PINT_INTEGER_IMP]; ALL_TAC] THEN
  SUBGOAL_THEN `ec_c4(rational_field,&0,&0,&0,&0,D) = &0` ASSUME_TAC THENL
   [REWRITE_TAC[ec_c4; ec_b2; ec_b4; RATIONAL_FIELD_CLAUSES;
                RATIONAL_FIELD_OPS] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_pminimal p (&0,&0,&0,&0,D) /\
    ec_additive_reduction p (&0,&0,&0,&0,D)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[EC_PMINIMAL_5_DISC; RAT_PINT_NUM; ec_additive_reduction;
                 RAT_PMULT_PORD; RAT_PMULT_ZERO] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`p:num`; `&0`; `&0`; `&0`; `&0`; `D:real`]
    EC_TAME_EXPONENT_REDUCTION) THEN
  ASM_REWRITE_TAC[RATIONAL_NUM] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[ec_kodaira; EC_JINV_J0] THEN
    ASM_SIMP_TAC[RAT_PINT_NUM; ARITH];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`(&0,&0,&0,&0,D):real#real#real#real#real`; `{p:num}`]
    EC_CONDUCTOR_AWAY6_EQ) THEN
  ASM_REWRITE_TAC[IN_SING; NPRODUCT_SING] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [ALL_TAC; ASM_SMT_TAC[]]; SIMP_TAC[]] THEN
  X_GEN_TAC `l:num` THEN STRIP_TAC THEN
  ASM_CASES_TAC `l:num = p` THENL
   [ASM_SMT_TAC[EC_TAME_EXPONENT_CASES; ARITH_RULE `~(2 = 0)`];
    ASM_REWRITE_TAC[]] THEN
  MATCH_MP_TAC EC_GOOD_AT_INTEGRAL THEN
  ASM_REWRITE_TAC[INTEGER_CLOSED; KODPORD_PMULT_NEG_EQ] THEN
  REWRITE_TAC[REAL_OF_NUM_POW; REAL_OF_NUM_MUL] THEN
  ASM_SIMP_TAC[RAT_PMULT_1_NUM; PRIME_DIVPROD_EQ; PRIME_DIVEXP_EQ] THEN
  ASM_SIMP_TAC[DIVIDES_PRIME_PRIME; ARITH_EQ] THEN
  MP_TAC(SPECL [`l:num`; `12`; `9`] KODSHORT_PRIME_23) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV);;

let RAT_PMULT_PPOW_NUM = prove
 (`!p j k m. prime p /\ ~(p divides m)
             ==> (rat_pmult p k (&p pow j * &m) <=> k <= j)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 0) /\ ~(p = 1) /\ ~(m = 0)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0; PRIME_1; DIVIDES_0]; ALL_TAC] THEN
  MP_TAC(SPECL [`p:num`; `k:num`; `&p pow j * &m`] RAT_PMULT_PORD) THEN
  ASM_SIMP_TAC[RAT_PORD_PPOW_NUM; RAT_PINT_MUL; RAT_PINT_POW; RAT_PINT_NUM;
               REAL_ENTIRE; REAL_POW_EQ_0; REAL_OF_NUM_EQ]);;

let EC_CONGRUENT5_KODAIRA = prove
 (`ec_kodaira 5 (&0,&0,&0,--(&25),&0) = Kodaira_Istar 0 /\
   ec_conductor_away6 (&0,&0,&0,--(&25),&0) = 25`,
  SUBGOAL_THEN `prime 5 /\ ~(5 divides 64) /\ ~(5 divides 48) /\
                ~(&5 pow 6 * &64 = &0)`
  STRIP_ASSUME_TAC THENL
   [CONV_TAC(ONCE_DEPTH_CONV PRIME_CONV) THEN
    CONV_TAC(ONCE_DEPTH_CONV DIVIDES_CONV) THEN
    CONV_TAC(ONCE_DEPTH_CONV REAL_RAT_REDUCE_CONV) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_disc(rational_field,&0,&0,&0,--(&25),&0) = &5 pow 6 * &64 /\
    ec_c4(rational_field,&0,&0,&0,--(&25),&0) = &5 pow 2 * &48 /\
    ec_jinv(rational_field,&0,&0,&0,--(&25),&0) = &1728`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ec_jinv; ec_disc; ec_c4; ec_b2; ec_b4; ec_b6; ec_b8;
                RATIONAL_FIELD_CLAUSES; RATIONAL_FIELD_OPS;
                NOPAIR_RATIONAL_DIV] THEN
    CONV_TAC(ONCE_DEPTH_CONV REAL_RAT_REDUCE_CONV) THEN
    REWRITE_TAC[RATIONAL_NUM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_pminimal 5 (&0,&0,&0,--(&25),&0) /\
    ec_additive_reduction 5 (&0,&0,&0,--(&25),&0)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[EC_PMINIMAL_5_DISC; ec_additive_reduction; RAT_PINT_NUM;
                 RAT_PINT_NEG; RAT_PMULT_PPOW_NUM; ARITH] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV;
    ALL_TAC] THEN
  MP_TAC(SPECL [`5`; `&0`; `&0`; `&0`; `--(&25)`; `&0`]
    EC_TAME_EXPONENT_REDUCTION) THEN
  ASM_REWRITE_TAC[RATIONAL_NUM; RATIONAL_NEG_EQ] THEN STRIP_TAC THEN
  SUBGOAL_THEN `rat_pord 5 (&5 pow 6 * &64) = 6` ASSUME_TAC THENL
   [MATCH_MP_TAC RAT_PORD_PPOW_NUM THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[ec_kodaira; RAT_PINT_NUM; ARITH]; ALL_TAC] THEN
  MP_TAC(ISPECL [`(&0,&0,&0,--(&25),&0):real#real#real#real#real`; `{5}`]
    EC_CONDUCTOR_AWAY6_EQ) THEN
  ASM_REWRITE_TAC[IN_SING; NPRODUCT_SING; ARITH] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  CONJ_TAC THENL
   [ALL_TAC;
    GEN_TAC THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[ARITH]] THEN
  X_GEN_TAC `l:num` THEN STRIP_TAC THEN
  ASM_CASES_TAC `l = 5` THENL
   [ASM_SMT_TAC[EC_TAME_EXPONENT_CASES; ARITH_RULE `~(2 = 0)`];
    ASM_REWRITE_TAC[]] THEN
  MATCH_MP_TAC EC_GOOD_AT_INTEGRAL THEN
  REWRITE_TAC[INTEGER_CLOSED; INTEGER_NEG] THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `&5 pow 6 * &64 = &(2 EXP 6 * 5 EXP 6)` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_POW] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV;
    ALL_TAC] THEN
  ASM_SIMP_TAC[RAT_PMULT_1_NUM; PRIME_DIVPROD_EQ; PRIME_DIVEXP_EQ] THEN
  ASM_SIMP_TAC[DIVIDES_PRIME_PRIME; PRIME_2; ARITH_EQ] THEN
  ASM_ARITH_TAC);;

let EC_EVAL_TAC =
  REWRITE_TAC[ec_disc; ec_c4; ec_b2; ec_b4; ec_b6; ec_b8;
              RATIONAL_FIELD_CLAUSES; RATIONAL_FIELD_OPS] THEN
  CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN CONV_TAC REAL_RAT_REDUCE_CONV;;

let EC_I1STAR_EXAMPLE = prove
 (`ec_kodaira 5 (&0,&0,&0,&50,&250) = Kodaira_Istar 1 /\
   ec_kodaira 7 (&0,&0,&0,&50,&250) = Kodaira_I 1 /\
   ec_conductor_away6 (&0,&0,&0,&50,&250) = 175`,
  SUBGOAL_THEN
   `prime 5 /\ prime 7 /\ ~(5 divides 448) /\ ~(5 divides 96) /\
    ~(7 divides 5000000) /\ ~(7 divides 2400)`
  STRIP_ASSUME_TAC THENL
   [CONV_TAC(ONCE_DEPTH_CONV PRIME_CONV) THEN
    CONV_TAC(ONCE_DEPTH_CONV DIVIDES_CONV) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ec_disc(rational_field,&0,&0,&0,&50,&250) = &0)`
  ASSUME_TAC THENL [EC_EVAL_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_pminimal 5 (&0,&0,&0,&50,&250) /\
    ec_additive_reduction 5 (&0,&0,&0,&50,&250) /\
    rat_pord 5 (ec_disc(rational_field,&0,&0,&0,&50,&250)) = 7 /\
    ~rat_pint 5 (ec_jinv(rational_field,&0,&0,&0,&50,&250))`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ec_disc(rational_field,&0,&0,&0,&50,&250) = --(&5 pow 7 * &448) /\
      ec_c4(rational_field,&0,&0,&0,&50,&250) = --(&5 pow 2 * &96)`
    STRIP_ASSUME_TAC THENL [EC_EVAL_TAC; ALL_TAC] THEN
    MP_TAC(SPECL [`5`; `&0`; `&0`; `&0`; `&50`; `&250`] EC_JINV_PINT) THEN
    MP_TAC(SPECL [`5`; `&0`; `&0`; `&0`; `&50`; `&250`]
      EC_PMINIMAL_5_DISC) THEN
    ASM_SIMP_TAC[RAT_PINT_NUM; ARITH] THEN
    DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[ec_additive_reduction; RAT_PINT_NUM; ARITH;
                 KODPORD_PMULT_NEG_EQ; RAT_PMULT_PPOW_NUM; RAT_PORD_NEG;
                 RAT_PORD_PPOW_NUM] THEN
    REWRITE_TAC[REAL_NEG_EQ_0; REAL_ENTIRE; REAL_POW_EQ_0; REAL_OF_NUM_EQ;
                ARITH_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_multiplicative_reduction 7 (&0,&0,&0,&50,&250) /\
    ec_pminimal 7 (&0,&0,&0,&50,&250) /\
    rat_pord 7 (ec_disc(rational_field,&0,&0,&0,&50,&250)) = 1`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ec_disc(rational_field,&0,&0,&0,&50,&250) =
      --(&7 pow 1 * &5000000) /\
      ec_c4(rational_field,&0,&0,&0,&50,&250) = --(&7 pow 0 * &2400)`
    STRIP_ASSUME_TAC THENL [EC_EVAL_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `ec_multiplicative_reduction 7 (&0,&0,&0,&50,&250)`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[ec_multiplicative_reduction; RAT_PINT_NUM; ARITH;
                   KODPORD_PMULT_NEG_EQ; RAT_PMULT_PPOW_NUM];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC EC_PMINIMAL_C4 THEN
      RULE_ASSUM_TAC(REWRITE_RULE[ec_multiplicative_reduction]) THEN
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[RAT_PORD_NEG; RAT_PORD_PPOW_NUM]];
    ALL_TAC] THEN
  MP_TAC(SPECL [`5`; `&0`; `&0`; `&0`; `&50`; `&250`]
    EC_TAME_EXPONENT_REDUCTION) THEN
  MP_TAC(SPECL [`7`; `&0`; `&0`; `&0`; `&50`; `&250`]
    EC_TAME_EXPONENT_REDUCTION) THEN
  ASM_REWRITE_TAC[RATIONAL_NUM] THEN STRIP_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`7`; `&0`; `&0`; `&0`; `&50`; `&250`; `&0`; `&0`; `&0`;
                `&50`; `&250`] EC_MINDISC_PORD) THEN
  ASM_SIMP_TAC[RATIONAL_NUM; EC_RATIONAL_MODEL_REFL] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `~ec_good_at 5 (&0,&0,&0,&50,&250) /\
    ~ec_good_at 7 (&0,&0,&0,&50,&250)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`5`; `(&0,&0,&0,&50,&250):real#real#real#real#real`]
        EC_TAME_EXPONENT_CASES) THEN
      ASM_REWRITE_TAC[ARITH_EQ] THEN MESON_TAC[];
      MATCH_MP_TAC EC_MULTIPLICATIVE_NOT_GOOD_AT THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[ec_kodaira; ARITH];
    ASM_REWRITE_TAC[ec_kodaira; ARITH];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`(&0,&0,&0,&50,&250):real#real#real#real#real`; `{5,7}`]
    EC_CONDUCTOR_AWAY6_EQ) THEN
  ANTS_TAC THENL
   [ALL_TAC;
    DISCH_THEN SUBST1_TAC THEN
    SIMP_TAC[NPRODUCT_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_INSERT;
             NOT_IN_EMPTY; ARITH] THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV] THEN
  REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN CONJ_TAC THENL
   [ALL_TAC;
    GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[ARITH]] THEN
  X_GEN_TAC `l:num` THEN STRIP_TAC THEN
  ASM_CASES_TAC `l = 5` THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `l = 7` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC EC_GOOD_AT_INTEGRAL THEN REWRITE_TAC[INTEGER_CLOSED] THEN
  SUBGOAL_THEN
   `ec_disc(rational_field,&0,&0,&0,&50,&250) =
    --(&(2 EXP 6 * 5 EXP 7 * 7))`
  SUBST1_TAC THENL [EC_EVAL_TAC; REWRITE_TAC[KODPORD_PMULT_NEG_EQ]] THEN
  ASM_SIMP_TAC[RAT_PMULT_1_NUM; PRIME_DIVPROD_EQ; PRIME_DIVEXP_EQ] THEN
  ASM_SIMP_TAC[DIVIDES_PRIME_PRIME; PRIME_2; ARITH_EQ] THEN
  ASM_ARITH_TAC);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_kodaira_iface;;
type_invention_error := ellport_kodaira_tie;;
