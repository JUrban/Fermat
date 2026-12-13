(* ========================================================================= *)
(* Fermat's Last Theorem for exponent 3, via the elliptic curve              *)
(* E: y^2 = x^3 - 432. A solution of x^3 + y^3 = z^3 with x y z <> 0 gives   *)
(* the rational point (12 z/(x + y), 36 (x - y)/(x + y)) of E, and           *)
(* E(Q) = {O, (12,36), (12,-36)}. The proof is a descent by the 3-isogeny    *)
(* from E': y^2 = x^3 + 16 to E, and its dual. The Kummer map on E' is       *)
(* trivial (arithmetic in ZZ). The one on E takes values in the unit classes *)
(* of the UFD ZZ[omega], which come from the torsion. So every point is      *)
(* torsion plus 3 times a point, the canonical height makes E(Q) torsion,    *)
(* and reduction mod 5 and 7 determines the torsion.                         *)
(* ========================================================================= *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/congruent.ml";;
needs "Elliptic/canheight.ml";;
needs "Elliptic/eisenstein.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_flt3_iface = !the_interface;;
let ellport_flt3_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Arithmetic: X^3 + 2 Y^3 + 4 Z^3 = 0 has only the trivial solution;        *)
(* prime powers in ZZ; rational points of y^2 = x^3 + D in lowest terms.     *)
(* ------------------------------------------------------------------------- *)

let FLT3_HALF = prove
 (`!x t:int. x pow 3 = &2 * t ==> ?a. x = &2 * a`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM int_divides] THEN
  MATCH_MP_TAC INT_PRIME_DIVPOW THEN EXISTS_TAC `3` THEN
  ASM_REWRITE_TAC[INT_PRIME_2] THEN REWRITE_TAC[int_divides] THEN
  MESON_TAC[]);;

let INT_CUBE_124 = prove
 (`!x y z:int. x pow 3 + &2 * y pow 3 + &4 * z pow 3 = &0
               ==> x = &0 /\ y = &0 /\ z = &0`,
  SUBGOAL_THEN
   `!n x y z:int. x pow 3 + &2 * y pow 3 + &4 * z pow 3 = &0
                  ==> &2 pow n divides x /\ &2 pow n divides y /\
                      &2 pow n divides z`
  ASSUME_TAC THENL
   [INDUCT_TAC THEN REWRITE_TAC[INT_POW; INT_DIVIDES_1] THEN
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `?a:int. x = &2 * a` STRIP_ASSUME_TAC THENL
     [MATCH_MP_TAC FLT3_HALF THEN
      EXISTS_TAC `--((y:int) pow 3) - &2 * (z:int) pow 3` THEN
      POP_ASSUM MP_TAC THEN INT_ARITH_TAC;
      FIRST_X_ASSUM SUBST_ALL_TAC] THEN
    SUBGOAL_THEN `?b:int. y = &2 * b` STRIP_ASSUME_TAC THENL
     [MATCH_MP_TAC FLT3_HALF THEN
      EXISTS_TAC `--(&2 * (a:int) pow 3) - (z:int) pow 3` THEN
      POP_ASSUM MP_TAC THEN INT_ARITH_TAC;
      FIRST_X_ASSUM SUBST_ALL_TAC] THEN
    SUBGOAL_THEN `?c:int. z = &2 * c` STRIP_ASSUME_TAC THENL
     [MATCH_MP_TAC FLT3_HALF THEN
      EXISTS_TAC `--((a:int) pow 3) - &2 * (b:int) pow 3` THEN
      POP_ASSUM MP_TAC THEN INT_ARITH_TAC;
      FIRST_X_ASSUM SUBST_ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`a:int`; `b:int`; `c:int`]) THEN
    ANTS_TAC THENL [POP_ASSUM MP_TAC THEN INT_ARITH_TAC; ALL_TAC] THEN
    SIMP_TAC[INT_DIVIDES_MUL_L];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x:int. (!n. &2 pow n divides x) ==> x = &0`
   (fun th -> ASM_MESON_TAC[th]) THEN
  X_GEN_TAC `x:int` THEN
  SUBGOAL_THEN `&0:int <= abs x` MP_TAC THENL
   [INT_ARITH_TAC; REWRITE_TAC[GSYM INT_OF_NUM_EXISTS]] THEN
  DISCH_THEN(X_CHOOSE_TAC `k:num`) THEN
  DISCH_THEN(MP_TAC o MATCH_MP INT_DIVIDES_LE o SPEC `k:num`) THEN
  ASM_REWRITE_TAC[INT_ABS_POW; INT_ABS_NUM; INT_OF_NUM_POW; INT_OF_NUM_LE;
                  GSYM NOT_LT; LT_POW2_REFL]);;

let RATIONAL_CUBE_124 = prove
 (`!x y z. rational x /\ rational y /\ rational z /\
           x pow 3 + &2 * y pow 3 + &4 * z pow 3 = &0
           ==> x = &0 /\ y = &0 /\ z = &0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[RATIONAL_INT_FRAC; IMP_CONJ] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`p1:int`; `q1:int`] THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`p2:int`; `q2:int`] THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`p3:int`; `q3:int`] THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
  DISCH_TAC THEN
  MP_TAC(SPECL [`(p1:int) * q2 * q3`; `(p2:int) * q1 * q3`;
                `(p3:int) * q1 * q2`] INT_CUBE_124) THEN
  ASM_REWRITE_TAC[INT_ENTIRE] THEN ANTS_TAC THENL
   [POP_ASSUM MP_TAC THEN
    MAP_EVERY UNDISCH_TAC
     [`~(q1:int = &0)`; `~(q2:int = &0)`; `~(q3:int = &0)`] THEN
    REWRITE_TAC[int_eq; int_pow_th; int_mul_th; int_add_th;
                int_of_num_th] THEN
    CONV_TAC REAL_FIELD;
    STRIP_TAC THEN
    ASM_REWRITE_TAC[int_of_num_th; real_div; REAL_MUL_LZERO]]);;

let INT_PPOW_EXTRACT = prove
 (`!p a:int. prime p /\ ~(a = &0)
             ==> ?k b. a = &p pow k * b /\ ~(&p divides b)`,
  GEN_TAC THEN ASM_CASES_TAC `prime p` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC WF_INT_MEASURE THEN EXISTS_TAC `abs:int->int` THEN
  REWRITE_TAC[INT_ABS_POS] THEN X_GEN_TAC `a:int` THEN
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `&p divides (a:int)` THENL
   [ALL_TAC;
    MAP_EVERY EXISTS_TAC [`0`; `a:int`] THEN
    ASM_REWRITE_TAC[INT_POW; INT_MUL_LID]] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `c:int` SUBST_ALL_TAC o
    GEN_REWRITE_RULE I [int_divides]) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `c:int`) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[INT_ENTIRE; DE_MORGAN_THM]) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [MATCH_MP_TAC INT_PRIME_FACTOR_LT THEN EXISTS_TAC `&p:int` THEN
    ASM_REWRITE_TAC[INT_PRIME; INT_ENTIRE];
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`k:num`; `b:int`] THEN STRIP_TAC THEN
    MAP_EVERY EXISTS_TAC [`SUC k`; `b:int`] THEN
    ASM_REWRITE_TAC[INT_POW; INT_MUL_ASSOC]]);;

let INT_PPOW_UNIQUE_LE = prove
 (`!p k1 k2 b1 b2:int.
        prime p /\ k1 <= k2 /\ &p pow k1 * b1 = &p pow k2 * b2 /\
        ~(&p divides b1)
        ==> k1 = k2 /\ b1 = b2`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LE_EXISTS] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl)) THEN
  FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
  REWRITE_TAC[INT_POW_ADD; GSYM INT_MUL_ASSOC; INT_EQ_MUL_LCANCEL] THEN
  ASM_SIMP_TAC[INT_POW_EQ_0; INT_OF_NUM_EQ; PRIME_IMP_NZ] THEN
  STRUCT_CASES_TAC(SPEC `d:num` num_CASES) THEN
  REWRITE_TAC[ADD_CLAUSES; INT_POW; INT_MUL_LID] THEN
  DISCH_THEN SUBST_ALL_TAC THEN
  ASM_MESON_TAC[INT_DIVIDES_RMUL; INT_DIVIDES_REFL]);;

let INT_PPOW_UNIQUE = prove
 (`!p k1 k2 b1 b2:int. prime p /\ &p pow k1 * b1 = &p pow k2 * b2 /\
         ~(&p divides b1) /\ ~(&p divides b2) ==> k1 = k2 /\ b1 = b2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  DISJ_CASES_TAC(ARITH_RULE `(k1:num) <= k2 \/ k2 <= k1`) THENL
   [MP_TAC(SPECL [`p:num`; `k1:num`; `k2:num`; `b1:int`; `b2:int`]
      INT_PPOW_UNIQUE_LE);
    MP_TAC(SPECL [`p:num`; `k2:num`; `k1:num`; `b2:int`; `b1:int`]
      INT_PPOW_UNIQUE_LE)] THEN
  ASM_SMT_TAC[]);;

let FLT3_INT_PRIME_3 = prove
 (`int_prime(&3)`,
  REWRITE_TAC[INT_PRIME; PRIME_3]);;

let FLT3_INT_NDIVIDES_23 = prove
 (`~(&2:int divides &3) /\ ~(&3:int divides &2)`,
  REWRITE_TAC[GSYM num_divides] THEN
  CONV_TAC(ONCE_DEPTH_CONV DIVIDES_CONV) THEN REWRITE_TAC[]);;

let INT_CUBE_23 = prove
 (`!A B N m:int. coprime(N,&6) /\ &4 pow A * &3 pow B * N = m pow 3
                 ==> 3 divides A /\ 3 divides B /\ ?m'. N = m' pow 3`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(&2 divides (N:int)) /\ ~(&3 divides (N:int))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `coprime(N:int,&6)` THEN
    REWRITE_TAC[INT_ARITH `&6:int = &2 * &3`; INT_COPRIME_RMUL] THEN
    ONCE_REWRITE_TAC[INT_COPRIME_SYM] THEN
    SIMP_TAC[INT_PRIME_COPRIME_EQ; INT_PRIME_2; FLT3_INT_PRIME_3];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(m:int = &0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `&4 pow A * &3 pow B * N = (&0:int) pow 3` THEN
    REWRITE_TAC[INT_POW_ZERO; INT_ENTIRE; INT_POW_EQ_0; INT_OF_NUM_EQ;
                ARITH_EQ] THEN
    ASM_MESON_TAC[INT_DIVIDES_0];
    ALL_TAC] THEN
  MP_TAC(SPECL [`2`; `m:int`] INT_PPOW_EXTRACT) THEN
  ASM_REWRITE_TAC[PRIME_2; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`i:num`; `m1:int`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  MP_TAC(SPECL [`3`; `m1:int`] INT_PPOW_EXTRACT) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[INT_ENTIRE; DE_MORGAN_THM]) THEN
  ASM_REWRITE_TAC[PRIME_3; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`j:num`; `m2:int`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  SUBGOAL_THEN `&2 pow (2 * A) * (&3 pow B * N) =
                &2 pow (i * 3) * (&3 pow (j * 3) * (m2:int) pow 3)`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM INT_POW_POW] THEN CONV_TAC(DEPTH_CONV INT_RED_CONV) THEN
    FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN CONV_TAC INT_RING;
    ALL_TAC] THEN
  RULE_ASSUM_TAC(SIMP_RULE[INT_PRIME_DIVPROD_EQ; INT_PRIME_2;
                           DE_MORGAN_THM]) THEN
  MP_TAC(SPECL [`2`; `2 * (A:num)`; `(i:num) * 3`; `&3 pow B * N:int`;
                `&3 pow (j * 3) * (m2:int) pow 3`] INT_PPOW_UNIQUE) THEN
  ASM_REWRITE_TAC[PRIME_2] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[INT_PRIME_DIVPROD_EQ; INT_PRIME_2] THEN
    ASM_MESON_TAC[INT_PRIME_DIVPOW; INT_PRIME_2; FLT3_INT_NDIVIDES_23];
    STRIP_TAC] THEN
  MP_TAC(SPECL [`3`; `B:num`; `(j:num) * 3`; `N:int`;
                `(m2:int) pow 3`] INT_PPOW_UNIQUE) THEN
  ASM_REWRITE_TAC[PRIME_3] THEN ANTS_TAC THENL
   [ASM_MESON_TAC[INT_PRIME_DIVPOW; FLT3_INT_PRIME_3];
    STRIP_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[divides] THEN EXISTS_TAC `A - i:num` THEN
    UNDISCH_TAC `2 * (A:num) = i * 3` THEN ARITH_TAC;
    REWRITE_TAC[divides] THEN EXISTS_TAC `j:num` THEN
    ASM_REWRITE_TAC[MULT_SYM];
    EXISTS_TAC `m2:int` THEN ASM_REWRITE_TAC[]]);;

let INT_CUBE_EQ_SQUARE = prove
 (`!q s:int. &0 < q /\ &0 < s /\ q pow 3 = s pow 2
             ==> ?e. &0 < e /\ q = e pow 2 /\ s = e pow 3`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`q:int`; `q:int`; `s:int`; `2`] INT_POW_MUL_EXISTS) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [ASM_INT_ARITH_TAC; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN CONV_TAC INT_RING;
    DISCH_THEN(X_CHOOSE_THEN `e0:int`
      (MP_TAC o ONCE_REWRITE_RULE[GSYM INT_POW2_ABS]))] THEN
  MP_TAC(SPEC `e0:int` INT_ABS_POS) THEN
  SPEC_TAC(`abs e0:int`,`e:int`) THEN GEN_TAC THEN
  REPEAT DISCH_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
  EXISTS_TAC `e:int` THEN
  RULE_ASSUM_TAC(REWRITE_RULE[INT_POW_2; INT_LT_SQUARE]) THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_INT_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC INT_POW_EQ THEN EXISTS_TAC `2` THEN
  ASM_SIMP_TAC[INT_POW_LE; INT_LT_IMP_LE; ARITH_EQ] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN CONV_TAC INT_RING);;

let RATIONAL_POINT_E2E3 = prove
 (`!D x y. integer D /\ rational x /\ rational y /\ y pow 2 = x pow 3 + D
           ==> ?m n e:int. ~(e = &0) /\ coprime(m,e) /\ coprime(n,e) /\
                           x = real_of_int m / real_of_int e pow 2 /\
                           y = real_of_int n / real_of_int e pow 3`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  DISCH_THEN(SUBST1_TAC o SYM o MATCH_MP REAL_OF_INT_OF_REAL) THEN
  SPEC_TAC(`int_of_real D`,`d:int`) THEN GEN_TAC THEN
  REPEAT DISCH_TAC THEN
  MP_TAC(SPEC `y:real` RAT_HEIGHT_LOWEST_TERMS) THEN
  MP_TAC(SPEC `x:real` RAT_HEIGHT_LOWEST_TERMS) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`p:int`; `q:int`] THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`r:int`; `s:int`] THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
  SUBGOAL_THEN `(r:int) pow 2 * q pow 3 = s pow 2 * (p pow 3 + d * q pow 3)`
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
       [EXISTS_TAC `(p:int) pow 3 + d * q pow 3` THEN CONJ_TAC THENL
         [UNDISCH_TAC
           `(r:int) pow 2 * q pow 3 = s pow 2 * (p pow 3 + d * q pow 3)` THEN
          CONV_TAC INTEGER_RULE;
          UNDISCH_TAC `coprime(p:int,q)` THEN CONV_TAC INTEGER_RULE];
        EXISTS_TAC `(r:int) pow 2` THEN CONJ_TAC THENL
         [UNDISCH_TAC
           `(r:int) pow 2 * q pow 3 = s pow 2 * (p pow 3 + d * q pow 3)` THEN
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
  ASM_REWRITE_TAC[int_pow_th] THEN ASM_INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The curves y^2 = x^3 + D over Q and the 3-isogeny phi_D to                *)
(* y^2 = x^3 - 27 D, with kernel x = 0, and its dual phihat_D; then          *)
(* phi_D o phihat_D = 3.                                                     *)
(* ------------------------------------------------------------------------- *)

let EC_CURVE_J0 = prove
 (`(!D. ec_curve(rational_field,&0,&0,&0,&0,D) NONE) /\
   (!D x y. ec_curve(rational_field,&0,&0,&0,&0,D) (SOME(x,y)) <=>
            rational x /\ rational y /\ y pow 2 = x pow 3 + D)`,
  REWRITE_TAC[ec_curve; EC_CURVE_RATIONAL_SOME] THEN REPEAT GEN_TAC THEN
  REPEAT(AP_TERM_TAC ORELSE AP_THM_TAC) THEN REAL_ARITH_TAC);;

let EC_DISC_J0 = prove
 (`!D. ec_disc(rational_field,&0,&0,&0,&0,D) = --(&432) * D pow 2`,
  REWRITE_TAC[ec_disc; ec_b2; ec_b4; ec_b6; ec_b8; RATIONAL_FIELD_CLAUSES;
              RATIONAL_FIELD_OPS] THEN
  CONV_TAC REAL_RING);;

let EC_GROUP_J0 = prove
 (`!D. rational D /\ ~(D = &0)
       ==> abelian_group(ec_group(rational_field,&0,&0,&0,&0,D)) /\
           group_carrier(ec_group(rational_field,&0,&0,&0,&0,D)) =
           ec_curve(rational_field,&0,&0,&0,&0,D) /\
           group_id(ec_group(rational_field,&0,&0,&0,&0,D)) = NONE /\
           group_inv(ec_group(rational_field,&0,&0,&0,&0,D)) =
           ec_neg(rational_field,&0,&0,&0,&0,D) /\
           group_mul(ec_group(rational_field,&0,&0,&0,&0,D)) =
           ec_add(rational_field,&0,&0,&0,&0,D)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC EC_RATIONAL_GROUP THEN
  ASM_REWRITE_TAC[RATIONAL_NUM; EC_DISC_J0; REAL_ENTIRE; REAL_POW_EQ_0] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV);;

let EC_NEG_J0 = prove
 (`!D x y. ec_neg(rational_field,&0,&0,&0,&0,D) (SOME(x,y)) = SOME(x,--y)`,
  REWRITE_TAC[ec_neg; RATIONAL_FIELD_CLAUSES; option_INJ; PAIR_EQ] THEN
  REAL_ARITH_TAC);;

let EC_ADD_J0 = prove
 (`!D x1 y1 x2 y2.
        rational x1 /\ rational y1 /\ rational x2 /\ rational y2
        ==> ec_add(rational_field,&0,&0,&0,&0,D) (SOME(x1,y1)) (SOME(x2,y2)) =
            if x1 = x2 /\ y1 + y2 = &0 then NONE
            else let l = if x1 = x2 then (&3 * x1 pow 2) / (&2 * y1)
                         else (y2 - y1) / (x2 - x1) in
                 SOME(l pow 2 - (x1 + x2),
                      --(l * (l pow 2 - (x1 + x2) - x1) + y1))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ec_add; RATIONAL_FIELD_CLAUSES] THEN
  REWRITE_TAC[REAL_MUL_LZERO; REAL_ADD_RID; REAL_ADD_LID] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[RATIONAL_FIELD_OPS; REAL_MUL_RZERO; REAL_ADD_RID;
              REAL_SUB_RZERO] THEN
  ASM_SIMP_TAC[RATIONAL_FIELD_OPS; RATIONAL_CLOSED] THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[option_INJ; PAIR_EQ] THEN
  CONV_TAC REAL_RING);;

let GROUP_POW_3 = prove
 (`!G x:A. x IN group_carrier G
           ==> group_pow G x 3 = group_mul G x (group_mul G x x)`,
  REWRITE_TAC[num_CONV `3`; num_CONV `2`; num_CONV `1`; group_pow] THEN
  SIMP_TAC[GROUP_MUL_RID]);;

let ec_isog3 = define
 `(ec_isog3 (D:real) NONE = NONE) /\
  (ec_isog3 D (SOME(x,y)) =
        if x = &0 then NONE
        else SOME((x pow 3 + &4 * D) / x pow 2,
                  y * (x pow 3 - &8 * D) / x pow 3))`;;

let ec_isog3_dual = define
 `(ec_isog3_dual (D:real) NONE = NONE) /\
  (ec_isog3_dual D (SOME(x,y)) =
        if x = &0 then NONE
        else SOME((x pow 3 - &108 * D) / (&9 * x pow 2),
                  y * (x pow 3 + &216 * D) / (&27 * x pow 3)))`;;

let EC_ISOG3_CURVE = prove
 (`!D P. rational D /\ ec_curve(rational_field,&0,&0,&0,&0,D) P
         ==> ec_curve(rational_field,&0,&0,&0,&0,--(&27 * D))
               (ec_isog3 D P)`,
  GEN_TAC THEN REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM] THEN
  REWRITE_TAC[ec_isog3; EC_CURVE_J0] THEN
  MAP_EVERY X_GEN_TAC [`x:real`; `y:real`] THEN STRIP_TAC THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[EC_CURVE_J0] THEN
  REPEAT CONJ_TAC THENL [RATIONAL_TAC; RATIONAL_TAC; ALL_TAC] THEN
  UNDISCH_TAC `y pow 2 = x pow 3 + D` THEN UNDISCH_TAC `~(x = &0)` THEN
  CONV_TAC REAL_FIELD);;

let EC_ISOG3_DUAL_CURVE = prove
 (`!D P. rational D /\ ec_curve(rational_field,&0,&0,&0,&0,--(&27 * D)) P
         ==> ec_curve(rational_field,&0,&0,&0,&0,D) (ec_isog3_dual D P)`,
  GEN_TAC THEN REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM] THEN
  REWRITE_TAC[ec_isog3_dual; EC_CURVE_J0] THEN
  MAP_EVERY X_GEN_TAC [`x:real`; `y:real`] THEN STRIP_TAC THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[EC_CURVE_J0] THEN
  REPEAT CONJ_TAC THENL [RATIONAL_TAC; RATIONAL_TAC; ALL_TAC] THEN
  UNDISCH_TAC `y pow 2 = x pow 3 + --(&27 * D)` THEN
  UNDISCH_TAC `~(x = &0)` THEN CONV_TAC REAL_FIELD);;

let EC_ISOG3_TRIPLE_X = prove
 (`!x y D l x2 y2 m x3 X.
        y pow 2 = x pow 3 - &27 * D /\ ~(y = &0) /\ ~(x = &0) /\
        ~(x2 - x = &0) /\
        l * (&2 * y) = &3 * x pow 2 /\
        x2 = l pow 2 - (x + x) /\
        y2 = --(l * (x2 - x) + y) /\
        m * (x2 - x) = y2 - y /\
        x3 = m pow 2 - (x + x2) /\
        X * (&9 * x pow 2) = x pow 3 - &108 * D
        ==> x3 * X pow 2 = X pow 3 + &4 * D`,
  CONV_TAC REAL_RING);;

let EC_ISOG3_TRIPLE_Y = prove
 (`!x y D l x2 y2 m x3 y3 X Y.
        y pow 2 = x pow 3 - &27 * D /\ ~(y = &0) /\ ~(x = &0) /\
        ~(x2 - x = &0) /\
        l * (&2 * y) = &3 * x pow 2 /\
        x2 = l pow 2 - (x + x) /\
        y2 = --(l * (x2 - x) + y) /\
        m * (x2 - x) = y2 - y /\
        x3 = m pow 2 - (x + x2) /\
        y3 = --(m * (x3 - x) + y) /\
        X * (&9 * x pow 2) = x pow 3 - &108 * D /\
        Y * (&27 * x pow 3) = y * (x pow 3 + &216 * D)
        ==> y3 * X pow 3 = Y * (X pow 3 - &8 * D)`,
  CONV_TAC REAL_RING);;

let EC_ISOG3_TRIPLE = prove
 (`!D P. rational D /\ ~(D = &0) /\
         ec_curve(rational_field,&0,&0,&0,&0,--(&27 * D)) P
         ==> ec_isog3 D (ec_isog3_dual D P) =
             group_pow (ec_group(rational_field,&0,&0,&0,&0,--(&27 * D))) P 3`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `rational(--(&27 * D)) /\ ~(--(&27 * D) = &0)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [RATIONAL_TAC; ASM_REAL_ARITH_TAC]; ALL_TAC] THEN
  MP_TAC(SPEC `--(&27 * D)` EC_GROUP_J0) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun gth ->
    MP_TAC(ISPECL [`ec_group(rational_field,&0,&0,&0,&0,--(&27 * D))`;
                   `P:(real#real)option`] GROUP_POW_3) THEN
    REWRITE_TAC[gth; IN] THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST1_TAC) THEN
  UNDISCH_TAC `ec_curve(rational_field,&0,&0,&0,&0,--(&27 * D)) P` THEN
  SPEC_TAC(`P:(real#real)option`,`P:(real#real)option`) THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; EC_CURVE_J0] THEN
  REWRITE_TAC[ec_isog3_dual; ec_isog3; CONJUNCT1 ec_add;
              CONJUNCT1(CONJUNCT2 ec_add)] THEN
  MAP_EVERY X_GEN_TAC [`x:real`; `y:real`] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[EC_ADD_J0] THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  ASM_CASES_TAC `y = &0` THENL
   [ASM_REWRITE_TAC[REAL_ADD_RID; CONJUNCT1(CONJUNCT2 ec_add)] THEN
    SUBGOAL_THEN `~(x = &0)` ASSUME_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `y pow 2 = x pow 3 + --(&27 * D)` THEN
      ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[ec_isog3; REAL_MUL_LZERO; real_div] THEN
    SUBGOAL_THEN `~((x pow 3 - &108 * D) * inv(&9 * x pow 2) = &0)`
    ASSUME_TAC THENL
     [UNDISCH_TAC `y pow 2 = x pow 3 + --(&27 * D)` THEN
      ASM_REWRITE_TAC[] THEN UNDISCH_TAC `~(D = &0)` THEN
      UNDISCH_TAC `~(x = &0)` THEN CONV_TAC REAL_FIELD;
      ASM_REWRITE_TAC[option_INJ; PAIR_EQ]] THEN
    UNDISCH_TAC `y pow 2 = x pow 3 + --(&27 * D)` THEN
    ASM_REWRITE_TAC[] THEN UNDISCH_TAC `~(D = &0)` THEN
    UNDISCH_TAC `~(x = &0)` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(y + y = &0)` (fun th -> REWRITE_TAC[th]) THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `l = (&3 * x pow 2) / (&2 * y)` THEN
  ABBREV_TAC `x2 = l pow 2 - (x + x)` THEN
  ABBREV_TAC `y2 = --(l * (x2 - x) + y)` THEN
  SUBGOAL_THEN `rational l /\ rational x2 /\ rational y2` STRIP_ASSUME_TAC
  THENL
   [MAP_EVERY EXPAND_TAC ["y2"; "x2"; "l"] THEN REPEAT CONJ_TAC THEN
    RATIONAL_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[EC_ADD_J0] THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  SUBGOAL_THEN `l * (&2 * y) = &3 * x pow 2` ASSUME_TAC THENL
   [EXPAND_TAC "l" THEN UNDISCH_TAC `~(y = &0)` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN `x2 = x <=> x = &0 \/ x pow 3 = &108 * D` ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`l * (&2 * y) = &3 * x pow 2`; `l pow 2 - (x + x) = x2`;
      `y pow 2 = x pow 3 + --(&27 * D)`; `~(y = &0)`] THEN
    CONV_TAC REAL_RING;
    ALL_TAC] THEN
  ASM_CASES_TAC `x2:real = x` THENL
   [SUBGOAL_THEN `x = &0 \/ x pow 3 = &108 * D` MP_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `y + y2 = &0` ASSUME_TAC THENL
     [UNDISCH_TAC `x2:real = x` THEN EXPAND_TAC "y2" THEN
      DISCH_THEN SUBST1_TAC THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[ec_isog3; REAL_SUB_REFL; real_div; REAL_MUL_LZERO] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[ec_isog3];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(x = &0) /\ ~(x pow 3 = &108 * D)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~(x:real = x2)` (fun th -> REWRITE_TAC[th]) THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[ec_isog3] THEN
  ABBREV_TAC `X = (x pow 3 - &108 * D) / (&9 * x pow 2)` THEN
  ABBREV_TAC `Y = y * (x pow 3 + &216 * D) / (&27 * x pow 3)` THEN
  SUBGOAL_THEN `X * (&9 * x pow 2) = x pow 3 - &108 * D /\
                Y * (&27 * x pow 3) = y * (x pow 3 + &216 * D)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["X"; "Y"] THEN UNDISCH_TAC `~(x = &0)` THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(X = &0)` (fun th -> ASSUME_TAC th THEN REWRITE_TAC[th])
  THENL
   [DISCH_TAC THEN UNDISCH_TAC `X * (&9 * x pow 2) = x pow 3 - &108 * D` THEN
    ASM_REWRITE_TAC[REAL_MUL_LZERO] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `m = (y2 - y) / (x2 - x)` THEN
  SUBGOAL_THEN `m * (x2 - x) = y2 - y` ASSUME_TAC THENL
   [EXPAND_TAC "m" THEN UNDISCH_TAC `~(x2:real = x)` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  ABBREV_TAC `x3 = m pow 2 - (x + x2)` THEN
  ABBREV_TAC `y3 = --(m * (x3 - x) + y)` THEN
  REWRITE_TAC[option_INJ; PAIR_EQ] THEN
  MP_TAC(SPECL [`x:real`; `y:real`; `D:real`; `l:real`; `x2:real`; `y2:real`;
                `m:real`; `x3:real`; `X:real`] EC_ISOG3_TRIPLE_X) THEN
  MP_TAC(SPECL [`x:real`; `y:real`; `D:real`; `l:real`; `x2:real`; `y2:real`;
                `m:real`; `x3:real`; `y3:real`; `X:real`; `Y:real`]
    EC_ISOG3_TRIPLE_Y) THEN
  ASM_REWRITE_TAC[REAL_SUB_0] THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
  UNDISCH_TAC `~(X = &0)` THEN
  MAP_EVERY UNDISCH_TAC
   [`x3 * X pow 2 = X pow 3 + &4 * D`;
    `y3 * X pow 3 = Y * (X pow 3 - &8 * D)`] THEN
  CONV_TAC REAL_FIELD);;

(* ------------------------------------------------------------------------- *)
(* The Kummer maps for D = k^2. On y^2 = x^3 + k^2 the function y - k is     *)
(* a cube exactly on the image of phihat. On y^2 = x^3 - 27 k^2, the         *)
(* function y - 3k sqrt(-3) in Q(sqrt -3), on pairs (a,b) = a + b sqrt(-3),  *)
(* is a cube exactly on the image of phi, and is multiplicative mod cubes.   *)
(* ------------------------------------------------------------------------- *)

let eisk_mul = define
 `eisk_mul (a:real,b:real) (c,d) = (a * c - &3 * b * d,a * d + b * c)`;;

let eisk_cube = define
 `eisk_cube (s:real,t:real) =
        (s pow 3 - &9 * s * t pow 2,&3 * s pow 2 * t - &3 * t pow 3)`;;

let EC_ISOG3_DUAL_IMAGE = prove
 (`!k x y w.
        rational k /\ ~(k = &0) /\ rational w /\ ~(w = &0) /\
        ec_curve(rational_field,&0,&0,&0,&0,k pow 2) (SOME(x,y)) /\
        y - k = w pow 3
        ==> ?P. ec_curve(rational_field,&0,&0,&0,&0,--(&27 * k pow 2)) P /\
                ec_isog3_dual (k pow 2) P = SOME(x,y)`,
  REWRITE_TAC[EC_CURVE_J0] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `y = k + w pow 3 /\ x pow 3 = w pow 6 + &2 * k * w pow 3`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `y - k = w pow 3` THEN
    UNDISCH_TAC `y pow 2 = x pow 3 + k pow 2` THEN CONV_TAC REAL_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(x - w pow 2 = &0)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN `&2 * k * w pow 3 = &0` MP_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`x - w pow 2 = &0`; `x pow 3 = w pow 6 + &2 * k * w pow 3`] THEN
      CONV_TAC REAL_RING;
      ASM_REWRITE_TAC[REAL_ENTIRE; REAL_POW_EQ_0] THEN
      CONV_TAC REAL_RAT_REDUCE_CONV];
    ALL_TAC] THEN
  EXISTS_TAC `SOME(&6 * k * w / (x - w pow 2),
                   &9 * k + &3 * w * (&6 * k * w / (x - w pow 2)))` THEN
  REWRITE_TAC[EC_CURVE_J0; ec_isog3_dual] THEN
  SUBGOAL_THEN `~(&6 * k * w / (x - w pow 2) = &0)` (fun th -> REWRITE_TAC[th])
  THENL
   [ASM_REWRITE_TAC[REAL_DIV_EQ_0; REAL_ENTIRE] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL [RATIONAL_TAC; RATIONAL_TAC; ALL_TAC; ALL_TAC] THENL
   [ALL_TAC; REWRITE_TAC[option_INJ; PAIR_EQ]] THEN
  MAP_EVERY UNDISCH_TAC
   [`~(x - w pow 2 = &0)`; `~(k = &0)`; `~(w = &0)`;
    `y = k + w pow 3`; `x pow 3 = w pow 6 + &2 * k * w pow 3`] THEN
  CONV_TAC REAL_FIELD);;

let EC_ISOG3_IMAGE = prove
 (`!k x y s t.
        rational k /\ ~(k = &0) /\ rational s /\ rational t /\
        ec_curve(rational_field,&0,&0,&0,&0,--(&27 * k pow 2)) (SOME(x,y)) /\
        (y,--(&3 * k)) = eisk_cube(s,t)
        ==> ?R. ec_curve(rational_field,&0,&0,&0,&0,k pow 2) R /\
                ec_isog3 (k pow 2) R = SOME(x,y)`,
  REWRITE_TAC[EC_CURVE_J0; eisk_cube; PAIR_EQ] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `k = t pow 3 - s pow 2 * t` SUBST_ALL_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `~(t = &0)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~(t pow 3 - s pow 2 * t = &0)` THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `x = s pow 2 + &3 * t pow 2` SUBST_ALL_TAC THENL
   [MATCH_MP_TAC REAL_POW_EQ_ODD THEN EXISTS_TAC `3` THEN
    CONV_TAC(ONCE_DEPTH_CONV NUM_ODD_CONV) THEN REWRITE_TAC[] THEN
    MAP_EVERY UNDISCH_TAC
     [`y pow 2 = x pow 3 + --(&27 * (t pow 3 - s pow 2 * t) pow 2)`;
      `y = s pow 3 - &9 * s * t pow 2`] THEN
    CONV_TAC REAL_RING;
    ALL_TAC] THEN
  EXISTS_TAC `SOME(--((t pow 3 - s pow 2 * t) / t),
                   --((t pow 3 - s pow 2 * t) * s / t))` THEN
  REWRITE_TAC[EC_CURVE_J0; ec_isog3] THEN
  SUBGOAL_THEN `~(--((t pow 3 - s pow 2 * t) / t) = &0)`
  (fun th -> REWRITE_TAC[th]) THENL
   [ASM_REWRITE_TAC[REAL_NEG_EQ_0; REAL_DIV_EQ_0]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL [RATIONAL_TAC; RATIONAL_TAC; ALL_TAC; ALL_TAC] THENL
   [ALL_TAC; REWRITE_TAC[option_INJ; PAIR_EQ]] THEN
  MAP_EVERY UNDISCH_TAC
   [`~(t = &0)`; `~(t pow 3 - s pow 2 * t = &0)`;
    `y = s pow 3 - &9 * s * t pow 2`] THEN
  CONV_TAC REAL_FIELD);;

let EC_ISOG3_KUMMER_CHORD = prove
 (`!k x1 y1 x2 y2 l nu x3 y3 c d.
     y1 pow 2 = x1 pow 3 - &27 * k pow 2 /\
     y2 pow 2 = x2 pow 3 - &27 * k pow 2 /\
     ~(x2 - x1 = &0) /\ l * (x2 - x1) = y2 - y1 /\
     nu = y1 - l * x1 /\ x3 = l pow 2 - (x1 + x2) /\
     y3 = --(l * (x3 - x1) + y1) /\
     ~(nu pow 2 + &27 * k pow 2 = &0) /\
     c * (nu pow 2 + &27 * k pow 2) = --(nu * x3) /\
     d * (nu pow 2 + &27 * k pow 2) = --(&3 * k * x3)
     ==> (y3,--(&3 * k)) =
         eisk_mul (eisk_mul (y1,--(&3 * k)) (y2,--(&3 * k)))
                  (eisk_cube(c,d))`,
  REWRITE_TAC[eisk_mul; eisk_cube; PAIR_EQ] THEN CONV_TAC REAL_RING);;

let EC_ISOG3_KUMMER_TANGENT = prove
 (`!k x1 y1 l nu x3 y3 c d.
     y1 pow 2 = x1 pow 3 - &27 * k pow 2 /\
     ~(y1 = &0) /\ l * (&2 * y1) = &3 * x1 pow 2 /\
     nu = y1 - l * x1 /\ x3 = l pow 2 - (x1 + x1) /\
     y3 = --(l * (x3 - x1) + y1) /\
     ~(nu pow 2 + &27 * k pow 2 = &0) /\
     c * (nu pow 2 + &27 * k pow 2) = --(nu * x3) /\
     d * (nu pow 2 + &27 * k pow 2) = --(&3 * k * x3)
     ==> (y3,--(&3 * k)) =
         eisk_mul (eisk_mul (y1,--(&3 * k)) (y1,--(&3 * k)))
                  (eisk_cube(c,d))`,
  REWRITE_TAC[eisk_mul; eisk_cube; PAIR_EQ] THEN CONV_TAC REAL_RING);;

let EC_ISOG3_KUMMER_MUL = prove
 (`!k x1 y1 x2 y2 x3 y3.
        rational k /\ ~(k = &0) /\
        ec_curve(rational_field,&0,&0,&0,&0,--(&27 * k pow 2)) (SOME(x1,y1)) /\
        ec_curve(rational_field,&0,&0,&0,&0,--(&27 * k pow 2)) (SOME(x2,y2)) /\
        ec_add(rational_field,&0,&0,&0,&0,--(&27 * k pow 2))
          (SOME(x1,y1)) (SOME(x2,y2)) = SOME(x3,y3)
        ==> ?c d. rational c /\ rational d /\
                  (y3,--(&3 * k)) =
                  eisk_mul (eisk_mul (y1,--(&3 * k)) (y2,--(&3 * k)))
                           (eisk_cube(c,d))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[EC_CURVE_J0] THEN STRIP_TAC THEN
  UNDISCH_TAC
   `ec_add(rational_field,&0,&0,&0,&0,--(&27 * k pow 2))
      (SOME(x1,y1)) (SOME(x2,y2)) = SOME(x3,y3)` THEN
  ASM_SIMP_TAC[EC_ADD_J0] THEN
  COND_CASES_TAC THEN REWRITE_TAC[option_DISTINCT] THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF; option_INJ; PAIR_EQ] THEN
  ABBREV_TAC `l = if x1 = x2 then (&3 * x2 pow 2) / (&2 * y1)
                  else (y2 - y1) / (x2 - x1)` THEN
  SUBGOAL_THEN `rational l` ASSUME_TAC THENL
   [EXPAND_TAC "l" THEN COND_CASES_TAC THEN RATIONAL_TAC; ALL_TAC] THEN
  STRIP_TAC THEN
  ABBREV_TAC `nu = y1 - l * x1` THEN
  SUBGOAL_THEN `rational nu /\ rational x3` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "nu" THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rhs(concl th) = `x3:real`)) THEN
    CONJ_TAC THEN RATIONAL_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < nu pow 2 + &27 * k pow 2` ASSUME_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH `&0 <= a /\ &0 < b ==> &0 < a + &27 * b`) THEN
    ASM_REWRITE_TAC[REAL_LE_POW_2; REAL_LT_POW_2];
    ALL_TAC] THEN
  SUBGOAL_THEN `y3 = --(l * (x3 - x1) + y1)` ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`l pow 2 - (x1 + x2) = x3`;
      `--(l * (l pow 2 - (x1 + x2) - x1) + y1) = y3`] THEN
    CONV_TAC REAL_RING;
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`--(nu * x3) / (nu pow 2 + &27 * k pow 2)`;
    `--(&3 * k * x3) / (nu pow 2 + &27 * k pow 2)`] THEN
  CONJ_TAC THENL [RATIONAL_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [RATIONAL_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `--(nu * x3) / (nu pow 2 + &27 * k pow 2) * (nu pow 2 + &27 * k pow 2) =
    --(nu * x3) /\
    --(&3 * k * x3) / (nu pow 2 + &27 * k pow 2) *
    (nu pow 2 + &27 * k pow 2) = --(&3 * k * x3)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_DIV_RMUL; REAL_LT_IMP_NZ]; ALL_TAC] THEN
  ASM_CASES_TAC `x1:real = x2` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    SUBGOAL_THEN `y2:real = y1` SUBST_ALL_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`~(x2:real = x2 /\ y1 + y2 = &0)`;
        `y1 pow 2 = x2 pow 3 + --(&27 * k pow 2)`;
        `y2 pow 2 = x2 pow 3 + --(&27 * k pow 2)`] THEN
      CONV_TAC REAL_RING;
      ALL_TAC] THEN
    SUBGOAL_THEN `~(y1 = &0) /\ l * (&2 * y1) = &3 * x2 pow 2`
    STRIP_ASSUME_TAC THENL
     [SUBGOAL_THEN `~(y1 = &0)` ASSUME_TAC THENL
       [UNDISCH_TAC `~(x2:real = x2 /\ y1 + y1 = &0)` THEN REAL_ARITH_TAC;
        ASM_REWRITE_TAC[]] THEN
      SUBGOAL_THEN `l = (&3 * x2 pow 2) / (&2 * y1)` SUBST1_TAC THENL
       [EXPAND_TAC "l" THEN REWRITE_TAC[]; ALL_TAC] THEN
      UNDISCH_TAC `~(y1 = &0)` THEN CONV_TAC REAL_FIELD;
      ALL_TAC] THEN
    MATCH_MP_TAC EC_ISOG3_KUMMER_TANGENT THEN
    MAP_EVERY EXISTS_TAC [`x2:real`; `l:real`; `nu:real`; `x3:real`];
    SUBGOAL_THEN `l * (x2 - x1) = y2 - y1` ASSUME_TAC THENL
     [SUBGOAL_THEN `l = (y2 - y1) / (x2 - x1)` SUBST1_TAC THENL
       [EXPAND_TAC "l" THEN REWRITE_TAC[ASSUME `~(x1:real = x2)`];
        ALL_TAC] THEN
      UNDISCH_TAC `~(x1:real = x2)` THEN CONV_TAC REAL_FIELD;
      ALL_TAC] THEN
    MATCH_MP_TAC EC_ISOG3_KUMMER_CHORD THEN
    MAP_EVERY EXISTS_TAC
     [`x1:real`; `x2:real`; `l:real`; `nu:real`; `x3:real`]] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN ASM_REAL_ARITH_TAC);;

let eisk_of = define
 `eisk_of (a:int,b:int) =
        (real_of_int a - real_of_int b / &2,real_of_int b / &2)`;;

let EISK_OF_MUL = prove
 (`!z w. eisk_of(ring_mul eisenstein_ring z w) =
         eisk_mul (eisk_of z) (eisk_of w)`,
  REWRITE_TAC[FORALL_PAIR_THM; EISENSTEIN_RING_CLAUSES; eisk_of; eisk_mul;
              PAIR_EQ; int_sub_th; int_add_th; int_mul_th] THEN
  REAL_ARITH_TAC);;

let EISK_OF_CUBE = prove
 (`!z. eisk_of(ring_pow eisenstein_ring z 3) = eisk_cube(eisk_of z)`,
  REWRITE_TAC[num_CONV `3`; num_CONV `2`; num_CONV `1`; ring_pow] THEN
  REWRITE_TAC[EISK_OF_MUL; FORALL_PAIR_THM; EISENSTEIN_RING_CLAUSES] THEN
  REWRITE_TAC[eisk_of; eisk_mul; eisk_cube; PAIR_EQ; int_of_num_th] THEN
  CONV_TAC REAL_RING);;

let EISK_CUBE_MUL = prove
 (`!z w. eisk_cube(eisk_mul z w) = eisk_mul (eisk_cube z) (eisk_cube w)`,
  REWRITE_TAC[FORALL_PAIR_THM; eisk_mul; eisk_cube; PAIR_EQ] THEN
  CONV_TAC REAL_RING);;

(* ------------------------------------------------------------------------- *)
(* Descent with the canonical height: if every point is a torsion point      *)
(* plus an m-th multiple (m >= 2), then every point is torsion.              *)
(* ------------------------------------------------------------------------- *)

let EC_CANHEIGHT_DESCENT = prove
 (`!a1 a2 a3 a4 a6 m.
     rational a1 /\ rational a2 /\ rational a3 /\ rational a4 /\
     rational a6 /\ ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0) /\
     2 <= m /\
     (!P. ec_curve(rational_field,a1,a2,a3,a4,a6) P
          ==> ?t Q. ec_curve(rational_field,a1,a2,a3,a4,a6) t /\
                    (?n. ~(n = 0) /\
                         group_pow (ec_group(rational_field,a1,a2,a3,a4,a6))
                                   t n = NONE) /\
                    ec_curve(rational_field,a1,a2,a3,a4,a6) Q /\
                    P = ec_add (rational_field,a1,a2,a3,a4,a6) t
                          (group_pow (ec_group(rational_field,a1,a2,a3,a4,a6))
                                     Q m))
     ==> !P. ec_curve(rational_field,a1,a2,a3,a4,a6) P
             ==> ?n. ~(n = 0) /\
                     group_pow (ec_group(rational_field,a1,a2,a3,a4,a6)) P n =
                     NONE`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(LABEL_TAC "desc" o check (is_forall o concl)) THEN
  MP_TAC(SPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`]
    EC_CANHEIGHT_EQ_0) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> SIMP_TAC[GSYM th]) THEN
  SUBGOAL_THEN
   `WF(\P Q. ec_curve(rational_field,a1,a2,a3,a4,a6) P /\
             ec_canheight(rational_field,a1,a2,a3,a4,a6) P <
             ec_canheight(rational_field,a1,a2,a3,a4,a6) Q)`
  MP_TAC THENL
   [MATCH_MP_TAC WF_FINITE THEN REWRITE_TAC[REAL_LT_REFL] THEN
    CONJ_TAC THENL [MESON_TAC[REAL_LT_TRANS]; ALL_TAC] THEN
    X_GEN_TAC `Q:(real#real)option` THEN MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `{P | ec_curve(rational_field,a1,a2,a3,a4,a6) P /\
           ec_canheight(rational_field,a1,a2,a3,a4,a6) P <=
           ec_canheight(rational_field,a1,a2,a3,a4,a6) Q}` THEN
    ASM_SIMP_TAC[EC_CANHEIGHT_FINITE] THEN
    SIMP_TAC[SUBSET; IN_ELIM_THM; REAL_LT_IMP_LE];
    REWRITE_TAC[WF_IND] THEN DISCH_THEN MATCH_MP_TAC] THEN
  X_GEN_TAC `P:(real#real)option` THEN
  DISCH_THEN(LABEL_TAC "ind") THEN DISCH_TAC THEN
  REMOVE_THEN "desc" (MP_TAC o SPEC `P:(real#real)option`) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`t:(real#real)option`; `Q:(real#real)option`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `k:num` STRIP_ASSUME_TAC)
    MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC) THEN
  SUBGOAL_THEN
   `ec_curve(rational_field,a1,a2,a3,a4,a6)
      (group_pow (ec_group(rational_field,a1,a2,a3,a4,a6)) Q m)`
  ASSUME_TAC THENL
   [MP_TAC(SPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`]
      EC_RATIONAL_GROUP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun gth ->
      MP_TAC(ISPECL [`ec_group(rational_field,a1,a2,a3,a4,a6)`;
                     `Q:(real#real)option`; `m:num`] GROUP_POW) THEN
      REWRITE_TAC[gth; IN]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_canheight(rational_field,a1,a2,a3,a4,a6)
     (ec_add (rational_field,a1,a2,a3,a4,a6) t
       (group_pow (ec_group(rational_field,a1,a2,a3,a4,a6)) Q m)) =
    &m pow 2 * ec_canheight(rational_field,a1,a2,a3,a4,a6) Q`
  SUBST_ALL_TAC THENL
   [MP_TAC(ISPECL [`rational_field`; `a1:real`; `a2:real`; `a3:real`;
                   `a4:real`; `a6:real`; `t:(real#real)option`;
                   `group_pow (ec_group(rational_field,a1,a2,a3,a4,a6)) Q m`]
      EC_ADD_SYM) THEN
    ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD; IN_RATIONAL_FIELD] THEN
    DISCH_THEN SUBST1_TAC THEN
    MP_TAC(SPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`]
      EC_CANHEIGHT_ADD_TORSION) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL
     [`group_pow (ec_group(rational_field,a1,a2,a3,a4,a6)) Q m`;
      `t:(real#real)option`; `k:num`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(SPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`]
      EC_CANHEIGHT_POW) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `ec_canheight(rational_field,a1,a2,a3,a4,a6) Q = &0` THEN
  ASM_REWRITE_TAC[REAL_MUL_RZERO] THEN
  REMOVE_THEN "ind" (MP_TAC o SPEC `Q:(real#real)option`) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN
  MP_TAC(SPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`]
    EC_CANHEIGHT_POS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `Q:(real#real)option`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `&4 <= &m pow 2` ASSUME_TAC THENL
   [MP_TAC(SPECL [`2`; `&2`; `&m`] REAL_POW_LE2) THEN
    ASM_REWRITE_TAC[REAL_OF_NUM_LE; LE_0] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`&m pow 2 - &4`;
                `ec_canheight(rational_field,a1,a2,a3,a4,a6) Q`]
    REAL_LE_MUL) THEN
  POP_ASSUM MP_TAC THEN POP_ASSUM MP_TAC THEN
  UNDISCH_TAC `~(ec_canheight(rational_field,a1,a2,a3,a4,a6) Q = &0)` THEN
  REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* E': y^2 = x^3 + 16. Here y - 4 is always a cube (the classes 2 and 4      *)
(* would solve X^3 + 2 Y^3 + 4 Z^3 = 0), so phihat maps E(Q) onto E'(Q).     *)
(* ------------------------------------------------------------------------- *)

let FLT3_COPRIME_SUMDIFF = INTEGER_RULE
 `!a1 b1 a b n E c c3 u v:int.
        coprime(a1,c) /\ coprime(a1,c3) /\ coprime(n,E) /\
        a = u * a1 /\ b = v * b1 /\ a + b = c * n /\ b - a = c3 * E
        ==> coprime(a1,b1)`;;

let FLT3_DUAL_CURVE_INT = prove
 (`!n e m:int.
        coprime(n,e) /\ (n - &4 * e pow 3) * (n + &4 * e pow 3) = m pow 3 /\
        ~(n - &4 * e pow 3 = &0) /\ ~(n + &4 * e pow 3 = &0)
        ==> ?i r. n - &4 * e pow 3 = &2 pow i * r pow 3`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC `a = (n:int) - &4 * e pow 3` THEN
  ABBREV_TAC `b = (n:int) + &4 * e pow 3` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `~(m:int = &0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `(a:int) * b = &0 pow 3` THEN
    ASM_REWRITE_TAC[INT_POW_ZERO; ARITH_EQ; INT_ENTIRE];
    ALL_TAC] THEN
  MP_TAC(SPECL [`2`; `a:int`] INT_PPOW_EXTRACT) THEN
  MP_TAC(SPECL [`2`; `b:int`] INT_PPOW_EXTRACT) THEN
  MP_TAC(SPECL [`2`; `m:int`] INT_PPOW_EXTRACT) THEN
  ASM_REWRITE_TAC[PRIME_2; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`k:num`; `m1:int`] THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`j:num`; `b1:int`] THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`i:num`; `a1:int`] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`2`; `(i:num) + j`; `(k:num) * 3`; `(a1:int) * b1`;
                `(m1:int) pow 3`] INT_PPOW_UNIQUE) THEN
  ASM_SIMP_TAC[PRIME_2; INT_PRIME_DIVPROD_EQ; INT_PRIME_2] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[INT_POW_ADD; GSYM INT_POW_POW] THEN
      UNDISCH_TAC `(a:int) * b = m pow 3` THEN ASM_REWRITE_TAC[] THEN
      CONV_TAC INT_RING;
      ASM_MESON_TAC[INT_PRIME_DIVPOW; INT_PRIME_2]];
    STRIP_TAC] THEN
  SUBGOAL_THEN `coprime(a1:int,b1)` ASSUME_TAC THENL
   [MATCH_MP_TAC FLT3_COPRIME_SUMDIFF THEN
    MAP_EVERY EXISTS_TAC
     [`a:int`; `b:int`; `n:int`; `(e:int) pow 3`; `&2:int`; `&8:int`;
      `(&2:int) pow i`; `(&2:int) pow j`] THEN
    REPEAT CONJ_TAC THENL
     [ONCE_REWRITE_TAC[INT_COPRIME_SYM] THEN
      ASM_SIMP_TAC[INT_PRIME_COPRIME_EQ; INT_PRIME_2];
      REWRITE_TAC[INT_ARITH `&8:int = &2 pow 3`; INT_COPRIME_RPOW] THEN
      ONCE_REWRITE_TAC[INT_COPRIME_SYM] THEN
      ASM_SIMP_TAC[INT_PRIME_COPRIME_EQ; INT_PRIME_2];
      ASM_REWRITE_TAC[INT_COPRIME_RPOW];
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[];
      MAP_EVERY EXPAND_TAC ["a"; "b"] THEN INT_ARITH_TAC;
      MAP_EVERY EXPAND_TAC ["a"; "b"] THEN INT_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(SPECL [`3`; `a1:int`; `b1:int`; `m1:int`] INT_COPRIME_POW_ODD) THEN
  ASM_REWRITE_TAC[ARITH_ODD] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:int` (X_CHOOSE_THEN `s:int`
    STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`i:num`; `r:int`] THEN ASM_REWRITE_TAC[]);;

let FLT3_DUAL_CURVE_TWIST = prove
 (`!x y w. rational x /\ rational y /\ rational w /\
           y pow 2 = x pow 3 + &16 /\ ~(w = &0)
           ==> ~(y - &4 = &2 * w pow 3) /\ ~(y - &4 = &4 * w pow 3)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THEN DISCH_TAC THENL
   [MP_TAC(SPECL [`w:real`; `--(x / (&2 * w))`; `&1`] RATIONAL_CUBE_124);
    MP_TAC(SPECL [`x / (&2 * w)`; `--w:real`; `-- &1`] RATIONAL_CUBE_124)] THEN
  ASM_SIMP_TAC[RATIONAL_CLOSED; REAL_NEG_EQ_0; REAL_OF_NUM_EQ; ARITH_EQ] THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
  UNDISCH_TAC `~(w = &0)` THEN CONV_TAC REAL_FIELD);;

let FLT3_DUAL_CURVE_CUBE = prove
 (`!x y. rational x /\ rational y /\ y pow 2 = x pow 3 + &16 /\ ~(y = &4)
         ==> ?w. rational w /\ y - &4 = w pow 3`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`&16`; `x:real`; `y:real`] RATIONAL_POINT_E2E3) THEN
  ASM_REWRITE_TAC[INTEGER_CLOSED; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`m:int`; `n:int`; `e:int`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(real_of_int e = &0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM int_of_num_th; GSYM int_eq]; ALL_TAC] THEN
  SUBGOAL_THEN `((n:int) - &4 * e pow 3) * (n + &4 * e pow 3) = m pow 3`
  ASSUME_TAC THENL
   [REWRITE_TAC[int_eq; int_mul_th; int_sub_th; int_add_th; int_pow_th;
                int_of_num_th] THEN
    UNDISCH_TAC `y pow 2 = x pow 3 + &16` THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `~(real_of_int e = &0)` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN `~((n:int) - &4 * e pow 3 = &0)` ASSUME_TAC THENL
   [UNDISCH_TAC `~(y = &4)` THEN ASM_REWRITE_TAC[CONTRAPOS_THM] THEN
    REWRITE_TAC[int_eq; int_mul_th; int_sub_th; int_pow_th;
                int_of_num_th] THEN
    UNDISCH_TAC `~(real_of_int e = &0)` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  ASM_CASES_TAC `(n:int) + &4 * e pow 3 = &0` THENL
   [EXISTS_TAC `-- &2` THEN SIMP_TAC[RATIONAL_CLOSED] THEN
    FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
    ASM_REWRITE_TAC[int_eq; int_add_th; int_mul_th; int_pow_th;
                    int_of_num_th] THEN
    UNDISCH_TAC `~(real_of_int e = &0)` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  MP_TAC(SPECL [`n:int`; `e:int`; `m:int`] FLT3_DUAL_CURVE_INT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[LEFT_IMP_EXISTS_THM]] THEN
  MAP_EVERY X_GEN_TAC [`i:num`; `r:int`] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`i:num`; `3`] DIVISION) THEN REWRITE_TAC[ARITH_EQ] THEN
  SPEC_TAC(`i MOD 3`,`t:num`) THEN SPEC_TAC(`i DIV 3`,`q:num`) THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC) THEN
  SUBGOAL_THEN `~(r:int = &0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `~((n:int) - &4 * e pow 3 = &0)` THEN
    ASM_REWRITE_TAC[INT_POW_ZERO; ARITH_EQ; INT_MUL_RZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `rational(&2 pow q * real_of_int r / real_of_int e) /\
    ~(&2 pow q * real_of_int r / real_of_int e = &0) /\
    y - &4 = &2 pow t * (&2 pow q * real_of_int r / real_of_int e) pow 3`
  MP_TAC THENL
   [REPEAT CONJ_TAC THENL
     [SIMP_TAC[RATIONAL_CLOSED; RATIONAL_REAL_OF_INT];
      REWRITE_TAC[real_div; REAL_ENTIRE; REAL_POW_EQ_0; REAL_INV_EQ_0;
                  REAL_OF_NUM_EQ; ARITH_EQ] THEN
      ASM_REWRITE_TAC[GSYM int_of_num_th; GSYM int_eq];
      UNDISCH_TAC
       `(n:int) - &4 * e pow 3 = &2 pow (q * 3 + t) * r pow 3` THEN
      ASM_REWRITE_TAC[int_eq; int_sub_th; int_mul_th; int_pow_th;
                      int_of_num_th] THEN
      REWRITE_TAC[REAL_POW_ADD; GSYM REAL_POW_POW] THEN
      UNDISCH_TAC `~(real_of_int e = &0)` THEN CONV_TAC REAL_FIELD];
    SPEC_TAC(`&2 pow q * real_of_int r / real_of_int e`,`w0:real`) THEN
    GEN_TAC THEN STRIP_TAC] THEN
  UNDISCH_TAC `y - &4 = &2 pow t * w0 pow 3` THEN
  SUBGOAL_THEN `(t:num) = 0 \/ t = 1 \/ t = 2` MP_TAC THENL
   [UNDISCH_TAC `(t:num) < 3` THEN ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
  CONV_TAC(ONCE_DEPTH_CONV REAL_RAT_POW_CONV) THEN
  REWRITE_TAC[REAL_MUL_LID] THEN DISCH_TAC THENL
   [EXISTS_TAC `w0:real` THEN ASM_REWRITE_TAC[];
    MP_TAC(SPECL [`x:real`; `y:real`; `w0:real`] FLT3_DUAL_CURVE_TWIST) THEN
    ASM_REWRITE_TAC[];
    MP_TAC(SPECL [`x:real`; `y:real`; `w0:real`] FLT3_DUAL_CURVE_TWIST) THEN
    ASM_REWRITE_TAC[]]);;

let FLT3_CURVE_SPECIAL = prove
 (`ec_curve(rational_field,&0,&0,&0,&0,--(&432)) (SOME(&12,&36)) /\
   ec_curve(rational_field,&0,&0,&0,&0,--(&432)) (SOME(&12,--(&36))) /\
   ec_neg(rational_field,&0,&0,&0,&0,--(&432)) (SOME(&12,&36)) =
   SOME(&12,--(&36)) /\
   ec_neg(rational_field,&0,&0,&0,&0,--(&432)) (SOME(&12,--(&36))) =
   SOME(&12,&36) /\
   ec_isog3_dual (&16) (SOME(&12,&36)) = SOME(&0,&4) /\
   ec_isog3_dual (&16) (SOME(&12,--(&36))) = SOME(&0,--(&4)) /\
   (&36,--(&12)) =
   eisk_mul (--(&1) / &2,--(&1) / &2) (eisk_cube(&0,--(&2))) /\
   (--(&36),--(&12)) =
   eisk_mul (--(&1) / &2,&1 / &2) (eisk_cube(&0,--(&2)))`,
  REWRITE_TAC[EC_CURVE_J0; EC_NEG_J0; ec_isog3_dual; eisk_mul; eisk_cube;
              RATIONAL_NUM; RATIONAL_NEG_EQ; REAL_NEG_NEG] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV);;

let FLT3_ISOG3_DUAL_ONTO = prove
 (`!R. ec_curve(rational_field,&0,&0,&0,&0,&16) R
       ==> ?Q. ec_curve(rational_field,&0,&0,&0,&0,--(&432)) Q /\
               ec_isog3_dual (&16) Q = R`,
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM] THEN CONJ_TAC THENL
   [DISCH_TAC THEN EXISTS_TAC `NONE:(real#real)option` THEN
    REWRITE_TAC[EC_CURVE_J0; ec_isog3_dual];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:real`; `y:real`] THEN
  REWRITE_TAC[EC_CURVE_J0] THEN STRIP_TAC THEN
  ASM_CASES_TAC `y = &4` THENL
   [EXISTS_TAC `SOME(&12,&36)` THEN REWRITE_TAC[FLT3_CURVE_SPECIAL] THEN
    REWRITE_TAC[option_INJ; PAIR_EQ] THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `y pow 2 = x pow 3 + &16` THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC REAL_RING;
    ALL_TAC] THEN
  MP_TAC(SPECL [`x:real`; `y:real`] FLT3_DUAL_CURVE_CUBE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:real` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`&4`; `x:real`; `y:real`; `w:real`] EC_ISOG3_DUAL_IMAGE) THEN
  CONV_TAC(ONCE_DEPTH_CONV REAL_RAT_REDUCE_CONV) THEN
  ASM_REWRITE_TAC[RATIONAL_NUM; EC_CURVE_J0] THEN
  DISCH_THEN MATCH_MP_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
  UNDISCH_TAC `y - &4 = &0 pow 3` THEN ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* E: y^2 = x^3 - 432. For a point (m/e^2,n/e^3), n - 12 e^3 sqrt(-3) is     *)
(* a unit times a cube in ZZ[omega]. So y - 12 sqrt(-3) is 1, omega or       *)
(* omega^2 mod cubes, and the last two classes are those of (12,-36) and     *)
(* (12,36). Hence every point is t + 3Q with t in {O, (12,36), (12,-36)}.    *)
(* ------------------------------------------------------------------------- *)

let EISENSTEIN_CURVE_COMMON_PRIME = prove
 (`!n e:int p.
        coprime(n,e) /\ ring_prime eisenstein_ring p /\
        ring_divides eisenstein_ring p (n - &12 * e pow 3,--(&24) * e pow 3) /\
        ring_divides eisenstein_ring p (n + &12 * e pow 3,&24 * e pow 3)
        ==> ring_divides eisenstein_ring p (&2,&0) \/
            ring_divides eisenstein_ring p (&1,&2)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`eisenstein_ring`;
                 `(n - &12 * (e:int) pow 3,--(&24) * e pow 3)`;
                 `(n + &12 * (e:int) pow 3,&24 * e pow 3)`; `p:int#int`]
         RING_DIVIDES_ADD) THEN
  MP_TAC(ISPECL [`eisenstein_ring`; `(n + &12 * (e:int) pow 3,&24 * e pow 3)`;
                 `(n - &12 * (e:int) pow 3,--(&24) * e pow 3)`; `p:int#int`]
         RING_DIVIDES_SUB) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_add eisenstein_ring (n - &12 * e pow 3,--(&24) * e pow 3)
                             (n + &12 * e pow 3,&24 * e pow 3) =
    ring_mul eisenstein_ring (&2,&0) (n,&0) /\
    ring_sub eisenstein_ring (n + &12 * e pow 3,&24 * e pow 3)
                             (n - &12 * e pow 3,--(&24) * e pow 3) =
    ring_mul eisenstein_ring (&1,&2)
     (ring_mul eisenstein_ring (ring_pow eisenstein_ring (&2,&0) 3)
       (ring_mul eisenstein_ring (&3,&0) (ring_pow eisenstein_ring (e,&0) 3)))`
  (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[EISENSTEIN_RING_POW_INT; EISENSTEIN_RING_CLAUSES; PAIR_EQ] THEN
    CONV_TAC INT_RING;
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_PRIME_DIVIDES_MUL; EISENSTEIN_CARRIER] THEN
  SUBGOAL_THEN
   `ring_divides eisenstein_ring p (ring_pow eisenstein_ring (&2,&0) 3)
    ==> ring_divides eisenstein_ring p (&2,&0)`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_PRIME_DIVIDES_POW; EISENSTEIN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_divides eisenstein_ring p (ring_pow eisenstein_ring (e,&0) 3)
    ==> ring_divides eisenstein_ring p (e,&0)`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_PRIME_DIVIDES_POW; EISENSTEIN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_divides eisenstein_ring p (&3,&0)
    ==> ring_divides eisenstein_ring p (&1,&2)`
  ASSUME_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`eisenstein_ring`; `p:int#int`; `(&1:int,&2:int)`;
                   `(--(&1):int,--(&2):int)`] RING_PRIME_DIVIDES_MUL) THEN
    ASM_REWRITE_TAC[EISENSTEIN_CARRIER] THEN
    SUBGOAL_THEN
     `ring_mul eisenstein_ring (&1,&2) (--(&1),--(&2)) = (&3:int,&0:int)`
    SUBST1_TAC THENL
     [REWRITE_TAC[EISENSTEIN_RING_CLAUSES; PAIR_EQ] THEN
      CONV_TAC INT_REDUCE_CONV;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(&1:int,&2:int) =
      ring_mul eisenstein_ring (--(&1),--(&2)) (--(&1),&0)`
    SUBST1_TAC THENL
     [REWRITE_TAC[EISENSTEIN_RING_CLAUSES; PAIR_EQ] THEN
      CONV_TAC INT_REDUCE_CONV;
      ASM_SIMP_TAC[RING_DIVIDES_RMUL; EISENSTEIN_CARRIER]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ring_divides eisenstein_ring p (n,&0) /\
      ring_divides eisenstein_ring p (e,&0))`
  MP_TAC THENL
   [STRIP_TAC THEN
    MP_TAC(SPECL [`n:int`; `e:int`] EISENSTEIN_INT_COPRIME) THEN
    ASM_REWRITE_TAC[ring_coprime] THEN
    DISCH_THEN(MP_TAC o SPEC `p:int#int` o CONJUNCT2 o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[ring_prime];
    ALL_TAC] THEN
  ASM_SMT_TAC[]);;

let EISENSTEIN_NORM_COPRIME_6 = prove
 (`!w. ~ring_divides eisenstein_ring (&2,&0) w /\
       ~ring_divides eisenstein_ring (&1,&2) w
       ==> coprime(eis_norm w,&6)`,
  GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[INT_ARITH `&6:int = &2 * &3`; INT_COPRIME_RMUL] THEN
  ONCE_REWRITE_TAC[INT_COPRIME_SYM] THEN
  SIMP_TAC[INT_PRIME_COPRIME_EQ; INT_PRIME_2; INT_PRIME; PRIME_CONV `prime 3`;
           INT_ABS_NUM; NUM_OF_INT_OF_NUM] THEN
  REWRITE_TAC[GSYM EISENSTEIN_INT_DIVIDES] THEN
  REWRITE_TAC[GSYM EIS_MUL_CONJ] THEN
  ASM_SIMP_TAC[RING_PRIME_DIVIDES_MUL; EISENSTEIN_PRIME_2;
               EISENSTEIN_CARRIER] THEN
  CONJ_TAC THENL
   [ONCE_REWRITE_TAC[GSYM EIS_CONJ_DIVIDES] THEN
    REWRITE_TAC[EIS_CONJ_CONJ; eis_conj] THEN CONV_TAC INT_REDUCE_CONV THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_divides eisenstein_ring (&1,&2)
     (ring_mul eisenstein_ring w (eis_conj w))`
  MP_TAC THENL
   [MATCH_MP_TAC RING_DIVIDES_TRANS THEN EXISTS_TAC `(&3:int,&0:int)` THEN
    ASM_REWRITE_TAC[ring_divides; EISENSTEIN_CARRIER] THEN
    EXISTS_TAC `(--(&1):int,--(&2):int)` THEN
    REWRITE_TAC[EISENSTEIN_RING_CLAUSES; PAIR_EQ] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_PRIME_DIVIDES_MUL; EISENSTEIN_PRIME_SQRT3;
               EISENSTEIN_CARRIER] THEN
  ONCE_REWRITE_TAC[GSYM EIS_CONJ_DIVIDES] THEN
  REWRITE_TAC[EIS_CONJ_CONJ; EIS_CONJ_SQRT3] THEN
  REWRITE_TAC[ring_divides; EISENSTEIN_CARRIER] THEN
  DISCH_THEN(X_CHOOSE_TAC `x:int#int`) THEN
  UNDISCH_TAC `~ring_divides eisenstein_ring (&1,&2) w` THEN
  REWRITE_TAC[ring_divides; EISENSTEIN_CARRIER] THEN
  EXISTS_TAC `ring_mul eisenstein_ring (--(&1),&0) (x:int#int)` THEN
  ASM_REWRITE_TAC[] THEN SPEC_TAC(`x:int#int`,`x:int#int`) THEN
  REWRITE_TAC[FORALL_PAIR_THM; EISENSTEIN_RING_CLAUSES; PAIR_EQ] THEN
  INT_ARITH_TAC);;

let RING_CUBE_REARRANGE = prove
 (`!r X Y u d:A.
        X IN ring_carrier r /\ Y IN ring_carrier r /\
        u IN ring_carrier r /\ d IN ring_carrier r
        ==> ring_mul r (ring_pow r X 3)
             (ring_mul r (ring_pow r Y 3) (ring_mul r u (ring_pow r d 3))) =
            ring_mul r u (ring_pow r (ring_mul r X (ring_mul r Y d)) 3)`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let EISENSTEIN_CURVE_CUBE = prove
 (`!m n e:int.
        coprime(n,e) /\ n pow 2 + &432 * e pow 6 = m pow 3
        ==> ?u d. ring_unit eisenstein_ring u /\
                  (n - &12 * e pow 3,--(&24) * e pow 3) =
                  ring_mul eisenstein_ring u (ring_pow eisenstein_ring d 3)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `eis_norm(n - &12 * e pow 3,--(&24) * e pow 3) = m pow 3 /\
    eis_conj(n - &12 * e pow 3,--(&24) * e pow 3) =
    (n + &12 * e pow 3,&24 * e pow 3)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[eis_norm; eis_conj; PAIR_EQ] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN CONV_TAC INT_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN `~((n - &12 * e pow 3,--(&24) * e pow 3) = (&0:int,&0:int))`
  ASSUME_TAC THENL
   [REWRITE_TAC[PAIR_EQ; INT_ARITH `--(&24) * x = &0 <=> x:int = &0`] THEN
    REWRITE_TAC[INT_POW_EQ_0; ARITH_EQ] THEN STRIP_TAC THEN
    UNDISCH_TAC `coprime(n:int,e)` THEN
    UNDISCH_TAC `n - &12 * (e:int) pow 3 = &0` THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC INT_REDUCE_CONV THEN REWRITE_TAC[INT_SUB_RZERO] THEN
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[INT_COPRIME_0; INT_DIVIDES_ZERO] THEN CONV_TAC INT_REDUCE_CONV;
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP EISENSTEIN_EXTRACT_2_SQRT3) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`A:num`; `B:num`; `w:int#int`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&4 pow A * &3 pow B * eis_norm w = (m:int) pow 3`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `eis_norm(n - &12 * (e:int) pow 3,--(&24) * e pow 3) = m pow 3` THEN
    FIRST_ASSUM(SUBST1_TAC o check (fun th ->
      is_eq(concl th) &&
      lhs(concl th) = `(n - &12 * (e:int) pow 3,--(&24) * e pow 3)`)) THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[EIS_NORM_MUL; EIS_NORM_POW] THEN
    REWRITE_TAC[eis_norm] THEN CONV_TAC INT_REDUCE_CONV;
    ALL_TAC] THEN
  MP_TAC(SPEC `w:int#int` EISENSTEIN_NORM_COPRIME_6) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`A:num`; `B:num`; `eis_norm w`; `m:int`] INT_CUBE_23) THEN
  ASM_REWRITE_TAC[divides] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `a:num` SUBST_ALL_TAC)
   (CONJUNCTS_THEN2 (X_CHOOSE_THEN `b:num` SUBST_ALL_TAC)
                    (X_CHOOSE_TAC `m':int`))) THEN
  SUBGOAL_THEN `ring_coprime eisenstein_ring (w,eis_conj w)` ASSUME_TAC THENL
   [SIMP_TAC[UFD_COPRIME; UFD_EISENSTEIN_RING; EISENSTEIN_CARRIER] THEN
    CONJ_TAC THENL
     [DISCH_THEN(MP_TAC o CONJUNCT1) THEN DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC
       `~((n - &12 * (e:int) pow 3,--(&24) * e pow 3) = (&0,&0))` THEN
      ASM_REWRITE_TAC[GSYM(CONJUNCT1(CONJUNCT2 EISENSTEIN_RING_CLAUSES))] THEN
      SIMP_TAC[RING_MUL_RZERO; RING_POW; EISENSTEIN_CARRIER];
      ALL_TAC] THEN
    X_GEN_TAC `p:int#int` THEN DISCH_TAC THEN STRIP_TAC THEN
    MP_TAC(SPECL [`n:int`; `e:int`; `p:int#int`]
      EISENSTEIN_CURVE_COMMON_PRIME) THEN
    ASM_REWRITE_TAC[NOT_IMP] THEN CONJ_TAC THENL
     [CONJ_TAC THENL
       [FIRST_ASSUM(SUBST1_TAC o check (fun th ->
          is_eq(concl th) &&
          lhs(concl th) = `(n - &12 * (e:int) pow 3,--(&24) * e pow 3)`)) THEN
        ASM_SIMP_TAC[RING_DIVIDES_LMUL; EISENSTEIN_CARRIER];
        FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
          is_eq(concl th) &&
          rhs(concl th) = `(n + &12 * (e:int) pow 3,&24 * e pow 3)`)) THEN
        FIRST_ASSUM(SUBST1_TAC o check (fun th ->
          is_eq(concl th) &&
          lhs(concl th) = `(n - &12 * (e:int) pow 3,--(&24) * e pow 3)`)) THEN
        REWRITE_TAC[EIS_CONJ_MUL; EIS_CONJ_POW] THEN
        ASM_SIMP_TAC[RING_DIVIDES_LMUL; EISENSTEIN_CARRIER]];
      ALL_TAC] THEN
    REWRITE_TAC[DE_MORGAN_THM] THEN CONJ_TAC THEN DISCH_TAC THENL
     [MP_TAC(ISPECL [`eisenstein_ring`; `p:int#int`; `(&2:int,&0:int)`]
        RING_NONUNIT_DIVIDES_IRREDUCIBLE) THEN
      ANTS_TAC THENL
       [ASM_SMT_TAC[ring_prime; EISENSTEIN_IRREDUCIBLE_2]; ALL_TAC] THEN
      REWRITE_TAC[ring_associates] THEN STRIP_TAC THEN
      UNDISCH_TAC `~ring_divides eisenstein_ring (&2,&0) w` THEN
      ASM_MESON_TAC[RING_DIVIDES_TRANS];
      MP_TAC(ISPECL [`eisenstein_ring`; `p:int#int`; `(&1:int,&2:int)`]
        RING_NONUNIT_DIVIDES_IRREDUCIBLE) THEN
      ANTS_TAC THENL
       [ASM_SMT_TAC[ring_prime; EISENSTEIN_IRREDUCIBLE_SQRT3]; ALL_TAC] THEN
      REWRITE_TAC[ring_associates] THEN STRIP_TAC THEN
      UNDISCH_TAC `~ring_divides eisenstein_ring (&1,&2) w` THEN
      ASM_MESON_TAC[RING_DIVIDES_TRANS]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul eisenstein_ring w (eis_conj w) =
    ring_pow eisenstein_ring (m',&0) 3`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[EIS_MUL_CONJ; EISENSTEIN_RING_POW_INT]; ALL_TAC] THEN
  MP_TAC(ISPECL [`eisenstein_ring`; `w:int#int`; `eis_conj w`;
                 `(m':int,&0:int)`; `3`] UFD_COPRIME_MUL_POW) THEN
  ASM_REWRITE_TAC[UFD_EISENSTEIN_RING; EISENSTEIN_CARRIER] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`u:int#int`; `dd:int#int`] THEN STRIP_TAC THEN
  EXISTS_TAC `u:int#int` THEN
  EXISTS_TAC `ring_mul eisenstein_ring (ring_pow eisenstein_ring (&2,&0) a)
               (ring_mul eisenstein_ring (ring_pow eisenstein_ring (&1,&2) b)
                         dd)` THEN
  ASM_REWRITE_TAC[] THEN
  ONCE_REWRITE_TAC[MULT_SYM] THEN
  SIMP_TAC[RING_POW_MUL; EISENSTEIN_CARRIER] THEN
  MATCH_MP_TAC RING_CUBE_REARRANGE THEN REWRITE_TAC[EISENSTEIN_CARRIER]);;

let FLT3_CURVE_GROUP = prove
 (`abelian_group(ec_group(rational_field,&0,&0,&0,&0,--(&432))) /\
   group_carrier(ec_group(rational_field,&0,&0,&0,&0,--(&432))) =
   ec_curve(rational_field,&0,&0,&0,&0,--(&432)) /\
   group_id(ec_group(rational_field,&0,&0,&0,&0,--(&432))) = NONE /\
   group_inv(ec_group(rational_field,&0,&0,&0,&0,--(&432))) =
   ec_neg(rational_field,&0,&0,&0,&0,--(&432)) /\
   group_mul(ec_group(rational_field,&0,&0,&0,&0,--(&432))) =
   ec_add(rational_field,&0,&0,&0,&0,--(&432))`,
  MATCH_MP_TAC EC_GROUP_J0 THEN
  REWRITE_TAC[RATIONAL_NUM; RATIONAL_NEG_EQ] THEN REAL_ARITH_TAC);;

let FLT3_CURVE_CUBE_TRIPLE = prove
 (`!x y s t. ec_curve(rational_field,&0,&0,&0,&0,--(&432)) (SOME(x,y)) /\
             rational s /\ rational t /\ (y,--(&12)) = eisk_cube(s,t)
             ==> ?Q. ec_curve(rational_field,&0,&0,&0,&0,--(&432)) Q /\
                     SOME(x,y) =
                     group_pow (ec_group(rational_field,&0,&0,&0,&0,--(&432)))
                               Q 3`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`&4`; `x:real`; `y:real`; `s:real`; `t:real`]
    EC_ISOG3_IMAGE) THEN
  CONV_TAC(ONCE_DEPTH_CONV REAL_RAT_REDUCE_CONV) THEN
  ASM_REWRITE_TAC[RATIONAL_NUM] THEN
  DISCH_THEN(X_CHOOSE_THEN `R:(real#real)option` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPEC `R:(real#real)option` FLT3_ISOG3_DUAL_ONTO) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `Q:(real#real)option` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `Q:(real#real)option` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`&16`; `Q:(real#real)option`] EC_ISOG3_TRIPLE) THEN
  CONV_TAC(ONCE_DEPTH_CONV REAL_RAT_REDUCE_CONV) THEN
  ASM_REWRITE_TAC[RATIONAL_NUM] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_MESON_TAC[]);;

let FLT3_CURVE_KUMMER_CLASS = prove
 (`!x y. ec_curve(rational_field,&0,&0,&0,&0,--(&432)) (SOME(x,y))
         ==> ?s t. rational s /\ rational t /\
                   ((y,--(&12)) = eisk_cube(s,t) \/
                    (y,--(&12)) =
                    eisk_mul (--(&1) / &2,&1 / &2) (eisk_cube(s,t)) \/
                    (y,--(&12)) =
                    eisk_mul (--(&1) / &2,--(&1) / &2) (eisk_cube(s,t)))`,
  REWRITE_TAC[EC_CURVE_J0] THEN REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`--(&432)`; `x:real`; `y:real`] RATIONAL_POINT_E2E3) THEN
  ASM_REWRITE_TAC[INTEGER_NEG; INTEGER_CLOSED] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`m:int`; `n:int`; `e:int`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(real_of_int e = &0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM int_of_num_th; GSYM int_eq]; ALL_TAC] THEN
  SUBGOAL_THEN `n pow 2 + &432 * e pow 6 = (m:int) pow 3` ASSUME_TAC THENL
   [REWRITE_TAC[int_eq; int_add_th; int_mul_th; int_pow_th; int_of_num_th] THEN
    UNDISCH_TAC `y pow 2 = x pow 3 + --(&432)` THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `~(real_of_int e = &0)` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  MP_TAC(SPECL [`m:int`; `n:int`; `e:int`] EISENSTEIN_CURVE_CUBE) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM; FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`u1:int`; `u2:int`; `d1:int`; `d2:int`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC (MP_TAC o AP_TERM `eisk_of`)) THEN
  REWRITE_TAC[EISK_OF_MUL; EISK_OF_CUBE] THEN
  ABBREV_TAC `s0 = (real_of_int d1 - real_of_int d2 / &2) / real_of_int e` THEN
  ABBREV_TAC `t0 = (real_of_int d2 / &2) / real_of_int e` THEN
  SUBGOAL_THEN `rational s0 /\ rational t0` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["s0"; "t0"] THEN
    SIMP_TAC[RATIONAL_CLOSED; RATIONAL_REAL_OF_INT];
    ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `(y,--(&12)) = eisk_mul (eisk_of(u1,u2)) (eisk_cube(s0,t0))`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `eisk_of(n - &12 * e pow 3,--(&24) * e pow 3) =
      eisk_mul (eisk_of(u1,u2)) (eisk_cube(eisk_of(d1,d2)))` THEN
    MAP_EVERY EXPAND_TAC ["s0"; "t0"] THEN
    REWRITE_TAC[ASSUME `y = real_of_int n / real_of_int e pow 3`] THEN
    REWRITE_TAC[eisk_of; eisk_mul; eisk_cube; PAIR_EQ; int_sub_th;
                int_mul_th; int_pow_th; int_neg_th; int_of_num_th] THEN
    UNDISCH_TAC `~(real_of_int e = &0)` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  REWRITE_TAC[EISENSTEIN_UNITS; PAIR_EQ] THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN (CONJUNCTS_THEN SUBST_ALL_TAC)) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `(y:real,--(&12))`)) THEN
  REWRITE_TAC[eisk_of; int_of_num_th; int_neg_th] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN DISCH_TAC THENL
   [MAP_EVERY EXISTS_TAC [`s0:real`; `t0:real`] THEN
    REWRITE_TAC[ASSUME `rational s0`; ASSUME `rational t0`;
                RATIONAL_NEG_EQ] THEN
    DISJ1_TAC;
    MAP_EVERY EXISTS_TAC [`--s0:real`; `--t0:real`] THEN
    REWRITE_TAC[ASSUME `rational s0`; ASSUME `rational t0`;
                RATIONAL_NEG_EQ] THEN
    DISJ1_TAC;
    MAP_EVERY EXISTS_TAC [`s0:real`; `t0:real`] THEN
    REWRITE_TAC[ASSUME `rational s0`; ASSUME `rational t0`;
                RATIONAL_NEG_EQ] THEN
    DISJ2_TAC THEN DISJ1_TAC;
    MAP_EVERY EXISTS_TAC [`--s0:real`; `--t0:real`] THEN
    REWRITE_TAC[ASSUME `rational s0`; ASSUME `rational t0`;
                RATIONAL_NEG_EQ] THEN
    DISJ2_TAC THEN DISJ1_TAC;
    MAP_EVERY EXISTS_TAC [`--s0:real`; `--t0:real`] THEN
    REWRITE_TAC[ASSUME `rational s0`; ASSUME `rational t0`;
                RATIONAL_NEG_EQ] THEN
    DISJ2_TAC THEN DISJ2_TAC;
    MAP_EVERY EXISTS_TAC [`s0:real`; `t0:real`] THEN
    REWRITE_TAC[ASSUME `rational s0`; ASSUME `rational t0`;
                RATIONAL_NEG_EQ] THEN
    DISJ2_TAC THEN DISJ2_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `(y:real,--(&12))`)) THEN
  REWRITE_TAC[ASSUME `y = real_of_int n / real_of_int e pow 3`] THEN
  REWRITE_TAC[eisk_mul; eisk_cube; PAIR_EQ] THEN CONV_TAC REAL_RING);;

let ABELIAN_GROUP_SOLVE_LEFT = prove
 (`!G x y z:A.
        abelian_group G /\ x IN group_carrier G /\ y IN group_carrier G /\
        z = group_mul G x y
        ==> x = group_mul G (group_inv G y) z`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `group_mul G x y:A = group_mul G y x` SUBST1_TAC THENL
   [ASM_MESON_TAC[abelian_group]; ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV; GROUP_MUL_LID]);;

let FLT3_CURVE_TWIST = prove
 (`!x y a b s t.
        ec_curve(rational_field,&0,&0,&0,&0,--(&432)) (SOME(x,y)) /\
        ec_curve(rational_field,&0,&0,&0,&0,--(&432)) (SOME(a,b)) /\
        rational s /\ rational t /\
        eisk_mul (y,--(&12)) (b,--(&12)) = eisk_cube(s,t) /\
        ~(ec_add(rational_field,&0,&0,&0,&0,--(&432))
            (SOME(x,y)) (SOME(a,b)) = NONE)
        ==> ?Q. ec_curve(rational_field,&0,&0,&0,&0,--(&432)) Q /\
                ec_add(rational_field,&0,&0,&0,&0,--(&432))
                  (SOME(x,y)) (SOME(a,b)) =
                group_pow (ec_group(rational_field,&0,&0,&0,&0,--(&432)))
                          Q 3`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `?x3 y3. ec_add(rational_field,&0,&0,&0,&0,--(&432))
              (SOME(x,y)) (SOME(a,b)) = SOME(x3,y3)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPEC `ec_add(rational_field,&0,&0,&0,&0,--(&432))
                   (SOME(x,y)) (SOME(a,b))` (cases "option")) THEN
    ASM_REWRITE_TAC[EXISTS_PAIR_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_curve(rational_field,&0,&0,&0,&0,--(&432)) (SOME(x3,y3))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rhs(concl th) = `SOME(x3:real,y3:real)`)) THEN
    MP_TAC FLT3_CURVE_GROUP THEN
    DISCH_THEN(fun gth ->
      MP_TAC(ISPECL [`ec_group(rational_field,&0,&0,&0,&0,--(&432))`;
                     `SOME(x:real,y:real)`; `SOME(a:real,b:real)`]
                    GROUP_MUL) THEN
      REWRITE_TAC[gth; IN] THEN ASM_REWRITE_TAC[]);
    ALL_TAC] THEN
  MP_TAC(SPECL [`&4`; `x:real`; `y:real`; `a:real`; `b:real`; `x3:real`;
                `y3:real`] EC_ISOG3_KUMMER_MUL) THEN
  CONV_TAC(ONCE_DEPTH_CONV REAL_RAT_REDUCE_CONV) THEN
  ASM_REWRITE_TAC[RATIONAL_NUM] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`c:real`; `d:real`] THEN STRIP_TAC THEN
  MATCH_MP_TAC FLT3_CURVE_CUBE_TRIPLE THEN
  MAP_EVERY EXISTS_TAC [`s * c - &3 * t * d`; `s * d + t * c`] THEN
  ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [RATIONAL_TAC; CONJ_TAC THENL [RATIONAL_TAC; ALL_TAC]] THEN
  REWRITE_TAC[GSYM eisk_mul; EISK_CUBE_MUL] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && rhs(concl th) = `eisk_cube(s,t)`)) THEN
  ASM_REWRITE_TAC[]);;

let FLT3_CURVE_DECOMPOSE = prove
 (`!P. ec_curve(rational_field,&0,&0,&0,&0,--(&432)) P
       ==> ?t Q. t IN {NONE, SOME(&12,&36), SOME(&12,--(&36))} /\
                 ec_curve(rational_field,&0,&0,&0,&0,--(&432)) Q /\
                 P = ec_add(rational_field,&0,&0,&0,&0,--(&432)) t
                       (group_pow
                         (ec_group(rational_field,&0,&0,&0,&0,--(&432))) Q 3)`,
  let tac a b a' b' =
    ASM_CASES_TAC
     (subst [a,`a:real`; b,`b:real`]
       `ec_add(rational_field,&0,&0,&0,&0,--(&432))
          (SOME(x,y)) (SOME(a,b)) = NONE`) THENL
     [MAP_EVERY EXISTS_TAC
       [subst [a',`a:real`; b',`b:real`] `SOME(a:real,b:real)`;
        `NONE:(real#real)option`] THEN
      ASM_REWRITE_TAC[CONJUNCT1(CONJUNCT2 ec_add); EC_CURVE_J0] THEN
      FIRST_X_ASSUM(MP_TAC o check (fun th ->
        is_eq(concl th) && rhs(concl th) = `NONE:(real#real)option`)) THEN
      REWRITE_TAC[EC_ADD_EQ_NONE; RATIONAL_FIELD_CLAUSES; option_INJ;
                  PAIR_EQ] THEN
      REAL_ARITH_TAC;
      MP_TAC(SPECL [`x:real`; `y:real`; a; b; `&6 * t`; `--(&2) * s`]
        FLT3_CURVE_TWIST) THEN
      ASM_REWRITE_TAC[FLT3_CURVE_SPECIAL] THEN ANTS_TAC THENL
       [CONJ_TAC THENL [RATIONAL_TAC; ALL_TAC] THEN
        CONJ_TAC THENL [RATIONAL_TAC; ALL_TAC] THEN
        REWRITE_TAC[eisk_mul; eisk_cube; PAIR_EQ] THEN CONV_TAC REAL_RING;
        ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `Q:(real#real)option` STRIP_ASSUME_TAC) THEN
      MAP_EVERY EXISTS_TAC
       [subst [a',`a:real`; b',`b:real`] `SOME(a:real,b:real)`;
        `Q:(real#real)option`] THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL
       [`ec_group(rational_field,&0,&0,&0,&0,--(&432))`;
        `SOME(x:real,y:real)`;
        subst [a,`a:real`; b,`b:real`] `SOME(a:real,b:real)`;
        `group_pow (ec_group(rational_field,&0,&0,&0,&0,--(&432))) Q 3`]
       ABELIAN_GROUP_SOLVE_LEFT) THEN
      REWRITE_TAC[FLT3_CURVE_GROUP; IN; FLT3_CURVE_SPECIAL] THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      CONV_TAC SYM_CONV THEN FIRST_ASSUM ACCEPT_TAC] in
  GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN
  SUBGOAL_THEN
   `group_pow (ec_group(rational_field,&0,&0,&0,&0,--(&432))) NONE 3 = NONE`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM(CONJUNCT1(CONJUNCT2(CONJUNCT2 FLT3_CURVE_GROUP)))] THEN
    REWRITE_TAC[GROUP_POW_ID];
    ALL_TAC] THEN
  UNDISCH_TAC `ec_curve(rational_field,&0,&0,&0,&0,--(&432)) P` THEN
  SPEC_TAC(`P:(real#real)option`,`P:(real#real)option`) THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM] THEN CONJ_TAC THENL
   [DISCH_TAC THEN
    MAP_EVERY EXISTS_TAC
     [`NONE:(real#real)option`; `NONE:(real#real)option`] THEN
    ASM_REWRITE_TAC[EC_CURVE_J0; CONJUNCT1 ec_add];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:real`; `y:real`] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`x:real`; `y:real`] FLT3_CURVE_KUMMER_CLASS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:real` (X_CHOOSE_THEN `t:real`
    STRIP_ASSUME_TAC)) THENL
   [MP_TAC(SPECL [`x:real`; `y:real`; `s:real`; `t:real`]
      FLT3_CURVE_CUBE_TRIPLE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `Q:(real#real)option` STRIP_ASSUME_TAC) THEN
    MAP_EVERY EXISTS_TAC [`NONE:(real#real)option`; `Q:(real#real)option`] THEN
    ASM_REWRITE_TAC[CONJUNCT1 ec_add];
    tac `&12` `&36` `&12` `--(&36)`;
    tac `&12` `--(&36)` `&12` `&36`]);;

(* ------------------------------------------------------------------------- *)
(* The torsion of E, by reduction mod 5 (6 points) and mod 7 (9 points),     *)
(* and so E(Q) = {O, (12,36), (12,-36)}.                                     *)
(* ------------------------------------------------------------------------- *)

let FLT3_CURVE_DISC = prove
 (`ec_disc(rational_field,&0,&0,&0,&0,--(&432)) = --(&80621568)`,
  REWRITE_TAC[ec_disc; ec_b2; ec_b4; ec_b6; ec_b8; RATIONAL_FIELD_CLAUSES;
              RATIONAL_FIELD_OPS] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV);;

let FLT3_CURVE_GOOD = prove
 (`(prime 5 /\ rat_pint 5 (&0) /\ rat_pint 5 (&0) /\
    rat_pint 5 (--(&432)) /\
    ~rat_pmult 5 1 (ec_disc(rational_field,&0,&0,&0,&0,--(&432)))) /\
   (prime 7 /\ rat_pint 7 (&0) /\ rat_pint 7 (&0) /\
    rat_pint 7 (--(&432)) /\
    ~rat_pmult 7 1 (ec_disc(rational_field,&0,&0,&0,&0,--(&432))))`,
  REWRITE_TAC[FLT3_CURVE_DISC] THEN
  MP_TAC(SPECL [`5`; `--(&80621568):int`] RAT_PMULT_INT) THEN
  MP_TAC(SPECL [`7`; `--(&80621568):int`] RAT_PMULT_INT) THEN
  REWRITE_TAC[int_neg_th; int_of_num_th; INT_DIVIDES_RNEG;
              GSYM num_divides] THEN
  CONV_TAC(ONCE_DEPTH_CONV PRIME_CONV) THEN
  CONV_TAC(ONCE_DEPTH_CONV DIVIDES_CONV) THEN
  SIMP_TAC[RAT_PINT_NUM; RAT_PINT_NEG; ARITH_EQ]);;

let FLT3_CURVE_REDUCE = prove
 (`rat_reduce 5 (&0) = &0 /\ rat_reduce 5 (--(&432)) = &3 /\
   rat_reduce 7 (&0) = &0 /\ rat_reduce 7 (--(&432)) = &2`,
  SUBGOAL_THEN `prime 5 /\ prime 7` STRIP_ASSUME_TAC THENL
   [CONV_TAC(ONCE_DEPTH_CONV PRIME_CONV) THEN REWRITE_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[RAT_REDUCE_0] THEN
  SUBGOAL_THEN `--(&432) = real_of_int(--(&432))` SUBST1_TAC THENL
   [REWRITE_TAC[int_neg_th; int_of_num_th]; ALL_TAC] THEN
  ASM_SIMP_TAC[RAT_REDUCE_INT] THEN CONV_TAC INT_REDUCE_CONV);;

let FLT3_CURVE_MOD5 = prove
 (`ec_curve(integer_mod_ring 5,&0,&0,&0,&0,&3) =
   {NONE, SOME(&1,&2), SOME(&1,&3), SOME(&2,&1), SOME(&2,&4),
    SOME(&3,&0)}`,
  REWRITE_TAC[EXTENSION; FORALL_OPTION_THM; FORALL_PAIR_THM] THEN
  REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY; IN; ec_curve; option_DISTINCT;
              option_INJ; PAIR_EQ] THEN
  SIMP_TAC[INTEGER_MOD_RING_CLAUSES; INTEGER_MOD_RING_POW; ARITH;
           IN_ELIM_THM] THEN
  MAP_EVERY X_GEN_TAC [`x:int`; `y:int`] THEN
  MATCH_MP_TAC(TAUT
   `(r ==> p /\ q) /\ (p /\ q ==> (s <=> r)) ==> (p /\ q /\ s <=> r)`) THEN
  CONJ_TAC THENL
   [STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC INT_REDUCE_CONV;
    REWRITE_TAC[INT_ARITH
     `&0:int <= x /\ x < &5 <=>
      x = &0 \/ x = &1 \/ x = &2 \/ x = &3 \/ x = &4`] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC INT_REDUCE_CONV THEN
    REWRITE_TAC[]]);;

let FLT3_CURVE_MOD7 = prove
 (`ec_curve(integer_mod_ring 7,&0,&0,&0,&0,&2) =
   {NONE, SOME(&0,&3), SOME(&0,&4), SOME(&3,&1), SOME(&3,&6),
    SOME(&5,&1), SOME(&5,&6), SOME(&6,&1), SOME(&6,&6)}`,
  REWRITE_TAC[EXTENSION; FORALL_OPTION_THM; FORALL_PAIR_THM] THEN
  REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY; IN; ec_curve; option_DISTINCT;
              option_INJ; PAIR_EQ] THEN
  SIMP_TAC[INTEGER_MOD_RING_CLAUSES; INTEGER_MOD_RING_POW; ARITH;
           IN_ELIM_THM] THEN
  MAP_EVERY X_GEN_TAC [`x:int`; `y:int`] THEN
  MATCH_MP_TAC(TAUT
   `(r ==> p /\ q) /\ (p /\ q ==> (s <=> r)) ==> (p /\ q /\ s <=> r)`) THEN
  CONJ_TAC THENL
   [STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC INT_REDUCE_CONV;
    REWRITE_TAC[INT_ARITH
     `&0:int <= x /\ x < &7 <=>
      x = &0 \/ x = &1 \/ x = &2 \/ x = &3 \/ x = &4 \/ x = &5 \/ x = &6`] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC INT_REDUCE_CONV THEN
    REWRITE_TAC[]]);;

let FLT3_CARD_INSERT = prove
 (`!x:A s. FINITE s /\ ~(x IN s) ==> CARD(x INSERT s) = SUC(CARD s)`,
  SIMP_TAC[CARD_CLAUSES]);;

let FLT3_CURVE_MOD_CARD = prove
 (`CARD(group_carrier(ec_group(integer_mod_ring 5,&0,&0,&0,&0,&3))) = 6 /\
   CARD(group_carrier(ec_group(integer_mod_ring 7,&0,&0,&0,&0,&2))) = 9`,
  MP_TAC(MATCH_MP EC_REDUCE_CURVE_GOOD (CONJUNCT1 FLT3_CURVE_GOOD)) THEN
  MP_TAC(MATCH_MP EC_REDUCE_CURVE_GOOD (CONJUNCT2 FLT3_CURVE_GOOD)) THEN
  REWRITE_TAC[FLT3_CURVE_REDUCE] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[EC_GROUP_NONSINGULAR; ec_nonsingular; FLT3_CURVE_MOD5;
               FLT3_CURVE_MOD7] THEN
  SIMP_TAC[FLT3_CARD_INSERT; CONJUNCT1 CARD_CLAUSES; FINITE_INSERT;
           FINITE_EMPTY; IN_INSERT; NOT_IN_EMPTY; option_DISTINCT;
           option_INJ; PAIR_EQ; INT_OF_NUM_EQ; ARITH_EQ] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let FLT3_CURVE_ADD = prove
 (`ec_add(rational_field,&0,&0,&0,&0,--(&432)) (SOME(&12,&36))
         (SOME(&12,&36)) = SOME(&12,--(&36)) /\
   ec_add(rational_field,&0,&0,&0,&0,--(&432)) (SOME(&12,--(&36)))
         (SOME(&12,--(&36))) = SOME(&12,&36) /\
   ec_add(rational_field,&0,&0,&0,&0,--(&432)) (SOME(&12,&36))
         (SOME(&12,--(&36))) = NONE /\
   ec_add(rational_field,&0,&0,&0,&0,--(&432)) (SOME(&12,--(&36)))
         (SOME(&12,&36)) = NONE`,
  REWRITE_TAC[ec_add; RATIONAL_FIELD_CLAUSES; RATIONAL_FIELD_OPS] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN
  SIMP_TAC[RATIONAL_FIELD_OPS; RATIONAL_CLOSED] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV);;

let EC_X3_MINUS_432_TORSION = prove
 (`{P | ec_curve(rational_field,&0,&0,&0,&0,--(&432)) P /\
        ?n. ~(n = 0) /\
            group_pow (ec_group(rational_field,&0,&0,&0,&0,--(&432))) P n =
            NONE} =
   {NONE, SOME(&12,&36), SOME(&12,--(&36))}`,
  MP_TAC(MATCH_MP EC_TORSION_REDUCTION_DIVIDES
          (CONJUNCT1 FLT3_CURVE_GOOD)) THEN
  MP_TAC(MATCH_MP EC_TORSION_REDUCTION_DIVIDES
          (CONJUNCT2 FLT3_CURVE_GOOD)) THEN
  REWRITE_TAC[FLT3_CURVE_REDUCE; FLT3_CURVE_MOD_CARD] THEN
  ABBREV_TAC
   `tors = {P | ec_curve(rational_field,&0,&0,&0,&0,--(&432)) P /\
                ?n. ~(n = 0) /\
                    group_pow (ec_group(rational_field,&0,&0,&0,&0,--(&432)))
                              P n = NONE}` THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `CARD(tors:(real#real)option->bool) <= 3` ASSUME_TAC THENL
   [MP_TAC(SPECL [`CARD(tors:(real#real)option->bool)`; `9`; `6`]
      DIVIDES_SUB) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN
    DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE {NONE, SOME(&12:real,&36:real), SOME(&12,--(&36))} /\
    CARD {NONE, SOME(&12:real,&36:real), SOME(&12,--(&36))} = 3`
  STRIP_ASSUME_TAC THENL
   [SIMP_TAC[CARD_CLAUSES; FINITE_INSERT; FINITE_EMPTY] THEN
    REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY; option_DISTINCT; option_INJ;
                PAIR_EQ] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC CARD_SUBSET_EQ THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [EXPAND_TAC "tors" THEN
    REWRITE_TAC[SUBSET; IN_INSERT; NOT_IN_EMPTY; IN_ELIM_THM] THEN
    MP_TAC(SPECL [`&0`; `&0`; `&0`; `&0`; `--(&432)`] EC_RATIONAL_GROUP) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[RATIONAL_NUM; RATIONAL_NEG_EQ; FLT3_CURVE_DISC] THEN
      CONV_TAC REAL_RAT_REDUCE_CONV;
      STRIP_TAC] THEN
    GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    (MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
      [REWRITE_TAC[EC_CURVE_RATIONAL_SOME; ec_curve; RATIONAL_NUM;
                   RATIONAL_NEG_EQ] THEN
       CONV_TAC REAL_RAT_REDUCE_CONV;
       DISCH_TAC THEN EXISTS_TAC `3:num` THEN REWRITE_TAC[ARITH_EQ] THEN
       REWRITE_TAC[ARITH_RULE `3 = SUC 2`; group_pow] THEN
       ASM_SIMP_TAC[GROUP_POW_2; IN] THEN
       REWRITE_TAC[FLT3_CURVE_ADD] THEN REWRITE_TAC[ec_add]]);
    DISCH_TAC THEN
    MP_TAC(ISPECL
     [`{NONE, SOME(&12:real,&36:real), SOME(&12,--(&36))}`;
      `tors:(real#real)option->bool`] CARD_SUBSET) THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]);;

let EC_X3_MINUS_432_POINTS = prove
 (`ec_curve(rational_field,&0,&0,&0,&0,--(&432)) =
   {NONE, SOME(&12,&36), SOME(&12,--(&36))}`,
  REWRITE_TAC[GSYM EC_X3_MINUS_432_TORSION] THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN REWRITE_TAC[IN] THEN
  X_GEN_TAC `P:(real#real)option` THEN EQ_TAC THEN SIMP_TAC[] THEN
  MP_TAC(SPECL [`&0`; `&0`; `&0`; `&0`; `--(&432)`; `3`]
    EC_CANHEIGHT_DESCENT) THEN
  REWRITE_TAC[RATIONAL_NUM; RATIONAL_NEG_EQ; EC_DISC_J0] THEN
  CONV_TAC(ONCE_DEPTH_CONV REAL_RAT_REDUCE_CONV) THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `Q:(real#real)option` THEN
    DISCH_THEN(MP_TAC o MATCH_MP FLT3_CURVE_DECOMPOSE) THEN
    REWRITE_TAC[GSYM EC_X3_MINUS_432_TORSION; IN_ELIM_THM] THEN
    MESON_TAC[];
    MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Fermat's Last Theorem for exponent 3.                                     *)
(* ------------------------------------------------------------------------- *)

let FLT_3 = prove
 (`!x y z:int. x pow 3 + y pow 3 = z pow 3 ==> x = &0 \/ y = &0 \/ z = &0`,
  REPEAT GEN_TAC THEN
  ASM_CASES_TAC `x:int = &0` THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `y:int = &0` THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `z:int = &0` THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(x + y:int = &0)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~(z:int = &0)` THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC(MESON[INT_POW_EQ_0; ARITH_EQ]
     `(z:int) pow 3 = &0 ==> z = &0`) THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rhs(concl th) = `(z:int) pow 3`)) THEN
    SUBGOAL_THEN `y:int = --x` SUBST1_TAC THENL
     [ASM_INT_ARITH_TAC; INT_ARITH_TAC];
    ALL_TAC] THEN
  MAP_EVERY (fun t -> SUBGOAL_THEN t ASSUME_TAC THENL
    [ASM_REWRITE_TAC[GSYM int_of_num_th; GSYM int_eq; GSYM int_add_th];
     ALL_TAC])
   [`~(real_of_int x = &0)`; `~(real_of_int y = &0)`;
    `~(real_of_int x + real_of_int y = &0)`] THEN
  SUBGOAL_THEN
   `real_of_int x pow 3 + real_of_int y pow 3 = real_of_int z pow 3`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM int_pow_th; GSYM int_add_th; GSYM int_eq];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_curve(rational_field,&0,&0,&0,&0,--(&432))
     (SOME(&12 * real_of_int z / (real_of_int x + real_of_int y),
           &36 * (real_of_int x - real_of_int y) /
                 (real_of_int x + real_of_int y)))`
  MP_TAC THENL
   [REWRITE_TAC[EC_CURVE_J0] THEN
    CONJ_TAC THENL
     [SIMP_TAC[RATIONAL_CLOSED; RATIONAL_REAL_OF_INT]; ALL_TAC] THEN
    CONJ_TAC THENL
     [SIMP_TAC[RATIONAL_CLOSED; RATIONAL_REAL_OF_INT]; ALL_TAC] THEN
    MAP_EVERY UNDISCH_TAC
     [`real_of_int x pow 3 + real_of_int y pow 3 = real_of_int z pow 3`;
      `~(real_of_int x + real_of_int y = &0)`] THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  REWRITE_TAC[EC_X3_MINUS_432_POINTS] THEN
  REWRITE_TAC[REWRITE_RULE[IN] (SPEC_ALL IN_INSERT);
              REWRITE_RULE[IN] NOT_IN_EMPTY] THEN
  REWRITE_TAC[option_DISTINCT; option_INJ; PAIR_EQ] THEN
  MAP_EVERY UNDISCH_TAC
   [`real_of_int x pow 3 + real_of_int y pow 3 = real_of_int z pow 3`;
    `~(real_of_int x + real_of_int y = &0)`;
    `~(real_of_int x = &0)`; `~(real_of_int y = &0)`] THEN
  CONV_TAC REAL_FIELD);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_flt3_iface;;
type_invention_error := ellport_flt3_tie;;
