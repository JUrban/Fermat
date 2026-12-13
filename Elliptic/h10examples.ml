(* ========================================================================= *)
(* Hilbert's tenth problem: Z is diophantine over the rings of integers of   *)
(* eight quadratic and four biquadratic fields, from Shlapentokh's theorem   *)
(* (shlapentokh.ml) and the rank formula for quadratic twists                *)
(* (nftwist.ml).                                                             *)
(*                                                                           *)
(* E: y^2 = x^3 - 25x has rank 1 over Q (EC_RANK_CONGRUENT_5), and its twist *)
(* by d is y^2 = x^3 - (20d)^2 x (EC_TWIST_CONGRUENT), the congruent-number  *)
(* curve of 5d up to squares. For 5d = 1, 2, 3 (EC_RANK_0_EXAMPLES) and 10   *)
(* it has rank 0; the last case is a new 2-isogeny descent: y^2 = x^3 - 100x *)
(* has only its 2-torsion points (CONG10_POINTS), so 10 is not a congruent   *)
(* number (NOT_CONGRUENT_10). Hence rank E(K) = rank E(Q) for                *)
(* K = Q(sqrt d), d = +-2, +-5, +-10, +-15, and for K = Q(sqrt d1, sqrt d2), *)
(* d1 = +-2, d2 = +-5, and Z is diophantine over O_K                         *)
(* (QUADRATIC_INTEGERS_DIOPHANTINE_EXAMPLES and                              *)
(* BIQUADRATIC_INTEGERS_DIOPHANTINE; in general                              *)
(* QUADRATIC_TWIST_INTEGERS_DIOPHANTINE). The fields are                     *)
(* quadratic_ring rational_field (&0,&d) and quadratic_ring over it; their   *)
(* rings of integers are Z + Z sqrt d or Z + Z (1 + sqrt d)/2                *)
(* (QUADRATIC_RATIONAL_INTEGERS_SQRT, _HALF), e.g. Z[sqrt 2]                 *)
(* (INTEGERS_DIOPHANTINE_ZSQRT2).                                            *)
(* ========================================================================= *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/congruent.ml";;
needs "Elliptic/shlapentokh.ml";;
needs "Elliptic/poonen.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_h10examples_iface = !the_interface;;
let ellport_h10examples_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* y^2 = x^3 - 100x has rank 0, and 10 is not a congruent number.            *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* k^2 = d m^4 + e n^4 has no coprime solutions for the (d,e) with           *)
(* d e = -100, d in the classes 2, -2, 5, -5 mod squares, and for those      *)
(* with d e = 400, d in the classes 2, 5, 10: mod 5, except for (10,40)      *)
(* and (40,10), where m, k and then n are even.                              *)
(* ------------------------------------------------------------------------- *)

let CONG10_INT_NONRES = prove
 (`!x:int. ~((x pow 2 == &2) (mod &5)) /\
           ~((x pow 2 == --(&2)) (mod &5)) /\
           ~((x pow 2 == &8) (mod &5))`,
  GEN_TAC THEN REWRITE_TAC[GSYM INT_REM_EQ] THEN
  ONCE_REWRITE_TAC[GSYM INT_POW_REM] THEN
  STRIP_ASSUME_TAC(SPEC `x:int` CONG5_INT_REM_CASES) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC INT_REDUCE_CONV);;

let CONG10_INT_NONRES_CASE = prove
 (`!c e m n k:int.
        coprime(m,n) /\ k pow 2 = c * m pow 4 + &25 * e * n pow 4 /\
        (!x. ~((x pow 2 == c) (mod &5))) /\
        (!x. ~((x pow 2 == e) (mod &5)))
        ==> F`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "c") (LABEL_TAC "e")))) THEN
  ASM_CASES_TAC `&5 divides (m:int)` THENL
   [ALL_TAC;
    FIRST_ASSUM(MP_TAC o MATCH_MP CONG5_INT_FOURTH) THEN
    REWRITE_TAC[int_congruent] THEN DISCH_THEN(X_CHOOSE_TAC `d:int`) THEN
    REMOVE_THEN "c" (MP_TAC o SPEC `k:int`) THEN
    REWRITE_TAC[int_congruent] THEN
    EXISTS_TAC `c * d + &5 * e * (n:int) pow 4` THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
    CONV_TAC INT_RING] THEN
  SUBGOAL_THEN `~(&5 divides (n:int))` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `&5:int` o
      GEN_REWRITE_RULE I [INT_COPRIME]) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[GSYM INT_REM_EQ_0] THEN
    CONV_TAC INT_REDUCE_CONV;
    UNDISCH_TAC `&5 divides (m:int)` THEN REWRITE_TAC[int_divides] THEN
    DISCH_THEN(X_CHOOSE_THEN `b:int` SUBST_ALL_TAC)] THEN
  SUBGOAL_THEN `&5 divides (k:int)` MP_TAC THENL
   [ONCE_REWRITE_TAC[GSYM CONG5_INT_DIVIDES_SQUARE] THEN
    ASM_REWRITE_TAC[int_divides] THEN
    EXISTS_TAC `&125 * c * (b:int) pow 4 + &5 * e * n pow 4` THEN
    CONV_TAC INT_RING;
    REWRITE_TAC[int_divides] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:int` SUBST_ALL_TAC)] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP CONG5_INT_FOURTH) THEN
  REWRITE_TAC[int_congruent] THEN DISCH_THEN(X_CHOOSE_TAC `d:int`) THEN
  REMOVE_THEN "e" (MP_TAC o SPEC `a:int`) THEN
  REWRITE_TAC[int_congruent] THEN
  EXISTS_TAC `&5 * c * (b:int) pow 4 + e * d` THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
  CONV_TAC INT_RING);;

let CONG10_INT_FIVE_CASE = prove
 (`!c e u v m n k:int.
        coprime(m,n) /\ k pow 2 = &5 * (c * m pow 4 + e * n pow 4) /\
        (c == u) (mod &5) /\ (e == u) (mod &5) /\ (u * v == &1) (mod &5)
        ==> F`,
  REPEAT GEN_TAC THEN REWRITE_TAC[int_congruent] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (X_CHOOSE_TAC `c1:int`) (CONJUNCTS_THEN2
     (X_CHOOSE_TAC `e1:int`) (X_CHOOSE_TAC `w:int`))))) THEN
  SUBGOAL_THEN `&5 divides (k:int)` MP_TAC THENL
   [ONCE_REWRITE_TAC[GSYM CONG5_INT_DIVIDES_SQUARE] THEN
    ASM_REWRITE_TAC[int_divides] THEN MESON_TAC[];
    REWRITE_TAC[int_divides] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:int` SUBST_ALL_TAC)] THEN
  MP_TAC(SPECL [`m:int`; `n:int`] CONG5_INT_SUM4) THEN
  ASM_REWRITE_TAC[int_divides] THEN
  EXISTS_TAC `v * ((a:int) pow 2 - c1 * m pow 4 - e1 * n pow 4) -
              w * (m pow 4 + n pow 4)` THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
  CONV_TAC INT_RING);;

let CONG10_INT_DIVIDES_2 = prove
 (`!x:int. (&2 divides x pow 2 <=> &2 divides x) /\
           (&2 divides x pow 4 <=> &2 divides x)`,
  GEN_TAC THEN REWRITE_TAC[GSYM INT_REM_EQ_0] THEN
  ONCE_REWRITE_TAC[GSYM INT_POW_REM] THEN
  SUBGOAL_THEN `(x:int) rem &2 = &0 \/ x rem &2 = &1` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`x:int`; `&2:int`] INT_DIVISION) THEN INT_ARITH_TAC;
    ASM_REWRITE_TAC[] THEN CONV_TAC INT_REDUCE_CONV;
    ASM_REWRITE_TAC[] THEN CONV_TAC INT_REDUCE_CONV]);;

let CONG10_INT_TWO_CASE = prove
 (`!m n k:int. coprime(m,n) ==> ~(k pow 2 = &10 * m pow 4 + &40 * n pow 4)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `&2 divides (k:int)` MP_TAC THENL
   [ONCE_REWRITE_TAC[GSYM(CONJUNCT1(SPEC_ALL CONG10_INT_DIVIDES_2))] THEN
    ASM_REWRITE_TAC[int_divides] THEN
    EXISTS_TAC `&5 * (m:int) pow 4 + &20 * n pow 4` THEN INT_ARITH_TAC;
    REWRITE_TAC[int_divides] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:int` SUBST_ALL_TAC)] THEN
  SUBGOAL_THEN `&2 divides (m:int)` MP_TAC THENL
   [ONCE_REWRITE_TAC[GSYM(CONJUNCT2(SPEC_ALL CONG10_INT_DIVIDES_2))] THEN
    REWRITE_TAC[int_divides] THEN
    EXISTS_TAC `(c:int) pow 2 - &2 * m pow 4 - &10 * n pow 4` THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
    CONV_TAC INT_RING;
    REWRITE_TAC[int_divides] THEN
    DISCH_THEN(X_CHOOSE_THEN `b:int` SUBST_ALL_TAC)] THEN
  SUBGOAL_THEN `&2 divides (c:int)` MP_TAC THENL
   [ONCE_REWRITE_TAC[GSYM(CONJUNCT1(SPEC_ALL CONG10_INT_DIVIDES_2))] THEN
    REWRITE_TAC[int_divides] THEN
    EXISTS_TAC `&20 * (b:int) pow 4 + &5 * n pow 4` THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
    CONV_TAC INT_RING;
    REWRITE_TAC[int_divides] THEN
    DISCH_THEN(X_CHOOSE_THEN `e:int` SUBST_ALL_TAC)] THEN
  SUBGOAL_THEN `&2 divides (n:int)` ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[GSYM(CONJUNCT2(SPEC_ALL CONG10_INT_DIVIDES_2))] THEN
    REWRITE_TAC[int_divides] THEN
    EXISTS_TAC `(e:int) pow 2 - &10 * b pow 4 - &2 * n pow 4` THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
    CONV_TAC INT_RING;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `&2:int` o GEN_REWRITE_RULE I [INT_COPRIME]) THEN
  ASM_REWRITE_TAC[] THEN
  SIMP_TAC[INT_DIVIDES_RMUL; INT_DIVIDES_REFL] THEN
  REWRITE_TAC[GSYM INT_REM_EQ_0] THEN CONV_TAC INT_REDUCE_CONV);;

let CONG10_INT_CASES = prove
 (`!m n k:int.
        coprime(m,n)
        ==> ~(k pow 2 = &2 * m pow 4 + --(&50) * n pow 4) /\
            ~(k pow 2 = --(&2) * m pow 4 + &50 * n pow 4) /\
            ~(k pow 2 = &5 * m pow 4 + --(&20) * n pow 4) /\
            ~(k pow 2 = --(&5) * m pow 4 + &20 * n pow 4) /\
            ~(k pow 2 = &2 * m pow 4 + &200 * n pow 4) /\
            ~(k pow 2 = &8 * m pow 4 + &50 * n pow 4) /\
            ~(k pow 2 = &5 * m pow 4 + &80 * n pow 4) /\
            ~(k pow 2 = &20 * m pow 4 + &20 * n pow 4) /\
            ~(k pow 2 = &10 * m pow 4 + &40 * n pow 4)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT CONJ_TAC THEN DISCH_TAC THENL
   [MP_TAC(SPECL [`&2:int`; `--(&2):int`; `m:int`; `n:int`; `k:int`]
      CONG10_INT_NONRES_CASE);
    MP_TAC(SPECL [`--(&2):int`; `&2:int`; `m:int`; `n:int`; `k:int`]
      CONG10_INT_NONRES_CASE);
    MP_TAC(SPECL [`&1:int`; `--(&4):int`; `&1:int`; `&1:int`;
                  `m:int`; `n:int`; `k:int`] CONG10_INT_FIVE_CASE);
    MP_TAC(SPECL [`--(&1):int`; `&4:int`; `--(&1):int`; `--(&1):int`;
                  `m:int`; `n:int`; `k:int`] CONG10_INT_FIVE_CASE);
    MP_TAC(SPECL [`&2:int`; `&8:int`; `m:int`; `n:int`; `k:int`]
      CONG10_INT_NONRES_CASE);
    MP_TAC(SPECL [`&8:int`; `&2:int`; `m:int`; `n:int`; `k:int`]
      CONG10_INT_NONRES_CASE);
    MP_TAC(SPECL [`&1:int`; `&16:int`; `&1:int`; `&1:int`;
                  `m:int`; `n:int`; `k:int`] CONG10_INT_FIVE_CASE);
    MP_TAC(SPECL [`&4:int`; `&4:int`; `&4:int`; `&4:int`;
                  `m:int`; `n:int`; `k:int`] CONG10_INT_FIVE_CASE);
    MP_TAC(SPECL [`m:int`; `n:int`; `k:int`] CONG10_INT_TWO_CASE)] THEN
  ASM_REWRITE_TAC[CONG10_INT_NONRES] THEN
  REWRITE_TAC[GSYM INT_REM_EQ] THEN CONV_TAC INT_REDUCE_CONV THEN
  INT_ARITH_TAC);;

let CONG10_INT_NO_SOLUTIONS = prove
 (`!m n k:int.
        coprime(m,n)
        ==> ~(k pow 2 = &2 * m pow 4 + --(&50) * n pow 4) /\
            ~(k pow 2 = --(&2) * m pow 4 + &50 * n pow 4) /\
            ~(k pow 2 = &5 * m pow 4 + --(&20) * n pow 4) /\
            ~(k pow 2 = --(&5) * m pow 4 + &20 * n pow 4) /\
            ~(k pow 2 = &20 * m pow 4 + --(&5) * n pow 4) /\
            ~(k pow 2 = --(&20) * m pow 4 + &5 * n pow 4) /\
            ~(k pow 2 = &50 * m pow 4 + --(&2) * n pow 4) /\
            ~(k pow 2 = --(&50) * m pow 4 + &2 * n pow 4) /\
            ~(k pow 2 = &2 * m pow 4 + &200 * n pow 4) /\
            ~(k pow 2 = &200 * m pow 4 + &2 * n pow 4) /\
            ~(k pow 2 = &8 * m pow 4 + &50 * n pow 4) /\
            ~(k pow 2 = &50 * m pow 4 + &8 * n pow 4) /\
            ~(k pow 2 = &5 * m pow 4 + &80 * n pow 4) /\
            ~(k pow 2 = &80 * m pow 4 + &5 * n pow 4) /\
            ~(k pow 2 = &20 * m pow 4 + &20 * n pow 4) /\
            ~(k pow 2 = &10 * m pow 4 + &40 * n pow 4) /\
            ~(k pow 2 = &40 * m pow 4 + &10 * n pow 4)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o ONCE_REWRITE_RULE[INT_COPRIME_SYM]) THEN
  ASM_SIMP_TAC[CONG10_INT_CASES] THEN
  ONCE_REWRITE_TAC[INT_ADD_SYM] THEN ASM_SIMP_TAC[CONG10_INT_CASES]);;

(* ------------------------------------------------------------------------- *)
(* The descent: x = d u^2 on y^2 = x^3 + d e x gives coprime m, n and an     *)
(* integer k with k^2 = d m^4 + e n^4. Instances for y^2 = x^3 - 100x and    *)
(* for y^2 = x^3 + 400x.                                                     *)
(* ------------------------------------------------------------------------- *)

let CONG10_DESCENT = prove
 (`!d e:int x y u.
        ~(d = &0) /\ rational y /\ rational u /\ ~(x = &0) /\
        y pow 2 = x pow 3 + real_of_int(d * e) * x /\
        x = real_of_int d * u pow 2
        ==> ?m n k. coprime(m,n) /\ k pow 2 = d * m pow 4 + e * n pow 4`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `x:real`)) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RATIONAL_COPRIME_FRAC o
    check ((=) `rational u` o concl)) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`m:int`; `n:int`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `u:real`)) THEN
  SUBGOAL_THEN
   `~(real_of_int d = &0) /\ ~(real_of_int m = &0) /\
    ~(real_of_int n = &0)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[GSYM int_of_num_th; GSYM int_eq];
      DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o check (fun th -> is_neg(concl th) &&
        can (find_term ((=) `real_of_int m`)) (concl th))) THEN
      ASM_REWRITE_TAC[real_div; REAL_MUL_LZERO; REAL_POW_ZERO; ARITH_EQ;
                      REAL_MUL_RZERO];
      ASM_REWRITE_TAC[GSYM int_of_num_th; GSYM int_eq]];
    ALL_TAC] THEN
  ABBREV_TAC
   `z = y * real_of_int n pow 3 / (real_of_int d * real_of_int m)` THEN
  SUBGOAL_THEN
   `z pow 2 = real_of_int d * real_of_int m pow 4 +
              real_of_int e * real_of_int n pow 4`
  ASSUME_TAC THENL
   [EXPAND_TAC "z" THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
      lhs(concl th) = `(y:real) pow 2`)) THEN
    REWRITE_TAC[int_mul_th] THEN
    MAP_EVERY UNDISCH_TAC
     [`~(real_of_int d = &0)`; `~(real_of_int m = &0)`;
      `~(real_of_int n = &0)`] THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN `rational z` ASSUME_TAC THENL
   [EXPAND_TAC "z" THEN
    REPEAT(CONJ_TAC ORELSE MATCH_MP_TAC RATIONAL_MUL ORELSE
           MATCH_MP_TAC RATIONAL_DIV ORELSE MATCH_MP_TAC RATIONAL_POW) THEN
    ASM_REWRITE_TAC[RATIONAL_REAL_OF_INT];
    ALL_TAC] THEN
  SUBGOAL_THEN `integer z` MP_TAC THENL
   [MATCH_MP_TAC RATIONAL_SQUARE_INTEGER THEN ASM_REWRITE_TAC[] THEN
    REPEAT(MATCH_MP_TAC INTEGER_ADD ORELSE MATCH_MP_TAC INTEGER_MUL ORELSE
           MATCH_MP_TAC INTEGER_POW ORELSE CONJ_TAC) THEN
    REWRITE_TAC[INTEGER_REAL_OF_INT];
    DISCH_THEN(ASSUME_TAC o MATCH_MP REAL_OF_INT_OF_REAL)] THEN
  MAP_EVERY EXISTS_TAC [`m:int`; `n:int`; `int_of_real z`] THEN
  ASM_REWRITE_TAC[int_eq; int_pow_th; int_add_th; int_mul_th]);;

let CONG10_CURVE_DESCENT = prove
 (`!x y u d:int.
        rational y /\ rational u /\ ~(x = &0) /\
        y pow 2 = x pow 3 - &100 * x /\
        (d = &2 \/ d = --(&2) \/ d = &5 \/ d = --(&5) \/
         d = &20 \/ d = --(&20) \/ d = &50 \/ d = --(&50))
        ==> ~(x = real_of_int d * u pow 2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_THEN(ASSUME_TAC o SYM) THEN
  MP_TAC(SPECL [`d:int`; `--(&100) div d`; `x:real`; `y:real`; `u:real`]
    CONG10_DESCENT) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `d:int`)) THEN
  CONV_TAC INT_REDUCE_CONV THEN
  RULE_ASSUM_TAC(REWRITE_RULE[int_neg_th; int_of_num_th]) THEN
  REWRITE_TAC[int_neg_th; int_of_num_th] THEN
  ASM_REWRITE_TAC[REAL_ARITH `a + --(&100) * x = a - &100 * x`] THEN
  REWRITE_TAC[NOT_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`m:int`; `n:int`; `k:int`] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`m:int`; `n:int`; `k:int`] CONG10_INT_NO_SOLUTIONS) THEN
  ASM_REWRITE_TAC[]);;

let CONG10_BAR_DESCENT = prove
 (`!x y u d:int.
        rational y /\ rational u /\ ~(x = &0) /\
        y pow 2 = x pow 3 + &400 * x /\
        (d = &2 \/ d = &5 \/ d = &8 \/ d = &10 \/ d = &20 \/
         d = &40 \/ d = &50 \/ d = &80 \/ d = &200)
        ==> ~(x = real_of_int d * u pow 2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_THEN(ASSUME_TAC o SYM) THEN
  MP_TAC(SPECL [`d:int`; `&400 div d`; `x:real`; `y:real`; `u:real`]
    CONG10_DESCENT) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `d:int`)) THEN
  CONV_TAC INT_REDUCE_CONV THEN
  RULE_ASSUM_TAC(REWRITE_RULE[int_neg_th; int_of_num_th]) THEN
  REWRITE_TAC[int_neg_th; int_of_num_th] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[NOT_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`m:int`; `n:int`; `k:int`] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`m:int`; `n:int`; `k:int`] CONG10_INT_NO_SOLUTIONS) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* E(Q) is finite: t0 = E[2] = {O, (0,0), (10,0), (-10,0)} covers the        *)
(* classes 1, -1, 10, -10 of the descent map on E, and s0 = {O} the          *)
(* class 1 on y^2 = x^3 + 400x.                                              *)
(* ------------------------------------------------------------------------- *)

let CONG10_INT_DIVIDES_NEG100 = prove
 (`!d:int. d divides --(&100) /\ ~(d = &0)
           ==> d = &1 \/ d = --(&1) \/ d = &2 \/ d = --(&2) \/
               d = &4 \/ d = --(&4) \/ d = &5 \/ d = --(&5) \/
               d = &10 \/ d = --(&10) \/ d = &20 \/ d = --(&20) \/
               d = &25 \/ d = --(&25) \/ d = &50 \/ d = --(&50) \/
               d = &100 \/ d = --(&100)`,
  REWRITE_TAC[INT_DIVIDES_RNEG] THEN REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `abs d:int` CONG5_INT_DIVIDES_100) THEN
  ASM_REWRITE_TAC[INT_DIVIDES_LABS; GSYM INT_ABS_NZ] THEN
  REWRITE_TAC[INT_ARITH `abs(d:int) = &n <=> d = &n \/ d = --(&n)`] THEN
  REWRITE_TAC[GSYM DISJ_ASSOC]);;

let CONG10_INT_DIVIDES_400 = prove
 (`!d:int. d divides &400 /\ &0 < d
           ==> d = &1 \/ d = &2 \/ d = &4 \/ d = &5 \/ d = &8 \/ d = &10 \/
               d = &16 \/ d = &20 \/ d = &25 \/ d = &40 \/ d = &50 \/
               d = &80 \/ d = &100 \/ d = &200 \/ d = &400`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`d:int`; `400`] FLT4_INT_DIVISOR_ABS) THEN
  ASM_REWRITE_TAC[ARITH_EQ] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `d:int = &n` SUBST1_TAC THENL [ASM_INT_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[INT_OF_NUM_EQ] THEN
  UNDISCH_TAC `n divides 400` THEN UNDISCH_TAC `n <= 400` THEN
  SPEC_TAC(`n:num`,`n:num`) THEN
  REWRITE_TAC[ARITH_RULE `(n:num) <= 400 <=> n < 401`] THEN
  CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC(ONCE_DEPTH_CONV DIVIDES_CONV) THEN
  CONV_TAC NUM_REDUCE_CONV);;

let CONG10_CURVE_CLAUSES = prove
 (`(!x y. ec_curve(rational_field,&0,&0,&0,--(&100),&0) (SOME(x,y)) <=>
          rational x /\ rational y /\ y pow 2 = x pow 3 - &100 * x) /\
   (!x y. ec_curve(rational_field,&0,&0,&0,&400,&0) (SOME(x,y)) <=>
          rational x /\ rational y /\ y pow 2 = x pow 3 + &400 * x)`,
  REWRITE_TAC[EC_CURVE_RATIONAL_SOME] THEN REPEAT STRIP_TAC THEN
  REPEAT(AP_TERM_TAC ORELSE AP_THM_TAC) THEN REAL_ARITH_TAC);;

let CONG10_FINITE = prove
 (`FINITE(group_carrier(ec_group(rational_field,&0,&0,&0,--(&100),&0)))`,
  MP_TAC(SPECL [`&0:int`; `--(&100):int`;
                `{NONE, SOME(&0:real,&0:real), SOME(&10,&0),
                  SOME(--(&10),&0)}`;
                `{NONE:(real#real)option}`] EC_ISOG2_FINITE_POINTS) THEN
  REWRITE_TAC[int_of_num_th; int_neg_th] THEN
  CONV_TAC(ONCE_DEPTH_CONV INT_REDUCE_CONV) THEN
  REWRITE_TAC[REAL_ARITH `--(&2 * &0) = &0`;
              REAL_ARITH `&0 pow 2 - &4 * --(&100) = &400`] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY; IN_INSERT; NOT_IN_EMPTY] THEN
  REPEAT CONJ_TAC THENL
   [GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[CONG10_CURVE_CLAUSES; CONJUNCT1 ec_curve; CONJUNCT1 ec_add;
                EC_ADD_EQ_NONE; RATIONAL_FIELD_CLAUSES; RATIONAL_NUM;
                RATIONAL_NEG_EQ] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV;
    REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_isog2_alpha;
                RATIONAL_FIELD_CLAUSES] THEN
    CONJ_TAC THENL
     [DISCH_TAC THEN
      MAP_EVERY EXISTS_TAC [`NONE:(real#real)option`; `&1`] THEN
      REWRITE_TAC[RATIONAL_NUM; ec_isog2_alpha; RATIONAL_FIELD_CLAUSES] THEN
      CONV_TAC REAL_RAT_REDUCE_CONV;
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`x:real`; `y:real`] THEN DISCH_TAC THEN
    COND_CASES_TAC THENL
     [MAP_EVERY EXISTS_TAC [`SOME(&0:real,&0:real)`; `&100`] THEN
      REWRITE_TAC[RATIONAL_NUM; ec_isog2_alpha; RATIONAL_FIELD_CLAUSES] THEN
      CONV_TAC REAL_RAT_REDUCE_CONV;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`&0:int`; `--(&100):int`; `SOME(x:real,y:real)`]
      RATIONAL_ISOG2_ALPHA_CLASSES) THEN
    ASM_REWRITE_TAC[int_of_num_th; int_neg_th; ec_isog2_alpha;
                    RATIONAL_FIELD_CLAUSES] THEN
    CONV_TAC(ONCE_DEPTH_CONV INT_REDUCE_CONV) THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`d:int`; `w:real`] THEN STRIP_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[CONG10_CURVE_CLAUSES]) THEN
    FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (is_conj o concl)) THEN
    MP_TAC(SPEC `d:int` CONG10_INT_DIVIDES_NEG100) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[int_of_num_th; int_neg_th]) THENL
     [MAP_EVERY EXISTS_TAC [`NONE:(real#real)option`; `w:real`];
      MAP_EVERY EXISTS_TAC [`SOME(&0:real,&0:real)`; `&10 * w`];
      MP_TAC(SPECL [`x:real`; `y:real`; `w / &2`; `&2:int`]
        CONG10_CURVE_DESCENT);
      MP_TAC(SPECL [`x:real`; `y:real`; `w / &2`; `--(&2):int`]
        CONG10_CURVE_DESCENT);
      MAP_EVERY EXISTS_TAC [`NONE:(real#real)option`; `w / &2`];
      MAP_EVERY EXISTS_TAC [`SOME(&0:real,&0:real)`; `&5 * w`];
      MP_TAC(SPECL [`x:real`; `y:real`; `w / &5`; `&5:int`]
        CONG10_CURVE_DESCENT);
      MP_TAC(SPECL [`x:real`; `y:real`; `w / &5`; `--(&5):int`]
        CONG10_CURVE_DESCENT);
      MAP_EVERY EXISTS_TAC [`SOME(&10:real,&0:real)`; `w:real`];
      MAP_EVERY EXISTS_TAC [`SOME(--(&10):real,&0:real)`; `w:real`];
      MP_TAC(SPECL [`x:real`; `y:real`; `w / &20`; `&20:int`]
        CONG10_CURVE_DESCENT);
      MP_TAC(SPECL [`x:real`; `y:real`; `w / &20`; `--(&20):int`]
        CONG10_CURVE_DESCENT);
      MAP_EVERY EXISTS_TAC [`NONE:(real#real)option`; `w / &5`];
      MAP_EVERY EXISTS_TAC [`SOME(&0:real,&0:real)`; `&2 * w`];
      MP_TAC(SPECL [`x:real`; `y:real`; `w / &50`; `&50:int`]
        CONG10_CURVE_DESCENT);
      MP_TAC(SPECL [`x:real`; `y:real`; `w / &50`; `--(&50):int`]
        CONG10_CURVE_DESCENT);
      MAP_EVERY EXISTS_TAC [`NONE:(real#real)option`; `w / &10`];
      MAP_EVERY EXISTS_TAC [`SOME(&0:real,&0:real)`; `w:real`]] THEN
    REWRITE_TAC[int_of_num_th; int_neg_th] THEN
    ASM_SIMP_TAC[RATIONAL_CLOSED; ec_isog2_alpha; RATIONAL_FIELD_CLAUSES] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN
    TRY(MATCH_MP_TAC(TAUT `p ==> ~p ==> q`)) THEN
    FIRST_X_ASSUM(MP_TAC o check ((=) `(w:real) pow 2` o rand o concl)) THEN
    CONV_TAC REAL_FIELD;
    GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[CONJUNCT1 ec_curve; ec_isog2_dual; o_THM; ec_isog2;
                ec_cov_point; CONJUNCT1 ec_add];
    ALL_TAC] THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_isog2_alpha;
              RATIONAL_FIELD_CLAUSES] THEN
  CONJ_TAC THENL
   [DISCH_TAC THEN MAP_EVERY EXISTS_TAC [`NONE:(real#real)option`; `&1`] THEN
    REWRITE_TAC[RATIONAL_NUM; ec_isog2_alpha; RATIONAL_FIELD_CLAUSES] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV;
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:real`; `y:real`] THEN DISCH_TAC THEN
  COND_CASES_TAC THENL
   [MAP_EVERY EXISTS_TAC [`NONE:(real#real)option`; `&20`] THEN
    REWRITE_TAC[RATIONAL_NUM; ec_isog2_alpha; RATIONAL_FIELD_CLAUSES] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`&0:int`; `&400:int`; `SOME(x:real,y:real)`]
    RATIONAL_ISOG2_ALPHA_CLASSES) THEN
  ASM_REWRITE_TAC[int_of_num_th; ec_isog2_alpha; RATIONAL_FIELD_CLAUSES] THEN
  CONV_TAC(ONCE_DEPTH_CONV INT_REDUCE_CONV) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`d:int`; `w:real`] THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[CONG10_CURVE_CLAUSES]) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (is_conj o concl)) THEN
  SUBGOAL_THEN `&0 < x` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM REAL_NOT_LE] THEN DISCH_TAC THEN
    MP_TAC(SPECL [`--x`; `x pow 2 + &400`] REAL_LT_MUL) THEN
    MP_TAC(SPEC `y:real` REAL_LE_POW_2) THEN
    MP_TAC(SPEC `x:real` REAL_LE_POW_2) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0:int < d` ASSUME_TAC THENL
   [REWRITE_TAC[int_lt; int_of_num_th; GSYM REAL_NOT_LE] THEN DISCH_TAC THEN
    MP_TAC(SPECL [`x:real`; `--(real_of_int d)`] REAL_LT_MUL) THEN
    MP_TAC(SPEC `w:real` REAL_LE_POW_2) THEN
    SUBGOAL_THEN `~(real_of_int d = &0)` MP_TAC THENL
     [ASM_REWRITE_TAC[GSYM int_of_num_th; GSYM int_eq]; ALL_TAC] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPEC `d:int` CONG10_INT_DIVIDES_400) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[int_of_num_th]) THENL
   [MAP_EVERY EXISTS_TAC [`NONE:(real#real)option`; `w:real`];
    MP_TAC(SPECL [`x:real`; `y:real`; `w / &2`; `&2:int`]
      CONG10_BAR_DESCENT);
    MAP_EVERY EXISTS_TAC [`NONE:(real#real)option`; `w / &2`];
    MP_TAC(SPECL [`x:real`; `y:real`; `w / &5`; `&5:int`]
      CONG10_BAR_DESCENT);
    MP_TAC(SPECL [`x:real`; `y:real`; `w / &8`; `&8:int`]
      CONG10_BAR_DESCENT);
    MP_TAC(SPECL [`x:real`; `y:real`; `w / &10`; `&10:int`]
      CONG10_BAR_DESCENT);
    MAP_EVERY EXISTS_TAC [`NONE:(real#real)option`; `w / &4`];
    MP_TAC(SPECL [`x:real`; `y:real`; `w / &20`; `&20:int`]
      CONG10_BAR_DESCENT);
    MAP_EVERY EXISTS_TAC [`NONE:(real#real)option`; `w / &5`];
    MP_TAC(SPECL [`x:real`; `y:real`; `w / &40`; `&40:int`]
      CONG10_BAR_DESCENT);
    MP_TAC(SPECL [`x:real`; `y:real`; `w / &50`; `&50:int`]
      CONG10_BAR_DESCENT);
    MP_TAC(SPECL [`x:real`; `y:real`; `w / &80`; `&80:int`]
      CONG10_BAR_DESCENT);
    MAP_EVERY EXISTS_TAC [`NONE:(real#real)option`; `w / &10`];
    MP_TAC(SPECL [`x:real`; `y:real`; `w / &200`; `&200:int`]
      CONG10_BAR_DESCENT);
    MAP_EVERY EXISTS_TAC [`NONE:(real#real)option`; `w / &20`]] THEN
  REWRITE_TAC[int_of_num_th] THEN
  ASM_SIMP_TAC[RATIONAL_CLOSED; ec_isog2_alpha; RATIONAL_FIELD_CLAUSES] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN
  TRY(MATCH_MP_TAC(TAUT `p ==> ~p ==> q`)) THEN
  FIRST_X_ASSUM(MP_TAC o check ((=) `(w:real) pow 2` o rand o concl)) THEN
  CONV_TAC REAL_FIELD);;

(* ------------------------------------------------------------------------- *)
(* Torsion by reduction mod 3, where the curve is y^2 = x^3 + 2x with 4      *)
(* points (EC_CURVE_X3_MINUS_X_MOD3), and the main results.                  *)
(* ------------------------------------------------------------------------- *)

let CONG10_TORSION = prove
 (`{P | ec_curve(rational_field,&0,&0,&0,--(&100),&0) P /\
        ?n. ~(n = 0) /\
            group_pow (ec_group(rational_field,&0,&0,&0,--(&100),&0)) P n =
            NONE} =
   {NONE, SOME(&0,&0), SOME(&10,&0), SOME(--(&10),&0)}`,
  SUBGOAL_THEN `prime 3` ASSUME_TAC THENL
   [CONV_TAC PRIME_CONV; ALL_TAC] THEN
  SUBGOAL_THEN
   `rat_pint 3 (&0) /\ rat_pint 3 (--(&100)) /\
    ~rat_pmult 3 1 (ec_disc(rational_field,&0,&0,&0,--(&100),&0))`
  STRIP_ASSUME_TAC THENL
   [SIMP_TAC[RAT_PINT_NUM; RAT_PINT_NEG; ARITH_EQ] THEN
    REWRITE_TAC[EC_DISC_ISOG2_FORM] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
    MP_TAC(SPECL [`3`; `&64000000:int`] RAT_PMULT_INT) THEN
    ASM_REWRITE_TAC[int_of_num_th; GSYM num_divides] THEN
    CONV_TAC(ONCE_DEPTH_CONV DIVIDES_CONV) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC EC_TORSION_FROM_REDUCTION THEN EXISTS_TAC `3` THEN
  MP_TAC(SPECL [`3`; `&0`; `--(&100)`; `&0`] EC_REDUCE_CURVE_GOOD) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `rat_reduce 3 (&0) = &0 /\ rat_reduce 3 (--(&100)) = &2`
  (fun th -> REWRITE_TAC[th]) THENL
   [ASM_SIMP_TAC[RAT_REDUCE_0] THEN
    SUBGOAL_THEN `--(&100) = real_of_int(--(&100))` SUBST1_TAC THENL
     [REWRITE_TAC[int_neg_th; int_of_num_th]; ALL_TAC] THEN
    ASM_SIMP_TAC[RAT_REDUCE_INT] THEN CONV_TAC INT_REDUCE_CONV;
    ALL_TAC] THEN
  STRIP_TAC THEN
  ASM_SIMP_TAC[EC_GROUP_NONSINGULAR; ec_nonsingular;
               EC_CURVE_X3_MINUS_X_MOD3] THEN
  SUBGOAL_THEN
   `CARD {NONE, SOME(&0:int,&0:int), SOME(&1,&0), SOME(&2,&0)} = 4 /\
    FINITE {NONE, SOME(&0:real,&0:real), SOME(&10,&0), SOME(--(&10),&0)} /\
    CARD {NONE, SOME(&0:real,&0:real), SOME(&10,&0), SOME(--(&10),&0)} = 4`
  (fun th -> REWRITE_TAC[th; LE_REFL]) THENL
   [SIMP_TAC[CARD_CLAUSES; FINITE_INSERT; FINITE_EMPTY] THEN
    REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY; option_DISTINCT; option_INJ;
                PAIR_EQ] THEN
    CONV_TAC INT_REDUCE_CONV THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
    CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; IN_INSERT; NOT_IN_EMPTY; IN_ELIM_THM] THEN
  MP_TAC(SPECL [`&0`; `&0`; `&0`; `--(&100)`; `&0`] EC_RATIONAL_GROUP) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[RATIONAL_NUM; RATIONAL_NEG_EQ; EC_DISC_ISOG2_FORM] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV;
    STRIP_TAC] THEN
  GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  (MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
    [REWRITE_TAC[CONG10_CURVE_CLAUSES; ec_curve; RATIONAL_NUM;
                 RATIONAL_NEG_EQ] THEN
     CONV_TAC REAL_RAT_REDUCE_CONV;
     DISCH_TAC THEN EXISTS_TAC `2` THEN
     ASM_SIMP_TAC[ARITH_EQ; GROUP_POW_2; IN] THEN
     REWRITE_TAC[EC_ADD_EQ_NONE; ec_add; RATIONAL_FIELD_CLAUSES] THEN
     CONV_TAC REAL_RAT_REDUCE_CONV]));;

let CONG10_POINTS = prove
 (`ec_curve(rational_field,&0,&0,&0,--(&100),&0) =
   {NONE, SOME(&0,&0), SOME(&10,&0), SOME(--(&10),&0)}`,
  REWRITE_TAC[GSYM CONG10_TORSION] THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC EC_RATIONAL_FINITE_TORSION THEN
  REWRITE_TAC[CONG10_FINITE; RATIONAL_NUM; RATIONAL_NEG_EQ;
              EC_DISC_ISOG2_FORM] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV);;

let EC_RANK_CONGRUENT_10 = prove
 (`group_rank(ec_group(rational_field,&0,&0,&0,--(&100),&0)) = 0`,
  MATCH_MP_TAC GROUP_RANK_FINITE THEN REWRITE_TAC[CONG10_FINITE]);;

let NOT_CONGRUENT_10 = prove
 (`~congruent_number(&10)`,
  DISCH_THEN(MP_TAC o MATCH_MP CONGRUENT_NUMBER_CURVE) THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN REWRITE_TAC[CONG10_POINTS] THEN
  REWRITE_TAC[REWRITE_RULE[IN] (SPEC_ALL IN_INSERT); NOT_IN_EMPTY;
              REWRITE_RULE[IN] NOT_IN_EMPTY] THEN
  REWRITE_TAC[option_DISTINCT; option_INJ; PAIR_EQ] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The fields Q(sqrt d) and their rings of integers.                         *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* A squarefree d <> 1 is not a rational square, and Q(sqrt d) is a number  *)
(* field.                                                                    *)
(* ------------------------------------------------------------------------- *)

let QUADRATIC_RATIONAL_NONSQUARE = prove
 (`!d. squarefree(num_of_int(abs d)) /\ ~(d = &1)
      ==> !x. rational x ==> ~(x pow 2 = real_of_int d)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`rational_field`; `x:real`; `d:int`]
    SQRT_SQUAREFREE_NOT_IN_PRIME_SUBFIELD) THEN
  ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD; RING_CHAR_RATIONAL_FIELD;
                  RATIONAL_FIELD_PRIME_SUBFIELD; RATIONAL_FIELD_OPS;
                  RATIONAL_FIELD_OF_INT; IN_RATIONAL_FIELD]);;

let QUADRATIC_RATIONAL_NUMBER_FIELD = prove
 (`!d. squarefree(num_of_int(abs d)) /\ ~(d = &1)
      ==> number_field(quadratic_ring rational_field (&0,real_of_int d))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`rational_field`; `real_of_int d`]
    NF_QUADRATIC_NUMBER_FIELD) THEN
  REWRITE_TAC[NUMBER_FIELD_RATIONAL_FIELD_COMPAT; RATIONAL_FIELD_CLAUSES;
              IN_ELIM_THM; RATIONAL_REAL_OF_INT; RATIONAL_FIELD_OPS] THEN
  ASM_SIMP_TAC[QUADRATIC_RATIONAL_NONSQUARE]);;

(* ------------------------------------------------------------------------- *)
(* The operations of Q(sqrt D), its prime subfield {(x,0) | x rational}, and *)
(* its degree 2 over the prime subfield (basis 1, sqrt D).                   *)
(* ------------------------------------------------------------------------- *)

let SQO_CLAUSES = prove
 (`!D. rational D
       ==> (!x y. (x,y) IN
                  ring_carrier(quadratic_ring rational_field (&0,D)) <=>
                  rational x /\ rational y) /\
           ring_0(quadratic_ring rational_field (&0,D)) = (&0,&0) /\
           ring_1(quadratic_ring rational_field (&0,D)) = (&1,&0) /\
           (!x1 y1 x2 y2.
              ring_add(quadratic_ring rational_field (&0,D)) (x1,y1) (x2,y2) =
              (x1 + x2,y1 + y2)) /\
           (!x1 y1 x2 y2.
              ring_mul(quadratic_ring rational_field (&0,D)) (x1,y1) (x2,y2) =
              (x1 * x2 + D * y1 * y2,x1 * y2 + x2 * y1)) /\
           (!n. ring_of_num(quadratic_ring rational_field (&0,D)) n =
                (&n,&0)) /\
           (!n. ring_of_int(quadratic_ring rational_field (&0,D)) n =
                (real_of_int n,&0))`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`rational_field`; `&0`; `D:real`]
    RING_OF_NUM_QUADRATIC_RING) THEN
  MP_TAC(ISPECL [`rational_field`; `&0`; `D:real`]
    QUADRATIC_RING_CLAUSES) THEN
  ASM_REWRITE_TAC[RATIONAL_FIELD_CLAUSES; IN_ELIM_THM; RATIONAL_NUM;
                  RATIONAL_FIELD_OPS; REAL_MUL_LZERO; REAL_SUB_RZERO] THEN
  STRIP_TAC THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[FORALL_INT_CASES; RING_OF_INT_OF_NUM; RING_OF_INT_NEG] THEN
  ASM_REWRITE_TAC[int_of_num_th; int_neg_th; REAL_NEG_0]);;

let SQO_FIELD = prove
 (`!D. rational D /\ (!x. rational x ==> ~(x pow 2 = D))
       ==> field(quadratic_ring rational_field (&0,D))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`rational_field`; `D:real`] QPM_FIELD) THEN
  ASM_SIMP_TAC[FIELD_RATIONAL_FIELD; RATIONAL_FIELD_CLAUSES; IN_ELIM_THM;
               RATIONAL_FIELD_OPS]);;

let SQO_PRIME_SUBFIELD = prove
 (`!D x y.
        rational D
        ==> ((x,y) IN
             ring_carrier(subfield_generated
                           (quadratic_ring rational_field (&0,D)) {}) <=>
             rational x /\ y = &0)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`rational_field`; `quadratic_ring rational_field (&0,D)`;
                 `\x:real. x,&0`; `{}:real->bool`]
    SUBFIELD_GENERATED_BY_MONOMORPHIC_IMAGE) THEN
  ANTS_TAC THENL
   [MP_TAC(ISPECL [`rational_field`; `&0`; `D:real`]
      RING_MONOMORPHISM_QUADRATIC_RING) THEN
    ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED; FIELD_RATIONAL_FIELD; SING_SUBSET;
                 EMPTY_SUBSET;
                 RATIONAL_FIELD_CLAUSES; IN_ELIM_THM; RATIONAL_NUM];
    ASM_SIMP_TAC[SQO_CLAUSES; IMAGE_CLAUSES]] THEN
  REWRITE_TAC[REWRITE_RULE[RATIONAL_FIELD_CLAUSES]
    RATIONAL_FIELD_PRIME_SUBFIELD] THEN
  REWRITE_TAC[IN_IMAGE; RATIONAL_FIELD_CLAUSES; IN_ELIM_THM; PAIR_EQ] THEN
  MESON_TAC[]);;

let SQO_EXTENSION_DEGREE = prove
 (`!D. rational D /\ (!x. rational x ==> ~(x pow 2 = D))
       ==> extension_degree
             (subfield_generated (quadratic_ring rational_field (&0,D)) {},
              quadratic_ring rational_field (&0,D)) I = 2`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `field(quadratic_ring rational_field (&0,D))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[SQO_FIELD]; ALL_TAC] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC FREE_BASIS_EXTENSION_DEGREE THEN
  EXISTS_TAC `\i. if i = 0 then ring_1(quadratic_ring rational_field (&0,D))
                  else (&0,&1)` THEN
  ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED;
               RING_HOMOMORPHISM_SUBFIELD_INCLUSION] THEN
  MATCH_MP_TAC FREE_BASIS_SUBFIELD_GENERATED_2 THEN
  REWRITE_TAC[FORALL_PAIR_THM; EXISTS_PAIR_THM] THEN
  ASM_SIMP_TAC[SQO_PRIME_SUBFIELD] THEN
  ASM_SIMP_TAC[SQO_CLAUSES; RATIONAL_NUM; REAL_OF_NUM_EQ; ARITH_EQ] THEN
  MAP_EVERY X_GEN_TAC [`u:real`; `v:real`] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`u:real`; `&0`; `v:real`; `&0`] THEN
  ASM_REWRITE_TAC[PAIR_EQ] THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The carrier of O_k from an integral basis 1, w, and the half-integer      *)
(* pairs (a + b/2,b/2).                                                      *)
(* ------------------------------------------------------------------------- *)

let SQO_INTEGERS_BASIS = prove
 (`!k:A ring w.
        free_basis (integer_ring,ring_of_integers k) (ring_of_int k) 2
                   (\i. if i = 0 then ring_1 k else w)
        ==> !z. z IN ring_carrier(ring_of_integers k) <=>
                ?a b. z = ring_add k (ring_of_int k a)
                                     (ring_mul k (ring_of_int k b) w)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[free_basis; FORALL_LT_2; ARITH_EQ] THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC (MP_TAC o CONJUNCT1)) THEN
  SUBGOAL_THEN
   `!c. ring_sum (ring_of_integers k) {i | i < 2}
          (\i. ring_mul (ring_of_integers k) (ring_of_int k (c i))
                        (if i = 0 then ring_1 k else w)) =
        ring_add k (ring_of_int k (c 0))
                   (ring_mul k (ring_of_int k (c 1)) w):A`
  (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_LT_2 o lhand o snd) THEN
    ASM_SIMP_TAC[RING_MUL; RING_OF_INT_IN_RING_OF_INTEGERS; ARITH_EQ] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[RING_OF_INTEGERS] THEN
    SIMP_TAC[RING_MUL_RID; RING_OF_INT];
    DISCH_TAC THEN X_GEN_TAC `z:A` THEN EQ_TAC THENL
     [DISCH_THEN(fun th -> FIRST_X_ASSUM(MP_TAC o C MATCH_MP th)) THEN
      MESON_TAC[];
      REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
      MAP_EVERY X_GEN_TAC [`a:int`; `b:int`] THEN DISCH_THEN SUBST1_TAC THEN
      MP_TAC(ISPEC `k:A ring` (CONJUNCT1 RING_OF_INTEGERS_SUBRING)) THEN
      ASM_SIMP_TAC[IN_SUBRING_ADD; IN_SUBRING_MUL;
                   RING_OF_INT_IN_RING_OF_INTEGERS]]]);;

let SQO_HALF_INTEGERS = prove
 (`!u v. (?a b. u = real_of_int a + real_of_int b / &2 /\
                v = real_of_int b / &2) <=>
         integer(u - v) /\ integer(&2 * v)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[INTEGER_AS_REAL_OF_INT] THEN
  EQ_TAC THENL
   [REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`a:int`; `b:int`] THEN STRIP_TAC THEN
    CONJ_TAC THENL [EXISTS_TAC `a:int`; EXISTS_TAC `b:int`] THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `a:int`) (X_CHOOSE_TAC `b:int`))
    THEN MAP_EVERY EXISTS_TAC [`a:int`; `b:int`] THEN
    POP_ASSUM MP_TAC THEN POP_ASSUM MP_TAC THEN REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The rings of integers of Q(sqrt d).                                       *)
(* ------------------------------------------------------------------------- *)

let QUADRATIC_RATIONAL_INTEGERS_SQRT = prove
 (`!d. squarefree(num_of_int(abs d)) /\ ~(d = &1) /\ ~((d == &1) (mod &4))
      ==> ring_carrier(ring_of_integers
                        (quadratic_ring rational_field (&0,real_of_int d))) =
          {(a,b) | integer a /\ integer b}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `d:int` QUADRATIC_RATIONAL_NONSQUARE) THEN
  MP_TAC(SPEC `d:int` QUADRATIC_RATIONAL_NUMBER_FIELD) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL [`quadratic_ring rational_field (&0,real_of_int d)`;
                 `(&0,&1):real#real`; `d:int`]
    QUADRATIC_FIELD_INTEGRAL_BASIS_SQRT) THEN
  ASM_SIMP_TAC[SQO_EXTENSION_DEGREE; RATIONAL_REAL_OF_INT] THEN
  MP_TAC(SPEC `real_of_int d` SQO_CLAUSES) THEN
  REWRITE_TAC[RATIONAL_REAL_OF_INT] THEN STRIP_TAC THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_POW_2; RATIONAL_NUM; PAIR_EQ] THEN REAL_ARITH_TAC;
    DISCH_THEN(MP_TAC o MATCH_MP SQO_INTEGERS_BASIS)] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; th]) THEN
  ASM_REWRITE_TAC[IN_ELIM_PAIR_THM; PAIR_EQ; INTEGER_AS_REAL_OF_INT] THEN
  REWRITE_TAC[REAL_MUL_RZERO; REAL_MUL_LZERO; REAL_MUL_RID; REAL_ADD_RID;
              REAL_ADD_LID] THEN
  MESON_TAC[]);;

let QUADRATIC_RATIONAL_INTEGERS_HALF = prove
 (`!d. squarefree(num_of_int(abs d)) /\ ~(d = &1) /\ (d == &1) (mod &4)
      ==> ring_carrier(ring_of_integers
                        (quadratic_ring rational_field (&0,real_of_int d))) =
          {(a,b) | integer(a - b) /\ integer(&2 * b)}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `d:int` QUADRATIC_RATIONAL_NONSQUARE) THEN
  MP_TAC(SPEC `d:int` QUADRATIC_RATIONAL_NUMBER_FIELD) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL [`quadratic_ring rational_field (&0,real_of_int d)`;
                 `(&0,&1):real#real`; `d:int`]
    QUADRATIC_FIELD_INTEGRAL_BASIS_HALF) THEN
  ASM_SIMP_TAC[SQO_EXTENSION_DEGREE; RATIONAL_REAL_OF_INT] THEN
  MP_TAC(SPEC `real_of_int d` SQO_CLAUSES) THEN
  REWRITE_TAC[RATIONAL_REAL_OF_INT] THEN STRIP_TAC THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_POW_2; RATIONAL_NUM; PAIR_EQ] THEN REAL_ARITH_TAC;
    DISCH_THEN(MP_TAC o MATCH_MP SQO_INTEGERS_BASIS)] THEN
  SUBGOAL_THEN
   `ring_div (quadratic_ring rational_field (&0,real_of_int d))
     (ring_add (quadratic_ring rational_field (&0,real_of_int d))
       (ring_1 (quadratic_ring rational_field (&0,real_of_int d))) (&0,&1))
     (ring_of_num (quadratic_ring rational_field (&0,real_of_int d)) 2) =
    (inv(&2),inv(&2))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC FIELD_DIV_UNIQUE THEN
    ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD; RATIONAL_NUM; RATIONAL_CLOSED;
                 PAIR_EQ; REAL_OF_NUM_EQ; ARITH_EQ] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a b. ring_add (quadratic_ring rational_field (&0,real_of_int d))
           (ring_of_int (quadratic_ring rational_field (&0,real_of_int d)) a)
           (ring_mul (quadratic_ring rational_field (&0,real_of_int d))
            (ring_of_int (quadratic_ring rational_field (&0,real_of_int d))
              b)
            (inv(&2),inv(&2))) =
          (real_of_int a + real_of_int b / &2,real_of_int b / &2)`
  (fun th -> REWRITE_TAC[th]) THENL
   [ASM_REWRITE_TAC[PAIR_EQ] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; th]) THEN
  REWRITE_TAC[IN_ELIM_PAIR_THM; PAIR_EQ; SQO_HALF_INTEGERS]);;

(* ------------------------------------------------------------------------- *)
(* Some squarefree numbers.                                                  *)
(* ------------------------------------------------------------------------- *)

let SQUAREFREE_EXAMPLES = prove
 (`squarefree 2 /\ squarefree 5 /\ squarefree 10 /\ squarefree 15`,
  SUBGOAL_THEN `prime 2 /\ prime 3 /\ prime 5` STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN CONV_TAC PRIME_CONV; ALL_TAC] THEN
  REWRITE_TAC[ARITH_RULE `10 = 2 * 5 /\ 15 = 3 * 5`] THEN
  ASM_SIMP_TAC[SQUAREFREE_MUL; PRIME_IMP_SQUAREFREE; COPRIME_PRIME_PRIME;
               ARITH_EQ]);;

(* ------------------------------------------------------------------------- *)
(* Z is diophantine over O_K for eight quadratic fields K.                   *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Integers in quadratic_ring, and rescaling a curve with a1 = a3 = 0.       *)
(* ------------------------------------------------------------------------- *)

let SQZ_RING_OF_INT_QUADRATIC_RING = prove
 (`!(r:A ring) p q n.
        p IN ring_carrier r /\ q IN ring_carrier r
        ==> ring_of_int (quadratic_ring r (p,q)) n =
            (ring_of_int r n,ring_0 r)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN SPEC_TAC(`n:int`,`n:int`) THEN
  REWRITE_TAC[FORALL_INT_CASES; RING_OF_INT_OF_NUM; RING_OF_INT_NEG] THEN
  ASM_SIMP_TAC[RING_OF_NUM_QUADRATIC_RING; QUADRATIC_RING_CLAUSES;
               RING_NEG_0]);;

let SQZ_RANK_SCALE = prove
 (`!a b c u.
        rational a /\ rational b /\ rational c /\ rational u /\ ~(u = &0)
        ==> group_rank(ec_group(rational_field,&0,a * u pow 2,&0,
                                b * u pow 4,c * u pow 6)) =
            group_rank(ec_group(rational_field,&0,a,&0,b,c))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC GROUP_RANK_ISOMORPHIC THEN
  MP_TAC(ISPECL [`rational_field`; `&0:real`; `(a:real) * u pow 2`;
                 `&0:real`; `(b:real) * u pow 4`; `(c:real) * u pow 6`;
                 `u:real`; `&0:real`; `&0:real`; `&0:real`]
    EC_COV_ISOMORPHIC_GROUP) THEN
  ASM_SIMP_TAC[FIELD_RATIONAL_FIELD; IN_RATIONAL_FIELD; RATIONAL_CLOSED;
               RATIONAL_FIELD_CLAUSES] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  ASM_SIMP_TAC[ec_cov; RATIONAL_FIELD_CLAUSES; RATIONAL_FIELD_OPS;
               RATIONAL_CLOSED; PAIR_EQ] THEN
  UNDISCH_TAC `~(u = &0)` THEN CONV_TAC REAL_FIELD);;

(* ------------------------------------------------------------------------- *)
(* The twist of y^2 = x^3 - n^2 x by d is y^2 = x^3 - (4 d n)^2 x.           *)
(* ------------------------------------------------------------------------- *)

let EC_TWIST_CONGRUENT = prove
 (`!d n. ec_twist rational_field d (&0,&0,&0,--(n pow 2),&0) =
        (&0,&0,&0,--((&4 * d * n) pow 2),&0)`,
  REWRITE_TAC[ec_twist; ec_b2; ec_b4; ec_b6; RATIONAL_FIELD_CLAUSES;
              RATIONAL_FIELD_OPS; PAIR_EQ] THEN
  REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* By the rank formula rank E(Q(sqrt d)) = rank E(Q) + rank E^d(Q) and       *)
(* Shlapentokh's theorem for k = Q.                                          *)
(* ------------------------------------------------------------------------- *)

let QUADRATIC_TWIST_INTEGERS_DIOPHANTINE = prove
 (`!a b c d.
        ~(ec_disc(rational_field,&0,real_of_int a,&0,real_of_int b,
                  real_of_int c) = &0) /\
        (!x. rational x ==> ~(x pow 2 = real_of_int d)) /\
        0 < group_rank(ec_group(rational_field,&0,real_of_int a,&0,
                                real_of_int b,real_of_int c)) /\
        group_rank(ec_group(rational_field,
                            ec_twist rational_field (real_of_int d)
                              (&0,real_of_int a,&0,real_of_int b,
                               real_of_int c))) = 0
        ==> diophantine
             (ring_of_integers
               (quadratic_ring rational_field (&0,real_of_int d)))
             {x:1->real#real | ?n. x one = (real_of_int n,&0)}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`rational_field`; `real_of_int d`]
    NF_QUADRATIC_NUMBER_FIELD) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_RATIONAL_FIELD_COMPAT; IN_RATIONAL_FIELD;
               RATIONAL_REAL_OF_INT; RATIONAL_FIELD_OPS;
               RATIONAL_FIELD_CLAUSES] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`rational_field`; `&0:real`; `real_of_int d`]
    SQZ_RING_OF_INT_QUADRATIC_RING) THEN
  MP_TAC(ISPECL [`rational_field`; `&0:real`; `real_of_int d`]
    QUADRATIC_RING_CLAUSES) THEN
  REWRITE_TAC[IN_RATIONAL_FIELD; RATIONAL_NUM; RATIONAL_REAL_OF_INT;
              RATIONAL_FIELD_CLAUSES; RATIONAL_FIELD_OF_INT] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2) THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`quadratic_ring rational_field (&0,real_of_int d)`;
                 `a:int`; `b:int`; `c:int`]
    SHLAPENTOKH_INTEGERS_DIOPHANTINE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  MP_TAC(ISPECL [`rational_field`; `real_of_int d`; `&0:real`;
                 `real_of_int a`; `&0:real`; `real_of_int b`;
                 `real_of_int c`]
    NF_EC_QUADRATIC_TWIST_RANK) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_RATIONAL_FIELD_COMPAT; IN_RATIONAL_FIELD;
               RATIONAL_REAL_OF_INT; RATIONAL_NUM; RATIONAL_FIELD_OPS;
               RATIONAL_FIELD_CLAUSES; ADD_CLAUSES]);;

(* ------------------------------------------------------------------------- *)
(* The twists y^2 = x^3 - (20 d)^2 x of y^2 = x^3 - 25x by d = 2, 5, 10, 15  *)
(* have rank 0: they are y^2 = x^3 - m^2 x for m = 10, 1, 2, 3 rescaled by   *)
(* u = 2, 10, 10, 10.                                                        *)
(* ------------------------------------------------------------------------- *)

let SQZ_TWIST_RANK_0 = prove
 (`group_rank(ec_group(rational_field,&0,&0,&0,--(&1600),&0)) = 0 /\
   group_rank(ec_group(rational_field,&0,&0,&0,--(&10000),&0)) = 0 /\
   group_rank(ec_group(rational_field,&0,&0,&0,--(&40000),&0)) = 0 /\
   group_rank(ec_group(rational_field,&0,&0,&0,--(&90000),&0)) = 0`,
  MAP_EVERY (fun (b,u) ->
     MP_TAC(SPECL [`&0:real`; b; `&0:real`; u] SQZ_RANK_SCALE))
   [`--(&100):real`,`&2:real`; `--(&1):real`,`&10:real`;
    `--(&4):real`,`&10:real`; `--(&9):real`,`&10:real`] THEN
  REWRITE_TAC[EC_RANK_CONGRUENT_10; EC_RANK_0_EXAMPLES; RATIONAL_NUM;
              RATIONAL_NEG_EQ] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN SIMP_TAC[]);;

let QUADRATIC_INTEGERS_DIOPHANTINE_EXAMPLES = prove
 (`!d. d IN {&2, --(&2), &5, --(&5), &10, --(&10), &15, --(&15)}
      ==> diophantine
           (ring_of_integers
             (quadratic_ring rational_field (&0,real_of_int d)))
           {x:1->real#real | ?n. x one = (real_of_int n,&0)}`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`&0:int`; `--(&25):int`; `&0:int`; `d:int`]
    QUADRATIC_TWIST_INTEGERS_DIOPHANTINE) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[int_of_num_th; int_neg_th; EC_RANK_CONGRUENT_5; ARITH;
              EC_DISC_ISOG2_FORM] THEN
  CONJ_TAC THENL [CONV_TAC REAL_RAT_REDUCE_CONV; ALL_TAC] THEN
  REWRITE_TAC[REAL_ARITH `--(&25) = --(&5 pow 2)`; EC_TWIST_CONGRUENT] THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[IN_INSERT; NOT_IN_EMPTY]) THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
  CONJ_TAC THEN TRY(MATCH_MP_TAC QUADRATIC_RATIONAL_NONSQUARE) THEN
  REWRITE_TAC[int_of_num_th; int_neg_th; INT_ABS_NEG; INT_ABS_NUM;
              NUM_OF_INT_OF_NUM; SQUAREFREE_EXAMPLES] THEN
  CONV_TAC(INT_REDUCE_CONV THENC REAL_RAT_REDUCE_CONV) THEN
  REWRITE_TAC[SQZ_TWIST_RANK_0]);;

(* ------------------------------------------------------------------------- *)
(* Z is diophantine over Z[sqrt 2].                                          *)
(* ------------------------------------------------------------------------- *)

let INTEGERS_DIOPHANTINE_ZSQRT2 = prove
 (`ring_carrier(ring_of_integers(quadratic_ring rational_field (&0,&2))) =
   {(a,b) | integer a /\ integer b} /\
   diophantine (ring_of_integers(quadratic_ring rational_field (&0,&2)))
               {x:1->real#real | ?n. x one = (real_of_int n,&0)}`,
  MP_TAC(SPEC `&2:int` QUADRATIC_RATIONAL_INTEGERS_SQRT) THEN
  MP_TAC(SPEC `&2:int` QUADRATIC_INTEGERS_DIOPHANTINE_EXAMPLES) THEN
  REWRITE_TAC[int_of_num_th; IN_INSERT; INT_ABS_NUM; NUM_OF_INT_OF_NUM;
              SQUAREFREE_EXAMPLES; GSYM INT_REM_EQ] THEN
  CONV_TAC INT_REDUCE_CONV THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Z is diophantine over O_K for four biquadratic fields K.                  *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Q(sqrt d) as quadratic_ring rational_field (&0,d) for rational d.         *)
(* ------------------------------------------------------------------------- *)

let SBQ_QR_CLAUSES = prove
 (`!d. rational d
       ==> (!x y. (x,y) IN ring_carrier(quadratic_ring rational_field (&0,d))
                  <=> rational x /\ rational y) /\
           ring_0(quadratic_ring rational_field (&0,d)) = (&0,&0) /\
           (!n. ring_of_num(quadratic_ring rational_field (&0,d)) n =
                (&n,&0)) /\
           (!n. ring_of_int(quadratic_ring rational_field (&0,d)) n =
                (real_of_int n,&0)) /\
           (!x1 y1 x2 y2.
              ring_mul(quadratic_ring rational_field (&0,d)) (x1,y1) (x2,y2) =
              (x1 * x2 + d * y1 * y2,x1 * y2 + x2 * y1)) /\
           (!x y. rational x /\ rational y
                  ==> ring_pow(quadratic_ring rational_field (&0,d)) (x,y) 2 =
                      (x pow 2 + d * y pow 2,&2 * x * y))`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`rational_field`; `&0`; `d:real`]
    SQZ_RING_OF_INT_QUADRATIC_RING) THEN
  MP_TAC(ISPECL [`rational_field`; `&0`; `d:real`]
    RING_OF_NUM_QUADRATIC_RING) THEN
  MP_TAC(ISPECL [`rational_field`; `&0`; `d:real`]
    QUADRATIC_RING_CLAUSES) THEN
  ASM_REWRITE_TAC[IN_RATIONAL_FIELD; RATIONAL_NUM] THEN
  REWRITE_TAC[RATIONAL_FIELD_CLAUSES; RATIONAL_FIELD_OPS;
              RATIONAL_FIELD_OF_INT] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
   [REWRITE_TAC[PAIR_EQ] THEN REAL_ARITH_TAC;
    MP_TAC(ISPECL [`quadratic_ring rational_field (&0,d)`; `(x:real,y:real)`]
      RING_POW_2) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[PAIR_EQ] THEN REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Twists of y^2 = x^3 + c x and the rank formula for them.                  *)
(* ------------------------------------------------------------------------- *)

let SBQ_EC_TWIST_SHORT = prove
 (`!k:A ring d a.
        d IN ring_carrier k /\ a IN ring_carrier k
        ==> ec_twist k d (ring_0 k,ring_0 k,ring_0 k,a,ring_0 k) =
            (ring_0 k,ring_0 k,ring_0 k,
             ring_mul k (ring_of_num k 16) (ring_mul k (ring_pow k d 2) a),
             ring_0 k)`,
  REWRITE_TAC[ec_twist; ec_b2; ec_b4; ec_b6; PAIR_EQ] THEN
  REPEAT STRIP_TAC THEN RING_TAC);;

let SBQ_TWIST_RANK_SHORT = prove
 (`!k:A ring d c.
        number_field k /\ d IN ring_carrier k /\
        (!x. x IN ring_carrier k ==> ~(ring_pow k x 2 = d)) /\
        c IN ring_carrier k /\ ~(c = ring_0 k)
        ==> group_rank(ec_group(quadratic_ring k (ring_0 k,d),
                                (ring_0 k,ring_0 k),(ring_0 k,ring_0 k),
                                (ring_0 k,ring_0 k),(c,ring_0 k),
                                (ring_0 k,ring_0 k))) =
            group_rank(ec_group(k,ring_0 k,ring_0 k,ring_0 k,c,ring_0 k)) +
            group_rank(ec_group(k,ring_0 k,ring_0 k,ring_0 k,
                                ring_mul k (ring_of_num k 16)
                                  (ring_mul k (ring_pow k d 2) c),
                                ring_0 k))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `d:A`; `ring_0 k:A`; `ring_0 k:A`;
                 `ring_0 k:A`; `c:A`; `ring_0 k:A`]
    NF_EC_QUADRATIC_TWIST_RANK) THEN
  ASM_SIMP_TAC[SBQ_EC_TWIST_SHORT; RING_0] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  SUBGOAL_THEN
   `ec_disc(k,ring_0 k,ring_0 k,ring_0 k,c,ring_0 k) =
    ring_neg k (ring_mul k (ring_of_num k 64) (ring_pow (k:A ring) c 3))`
  SUBST1_TAC THENL
   [REWRITE_TAC[ec_disc; ec_b2; ec_b4; ec_b6; ec_b8] THEN RING_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_of_num k 64 = ring_0 (k:A ring))` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [number_field]) THEN
    SIMP_TAC[RING_CHAR_EQ_0; ARITH_EQ];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_NEG_EQ_0; RING_MUL; RING_POW; RING_OF_NUM;
               INTEGRAL_DOMAIN_MUL_EQ_0; INTEGRAL_DOMAIN_POW_EQ_0;
               FIELD_IMP_INTEGRAL_DOMAIN; ARITH_EQ]);;

let SBQ_RANK_Q = prove
 (`!d c. rational d /\ (!x. rational x ==> ~(x pow 2 = d)) /\
         rational c /\ ~(c = &0)
         ==> group_rank(ec_group(quadratic_ring rational_field (&0,d),
                                 (&0,&0),(&0,&0),(&0,&0),(c,&0),(&0,&0))) =
             group_rank(ec_group(rational_field,&0,&0,&0,c,&0)) +
             group_rank(ec_group(rational_field,&0,&0,&0,
                                 &16 * d pow 2 * c,&0))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`rational_field`; `d:real`; `c:real`]
    SBQ_TWIST_RANK_SHORT) THEN
  ASM_REWRITE_TAC[NUMBER_FIELD_RATIONAL_FIELD_COMPAT; IN_RATIONAL_FIELD;
                  RATIONAL_FIELD_CLAUSES; RATIONAL_FIELD_OPS]);;

(* If a = u^4 b, then (x,y) |-> (x / u^2,y / u^3) maps y^2 = x^3 + a x       *)
(* isomorphically to y^2 = x^3 + b x.                                        *)

let SBQ_RANK_SCALE = prove
 (`!a b u. rational b /\ rational u /\ ~(u = &0) /\ a = u pow 4 * b
           ==> group_rank(ec_group(rational_field,&0,&0,&0,a,&0)) =
               group_rank(ec_group(rational_field,&0,&0,&0,b,&0))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC GROUP_RANK_ISOMORPHIC THEN
  MATCH_MP_TAC QTW_NF_EC_MODEL_ISOMORPHIC THEN
  ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD; IN_RATIONAL_FIELD; RATIONAL_NUM] THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[RATIONAL_CLOSED]; ALL_TAC] THEN
  MATCH_MP_TAC QTW_NF_EC_MODEL THEN
  MAP_EVERY EXISTS_TAC [`u:real`; `&0`; `&0`; `&0`] THEN
  ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD; IN_RATIONAL_FIELD; RATIONAL_NUM;
                  RATIONAL_FIELD_CLAUSES; RATIONAL_FIELD_OPS] THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[RATIONAL_CLOSED]; REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The biquadratic field and the rank of E over it.                          *)
(* ------------------------------------------------------------------------- *)

let SBQ_NONSQUARE = prove
 (`!d1 d2. rational d1 /\ rational d2 /\
           (!x. rational x ==> ~(x pow 2 = d2)) /\
           (!x. rational x ==> ~(x pow 2 = d1 * d2))
           ==> !x. x IN ring_carrier(quadratic_ring rational_field (&0,d1))
                   ==> ~(ring_pow (quadratic_ring rational_field (&0,d1)) x 2 =
                         (d2,&0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[FORALL_PAIR_THM; SBQ_QR_CLAUSES] THEN
  MAP_EVERY X_GEN_TAC [`a:real`; `b:real`] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[SBQ_QR_CLAUSES; PAIR_EQ] THEN
  REWRITE_TAC[REAL_ENTIRE; REAL_OF_NUM_EQ; ARITH_EQ] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC (DISJ_CASES_THEN SUBST_ALL_TAC)) THENL
   [DISCH_TAC THEN
    UNDISCH_TAC `!x. rational x ==> ~(x pow 2 = d1 * d2)` THEN
    DISCH_THEN(MP_TAC o SPEC `d1 * b:real`) THEN
    ASM_SIMP_TAC[RATIONAL_CLOSED] THEN
    UNDISCH_TAC `&0 pow 2 + d1 * b pow 2 = d2` THEN CONV_TAC REAL_RING;
    DISCH_TAC THEN
    UNDISCH_TAC `!x. rational x ==> ~(x pow 2 = d2)` THEN
    DISCH_THEN(MP_TAC o SPEC `a:real`) THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `a pow 2 + d1 * &0 pow 2 = d2` THEN CONV_TAC REAL_RING]);;

let SBQ_NUMBER_FIELD = prove
 (`!d1 d2. rational d1 /\ rational d2 /\
           (!x. rational x ==> ~(x pow 2 = d1)) /\
           (!x. rational x ==> ~(x pow 2 = d2)) /\
           (!x. rational x ==> ~(x pow 2 = d1 * d2))
           ==> number_field(quadratic_ring rational_field (&0,d1)) /\
               number_field(quadratic_ring
                             (quadratic_ring rational_field (&0,d1))
                             ((&0,&0),(d2,&0)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`rational_field`; `d1:real`] NF_QUADRATIC_NUMBER_FIELD) THEN
  ASM_REWRITE_TAC[NUMBER_FIELD_RATIONAL_FIELD_COMPAT; IN_RATIONAL_FIELD;
                  RATIONAL_FIELD_CLAUSES; RATIONAL_FIELD_OPS] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`d1:real`; `d2:real`] SBQ_NONSQUARE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`quadratic_ring rational_field (&0,d1)`; `(d2:real,&0)`]
    NF_QUADRATIC_NUMBER_FIELD) THEN
  ASM_SIMP_TAC[SBQ_QR_CLAUSES; RATIONAL_NUM]);;

let SBQ_RANK = prove
 (`!d1 d2. rational d1 /\ rational d2 /\
           (!x. rational x ==> ~(x pow 2 = d1)) /\
           (!x. rational x ==> ~(x pow 2 = d2)) /\
           (!x. rational x ==> ~(x pow 2 = d1 * d2)) /\
           d1 pow 2 = &4 /\ d2 pow 2 = &25
           ==> group_rank(ec_group(quadratic_ring
                                    (quadratic_ring rational_field (&0,d1))
                                    ((&0,&0),(d2,&0)),
                                   ((&0,&0),(&0,&0)),((&0,&0),(&0,&0)),
                                   ((&0,&0),(&0,&0)),((--(&25),&0),(&0,&0)),
                                   ((&0,&0),(&0,&0)))) = 1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`d1:real`; `d2:real`] SBQ_NUMBER_FIELD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(SPECL [`d1:real`; `d2:real`] SBQ_NONSQUARE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`quadratic_ring rational_field (&0,d1)`; `(d2:real,&0)`;
                 `(--(&25):real,&0)`] SBQ_TWIST_RANK_SHORT) THEN
  ASM_SIMP_TAC[SBQ_QR_CLAUSES; RATIONAL_NUM; RATIONAL_CLOSED; PAIR_EQ;
               REAL_MUL_LZERO; REAL_MUL_RZERO; REAL_ADD_LID; REAL_ADD_RID;
               REAL_POW_ZERO; ARITH_EQ] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPECL [`d1:real`; `--(&25)`] SBQ_RANK_Q) THEN
  MP_TAC(SPECL [`d1:real`; `--(&10000)`] SBQ_RANK_Q) THEN
  ASM_REWRITE_TAC[RATIONAL_NUM; RATIONAL_NEG_EQ] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN
  REPEAT(DISCH_THEN SUBST1_TAC) THEN
  MP_TAC(SPECL [`--(&1600)`; `--(&100)`; `&2`] SBQ_RANK_SCALE) THEN
  MP_TAC(SPECL [`--(&10000)`; `--(&1)`; `&10`] SBQ_RANK_SCALE) THEN
  MP_TAC(SPECL [`--(&640000)`; `--(&4)`; `&20`] SBQ_RANK_SCALE) THEN
  REWRITE_TAC[RATIONAL_NUM; RATIONAL_NEG_EQ] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN
  REPEAT(DISCH_THEN SUBST1_TAC) THEN
  REWRITE_TAC[EC_RANK_CONGRUENT_5; EC_RANK_CONGRUENT_10;
              EC_RANK_0_EXAMPLES] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let SBQ_INTEGERS_DIOPHANTINE = prove
 (`!d1 d2. rational d1 /\ rational d2 /\
           (!x. rational x ==> ~(x pow 2 = d1)) /\
           (!x. rational x ==> ~(x pow 2 = d2)) /\
           (!x. rational x ==> ~(x pow 2 = d1 * d2)) /\
           d1 pow 2 = &4 /\ d2 pow 2 = &25
           ==> diophantine
                (ring_of_integers
                  (quadratic_ring (quadratic_ring rational_field (&0,d1))
                                  ((&0,&0),(d2,&0))))
                {x:1->(real#real)#(real#real) |
                   ?n. x one = ((real_of_int n,&0),(&0,&0))}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`d1:real`; `d2:real`] SBQ_NUMBER_FIELD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(SPECL [`d1:real`; `d2:real`] SBQ_RANK) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN
   `ring_0(quadratic_ring (quadratic_ring rational_field (&0,d1))
                          ((&0,&0),(d2,&0))) = ((&0,&0),(&0,&0)) /\
    !n. ring_of_int(quadratic_ring (quadratic_ring rational_field (&0,d1))
                                   ((&0,&0),(d2,&0))) n =
        ((real_of_int n,&0),(&0,&0))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[QUADRATIC_RING_CLAUSES; SQZ_RING_OF_INT_QUADRATIC_RING;
                 SBQ_QR_CLAUSES; RATIONAL_NUM];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`quadratic_ring (quadratic_ring rational_field (&0,d1))
                    ((&0,&0),(d2,&0))`;
    `&0:int`; `--(&25):int`; `&0:int`] SHLAPENTOKH_INTEGERS_DIOPHANTINE) THEN
  ASM_REWRITE_TAC[int_neg_th; int_of_num_th; EC_RANK_CONGRUENT_5;
                  EC_DISC_ISOG2_FORM] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN CONV_TAC NUM_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* The four fields.                                                          *)
(* ------------------------------------------------------------------------- *)

let SBQ_PAIR_FACTS = prove
 (`!d1 d2. (d1,d2) IN {(&2,&5), (--(&2),&5), (&2,--(&5)), (--(&2),--(&5))}
           ==> (!x. rational x ==> ~(x pow 2 = real_of_int d1)) /\
               (!x. rational x ==> ~(x pow 2 = real_of_int d2)) /\
               (!x. rational x
                    ==> ~(x pow 2 = real_of_int d1 * real_of_int d2)) /\
               real_of_int d1 pow 2 = &4 /\ real_of_int d2 pow 2 = &25`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[GSYM int_mul_th] THEN
  REPEAT CONJ_TAC THEN TRY(MATCH_MP_TAC QUADRATIC_RATIONAL_NONSQUARE) THEN
  POP_ASSUM MP_TAC THEN
  REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY; PAIR_EQ] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[int_neg_th; int_of_num_th] THEN
  CONV_TAC INT_REDUCE_CONV THEN
  REWRITE_TAC[NUM_OF_INT_OF_NUM; SQUAREFREE_EXAMPLES] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV);;

let BIQUADRATIC_NUMBER_FIELD = prove
 (`!d1 d2. (d1,d2) IN {(&2,&5), (--(&2),&5), (&2,--(&5)), (--(&2),--(&5))}
          ==> number_field
               (quadratic_ring (quadratic_ring rational_field
                                  (&0,real_of_int d1))
                               ((&0,&0),(real_of_int d2,&0)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP SBQ_PAIR_FACTS) THEN
  MP_TAC(SPECL [`real_of_int d1`; `real_of_int d2`] SBQ_NUMBER_FIELD) THEN
  ASM_SIMP_TAC[RATIONAL_REAL_OF_INT]);;

let BIQUADRATIC_INTEGERS_DIOPHANTINE = prove
 (`!d1 d2. (d1,d2) IN {(&2,&5), (--(&2),&5), (&2,--(&5)), (--(&2),--(&5))}
          ==> diophantine
               (ring_of_integers
                 (quadratic_ring (quadratic_ring rational_field
                                    (&0,real_of_int d1))
                                 ((&0,&0),(real_of_int d2,&0))))
               {x:1->(real#real)#(real#real) |
                  ?n. x one = ((real_of_int n,&0),(&0,&0))}`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP SBQ_PAIR_FACTS) THEN
  MATCH_MP_TAC SBQ_INTEGERS_DIOPHANTINE THEN
  ASM_REWRITE_TAC[RATIONAL_REAL_OF_INT]);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_h10examples_iface;;
type_invention_error := ellport_h10examples_tie;;
