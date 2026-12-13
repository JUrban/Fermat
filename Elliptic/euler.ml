(* ========================================================================= *)
(* Euler's theorem (1738) that 8 and 9 are the only consecutive positive     *)
(* cube and square: the rational points of y^2 = x^3 + 1 are O, (-1,0),      *)
(* (0,+-1) and (2,+-3). Moving (-1,0) to the origin gives                    *)
(* y^2 = x^3 - 3x^2 + 3x, whose 2-isogenous curve is y^2 = x^3 + 6x^2 - 3x.  *)
(* The point-based 2-isogeny criterion EC_ISOG2_FINITE_POINTS shows that     *)
(* E(Q) is finite (positivity on one side, a mod 3 descent on the other).    *)
(* Reduction mod 5 then shows that the six known points are all of it.       *)
(* ========================================================================= *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/flt3.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_euler_iface = !the_interface;;
let ellport_euler_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The rank: y^2 = x^3 - 3x^2 + 3x has finite Mordell-Weil group.            *)
(* ------------------------------------------------------------------------- *)

let EULER_INT_NO_SOLUTIONS = prove
 (`!m e k:int.
        coprime(m,e)
        ==> ~(k pow 2 = --(m pow 4) + &6 * m pow 2 * e pow 2 + &3 * e pow 4) /\
            ~(k pow 2 = &3 * m pow 4 + &6 * m pow 2 * e pow 2 - e pow 4)`,
  let lemma = prove
   (`!m e k:int.
        coprime(m,e) /\
        k pow 2 = --(m pow 4) + &6 * m pow 2 * e pow 2 + &3 * e pow 4
        ==> F`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_CASES_TAC `&3 divides (m:int)` THENL
     [ALL_TAC;
      FIRST_ASSUM(MP_TAC o MATCH_MP CONG3_INT_FOURTH) THEN
      REWRITE_TAC[int_congruent] THEN DISCH_THEN(X_CHOOSE_TAC `d:int`) THEN
      MP_TAC(SPEC `k:int` CONG3_INT_SQUARE_NE_2) THEN
      REWRITE_TAC[int_congruent] THEN
      EXISTS_TAC `--d + &2 * (m:int) pow 2 * e pow 2 + e pow 4 - &1` THEN
      ASM_INT_ARITH_TAC] THEN
    SUBGOAL_THEN `~(&3 divides (e:int))` ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `&3:int` o
        GEN_REWRITE_RULE I [INT_COPRIME]) THEN
      ASM_REWRITE_TAC[] THEN REWRITE_TAC[GSYM INT_REM_EQ_0] THEN
      CONV_TAC INT_REDUCE_CONV;
      UNDISCH_TAC `&3 divides (m:int)` THEN REWRITE_TAC[int_divides] THEN
      DISCH_THEN(X_CHOOSE_THEN `b:int` SUBST_ALL_TAC)] THEN
    SUBGOAL_THEN `&3 divides (k:int)` MP_TAC THENL
     [ONCE_REWRITE_TAC[GSYM CONG3_INT_DIVIDES_SQUARE] THEN
      ASM_REWRITE_TAC[int_divides] THEN
      EXISTS_TAC `--(&27) * (b:int) pow 4 + &18 * b pow 2 * e pow 2 +
                  e pow 4` THEN
      CONV_TAC INT_RING;
      REWRITE_TAC[int_divides] THEN
      DISCH_THEN(X_CHOOSE_THEN `a:int` SUBST_ALL_TAC)] THEN
    UNDISCH_TAC `~(&3 divides (e:int))` THEN REWRITE_TAC[] THEN
    ONCE_REWRITE_TAC[GSYM CONG3_INT_DIVIDES_SQUARE] THEN
    ONCE_REWRITE_TAC[GSYM CONG3_INT_DIVIDES_SQUARE] THEN
    REWRITE_TAC[INT_POW_POW] THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[int_divides] THEN
    EXISTS_TAC `(a:int) pow 2 + &9 * b pow 4 - &6 * b pow 2 * e pow 2` THEN
    POP_ASSUM MP_TAC THEN CONV_TAC INT_RING) in
  REPEAT GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THEN DISCH_TAC THENL
   [ASM_MESON_TAC[lemma];
    MP_TAC(SPECL [`e:int`; `m:int`; `k:int`] lemma) THEN
    ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [ASM_MESON_TAC[INT_COPRIME_SYM]; CONV_TAC INT_RING]]);;

let EULER_BAR_DESCENT = prove
 (`!x y u d. rational y /\ rational u /\ ~(x = &0) /\
             y pow 2 = x pow 3 + &6 * x pow 2 - &3 * x /\
             (d = --(&1) \/ d = &3)
             ==> ~(x = d * u pow 2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  (SUBGOAL_THEN `~(d = &0) /\ rational d` STRIP_ASSUME_TAC THENL
    [ASM_REWRITE_TAC[RATIONAL_NUM; RATIONAL_NEG_EQ] THEN REAL_ARITH_TAC;
     ALL_TAC] THEN
   DISCH_THEN SUBST_ALL_TAC THEN
   MP_TAC(MATCH_MP RATIONAL_COPRIME_FRAC (ASSUME `rational u`)) THEN
   REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
   MAP_EVERY X_GEN_TAC [`m:int`; `n:int`] THEN STRIP_TAC THEN
   FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
     is_eq(concl th) && lhs(concl th) = `u:real`)) THEN
   SUBGOAL_THEN `~(real_of_int m = &0) /\ ~(real_of_int n = &0)`
   STRIP_ASSUME_TAC THENL
    [CONJ_TAC THENL
      [DISCH_TAC THEN
       FIRST_X_ASSUM(MP_TAC o check (fun th -> is_neg(concl th) &&
         can (find_term ((=) `real_of_int m`)) (concl th))) THEN
       ASM_REWRITE_TAC[real_div; REAL_MUL_LZERO; REAL_POW_ZERO; ARITH_EQ;
                       REAL_MUL_RZERO];
       ASM_REWRITE_TAC[GSYM int_of_num_th; GSYM int_eq]];
     ALL_TAC] THEN
   ABBREV_TAC `k = y * real_of_int n pow 3 / (d * real_of_int m)` THEN
   SUBGOAL_THEN
    `k pow 2 = d * real_of_int m pow 4 +
               &6 * real_of_int m pow 2 * real_of_int n pow 2 -
               (&3 / d) * real_of_int n pow 4`
   ASSUME_TAC THENL
    [EXPAND_TAC "k" THEN
     FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
       lhs(concl th) = `(y:real) pow 2`)) THEN
     MAP_EVERY UNDISCH_TAC
      [`~(d = &0)`; `~(real_of_int m = &0)`; `~(real_of_int n = &0)`] THEN
     CONV_TAC REAL_FIELD;
     ALL_TAC] THEN
   SUBGOAL_THEN `rational k` ASSUME_TAC THENL
    [EXPAND_TAC "k" THEN
     REPEAT(CONJ_TAC ORELSE MATCH_MP_TAC RATIONAL_MUL ORELSE
            MATCH_MP_TAC RATIONAL_DIV ORELSE MATCH_MP_TAC RATIONAL_POW) THEN
     ASM_REWRITE_TAC[RATIONAL_REAL_OF_INT];
     ALL_TAC] THEN
   FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
     is_eq(concl th) && lhs(concl th) = `d:real`)) THEN
   RULE_ASSUM_TAC(CONV_RULE(ONCE_DEPTH_CONV REAL_RAT_DIV_CONV)) THEN
   SUBGOAL_THEN `integer k` MP_TAC THENL
    [MATCH_MP_TAC RATIONAL_SQUARE_INTEGER THEN ASM_REWRITE_TAC[] THEN
     REPEAT(MATCH_MP_TAC INTEGER_ADD ORELSE MATCH_MP_TAC INTEGER_SUB ORELSE
            MATCH_MP_TAC INTEGER_MUL ORELSE MATCH_MP_TAC INTEGER_POW ORELSE
            GEN_REWRITE_TAC I [INTEGER_NEG] ORELSE CONJ_TAC) THEN
     REWRITE_TAC[INTEGER_REAL_OF_INT; INTEGER_CLOSED];
     DISCH_THEN(MP_TAC o MATCH_MP REAL_OF_INT_OF_REAL)] THEN
   DISCH_TAC THEN
   MP_TAC(SPECL [`m:int`; `n:int`; `int_of_real k`]
     EULER_INT_NO_SOLUTIONS) THEN
   ASM_REWRITE_TAC[int_eq; int_pow_th; int_add_th; int_mul_th; int_sub_th;
                   int_neg_th; int_of_num_th] THEN
   ASM_REAL_ARITH_TAC));;

let EULER_INT_DIVIDES_3 = prove
 (`!d:int. (d divides &3 \/ d divides --(&3)) /\ ~(d = &0)
           ==> d = &1 \/ d = --(&1) \/ d = &3 \/ d = --(&3)`,
  REWRITE_TAC[INT_DIVIDES_RNEG; DISJ_ACI] THEN REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`d:int`; `3`] FLT4_INT_DIVISOR_ABS) THEN
  ASM_REWRITE_TAC[ARITH_EQ] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `n = 1 \/ n = 3` MP_TAC THENL
   [UNDISCH_TAC `n divides 3` THEN UNDISCH_TAC `n <= 3` THEN
    SPEC_TAC(`n:num`,`n:num`) THEN
    REWRITE_TAC[ARITH_RULE `(n:num) <= 3 <=> n < 4`] THEN
    CONV_TAC EXPAND_CASES_CONV THEN
    CONV_TAC(ONCE_DEPTH_CONV DIVIDES_CONV) THEN CONV_TAC NUM_REDUCE_CONV;
    STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_INT_ARITH_TAC]);;

let EULER_CURVE_CLAUSES = prove
 (`(!x y. ec_curve(rational_field,&0,--(&3),&0,&3,&0) (SOME(x,y)) <=>
          rational x /\ rational y /\
          y pow 2 = x pow 3 - &3 * x pow 2 + &3 * x) /\
   (!x y. ec_curve(rational_field,&0,&6,&0,--(&3),&0) (SOME(x,y)) <=>
          rational x /\ rational y /\
          y pow 2 = x pow 3 + &6 * x pow 2 - &3 * x)`,
  REWRITE_TAC[EC_CURVE_RATIONAL_SOME] THEN REPEAT STRIP_TAC THEN
  REPEAT(AP_TERM_TAC ORELSE AP_THM_TAC) THEN REAL_ARITH_TAC);;

let EULER_FINITE = prove
 (`FINITE(group_carrier(ec_group(rational_field,&0,--(&3),&0,&3,&0)))`,
  MP_TAC(SPECL [`--(&3):int`; `&3:int`;
                `{NONE, SOME(&0:real,&0:real)}`;
                `{NONE, SOME(&0:real,&0:real)}`] EC_ISOG2_FINITE_POINTS) THEN
  REWRITE_TAC[int_of_num_th; int_neg_th] THEN
  CONV_TAC(ONCE_DEPTH_CONV INT_REDUCE_CONV) THEN
  REWRITE_TAC[REAL_ARITH `--(&2 * --(&3)) = &6`;
              REAL_ARITH `(--(&3)) pow 2 - &4 * &3 = --(&3)`] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY; IN_INSERT; NOT_IN_EMPTY] THEN
  REPEAT CONJ_TAC THENL
   [GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[EULER_CURVE_CLAUSES; CONJUNCT1 ec_curve; CONJUNCT1 ec_add;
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
     [MAP_EVERY EXISTS_TAC [`SOME(&0:real,&0:real)`; `&3`] THEN
      REWRITE_TAC[RATIONAL_NUM; ec_isog2_alpha; RATIONAL_FIELD_CLAUSES] THEN
      CONV_TAC REAL_RAT_REDUCE_CONV;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`--(&3):int`; `&3:int`; `SOME(x:real,y:real)`]
      RATIONAL_ISOG2_ALPHA_CLASSES) THEN
    ASM_REWRITE_TAC[int_of_num_th; int_neg_th; ec_isog2_alpha;
                    RATIONAL_FIELD_CLAUSES] THEN
    CONV_TAC(ONCE_DEPTH_CONV INT_REDUCE_CONV) THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`d:int`; `w:real`] THEN STRIP_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[EULER_CURVE_CLAUSES]) THEN
    FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (is_conj o concl)) THEN
    SUBGOAL_THEN `&0 < x` ASSUME_TAC THENL
     [REWRITE_TAC[GSYM REAL_NOT_LE] THEN DISCH_TAC THEN
      MP_TAC(SPECL [`--x`; `x pow 2 - &3 * x + &3`] REAL_LT_MUL) THEN
      MP_TAC(SPEC `y:real` REAL_LE_POW_2) THEN
      MP_TAC(SPEC `x - &3 / &2` REAL_LE_POW_2) THEN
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
    MP_TAC(SPEC `d:int` EULER_INT_DIVIDES_3) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[int_of_num_th; int_neg_th]) THEN
    TRY(UNDISCH_TAC `&0:int < --(&1)` THEN INT_ARITH_TAC) THEN
    TRY(UNDISCH_TAC `&0:int < --(&3)` THEN INT_ARITH_TAC) THENL
     [MAP_EVERY EXISTS_TAC [`NONE:(real#real)option`; `w:real`];
      MAP_EVERY EXISTS_TAC [`SOME(&0:real,&0:real)`; `w:real`]] THEN
    ASM_REWRITE_TAC[ec_isog2_alpha; RATIONAL_FIELD_CLAUSES] THEN
    FIRST_X_ASSUM(MP_TAC o check ((=) `(w:real) pow 2` o rand o concl)) THEN
    REAL_ARITH_TAC;
    GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[CONJUNCT1 ec_curve; EULER_CURVE_CLAUSES; ec_isog2_dual;
                o_THM; ec_isog2; ec_cov_point; CONJUNCT1 ec_add;
                RATIONAL_NUM; RATIONAL_FIELD_CLAUSES] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV;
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
   [MAP_EVERY EXISTS_TAC [`SOME(&0:real,&0:real)`; `&3`] THEN
    REWRITE_TAC[RATIONAL_NUM; ec_isog2_alpha; RATIONAL_FIELD_CLAUSES] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`&6:int`; `--(&3):int`; `SOME(x:real,y:real)`]
    RATIONAL_ISOG2_ALPHA_CLASSES) THEN
  ASM_REWRITE_TAC[int_of_num_th; int_neg_th; ec_isog2_alpha;
                  RATIONAL_FIELD_CLAUSES] THEN
  CONV_TAC(ONCE_DEPTH_CONV INT_REDUCE_CONV) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`d:int`; `w:real`] THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[EULER_CURVE_CLAUSES]) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (is_conj o concl)) THEN
  MP_TAC(SPEC `d:int` EULER_INT_DIVIDES_3) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[int_of_num_th; int_neg_th]) THENL
   [MAP_EVERY EXISTS_TAC [`NONE:(real#real)option`; `w:real`];
    MP_TAC(SPECL [`x:real`; `y:real`; `w:real`; `--(&1)`] EULER_BAR_DESCENT);
    MP_TAC(SPECL [`x:real`; `y:real`; `w / &3`; `&3`] EULER_BAR_DESCENT);
    MAP_EVERY EXISTS_TAC [`SOME(&0:real,&0:real)`; `w:real`]] THEN
  ASM_SIMP_TAC[RATIONAL_CLOSED; ec_isog2_alpha; RATIONAL_FIELD_CLAUSES] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN
  TRY(MATCH_MP_TAC(TAUT `p ==> ~p ==> q`)) THEN
  FIRST_X_ASSUM(MP_TAC o check ((=) `(w:real) pow 2` o rand o concl)) THEN
  CONV_TAC REAL_FIELD);;

(* ------------------------------------------------------------------------- *)
(* The torsion, by reduction mod 5 (6 points).                               *)
(* ------------------------------------------------------------------------- *)

let EC_ADD_RATIONAL_A2A4 = prove
 (`!a2 a4 a6 x1 y1 x2 y2.
        rational a2 /\ rational a4 /\
        rational x1 /\ rational y1 /\ rational x2 /\ rational y2
        ==> ec_add(rational_field,&0,a2,&0,a4,a6)
              (SOME(x1,y1)) (SOME(x2,y2)) =
            if x1 = x2 /\ y1 + y2 = &0 then NONE
            else let l = if x1 = x2
                         then (&3 * x1 pow 2 + &2 * a2 * x1 + a4) / (&2 * y1)
                         else (y2 - y1) / (x2 - x1) in
                 SOME(l pow 2 - a2 - (x1 + x2),
                      --(l * (l pow 2 - a2 - (x1 + x2) - x1) + y1))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ec_add; RATIONAL_FIELD_CLAUSES] THEN
  REWRITE_TAC[REAL_MUL_LZERO; REAL_ADD_RID; REAL_ADD_LID] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[RATIONAL_FIELD_OPS; REAL_MUL_RZERO; REAL_ADD_RID;
              REAL_SUB_RZERO] THEN
  ASM_SIMP_TAC[RATIONAL_FIELD_OPS; RATIONAL_CLOSED] THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[option_INJ; PAIR_EQ] THEN
  CONV_TAC REAL_RING);;

let EULER_CURVE_MOD5 = prove
 (`ec_curve(integer_mod_ring 5,&0,&2,&0,&3,&0) =
   {NONE, SOME(&0,&0), SOME(&1,&1), SOME(&1,&4), SOME(&3,&2), SOME(&3,&3)}`,
  REWRITE_TAC[EXTENSION; FORALL_OPTION_THM; FORALL_PAIR_THM] THEN
  REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY; IN; ec_curve; option_DISTINCT;
              option_INJ; PAIR_EQ] THEN
  SIMP_TAC[INTEGER_MOD_RING_CLAUSES; INTEGER_MOD_RING_POW; ARITH;
           IN_ELIM_THM] THEN
  REWRITE_TAC[INT_ARITH
   `&0:int <= x /\ x < &5 <=>
    x = &0 \/ x = &1 \/ x = &2 \/ x = &3 \/ x = &4`] THEN
  MAP_EVERY X_GEN_TAC [`u:int`; `v:int`] THEN
  EQ_TAC THENL
   [STRIP_TAC THEN
    REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
    RULE_ASSUM_TAC(CONV_RULE INT_REDUCE_CONV) THEN
    TRY(FIRST_ASSUM CONTR_TAC) THEN CONV_TAC INT_REDUCE_CONV;
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC INT_REDUCE_CONV]);;

let EULER_TORSION = prove
 (`{P | ec_curve(rational_field,&0,--(&3),&0,&3,&0) P /\
        ?n. ~(n = 0) /\
            group_pow (ec_group(rational_field,&0,--(&3),&0,&3,&0)) P n =
            NONE} =
   {NONE, SOME(&0,&0), SOME(&1,&1), SOME(&1,--(&1)), SOME(&3,&3),
    SOME(&3,--(&3))}`,
  SUBGOAL_THEN `prime 5` ASSUME_TAC THENL
   [CONV_TAC PRIME_CONV; ALL_TAC] THEN
  SUBGOAL_THEN
   `rat_pint 5 (&0) /\ rat_pint 5 (--(&3)) /\ rat_pint 5 (&3) /\
    ~rat_pmult 5 1 (ec_disc(rational_field,&0,--(&3),&0,&3,&0))`
  STRIP_ASSUME_TAC THENL
   [SIMP_TAC[RAT_PINT_NUM; RAT_PINT_NEG; ARITH_EQ] THEN
    REWRITE_TAC[EC_DISC_ISOG2_FORM] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
    MP_TAC(SPECL [`5`; `--(&432):int`] RAT_PMULT_INT) THEN
    ASM_REWRITE_TAC[int_of_num_th; int_neg_th; INT_DIVIDES_RNEG] THEN
    REWRITE_TAC[GSYM num_divides] THEN
    CONV_TAC(ONCE_DEPTH_CONV DIVIDES_CONV) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC EC_TORSION_FROM_REDUCTION THEN EXISTS_TAC `5` THEN
  MP_TAC(SPECL [`5`; `--(&3)`; `&3`; `&0`] EC_REDUCE_CURVE_GOOD) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `rat_reduce 5 (&0) = &0 /\ rat_reduce 5 (--(&3)) = &2 /\
    rat_reduce 5 (&3) = &3`
  (fun th -> REWRITE_TAC[th]) THENL
   [ASM_SIMP_TAC[RAT_REDUCE_0] THEN
    SUBGOAL_THEN `--(&3) = real_of_int(--(&3)) /\ &3 = real_of_int(&3)`
    (CONJUNCTS_THEN SUBST1_TAC) THENL
     [REWRITE_TAC[int_neg_th; int_of_num_th]; ALL_TAC] THEN
    ASM_SIMP_TAC[RAT_REDUCE_INT] THEN CONV_TAC INT_REDUCE_CONV;
    ALL_TAC] THEN
  STRIP_TAC THEN
  ASM_SIMP_TAC[EC_GROUP_NONSINGULAR; ec_nonsingular; EULER_CURVE_MOD5] THEN
  SUBGOAL_THEN
   `CARD {NONE, SOME(&0:int,&0:int), SOME(&1,&1), SOME(&1,&4), SOME(&3,&2),
          SOME(&3,&3)} = 6 /\
    FINITE {NONE, SOME(&0:real,&0:real), SOME(&1,&1), SOME(&1,--(&1)),
            SOME(&3,&3), SOME(&3,--(&3))} /\
    CARD {NONE, SOME(&0:real,&0:real), SOME(&1,&1), SOME(&1,--(&1)),
          SOME(&3,&3), SOME(&3,--(&3))} = 6`
  (fun th -> REWRITE_TAC[th; LE_REFL]) THENL
   [SIMP_TAC[CARD_CLAUSES; FINITE_INSERT; FINITE_EMPTY] THEN
    REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY; option_DISTINCT; option_INJ;
                PAIR_EQ] THEN
    CONV_TAC INT_REDUCE_CONV THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
    CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; IN_INSERT; NOT_IN_EMPTY; IN_ELIM_THM] THEN
  MP_TAC(SPECL [`&0`; `--(&3)`; `&0`; `&3`; `&0`] EC_RATIONAL_GROUP) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[RATIONAL_NUM; RATIONAL_NEG_EQ; EC_DISC_ISOG2_FORM] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV;
    STRIP_TAC] THEN
  SUBGOAL_THEN
   `ec_add(rational_field,&0,--(&3),&0,&3,&0) (SOME(&0,&0)) (SOME(&0,&0)) =
    NONE /\
    ec_add(rational_field,&0,--(&3),&0,&3,&0) (SOME(&1,&1)) (SOME(&1,&1)) =
    SOME(&1,--(&1)) /\
    ec_add(rational_field,&0,--(&3),&0,&3,&0)
      (SOME(&1,--(&1))) (SOME(&1,--(&1))) = SOME(&1,&1) /\
    ec_add(rational_field,&0,--(&3),&0,&3,&0)
      (SOME(&1,&1)) (SOME(&1,--(&1))) = NONE /\
    ec_add(rational_field,&0,--(&3),&0,&3,&0)
      (SOME(&1,--(&1))) (SOME(&1,&1)) = NONE /\
    ec_add(rational_field,&0,--(&3),&0,&3,&0) (SOME(&3,&3)) (SOME(&3,&3)) =
    SOME(&1,&1) /\
    ec_add(rational_field,&0,--(&3),&0,&3,&0)
      (SOME(&3,--(&3))) (SOME(&3,--(&3))) = SOME(&1,--(&1))`
  STRIP_ASSUME_TAC THENL
   [SIMP_TAC[EC_ADD_RATIONAL_A2A4; RATIONAL_NUM; RATIONAL_NEG_EQ] THEN
    REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN REWRITE_TAC[] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_curve(rational_field,&0,--(&3),&0,&3,&0) NONE /\
    ec_curve(rational_field,&0,--(&3),&0,&3,&0) (SOME(&0,&0)) /\
    ec_curve(rational_field,&0,--(&3),&0,&3,&0) (SOME(&1,&1)) /\
    ec_curve(rational_field,&0,--(&3),&0,&3,&0) (SOME(&1,--(&1))) /\
    ec_curve(rational_field,&0,--(&3),&0,&3,&0) (SOME(&3,&3)) /\
    ec_curve(rational_field,&0,--(&3),&0,&3,&0) (SOME(&3,--(&3)))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[EULER_CURVE_CLAUSES; ec_curve; RATIONAL_NUM;
                RATIONAL_NEG_EQ] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV;
    ALL_TAC] THEN
  GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  EXISTS_TAC `6` THEN REWRITE_TAC[ARITH_EQ] THEN
  REWRITE_TAC[ARITH_RULE `6 = 2 * 3`] THEN
  ASM_SIMP_TAC[GROUP_POW_MUL; GROUP_POW_2; IN] THEN
  ASM_REWRITE_TAC[CONJUNCT1 ec_add] THEN
  ASM_SIMP_TAC[GROUP_POW_3; IN] THEN
  ASM_REWRITE_TAC[CONJUNCT1 ec_add; CONJUNCT1(CONJUNCT2 ec_add)]);;

(* ------------------------------------------------------------------------- *)
(* The rational points of y^2 = x^3 + 1, and Euler's theorem.                *)
(* ------------------------------------------------------------------------- *)

let EULER_TRANS_POINTS = prove
 (`ec_curve(rational_field,&0,--(&3),&0,&3,&0) =
   {NONE, SOME(&0,&0), SOME(&1,&1), SOME(&1,--(&1)), SOME(&3,&3),
    SOME(&3,--(&3))}`,
  REWRITE_TAC[GSYM EULER_TORSION] THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC EC_RATIONAL_FINITE_TORSION THEN
  REWRITE_TAC[EULER_FINITE; RATIONAL_NUM; RATIONAL_NEG_EQ;
              EC_DISC_ISOG2_FORM] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV);;

let EULER_POINTS = prove
 (`ec_curve(rational_field,&0,&0,&0,&0,&1) =
   {NONE, SOME(--(&1),&0), SOME(&0,&1), SOME(&0,--(&1)), SOME(&2,&3),
    SOME(&2,--(&3))}`,
  REWRITE_TAC[EXTENSION; FORALL_OPTION_THM; FORALL_PAIR_THM] THEN
  REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY; option_DISTINCT; option_INJ;
              PAIR_EQ] THEN
  REWRITE_TAC[IN; CONJUNCT1 ec_curve] THEN
  MAP_EVERY X_GEN_TAC [`x:real`; `y:real`] THEN
  MP_TAC(AP_THM EULER_TRANS_POINTS `SOME(x + &1,y:real)`) THEN
  REWRITE_TAC[REWRITE_RULE[IN] (SPEC_ALL IN_INSERT);
              REWRITE_RULE[IN] NOT_IN_EMPTY] THEN
  REWRITE_TAC[option_DISTINCT; option_INJ; PAIR_EQ; EULER_CURVE_CLAUSES;
              EC_CURVE_J0] THEN
  SUBGOAL_THEN `rational(x + &1) <=> rational x` SUBST1_TAC THENL
   [EQ_TAC THEN DISCH_TAC THENL
     [SUBGOAL_THEN `x = (x + &1) - &1` SUBST1_TAC THENL
       [REAL_ARITH_TAC; RATIONAL_TAC];
      RATIONAL_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_ARITH
   `(x + &1) pow 3 - &3 * (x + &1) pow 2 + &3 * (x + &1) = x pow 3 + &1`] THEN
  REWRITE_TAC[REAL_ARITH `x + &1 = &0 <=> x = --(&1)`;
              REAL_ARITH `x + &1 = &1 <=> x = &0`;
              REAL_ARITH `x + &1 = &3 <=> x = &2`] THEN
  DISCH_THEN SUBST1_TAC THEN REAL_ARITH_TAC);;

let EULER_CUBE_PLUS_ONE = prove
 (`!x y:int.
        y pow 2 = x pow 3 + &1
        ==> x = --(&1) /\ y = &0 \/ x = &0 /\ (y = &1 \/ y = --(&1)) \/
            x = &2 /\ (y = &3 \/ y = --(&3))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(AP_THM EULER_POINTS `SOME(real_of_int x,real_of_int y)`) THEN
  REWRITE_TAC[REWRITE_RULE[IN] (SPEC_ALL IN_INSERT);
              REWRITE_RULE[IN] NOT_IN_EMPTY] THEN
  REWRITE_TAC[EC_CURVE_J0; option_DISTINCT; option_INJ; PAIR_EQ;
              RATIONAL_REAL_OF_INT] THEN
  SUBGOAL_THEN `real_of_int y pow 2 = real_of_int x pow 3 + &1`
  (fun th -> REWRITE_TAC[th]) THENL
   [ASM_REWRITE_TAC[GSYM int_pow_th; GSYM int_add_th; GSYM int_of_num_th;
                    GSYM int_eq];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM int_of_num_th; GSYM int_neg_th; GSYM int_eq] THEN
  SMT_TAC[]);;

let EULER_CUBE_SQUARE = prove
 (`!x y. 0 < x /\ x EXP 3 + 1 = y EXP 2 ==> x = 2 /\ y = 3`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`&x:int`; `&y:int`] EULER_CUBE_PLUS_ONE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[INT_OF_NUM_POW; INT_OF_NUM_ADD; INT_OF_NUM_EQ];
    ALL_TAC] THEN
  REWRITE_TAC[INT_OF_NUM_EQ; INT_ARITH `~(&n:int = --(&1))`;
              INT_ARITH `~(&n:int = --(&3))`] THEN
  UNDISCH_TAC `0 < x` THEN ARITH_TAC);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_euler_iface;;
type_invention_error := ellport_euler_tie;;
