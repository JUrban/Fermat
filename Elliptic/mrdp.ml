(* ========================================================================= *)
(* The theorem of Matiyasevich, Robinson, Davis and Putnam (MRDP) and        *)
(* Hilbert's tenth problem over rings of integers.                           *)
(*                                                                           *)
(* Terms nterm are polynomials with natural coefficients in variables        *)
(* Nvar i, formulas nform are built from equations of terms by               *)
(* conjunction, disjunction, existential and bounded universal               *)
(* quantification, and a set of assignments num -> num is ndiophantine if    *)
(* it is the projection of the solution set of an equation of terms. MRDP:   *)
(* the set defined by every formula is ndiophantine. On the way:             *)
(* exponentiation is diophantine (through the Pell equation, a port of       *)
(* HOL Light's Examples/pell.ml), so are division with remainder,            *)
(* binomial coefficients, factorials and products of arithmetic              *)
(* progressions, and diophantine sets are closed under bounded universal     *)
(* quantification (Davis, Putnam, Robinson).                                 *)
(*                                                                           *)
(* With Lagrange's four-square theorem (a port of 100/four_squares.ml): if   *)
(* Z is diophantine over the ring of integers O_k of a number field k, so    *)
(* is every set of natural numbers defined by a formula                      *)
(* (MRDP_RING_OF_INTEGERS), in particular over the twelve fields of          *)
(* h10examples.ml (MRDP_QUADRATIC_EXAMPLES, MRDP_BIQUADRATIC_EXAMPLES).      *)
(* ========================================================================= *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Library/prime.ml";;
needs "Library/floor.ml";;
needs "Elliptic/h10examples.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_mrdp_iface = !the_interface;;
let ellport_mrdp_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Terms, formulas and diophantine sets of assignments; the Pell             *)
(* sequences of Examples/pell.ml (there called X and Y).                     *)
(* ------------------------------------------------------------------------- *)

(* Terms: polynomials with natural coefficients in the variables Nvar i.     *)

let nterm_INDUCT,nterm_RECURSION = define_type
 "nterm = Nvar num | Nconst num | Nadd nterm nterm | Nmul nterm nterm";;

let nval = define
 `(nval (v:num->num) (Nvar i) = v i) /\
  (nval v (Nconst n) = n) /\
  (nval v (Nadd s t) = nval v s + nval v t) /\
  (nval v (Nmul s t) = nval v s * nval v t)`;;

(* Formulas: equations of terms, conjunction, disjunction, existential      *)
(* quantification and bounded universal quantification                      *)
(* (Nall x t p: for all x < t, p; the bound t is evaluated outside).         *)

let nform_INDUCT,nform_RECURSION = define_type
 "nform = Neq nterm nterm | Nand nform nform | Nor nform nform
        | Nex num nform | Nall num nterm nform";;

let nholds = define
 `(nholds (v:num->num) (Neq s t) <=> nval v s = nval v t) /\
  (nholds v (Nand p q) <=> nholds v p /\ nholds v q) /\
  (nholds v (Nor p q) <=> nholds v p \/ nholds v q) /\
  (nholds v (Nex x p) <=> ?n. nholds (\i. if i = x then n else v i) p) /\
  (nholds v (Nall x t p) <=>
        !n. n < nval v t ==> nholds (\i. if i = x then n else v i) p)`;;

(* A set of assignments is diophantine if it is the set of v for which some *)
(* equation p = q of terms has a solution, the even variables being v and   *)
(* the odd ones the unknowns.                                               *)

let ndiophantine = new_definition
 `ndiophantine (s:(num->num)->bool) <=>
        ?p q. !v. v IN s <=>
                  ?w. nval (\i. if EVEN i then v(i DIV 2) else w(i DIV 2)) p =
                      nval (\i. if EVEN i then v(i DIV 2) else w(i DIV 2)) q`;;

(* The Pell sequences of Examples/pell.ml: x_n + y_n sqrt(a^2 - 1) =         *)
(* (a + sqrt(a^2 - 1))^n.                                                   *)

let XPELL_DEF =
  let th = prove
   (`!a. ?X. !n. X n = if n = 0 then 1
                       else if n = 1 then a
                       else 2 * a * X(n-1) - X(n-2)`,
    GEN_TAC THEN MATCH_MP_TAC(MATCH_MP WF_REC WF_num) THEN
    REPEAT STRIP_TAC THEN
    REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
    BINOP_TAC THEN
    ASM_SIMP_TAC[ARITH_RULE `n - m < n <=> ~(m = 0) /\ ~(n = 0)`; ARITH_EQ]) in
  new_specification ["xpell"] (REWRITE_RULE[SKOLEM_THM] th);;

let YPELL_DEF =
  let th = prove
   (`!a. ?Y. !n. Y n = if n = 0 then 0
                       else if n = 1 then 1
                       else 2 * a * Y(n-1) - Y(n-2)`,
    GEN_TAC THEN MATCH_MP_TAC(MATCH_MP WF_REC WF_num) THEN
    REPEAT STRIP_TAC THEN
    REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
    BINOP_TAC THEN
    ASM_SIMP_TAC[ARITH_RULE `n - m < n <=> ~(m = 0) /\ ~(n = 0)`; ARITH_EQ]) in
  new_specification ["ypell"] (REWRITE_RULE[SKOLEM_THM] th);;

(* ------------------------------------------------------------------------- *)
(* The Pell equation and exponentiation: a port of HOL Light's               *)
(* Examples/pell.ml by John Harrison. The theorems carry the prefix          *)
(* SPL_, sqrt is Multivariate's and REAL_ARCH_POW_MINIMAL is proved          *)
(* without ln (Library/analysis.ml and Library/transc.ml clash with          *)
(* Multivariate). DIOPH_Y and DIOPH_EXP_LEMMA of the original are            *)
(* PELL_DIOPH_Y and PELL_DIOPH_EXP here.                                     *)
(* ------------------------------------------------------------------------- *)

prioritize_real();;

let SPL_PELL_INDUCTION = prove
 (`P 0 /\ P 1 /\ (!n. P n /\ P (n + 1) ==> P(n + 2)) ==> !n. P n`,
  STRIP_TAC THEN
  SUBGOAL_THEN `!n. P n /\ P(n + 1)` (fun th -> REWRITE_TAC[th]) THEN
  INDUCT_TAC THEN ASM_REWRITE_TAC[ADD_CLAUSES] THEN
  ASM_SIMP_TAC[ADD1; ARITH_RULE `SUC(n + 1) = n + 2`]);;

(* ------------------------------------------------------------------------- *)
(* Useful number-theoretic basics                                            *)
(* ------------------------------------------------------------------------- *)

let SPL_ROOT_NONPOWER = prove
 (`!p q d n. ~(q = 0) /\ (p EXP n = d * q EXP n) ==> ?a. d = a EXP n`,
  REPEAT GEN_TAC THEN
  ASM_CASES_TAC `n = 0` THEN ASM_SIMP_TAC[EXP; MULT_CLAUSES] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`n:num`; `q:num`; `p:num`] DIVIDES_EXP2_REV) THEN
  ASM_REWRITE_TAC[divides; LEFT_IMP_EXISTS_THM] THEN
  DISCH_THEN(MP_TAC o SPEC `d:num`) THEN
  REWRITE_TAC[EQT_INTRO(SPEC_ALL MULT_SYM)] THEN
  ONCE_REWRITE_TAC[MULT_SYM] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:num` SUBST_ALL_TAC) THEN
  EXISTS_TAC `a:num` THEN
  UNDISCH_TAC `(a * q) EXP n = d * q EXP n` THEN
  ASM_SIMP_TAC[MULT_EXP; EQ_MULT_RCANCEL; EXP_EQ_0]);;

let SPL_INTEGER_SUB_LEMMA = prove
 (`!x y. ?n. (&x - &y) pow 2 = &n pow 2`,
  REPEAT STRIP_TAC THEN
  DISJ_CASES_THEN MP_TAC (SPECL [`&x`; `&y`] REAL_LE_TOTAL) THEN
  REWRITE_TAC[REAL_OF_NUM_LE] THEN DISCH_TAC THENL
   [EXISTS_TAC `y - x:num`; EXISTS_TAC `x - y:num`] THEN
  ASM_SIMP_TAC[GSYM REAL_OF_NUM_SUB] THEN
  REWRITE_TAC[REAL_POW_2] THEN REAL_ARITH_TAC);;

let SPL_SQRT_LINEAR_EQ = prove
 (`!a u v x y.
       2 <= a
       ==> ((&u + &v * sqrt(&a pow 2 - &1) = &x + &y * sqrt(&a pow 2 - &1)) <=>
            (u = x) /\ (v = y))`,
  REPEAT STRIP_TAC THEN EQ_TAC THEN SIMP_TAC[] THEN
  REWRITE_TAC[REAL_ARITH `(a + b = c + d) <=> (a - c = d - b)`] THEN
  REWRITE_TAC[GSYM REAL_SUB_RDISTRIB] THEN
  DISCH_THEN(MP_TAC o C AP_THM `2` o AP_TERM `(pow)`) THEN
  REWRITE_TAC[REAL_POW_MUL] THEN
  ASM_SIMP_TAC[SQRT_POW_2; REAL_SUB_LE; REAL_POW_LE_1; REAL_OF_NUM_LE;
               ARITH_RULE `2 <= a ==> 1 <= a`] THEN
  X_CHOOSE_TAC `p:num` (SPECL [`u:num`; `x:num`] SPL_INTEGER_SUB_LEMMA) THEN
  X_CHOOSE_TAC `q:num` (SPECL [`y:num`; `v:num`] SPL_INTEGER_SUB_LEMMA) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `&a pow 2 - &1 = &(a EXP 2 - 1)` SUBST1_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_POW] THEN MATCH_MP_TAC REAL_OF_NUM_SUB THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_LE; GSYM REAL_OF_NUM_POW] THEN
    ASM_SIMP_TAC[REAL_POW_LE_1; REAL_OF_NUM_LE;
                 ARITH_RULE `2 <= a ==> 1 <= a`]; ALL_TAC] THEN
  REWRITE_TAC[REAL_OF_NUM_POW; REAL_OF_NUM_MUL; REAL_OF_NUM_EQ] THEN
  DISCH_TAC THEN
  MP_TAC(SPECL [`p:num`; `q:num`; `a EXP 2 - 1`; `2`] SPL_ROOT_NONPOWER) THEN
  ASM_REWRITE_TAC[EQT_INTRO(SPEC_ALL MULT_SYM)] THEN
  MATCH_MP_TAC(TAUT `~b /\ (a ==> c) ==> ((~a ==> b) ==> c)`) THEN
  CONJ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `b:num` MP_TAC) THEN
    DISCH_THEN(MP_TAC o MATCH_MP
     (ARITH_RULE `(a - 1 = b) ==> 1 < a ==> (a - b = 1)`)) THEN
    SUBST1_TAC(SYM(SPEC `a:num` (CONJUNCT1 EXP))) THEN
    ASM_REWRITE_TAC[LT_EXP; ARITH_LE; ARITH_LT] THEN
    REWRITE_TAC[EXP] THEN
    DISCH_THEN(MP_TAC o MATCH_MP (ARITH_RULE
      `(a - b = 1) ==> (a = b + 1)`)) THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_EQ; GSYM REAL_OF_NUM_ADD; GSYM
                REAL_OF_NUM_POW] THEN
    REWRITE_TAC[REAL_POW_2] THEN
    DISCH_THEN(MP_TAC o MATCH_MP
     (REAL_ARITH `(a * a = b * b + &1) ==> ((a + b) * (a - b) = &1)`)) THEN
    DISCH_THEN(MP_TAC o C AP_THM `2` o AP_TERM `(pow)`) THEN
    REWRITE_TAC[REAL_POW_MUL] THEN
    X_CHOOSE_TAC `c:num` (SPECL [`a:num`; `b:num`] SPL_INTEGER_SUB_LEMMA) THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GSYM REAL_POW_MUL] THEN
    REWRITE_TAC[REAL_OF_NUM_POW; REAL_OF_NUM_MUL; REAL_OF_NUM_ADD] THEN
    REWRITE_TAC[REAL_OF_NUM_EQ; EXP_ONE; EXP_EQ_1; MULT_EQ_1; ARITH_EQ] THEN
    UNDISCH_TAC `2 <= a` THEN ARITH_TAC;
    DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `p EXP 2 = 0 EXP 2 * (a EXP 2 - 1)` THEN
    REWRITE_TAC[ARITH; MULT_CLAUSES; EXP_EQ_0] THEN
    DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `(&u - &x) pow 2 = &0 pow 2` THEN
    UNDISCH_TAC `(&y - &v) pow 2 = &0 pow 2` THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN
    REWRITE_TAC[REAL_POW_EQ_0; ARITH_EQ; REAL_SUB_0] THEN
    SIMP_TAC[REAL_OF_NUM_EQ]]);;

(* ------------------------------------------------------------------------- *)
(* Recurrence defining the solutions.                                        *)
(* ------------------------------------------------------------------------- *)

let SPL_X_CLAUSES = prove
 (`(!a. xpell a 0 = 1) /\
   (!a. xpell a 1 = a) /\
   (!a n. xpell a (n + 2) = 2 * a * xpell a (n + 1) - xpell a (n))`,
  REPEAT STRIP_TAC THEN GEN_REWRITE_TAC LAND_CONV [XPELL_DEF] THEN
  REWRITE_TAC[ARITH_EQ; ADD_EQ_0; ARITH_RULE `~(n + 2 = 1)`] THEN
  REWRITE_TAC[ARITH_RULE `((n + 2) - 2 = n) /\ ((n + 2) - 1 = n + 1)`]);;

let SPL_Y_CLAUSES = prove
 (`(!a. ypell a 0 = 0) /\
   (!a. ypell a 1 = 1) /\
   (!a n. ypell a (n + 2) = 2 * a * ypell a (n + 1) - ypell a (n))`,
  REPEAT STRIP_TAC THEN GEN_REWRITE_TAC LAND_CONV [YPELL_DEF] THEN
  REWRITE_TAC[ARITH_EQ; ADD_EQ_0; ARITH_RULE `~(n + 2 = 1)`] THEN
  REWRITE_TAC[ARITH_RULE `((n + 2) - 2 = n) /\ ((n + 2) - 1 = n + 1)`]);;

(* ------------------------------------------------------------------------- *)
(* An obvious but tiresome lemma: the Xs and Ys increase.                    *)
(* ------------------------------------------------------------------------- *)

let SPL_X_INCREASES = prove
 (`!a n. ~(a = 0) ==> xpell a n <= xpell a (n + 1)`,
  GEN_TAC THEN REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN DISCH_TAC THEN
  MATCH_MP_TAC num_WF THEN REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `n = 0` THEN
  ASM_REWRITE_TAC[SPL_X_CLAUSES; ADD_CLAUSES;
    ARITH_RULE `1 <= a <=> ~(a = 0)`] THEN
  GEN_REWRITE_TAC RAND_CONV [XPELL_DEF] THEN
  ASM_REWRITE_TAC[ADD_EQ_0; ARITH_EQ;
    ARITH_RULE `(n + 1 = 1) <=> (n = 0)`] THEN
  REWRITE_TAC[ADD_SUB] THEN
  MATCH_MP_TAC(ARITH_RULE `a + b <= c ==> a <= c - b:num`) THEN
  MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `2 * xpell a n` THEN CONJ_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[LE_MULT_LCANCEL; ARITH_EQ] THEN
    UNDISCH_TAC `~(a = 0)` THEN SPEC_TAC(`a:num`,`a:num`) THEN
    INDUCT_TAC THEN REWRITE_TAC[ADD_CLAUSES; MULT_CLAUSES] THEN
    REWRITE_TAC[ARITH_RULE `a <= b + a:num`]] THEN
  MATCH_MP_TAC(ARITH_RULE `b <= a ==> a + b <= 2 * a`) THEN
  SUBGOAL_THEN `n = (n - 1) + 1` SUBST1_TAC THENL
   [UNDISCH_TAC `~(n = 0)` THEN ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[ARITH_RULE `((n + 1) + 1) - 2 = n`] THEN
  FIRST_ASSUM MATCH_MP_TAC THEN
  UNDISCH_TAC `~(n = 0)` THEN ARITH_TAC);;

let SPL_Y_INCREASES = prove
 (`!a n. ~(a = 0) ==> ypell a n <= ypell a (n + 1)`,
  GEN_TAC THEN REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN DISCH_TAC THEN
  MATCH_MP_TAC num_WF THEN REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `n = 0` THEN
  ASM_REWRITE_TAC[SPL_Y_CLAUSES; ADD_CLAUSES; LE_0] THEN
  GEN_REWRITE_TAC RAND_CONV [YPELL_DEF] THEN
  ASM_REWRITE_TAC[ADD_EQ_0; ARITH_EQ;
    ARITH_RULE `(n + 1 = 1) <=> (n = 0)`] THEN
  REWRITE_TAC[ADD_SUB] THEN
  MATCH_MP_TAC(ARITH_RULE `a + b <= c ==> a <= c - b:num`) THEN
  MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `2 * ypell a n` THEN CONJ_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[LE_MULT_LCANCEL; ARITH_EQ] THEN
    UNDISCH_TAC `~(a = 0)` THEN SPEC_TAC(`a:num`,`a:num`) THEN
    INDUCT_TAC THEN REWRITE_TAC[ADD_CLAUSES; MULT_CLAUSES] THEN
    REWRITE_TAC[ARITH_RULE `a <= b + a:num`]] THEN
  MATCH_MP_TAC(ARITH_RULE `b <= a ==> a + b <= 2 * a`) THEN
  SUBGOAL_THEN `n = (n - 1) + 1` SUBST1_TAC THENL
   [UNDISCH_TAC `~(n = 0)` THEN ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[ARITH_RULE `((n + 1) + 1) - 2 = n`] THEN
  FIRST_ASSUM MATCH_MP_TAC THEN
  UNDISCH_TAC `~(n = 0)` THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Show that the expression is a power of the basis.                         *)
(* ------------------------------------------------------------------------- *)

let SPL_XY_POWER_POS = prove
 (`!a n. ~(a = 0) ==> (&(xpell a n) + &(ypell a n) * sqrt(&a pow 2 - &1) =
                       (&a + sqrt(&a pow 2 - &1)) pow n)`,
  GEN_TAC THEN REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN DISCH_TAC THEN
  MATCH_MP_TAC num_WF THEN GEN_TAC THEN DISCH_TAC THEN
  ONCE_REWRITE_TAC[XPELL_DEF; YPELL_DEF] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[ARITH_EQ] THEN
  REWRITE_TAC[REAL_MUL_LZERO; REAL_ADD_RID; real_pow] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[REAL_POW_1; REAL_MUL_LID] THEN
  REWRITE_TAC[REAL_OF_NUM_ADD] THEN
  SUBGOAL_THEN
   `(&(2 * a * xpell a (n - 1) - xpell a (n - 2)) =
     &(2 * a * xpell a (n - 1)) - &(xpell a (n - 2))) /\
    (&(2 * a * ypell a (n - 1) - ypell a (n - 2)) =
     &(2 * a * ypell a (n - 1)) - &(ypell a (n - 2)))`
   (CONJUNCTS_THEN SUBST1_TAC)
  THENL
   [CONJ_TAC THEN MATCH_MP_TAC(GSYM REAL_OF_NUM_SUB) THEN
    MATCH_MP_TAC(ARITH_RULE
     `x <= y /\ y <= 2 * a * y ==> x <= 2 * a * y`) THEN
    ASM_SIMP_TAC[ARITH_RULE
     `~(n = 0) /\ ~(n = 1) ==> (n - 1 = (n - 2) + 1)`] THEN
    ASM_SIMP_TAC[SPL_X_INCREASES; SPL_Y_INCREASES] THEN
    REWRITE_TAC[MULT_ASSOC] THEN
    GEN_REWRITE_TAC LAND_CONV [ARITH_RULE `n = 1 * n`] THEN
    REWRITE_TAC[LE_MULT_RCANCEL] THEN DISJ1_TAC THEN
    UNDISCH_TAC `~(a = 0)` THEN ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[REAL_ARITH
   `(x1 - x2) + (y1 - y2) * a = (x1 + y1 * a) - (x2 + y2 * a)`] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_MUL] THEN
  REWRITE_TAC[GSYM REAL_MUL_ASSOC; GSYM REAL_ADD_LDISTRIB] THEN
  ASM_SIMP_TAC[ARITH_RULE
   `~(n = 0) /\ ~(n = 1) ==> n - 2 < n /\ n - 1 < n`] THEN
  ASM_SIMP_TAC[ARITH_RULE
     `~(n = 0) /\ ~(n = 1) ==> (n - 1 = 1 + (n - 2))`] THEN
  REWRITE_TAC[REAL_POW_ADD; REAL_MUL_ASSOC; REAL_POW_1] THEN
  REWRITE_TAC[REAL_ARITH `a * b - b = (a - &1) * b`] THEN
  SUBGOAL_THEN `n = 2 + (n - 2)`
    (fun th -> GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [th])
  THENL
   [MAP_EVERY UNDISCH_TAC [`~(n = 0)`; `~(n = 1)`] THEN ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[REAL_POW_ADD] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[REAL_POW_2; REAL_ADD_LDISTRIB; REAL_ADD_RDISTRIB] THEN
  REWRITE_TAC[GSYM REAL_POW_2] THEN
  ASM_SIMP_TAC[GSYM REAL_POW_2; SQRT_POW_2; REAL_SUB_LE;
               REAL_POW_LE_1; REAL_OF_NUM_LE;
               ARITH_RULE `1 <= a <=> ~(a = 0)`] THEN
  REWRITE_TAC[REAL_POW_2] THEN REAL_ARITH_TAC);;

let SPL_XY_POWER_NEG = prove
 (`!a n. ~(a = 0) ==> (&(xpell a n) - &(ypell a n) * sqrt(&a pow 2 - &1) =
                       (&a - sqrt(&a pow 2 - &1)) pow n)`,
  GEN_TAC THEN REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN DISCH_TAC THEN
  MATCH_MP_TAC num_WF THEN GEN_TAC THEN DISCH_TAC THEN
  ONCE_REWRITE_TAC[XPELL_DEF; YPELL_DEF] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[ARITH_EQ] THEN
  REWRITE_TAC[REAL_MUL_LZERO; REAL_SUB_RZERO; real_pow] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[REAL_POW_1; REAL_MUL_LID] THEN
  REWRITE_TAC[REAL_OF_NUM_ADD] THEN
  SUBGOAL_THEN
   `(&(2 * a * xpell a (n - 1) - xpell a (n - 2)) =
     &(2 * a * xpell a (n - 1)) - &(xpell a (n - 2))) /\
    (&(2 * a * ypell a (n - 1) - ypell a (n - 2)) =
     &(2 * a * ypell a (n - 1)) - &(ypell a (n - 2)))`
   (CONJUNCTS_THEN SUBST1_TAC)
  THENL
   [CONJ_TAC THEN MATCH_MP_TAC(GSYM REAL_OF_NUM_SUB) THEN
    MATCH_MP_TAC(ARITH_RULE
     `x <= y /\ y <= 2 * a * y ==> x <= 2 * a * y`) THEN
    ASM_SIMP_TAC[ARITH_RULE
     `~(n = 0) /\ ~(n = 1) ==> (n - 1 = (n - 2) + 1)`] THEN
    ASM_SIMP_TAC[SPL_X_INCREASES; SPL_Y_INCREASES] THEN
    REWRITE_TAC[MULT_ASSOC] THEN
    GEN_REWRITE_TAC LAND_CONV [ARITH_RULE `n = 1 * n`] THEN
    REWRITE_TAC[LE_MULT_RCANCEL] THEN DISJ1_TAC THEN
    UNDISCH_TAC `~(a = 0)` THEN ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[REAL_ARITH
   `(x1 - x2) - (y1 - y2) * a = (x1 - y1 * a) - (x2 - y2 * a)`] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_MUL] THEN
  REWRITE_TAC[GSYM REAL_MUL_ASSOC; GSYM REAL_SUB_LDISTRIB] THEN
  ASM_SIMP_TAC[ARITH_RULE
   `~(n = 0) /\ ~(n = 1) ==> n - 2 < n /\ n - 1 < n`] THEN
  ASM_SIMP_TAC[ARITH_RULE
     `~(n = 0) /\ ~(n = 1) ==> (n - 1 = 1 + (n - 2))`] THEN
  REWRITE_TAC[REAL_POW_ADD; REAL_MUL_ASSOC; REAL_POW_1] THEN
  REWRITE_TAC[REAL_ARITH `a * b - b = (a - &1) * b`] THEN
  SUBGOAL_THEN `n = 2 + (n - 2)`
    (fun th -> GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [th])
  THENL
   [MAP_EVERY UNDISCH_TAC [`~(n = 0)`; `~(n = 1)`] THEN ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[REAL_POW_ADD] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[REAL_POW_2; REAL_SUB_LDISTRIB; REAL_SUB_RDISTRIB] THEN
  REWRITE_TAC[GSYM REAL_POW_2] THEN
  ASM_SIMP_TAC[GSYM REAL_POW_2; SQRT_POW_2; REAL_SUB_LE;
               REAL_POW_LE_1; REAL_OF_NUM_LE;
               ARITH_RULE `1 <= a <=> ~(a = 0)`] THEN
  REWRITE_TAC[REAL_POW_2] THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Hence all members of recurrence relations are Pell solutions.             *)
(* ------------------------------------------------------------------------- *)

let SPL_XY_ARE_SOLUTIONS = prove
 (`!a n. ~(a = 0)
         ==> ((xpell a n) EXP 2 = (a EXP 2 - 1) * (ypell a n) EXP 2 + 1)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `n:num` o MATCH_MP SPL_XY_POWER_NEG) THEN
  FIRST_ASSUM(MP_TAC o SPEC `n:num` o MATCH_MP SPL_XY_POWER_POS) THEN
  REWRITE_TAC[IMP_IMP] THEN
  DISCH_THEN(fun th ->
   MP_TAC(MK_COMB(AP_TERM `( * )` (CONJUNCT1 th),CONJUNCT2 th))) THEN
  REWRITE_TAC[GSYM REAL_POW_MUL] THEN
  REWRITE_TAC[REAL_ARITH `(x + y) * (x - y) = x * x - y * y`] THEN
  ONCE_REWRITE_TAC[AC REAL_MUL_AC
    `(a * b) * (c * d) = (a * c) * (b * d)`] THEN
  ASM_SIMP_TAC[GSYM REAL_POW_2; SQRT_POW_2; REAL_SUB_LE;
               REAL_POW_LE_1; REAL_OF_NUM_LE;
               ARITH_RULE `1 <= a <=> ~(a = 0)`] THEN
  REWRITE_TAC[REAL_ARITH `a - (a - &1) = &1`; REAL_POW_ONE] THEN
  REWRITE_TAC[REAL_EQ_SUB_RADD] THEN
  SUBGOAL_THEN `&a pow 2 - &1 = &(a EXP 2 - 1)` SUBST1_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_POW] THEN MATCH_MP_TAC REAL_OF_NUM_SUB THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_LE; GSYM REAL_OF_NUM_POW] THEN
    ASM_SIMP_TAC[REAL_POW_LE_1; REAL_OF_NUM_LE;
                 ARITH_RULE `1 <= a <=> ~(a = 0)`];
    REWRITE_TAC[REAL_OF_NUM_ADD; REAL_OF_NUM_MUL; REAL_OF_NUM_EQ;
                REAL_OF_NUM_POW] THEN
    REWRITE_TAC[MULT_AC; ADD_AC]]);;

(* ------------------------------------------------------------------------- *)
(* And they are all solutions.                                               *)
(* ------------------------------------------------------------------------- *)

let SPL_X_DEGENERATE = prove
 (`!n. xpell 1 n = 1`,
  MATCH_MP_TAC SPL_PELL_INDUCTION THEN SIMP_TAC[SPL_X_CLAUSES; ARITH]);;

let SPL_Y_DEGENERATE = prove
 (`!n. ypell 1 n = n`,
  MATCH_MP_TAC SPL_PELL_INDUCTION THEN SIMP_TAC[SPL_Y_CLAUSES] THEN
  REPEAT STRIP_TAC THEN ARITH_TAC);;

let SPL_REAL_ARCH_POW_MINIMAL = prove
 (`!x y. &1 < x /\ &1 < y
         ==> ?n. x pow n <= y /\ y < x pow (SUC n)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`x:real`; `y:real`] REAL_ARCH_POW) THEN
  ASM_REWRITE_TAC[] THEN GEN_REWRITE_TAC LAND_CONV [num_WOP] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPEC `m:num` num_CASES) THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC
   (X_CHOOSE_THEN `n:num` SUBST_ALL_TAC)) THENL
   [UNDISCH_TAC `y < x pow 0` THEN REWRITE_TAC[real_pow] THEN
    ASM_REAL_ARITH_TAC;
    EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[GSYM REAL_NOT_LT] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC]);;

let SPL_SOLUTIONS_INDUCTION = prove
 (`!a x y.
        ~(a = 0) /\ ~(a = 1) /\ ~(y = 0) /\
        (x EXP 2 = (a EXP 2 - 1) * y EXP 2 + 1)
        ==> ?x' y'. x' < x /\ y' < y /\
                    (x' EXP 2 = (a EXP 2 - 1) * y' EXP 2 + 1) /\
                    (&x + &y * sqrt(&a pow 2 - &1) =
                     (&x' + &y' * sqrt(&a pow 2 - &1)) *
                     (&a + sqrt(&a pow 2 - &1)))`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC `a * x - (a EXP 2 - 1) * y` THEN
  EXISTS_TAC `a * y - x:num` THEN
  SUBGOAL_THEN `x <= a * y:num` ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[SYM(REWRITE_RULE[NOT_SUC]
      (SPECL [`x:num`; `y:num`; `SUC 1`] EXP_MONO_LE))] THEN
    ASM_REWRITE_TAC[ARITH_SUC] THEN
    REWRITE_TAC[GSYM ADD1; LE_SUC_LT] THEN
    REWRITE_TAC[MULT_EXP; LT_MULT_RCANCEL] THEN
    REWRITE_TAC[ARITH_RULE `a - 1 < a <=> ~(a = 0)`] THEN
    ASM_REWRITE_TAC[EXP_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN `(a EXP 2 - 1) * y <= a * x:num` ASSUME_TAC THENL
   [SUBGOAL_THEN `(a EXP 2 - 1) * y EXP 2 < a * x * y` MP_TAC THENL
     [ALL_TAC;
      ASM_SIMP_TAC[MULT_ASSOC; EXP_2; LT_MULT_RCANCEL; LT_IMP_LE]] THEN
    REWRITE_TAC[GSYM LE_SUC_LT; ADD1] THEN
    FIRST_ASSUM(fun th -> GEN_REWRITE_TAC LAND_CONV [SYM th]) THEN
    GEN_REWRITE_TAC RAND_CONV [MULT_SYM] THEN
    REWRITE_TAC[EXP_2; GSYM MULT_ASSOC; LE_MULT_LCANCEL] THEN
    DISJ2_TAC THEN ONCE_REWRITE_TAC[MULT_SYM] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `d /\ (d ==> a /\ b /\ c)
                     ==> a /\ b /\ c /\ d`) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_EQ_RCANCEL_IMP THEN
    EXISTS_TAC `&a - sqrt(&a pow 2 - &1)` THEN CONJ_TAC THENL
     [REWRITE_TAC[REAL_SUB_0] THEN
      DISCH_THEN(MP_TAC o C AP_THM `2` o AP_TERM `(pow)`) THEN
      ASM_SIMP_TAC[SQRT_POW_2; REAL_SUB_LE; REAL_POW_LE_1; REAL_OF_NUM_LE;
                   ARITH_RULE `~(a = 0) ==> 1 <= a`] THEN
      REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN
    REWRITE_TAC[REAL_ARITH `(a + b) * (a - b) = a * a - b * b`] THEN
    ASM_SIMP_TAC[GSYM REAL_POW_2; SQRT_POW_2;  REAL_SUB_LE; REAL_POW_LE_1;
                 REAL_OF_NUM_LE; ARITH_RULE `~(a = 0) ==> 1 <= a`] THEN
    REWRITE_TAC[REAL_ARITH `a - (a - b) = b`; REAL_MUL_RID] THEN
    ASM_SIMP_TAC[GSYM REAL_OF_NUM_SUB] THEN
    REWRITE_TAC[REAL_ARITH
     `(x + y * s) * (a - s) = (a * x - (s * s) * y) + (a * y - x) * s`] THEN
    ASM_SIMP_TAC[GSYM REAL_POW_2; SQRT_POW_2;  REAL_SUB_LE; REAL_POW_LE_1;
                 REAL_OF_NUM_LE; ARITH_RULE `~(a = 0) ==> 1 <= a`] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_MUL] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[REAL_OF_NUM_POW] THEN MATCH_MP_TAC REAL_OF_NUM_SUB THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_LE; GSYM REAL_OF_NUM_POW] THEN
    ASM_SIMP_TAC[REAL_POW_LE_1; REAL_OF_NUM_LE;
                 ARITH_RULE `~(a = 0) ==> 1 <= a`]; ALL_TAC] THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN MP_TAC th) THEN
  SUBGOAL_THEN
   `(&x - &y * sqrt(&a pow 2 - &1)) =
    (&(a * x - (a EXP 2 - 1) * y) - &(a * y - x) * sqrt (&a pow 2 - &1)) *
    (&a - sqrt(&a pow 2 - &1))`
  MP_TAC THENL
   [MATCH_MP_TAC REAL_EQ_RCANCEL_IMP THEN
    EXISTS_TAC `&a + sqrt(&a pow 2 - &1)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC(REAL_ARITH `~(a = --b) ==> ~(a + b = &0)`) THEN
      DISCH_THEN(MP_TAC o C AP_THM `2` o AP_TERM `(pow)`) THEN
      REWRITE_TAC[REAL_POW_NEG; ARITH] THEN
      ASM_SIMP_TAC[SQRT_POW_2; REAL_SUB_LE; REAL_POW_LE_1; REAL_OF_NUM_LE;
                   ARITH_RULE `~(a = 0) ==> 1 <= a`] THEN
      REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN
    REWRITE_TAC[REAL_ARITH `(a - b) * (a + b) = a * a - b * b`] THEN
    ASM_SIMP_TAC[GSYM REAL_POW_2; SQRT_POW_2;  REAL_SUB_LE; REAL_POW_LE_1;
                 REAL_OF_NUM_LE; ARITH_RULE `~(a = 0) ==> 1 <= a`] THEN
    REWRITE_TAC[REAL_ARITH `a - (a - b) = b`; REAL_MUL_RID] THEN
    ASM_SIMP_TAC[GSYM REAL_OF_NUM_SUB] THEN
    REWRITE_TAC[REAL_ARITH
     `(x - y * s) * (a + s) = (a * x - (s * s) * y) - (a * y - x) * s`] THEN
    ASM_SIMP_TAC[GSYM REAL_POW_2; SQRT_POW_2;  REAL_SUB_LE; REAL_POW_LE_1;
                 REAL_OF_NUM_LE; ARITH_RULE `~(a = 0) ==> 1 <= a`] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_MUL] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[REAL_OF_NUM_POW] THEN MATCH_MP_TAC REAL_OF_NUM_SUB THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_LE; GSYM REAL_OF_NUM_POW] THEN
    ASM_SIMP_TAC[REAL_POW_LE_1; REAL_OF_NUM_LE;
                 ARITH_RULE `~(a = 0) ==> 1 <= a`]; ALL_TAC] THEN
  DISCH_THEN(fun th1 -> DISCH_THEN (fun th2 ->
   MP_TAC(MK_COMB(AP_TERM `( * )` th1,th2)))) THEN
  ONCE_REWRITE_TAC[AC REAL_MUL_AC
   `(a * b) * (c * d) = (c * a) * (d * b)`] THEN
  REWRITE_TAC[REAL_ARITH `(a + b) * (a - b) = a * a - b * b`] THEN
  REWRITE_TAC[REAL_ARITH `(a - b) * (a + b) = a * a - b * b`] THEN
  ONCE_REWRITE_TAC[AC REAL_MUL_AC
   `(a * b) * (c * b) = (c * a) * (b * b)`] THEN
  ASM_SIMP_TAC[GSYM REAL_POW_2; SQRT_POW_2;  REAL_SUB_LE; REAL_POW_LE_1;
               REAL_OF_NUM_LE; ARITH_RULE `~(a = 0) ==> 1 <= a`] THEN
  REWRITE_TAC[REAL_ARITH `a - (a - b) = b`; REAL_MUL_RID] THEN
  ASM_REWRITE_TAC[REAL_OF_NUM_POW] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_POW; GSYM REAL_OF_NUM_ADD;
              GSYM REAL_OF_NUM_MUL] THEN
  SUBGOAL_THEN `&a pow 2 - &1 = &(a EXP 2 - 1)` (SUBST1_TAC o SYM) THENL
   [REWRITE_TAC[REAL_OF_NUM_POW] THEN MATCH_MP_TAC REAL_OF_NUM_SUB THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_LE; GSYM REAL_OF_NUM_POW] THEN
    ASM_SIMP_TAC[REAL_POW_LE_1; REAL_OF_NUM_LE;
                 ARITH_RULE `~(a = 0) ==> 1 <= a`]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP (REAL_ARITH
   `((a * b + &1) - b * a = x - y) ==> (x = y + &1)`)) THEN
  SUBGOAL_THEN `&a pow 2 - &1 = &(a EXP 2 - 1)` SUBST1_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_POW] THEN MATCH_MP_TAC REAL_OF_NUM_SUB THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_LE; GSYM REAL_OF_NUM_POW] THEN
    ASM_SIMP_TAC[REAL_POW_LE_1; REAL_OF_NUM_LE;
                 ARITH_RULE `~(a = 0) ==> 1 <= a`]; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_OF_NUM_SUB; REAL_OF_NUM_ADD; REAL_OF_NUM_EQ;
               REAL_OF_NUM_POW; REAL_OF_NUM_MUL] THEN
  ABBREV_TAC `u = a * x - (a EXP 2 - 1) * y` THEN
  ABBREV_TAC `v = a * y - x:num` THEN
  DISCH_THEN(ASSUME_TAC o ONCE_REWRITE_RULE[MULT_SYM]) THEN
  REWRITE_TAC[MULT_AC] THEN
  MATCH_MP_TAC(TAUT `(a <=> b) /\ (~a /\ ~b ==> F) ==> a /\ b`) THEN
  CONJ_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV
     [SYM(REWRITE_RULE[NOT_SUC]
      (SPECL [`x:num`; `y:num`; `SUC 1`] EXP_MONO_LT))] THEN
    ASM_REWRITE_TAC[ARITH_SUC] THEN
    REWRITE_TAC[LT_ADD_RCANCEL; LT_MULT_LCANCEL] THEN
    REWRITE_TAC[num_CONV `2`; EXP_MONO_LT; NOT_SUC] THEN
    MATCH_MP_TAC(TAUT `a ==> (a /\ b <=> b)`) THEN
    REWRITE_TAC[SUB_EQ_0; ARITH_SUC; NOT_LE] THEN
    SUBST1_TAC(SYM(SPEC `a:num` (CONJUNCT1 EXP))) THEN
    REWRITE_TAC[LT_EXP] THEN REWRITE_TAC[ARITH] THEN
    MATCH_MP_TAC(ARITH_RULE `~(a = 0) /\ ~(a = 1) ==> 2 <= a`) THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[NOT_LT] THEN STRIP_TAC THEN
  UNDISCH_TAC
   `&x + &y * sqrt (&a pow 2 - &1) =
    (&u + &v * sqrt (&a pow 2 - &1)) * (&a + sqrt (&a pow 2 - &1))` THEN
  REWRITE_TAC[] THEN
  MATCH_MP_TAC(REAL_ARITH `a < b ==> ~(a = b)`) THEN
  MATCH_MP_TAC REAL_LET_TRANS THEN
  EXISTS_TAC `(&u + &v * sqrt (&a pow 2 - &1)) * &1` THEN CONJ_TAC THENL
   [REWRITE_TAC[REAL_MUL_RID] THEN MATCH_MP_TAC REAL_LE_ADD2 THEN
    ASM_REWRITE_TAC[REAL_OF_NUM_LE] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN
    ASM_SIMP_TAC[REAL_OF_NUM_LE; SQRT_POS_LE; REAL_POW_LE_1;
                 REAL_SUB_LE; ARITH_RULE `~(a = 0) ==> 1 <= a`];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LT_LMUL THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LTE_ADD THEN CONJ_TAC THENL
     [REWRITE_TAC[REAL_OF_NUM_LT; LT_NZ] THEN DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `0 EXP 2 = (a EXP 2 - 1) * v EXP 2 + 1` THEN
      DISCH_THEN(MP_TAC o SYM) THEN CONV_TAC NUM_REDUCE_CONV THEN
      REWRITE_TAC[ADD_EQ_0; ARITH_EQ]; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_POS] THEN
    ASM_SIMP_TAC[REAL_OF_NUM_LE; SQRT_POS_LE; REAL_POW_LE_1;
                 REAL_SUB_LE; ARITH_RULE `~(a = 0) ==> 1 <= a`];
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `&1 < x /\ &0 <= y ==> &1 < x + y`) THEN
  ASM_SIMP_TAC[REAL_OF_NUM_LE; SQRT_POS_LE; REAL_POW_LE_1;
               REAL_SUB_LE; ARITH_RULE `~(a = 0) ==> 1 <= a`] THEN
  REWRITE_TAC[REAL_OF_NUM_LT] THEN
  MATCH_MP_TAC(ARITH_RULE `~(a = 0) /\ ~(a = 1) ==> 1 < a`) THEN
  ASM_REWRITE_TAC[]);;

let SPL_SOLUTIONS_ARE_XY = prove
 (`!a x y.
    ~(a = 0) /\
    (x EXP 2 = (a EXP 2 - 1) * y EXP 2 + 1)
    ==> ?n. (x = xpell a n) /\ (y = ypell a n)`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `a = 1` THENL
   [ASM_REWRITE_TAC[ARITH; MULT_CLAUSES; ADD_CLAUSES; EXP_2] THEN
    SIMP_TAC[MULT_EQ_1; SPL_X_DEGENERATE; SPL_Y_DEGENERATE; GSYM EXISTS_REFL];
    ALL_TAC] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `?n. &x + &y * sqrt(&a pow 2 - &1) =
                    (&a + sqrt(&a pow 2 - &1)) pow n`
  MP_TAC THENL
   [UNDISCH_TAC `x EXP 2 = (a EXP 2 - 1) * y EXP 2 + 1` THEN
    SPEC_TAC(`x:num`,`x:num`) THEN SPEC_TAC(`y:num`,`y:num`) THEN
    MATCH_MP_TAC num_WF THEN X_GEN_TAC `y0:num` THEN DISCH_TAC THEN
    X_GEN_TAC `x0:num` THEN
    ASM_CASES_TAC `y0 = 0` THENL
     [ASM_REWRITE_TAC[EXP_2; MULT_CLAUSES; ADD_CLAUSES; MULT_EQ_1] THEN
      DISCH_THEN SUBST1_TAC THEN EXISTS_TAC `0` THEN
      REWRITE_TAC[REAL_MUL_LZERO; REAL_ADD_RID; real_pow]; ALL_TAC] THEN
    DISCH_TAC THEN
    MP_TAC(SPECL [`a:num`; `x0:num`; `y0:num`] SPL_SOLUTIONS_INDUCTION) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `x1:num` (X_CHOOSE_THEN `y1:num`
        STRIP_ASSUME_TAC)) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `y1:num`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `x1:num`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `n:num` SUBST1_TAC) THEN
    EXISTS_TAC `SUC n` THEN REWRITE_TAC[real_pow; REAL_MUL_AC]; ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM SPL_XY_POWER_POS] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `n:num` THEN
  ASM_SIMP_TAC[SPL_SQRT_LINEAR_EQ;
               ARITH_RULE `~(a = 0) /\ ~(a = 1) ==> 2 <= a`]);;

(* ------------------------------------------------------------------------- *)
(* Addition formulas.                                                        *)
(* ------------------------------------------------------------------------- *)

let SPL_ADDITION_FORMULA_POS = prove
 (`!a m n.
     ~(a = 0)
     ==> ((xpell a (m + n) =
           xpell a m * xpell a n + (a EXP 2 - 1) * ypell a m * ypell a n) /\
          (ypell a (m + n) = xpell a m * ypell a n + xpell a n * ypell a m))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN ASM_CASES_TAC `a = 1` THENL
   [ASM_REWRITE_TAC[SPL_X_DEGENERATE; SPL_Y_DEGENERATE] THEN
    REWRITE_TAC[ARITH; MULT_CLAUSES] THEN REWRITE_TAC[ADD_AC]; ALL_TAC] THEN
  MP_TAC(SPECL [`a:num`; `m + n:num`] SPL_XY_POWER_POS) THEN
  MP_TAC(SPECL [`a:num`; `m:num`] SPL_XY_POWER_POS) THEN
  MP_TAC(SPECL [`a:num`; `n:num`] SPL_XY_POWER_POS) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[REAL_POW_ADD] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[REAL_ARITH
   `(a + b * s) * (c + d * s) = (a  * c + (s * s) * b * d) +
                                (a * d + b * c) * s`] THEN
  ASM_SIMP_TAC[GSYM REAL_POW_2; SQRT_POW_2;  REAL_SUB_LE; REAL_POW_LE_1;
               REAL_OF_NUM_LE; ARITH_RULE `~(a = 0) ==> 1 <= a`] THEN
  SUBGOAL_THEN `&a pow 2 - &1 = &(a EXP 2 - 1)` SUBST1_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_POW] THEN MATCH_MP_TAC REAL_OF_NUM_SUB THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_LE; GSYM REAL_OF_NUM_POW] THEN
    ASM_SIMP_TAC[REAL_POW_LE_1; REAL_OF_NUM_LE;
                 ARITH_RULE `~(a = 0) ==> 1 <= a`]; ALL_TAC] THEN
  REWRITE_TAC[REAL_OF_NUM_MUL; REAL_OF_NUM_ADD] THEN
  SUBGOAL_THEN `&a pow 2 - &1 = &(a EXP 2 - 1)` (SUBST1_TAC o SYM) THENL
   [REWRITE_TAC[REAL_OF_NUM_POW] THEN MATCH_MP_TAC REAL_OF_NUM_SUB THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_LE; GSYM REAL_OF_NUM_POW] THEN
    ASM_SIMP_TAC[REAL_POW_LE_1; REAL_OF_NUM_LE;
                 ARITH_RULE `~(a = 0) ==> 1 <= a`]; ALL_TAC] THEN
  ASM_SIMP_TAC[SPL_SQRT_LINEAR_EQ;
               ARITH_RULE `~(a = 0) /\ ~(a = 1) ==> 2 <= a`] THEN
  REWRITE_TAC[MULT_AC]);;

let SPL_ADDITION_FORMULA_NEG = prove
 (`!a m n.
     ~(a = 0) /\ m <= n
     ==> ((xpell a (n - m) =
           xpell a m * xpell a n - (a EXP 2 - 1) * ypell a m * ypell a n) /\
          (ypell a (n - m) = xpell a m * ypell a n - xpell a n * ypell a m))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_CASES_TAC `a = 1` THENL
   [ASM_REWRITE_TAC[SPL_X_DEGENERATE; SPL_Y_DEGENERATE] THEN
    REWRITE_TAC[ARITH; MULT_CLAUSES]; ALL_TAC] THEN
  MP_TAC(SPECL [`a:num`; `n - m:num`] SPL_XY_POWER_POS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o AP_TERM
   `( * ) (((&a - sqrt (&a pow 2 - &1)) *
            (&a + sqrt (&a pow 2 - &1))) pow m)`) THEN
  GEN_REWRITE_TAC (LAND_CONV o LAND_CONV o ONCE_DEPTH_CONV)
   [REAL_ARITH `(x - y) * (x + y) = x * x - y * y`] THEN
  ASM_SIMP_TAC[GSYM REAL_POW_2; SQRT_POW_2; REAL_SUB_LE;
               REAL_POW_LE_1; REAL_OF_NUM_LE;
               ARITH_RULE `~(a = 0) ==> 1 <= a`] THEN
  REWRITE_TAC[REAL_ARITH `x - (x - &1) = &1`] THEN
  REWRITE_TAC[REAL_POW_MUL; REAL_POW_ONE; REAL_MUL_LID] THEN
  REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN
  REWRITE_TAC[GSYM REAL_POW_ADD] THEN
  ASM_SIMP_TAC[ARITH_RULE `m <= n ==> (m + (n - m) = n:num)`] THEN
  MP_TAC(SPECL [`a:num`; `m:num`] SPL_XY_POWER_NEG) THEN
  MP_TAC(SPECL [`a:num`; `n:num`] SPL_XY_POWER_POS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[REAL_ARITH
   `(a - b * s) * (c + d * s) = (a * c - (s * s) * b * d) +
                                (a * d - b * c) * s`] THEN
  ASM_SIMP_TAC[GSYM REAL_POW_2; SQRT_POW_2;  REAL_SUB_LE; REAL_POW_LE_1;
               REAL_OF_NUM_LE; ARITH_RULE `~(a = 0) ==> 1 <= a`] THEN
  ONCE_REWRITE_TAC[REAL_ARITH
   `(a + b * s = (x1 - x2) + (y1 - y2) * s) =
    ((a + x2) + (b + y2) * s = x1 + y1 * s)`] THEN
  SUBGOAL_THEN `&a pow 2 - &1 = &(a EXP 2 - 1)` SUBST1_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_POW] THEN MATCH_MP_TAC REAL_OF_NUM_SUB THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_LE; GSYM REAL_OF_NUM_POW] THEN
    ASM_SIMP_TAC[REAL_POW_LE_1; REAL_OF_NUM_LE;
                 ARITH_RULE `~(a = 0) ==> 1 <= a`]; ALL_TAC] THEN
  REWRITE_TAC[REAL_OF_NUM_MUL; REAL_OF_NUM_ADD] THEN
  SUBGOAL_THEN `&a pow 2 - &1 = &(a EXP 2 - 1)` (SUBST1_TAC o SYM) THENL
   [REWRITE_TAC[REAL_OF_NUM_POW] THEN MATCH_MP_TAC REAL_OF_NUM_SUB THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_LE; GSYM REAL_OF_NUM_POW] THEN
    ASM_SIMP_TAC[REAL_POW_LE_1; REAL_OF_NUM_LE;
                 ARITH_RULE `~(a = 0) ==> 1 <= a`]; ALL_TAC] THEN
  ASM_SIMP_TAC[SPL_SQRT_LINEAR_EQ;
               ARITH_RULE `~(a = 0) /\ ~(a = 1) ==> 2 <= a`] THEN
  DISCH_THEN(CONJUNCTS_THEN(SUBST1_TAC o SYM)) THEN
  REWRITE_TAC[MULT_AC] THEN REWRITE_TAC[ADD_SUB]);;

(* ------------------------------------------------------------------------- *)
(* Some stronger monotonicity theorems for Y.                                *)
(* ------------------------------------------------------------------------- *)

let SPL_Y_INCREASES_SUC = prove
 (`!a n. ~(a = 0) ==> ypell a n < ypell a (SUC n)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[ADD1; SPL_ADDITION_FORMULA_POS] THEN
  REWRITE_TAC[SPL_X_CLAUSES; SPL_Y_CLAUSES] THEN
  MATCH_MP_TAC(ARITH_RULE `1 * y <= ay /\ ~(x = 0) ==> y < x * 1 + ay`) THEN
  ASM_SIMP_TAC[LE_MULT_RCANCEL; ARITH_RULE `1 <= a <=> ~(a = 0)`] THEN
  MATCH_MP_TAC(ARITH_RULE
    `!n. (n = 1) /\ n <= m ==> ~(m = 0)`) THEN
  EXISTS_TAC `xpell a 0` THEN CONJ_TAC THENL
   [REWRITE_TAC[SPL_X_CLAUSES]; ALL_TAC] THEN
  SPEC_TAC(`n:num`,`n:num`) THEN
  INDUCT_TAC THEN REWRITE_TAC[ADD_CLAUSES; LE_REFL] THEN
  REWRITE_TAC[ADD1] THEN ASM_MESON_TAC[LE_TRANS; SPL_X_INCREASES]);;

let SPL_Y_INCREASES_LT = prove
 (`!a m n. ~(a = 0) /\ m < n ==> ypell a m < ypell a n`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  GEN_REWRITE_TAC LAND_CONV [LT_EXISTS] THEN
  SIMP_TAC[LEFT_IMP_EXISTS_THM] THEN X_GEN_TAC `d:num` THEN DISCH_TAC THEN
  MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `ypell a (SUC m)` THEN
  ASM_SIMP_TAC[SPL_Y_INCREASES_SUC] THEN
  REWRITE_TAC[ARITH_RULE `m + SUC d = SUC m + d`] THEN
  SPEC_TAC(`d:num`,`d:num`) THEN
  INDUCT_TAC THEN REWRITE_TAC[ADD_CLAUSES; LE_REFL] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ADD_CLAUSES]) THEN
  ASM_MESON_TAC[ADD1; LE_TRANS; SPL_Y_INCREASES]);;

let SPL_Y_INCREASES_LE = prove
 (`!a m n. ~(a = 0) /\ m <= n ==> ypell a m <= ypell a n`,
  REWRITE_TAC[LE_LT] THEN MESON_TAC[LE_REFL; SPL_Y_INCREASES_LT]);;

let SPL_Y_INJ = prove
 (`!a m n. ~(a = 0) ==> ((ypell a m = ypell a n) <=> (m = n))`,
  REPEAT STRIP_TAC THEN EQ_TAC THEN SIMP_TAC[] THEN
  MP_TAC(SPEC `a:num` SPL_Y_INCREASES_LT) THEN ASM_REWRITE_TAC[] THEN
  SMT_TAC[LT_CASES; LT_REFL]);;

(* ------------------------------------------------------------------------- *)
(* One for X (to get the same as Y, need a /= 1).                            *)
(* ------------------------------------------------------------------------- *)

let SPL_X_INCREASES_LE = prove
 (`!a m n. ~(a = 0) /\ m <= n ==> xpell a m <= xpell a n`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  GEN_REWRITE_TAC LAND_CONV [LE_EXISTS] THEN
  SIMP_TAC[LEFT_IMP_EXISTS_THM] THEN X_GEN_TAC `d:num` THEN
  DISCH_THEN(K ALL_TAC) THEN SPEC_TAC(`d:num`,`d:num`) THEN
  INDUCT_TAC THEN REWRITE_TAC[ADD_CLAUSES; LE_REFL] THEN
  REWRITE_TAC[ADD1] THEN ASM_MESON_TAC[LE_TRANS; SPL_X_INCREASES]);;

let SPL_X_INCREASES_LT = prove
 (`!a m n. ~(a = 0) /\ ~(a = 1) /\ m < n ==> xpell a m < xpell a n`,
  REPEAT GEN_TAC THEN
  GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [GSYM LE_SUC_LT] THEN
  STRIP_TAC THEN
  MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `xpell a (SUC m)` THEN
  ASM_SIMP_TAC[SPL_X_INCREASES_LE] THEN
  SPEC_TAC(`m:num`,`p:num`) THEN
  INDUCT_TAC THEN ASM_SIMP_TAC[ARITH; SPL_X_CLAUSES; ARITH_RULE
   `~(a = 0) /\ ~(a = 1) ==> 1 < a`] THEN
  REWRITE_TAC[ARITH_RULE `SUC(SUC p) = p + 2`] THEN
  REWRITE_TAC[SPL_X_CLAUSES; ADD1] THEN
  MATCH_MP_TAC(ARITH_RULE `a <= b /\ c < b ==> a < 2 * b - c`) THEN
  CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `xpell a (SUC p)` THEN
    ASM_REWRITE_TAC[]] THEN
  GEN_REWRITE_TAC LAND_CONV [ARITH_RULE `a = 1 * a`] THEN
  REWRITE_TAC[LE_MULT_RCANCEL; ADD1] THEN DISJ1_TAC THEN
  MAP_EVERY UNDISCH_TAC [`~(a = 0)`; `~(a = 1)`] THEN ARITH_TAC);;

let SPL_X_INCREASES_SUC = prove
 (`!a n. ~(a = 0) /\ ~(a = 1) ==> xpell a n < xpell a (SUC n)`,
  SIMP_TAC[SPL_X_INCREASES_LT; LT]);;

let SPL_X_INJ = prove
 (`!a m n. ~(a = 0) /\ ~(a = 1) ==> ((xpell a m = xpell a n) <=> (m = n))`,
  REPEAT STRIP_TAC THEN EQ_TAC THEN SIMP_TAC[] THEN
  MP_TAC(SPEC `a:num` SPL_X_INCREASES_LT) THEN ASM_REWRITE_TAC[] THEN
  SMT_TAC[LT_CASES; LT_REFL]);;

(* ------------------------------------------------------------------------- *)
(* Coprimality of "X a n" and "Y a n".                                       *)
(* ------------------------------------------------------------------------- *)

let SPL_XY_COPRIME = prove
 (`!a n. ~(a = 0) ==> coprime(xpell a n,ypell a n)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o SPEC `n:num` o MATCH_MP SPL_XY_ARE_SOLUTIONS) THEN
  ONCE_REWRITE_TAC[TAUT `a ==> b <=> ~b ==> ~a`] THEN
  REWRITE_TAC[coprime; NOT_FORALL_THM; LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `d:num` THEN REWRITE_TAC[NOT_IMP] THEN
  REWRITE_TAC[divides] THEN STRIP_TAC THEN ASM_REWRITE_TAC[EXP_2] THEN
  REWRITE_TAC[GSYM MULT_ASSOC] THEN
  GEN_REWRITE_TAC (funpow 2 RAND_CONV o LAND_CONV)
   [AC MULT_AC `a * d * x * d * x = d * d * a * x * x:num`] THEN
  DISCH_THEN(MP_TAC o MATCH_MP (ARITH_RULE
   `(a = b + 1) ==> (a - b = 1)`)) THEN
  ASM_REWRITE_TAC[GSYM LEFT_SUB_DISTRIB; MULT_EQ_1]);;

(* ------------------------------------------------------------------------- *)
(* Divisibility properties.                                                  *)
(* ------------------------------------------------------------------------- *)

let SPL_Y_DIVIDES_LEMMA = prove
 (`!a k n. ~(a = 0) ==> (ypell a n) divides (ypell a (n * k))`,
  REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN GEN_TAC THEN DISCH_TAC THEN
  ONCE_REWRITE_TAC[SWAP_FORALL_THM] THEN GEN_TAC THEN
  INDUCT_TAC THEN REWRITE_TAC[MULT_CLAUSES] THEN
  REWRITE_TAC[SPL_Y_CLAUSES; DIVIDES_0] THEN
  ASM_SIMP_TAC[SPL_ADDITION_FORMULA_POS] THEN
  UNDISCH_TAC `ypell a n divides ypell a (n * k)` THEN
  SIMP_TAC[divides; LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `d:num` THEN DISCH_TAC THEN
  EXISTS_TAC `xpell a n * d + xpell a (n * k)` THEN
  REWRITE_TAC[LEFT_ADD_DISTRIB] THEN REWRITE_TAC[MULT_AC; ADD_AC]);;

let SPL_Y_DIVIDES = prove
 (`!a m n. ~(a = 0) ==> ((ypell a m) divides (ypell a n) <=> m divides n)`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [ALL_TAC;
    GEN_REWRITE_TAC LAND_CONV [divides] THEN
    ASM_SIMP_TAC[LEFT_IMP_EXISTS_THM; SPL_Y_DIVIDES_LEMMA]] THEN
  ONCE_REWRITE_TAC[TAUT `a ==> b <=> ~b ==> ~a`] THEN
  ASM_CASES_TAC `n = 0` THEN ASM_REWRITE_TAC[DIVIDES_0] THEN
  ASM_CASES_TAC `m = 0` THENL
   [ASM_REWRITE_TAC[SPL_Y_CLAUSES; DIVIDES_ZERO] THEN
    MATCH_MP_TAC(ARITH_RULE
      `!n. (n = 1) /\ n <= m ==> ~(m = 0)`) THEN
    EXISTS_TAC `ypell a 1` THEN CONJ_TAC THENL
     [REWRITE_TAC[SPL_Y_CLAUSES]; ALL_TAC] THEN
    ASM_SIMP_TAC[SPL_Y_INCREASES_LE; ARITH_RULE `1 <= n <=> ~(n = 0)`];
    ALL_TAC] THEN
  MP_TAC(SPECL [`n:num`; `m:num`] DIVISION) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `q = n DIV m` THEN ABBREV_TAC `r = n MOD m` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `r = 0` THEN
  ASM_SIMP_TAC[ADD_CLAUSES; DIVIDES_LMUL; DIVIDES_REFL] THEN
  DISCH_TAC THEN
  ASM_SIMP_TAC[SPL_ADDITION_FORMULA_POS] THEN
  SUBGOAL_THEN `~((ypell a m) divides (xpell a (q * m) * ypell a r))`
  MP_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[TAUT `~a ==> ~b <=> b ==> a`] THEN DISCH_TAC THEN
    MATCH_MP_TAC DIVIDES_ADD_REVL THEN
    EXISTS_TAC `xpell a r * ypell a (q * m)` THEN
    ASM_REWRITE_TAC[] THEN
    GEN_REWRITE_TAC (funpow 3 RAND_CONV) [MULT_SYM] THEN
    ASM_SIMP_TAC[DIVIDES_LMUL; SPL_Y_DIVIDES_LEMMA]] THEN
  DISCH_THEN(MP_TAC o MATCH_MP
   (REWRITE_RULE[IMP_CONJ] COPRIME_DIVPROD)) THEN
  REWRITE_TAC[NOT_IMP] THEN CONJ_TAC THENL
   [MP_TAC(SPECL [`a:num`; `q * m:num`] SPL_XY_COPRIME) THEN
    ASM_REWRITE_TAC[] THEN
    ONCE_REWRITE_TAC[TAUT `a ==> b <=> ~b ==> ~a`] THEN
    REWRITE_TAC[coprime; NOT_FORALL_THM; NOT_IMP] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `d:num` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ONCE_REWRITE_TAC[MULT_SYM] THEN
    ASM_MESON_TAC[DIVIDES_TRANS; SPL_Y_DIVIDES_LEMMA]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN
  ASM_SIMP_TAC[DE_MORGAN_THM; NOT_LE; SPL_Y_INCREASES_LT] THEN
  ONCE_REWRITE_TAC[GSYM(CONJUNCT1 SPL_Y_CLAUSES)] THEN
  ASM_SIMP_TAC[SPL_Y_INJ]);;

(* ------------------------------------------------------------------------- *)
(* This lemma would be trivial from binomial theorem.                        *)
(* ------------------------------------------------------------------------- *)

let SPL_BINOMIAL_TRIVIALITY = prove
 (`!x y d n. ?p q.
      (&x + &y * sqrt(&d)) pow (n + 2) =
      &x pow (n + 2) +
      &(n + 2) * &x pow (n + 1) * &y * sqrt(&d) +
      &(((n + 1) * (n + 2)) DIV 2) * &x pow n * &y pow 2 * &d +
      &p * &y pow 3 + &q * &y pow 3 * sqrt(&d)`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THENL
   [REPEAT(EXISTS_TAC `0`) THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[REAL_POW_1; real_pow; REAL_MUL_LZERO; REAL_ADD_RID] THEN
    REWRITE_TAC[REAL_MUL_LID] THEN REWRITE_TAC[REAL_POW_2] THEN
    REWRITE_TAC[REAL_ARITH
      `(x + y) * (x + y) = x * x + &2 * x * y + y * y`] THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN
    ONCE_REWRITE_TAC[AC REAL_MUL_AC `(a * b) * (a * b) = (a * a) * b * b`] THEN
    SIMP_TAC[GSYM REAL_POW_2; SQRT_POW_2; REAL_POS]; ALL_TAC] THEN
  GEN_REWRITE_TAC (funpow 2 BINDER_CONV o LAND_CONV o TOP_DEPTH_CONV)
    [ADD_CLAUSES; real_pow] THEN
  FIRST_ASSUM(X_CHOOSE_THEN `p:num` (X_CHOOSE_THEN `q:num` SUBST1_TAC)) THEN
  REWRITE_TAC[REAL_ARITH
   `(x + y) * (xn + xn1 + xn2 + p + q) =
    (x * xn) + (x * xn1 + y * xn) + (x * xn2 + y * xn1) +
    (y * xn2 + p * x + q * y) + (p * y + q * x)`] THEN
  ONCE_REWRITE_TAC[REAL_ARITH
   `x * n2 * xn1 * y * d + (y * d) * xn2 = (n2 * x * xn1 + xn2)  * y * d`] THEN
  REWRITE_TAC[GSYM(CONJUNCT2 real_pow)] THEN
  REWRITE_TAC[ARITH_RULE `SUC(n + m) = n + SUC m`] THEN
  REWRITE_TAC[ARITH_RULE `SUC n + m = n + SUC m`] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[REAL_ARITH `&n * x + x = (&n + &1) * x`] THEN
  REWRITE_TAC[REAL_OF_NUM_ADD; ARITH_RULE `(n + 2) + 1 = n + 3`] THEN
  REWRITE_TAC[GSYM REAL_ADD_ASSOC; GSYM REAL_MUL_ASSOC;
              REAL_EQ_ADD_LCANCEL] THEN
  ONCE_REWRITE_TAC[REAL_ARITH
   `x * n12 * xn * y2 * d + y * s * n2 * xn1 * y * s + a =
    (n12 * (x * xn) * y2 * d + n2 * xn1 * (y * y) * (s * s)) + a`] THEN
  REWRITE_TAC[GSYM REAL_POW_2; GSYM(CONJUNCT2 real_pow)] THEN
  SIMP_TAC[SQRT_POW_2; REAL_POS] THEN
  REWRITE_TAC[ADD1; REAL_MUL_ASSOC; GSYM REAL_ADD_RDISTRIB] THEN
  SUBGOAL_THEN `&(((n + 1) * (n + 2)) DIV 2) + &(n + 2) =
                &(((n + 2) * (n + 3)) DIV 2)`
  SUBST1_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_ADD; REAL_OF_NUM_EQ] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC DIV_UNIQ THEN
    EXISTS_TAC `0` THEN REWRITE_TAC[ARITH; ADD_CLAUSES] THEN
    REWRITE_TAC[ARITH_RULE `(n + 2) * (n + 3) = n * n + 5 * n + 6`] THEN
    REWRITE_TAC[ARITH_RULE
     `(x + 5 * n + 6 = (y + n + 2) * 2) <=> (x + 3 * n + 2 = 2 * y)`] THEN
    REWRITE_TAC[ARITH_RULE `n * n + 3 * n + 2 = (n + 1) * (n + 2)`] THEN
    SUBGOAL_THEN `EVEN((n + 1) * (n + 2))` MP_TAC THENL
     [REWRITE_TAC[EVEN_MULT; EVEN_ADD; ARITH_EVEN] THEN
      CONV_TAC(EQT_INTRO o TAUT); ALL_TAC] THEN
    SIMP_TAC[EVEN_EXISTS; LEFT_IMP_EXISTS_THM] THEN
    SIMP_TAC[DIV_MULT; ARITH_EQ]; ALL_TAC] THEN
  REWRITE_TAC[REAL_EQ_ADD_LCANCEL] THEN REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN
  ONCE_REWRITE_TAC[REAL_ARITH `q * y3 * s * y * s = q * y * y3 * s * s`] THEN
  SIMP_TAC[GSYM REAL_POW_2; SQRT_POW_2; REAL_POS] THEN
  ONCE_REWRITE_TAC[REAL_ARITH
   `y * s * nn * xn * y2 * d = nn * d * xn * (y * y2) * s`] THEN
  REWRITE_TAC[GSYM(CONJUNCT2 real_pow)] THEN
  EXISTS_TAC `p * x + q * y * d:num` THEN REWRITE_TAC[ARITH_SUC] THEN
  EXISTS_TAC `((n + 1) * (n + 2)) DIV 2 * d * x EXP n +
              p * y + q * x` THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_ADD;
              GSYM REAL_OF_NUM_POW] THEN
  REWRITE_TAC[REAL_ADD_LDISTRIB; REAL_ADD_RDISTRIB] THEN
  REWRITE_TAC[REAL_MUL_AC] THEN REWRITE_TAC[REAL_ADD_AC]);;

(* ------------------------------------------------------------------------- *)
(* A lower bound theorem.                                                    *)
(* ------------------------------------------------------------------------- *)

let SPL_Y_LOWERBOUND = prove
 (`!a n. (2 * a - 1) EXP n <= ypell a (n + 1)`,
  GEN_TAC THEN INDUCT_TAC THEN REWRITE_TAC[EXP; ARITH; SPL_Y_CLAUSES] THEN
  ASM_CASES_TAC `a = 0` THEN ASM_REWRITE_TAC[ARITH; MULT_CLAUSES; LE_0] THEN
  REWRITE_TAC[ARITH_RULE `SUC n + 1 = n + 2`; SPL_Y_CLAUSES] THEN
  MATCH_MP_TAC LE_TRANS THEN
  EXISTS_TAC `(2 * a - 1) * ypell a (n + 1)` THEN
  ASM_REWRITE_TAC[LE_MULT_LCANCEL] THEN
  REWRITE_TAC[RIGHT_SUB_DISTRIB; MULT_CLAUSES; GSYM MULT_ASSOC] THEN
  MATCH_MP_TAC(ARITH_RULE `a <= b ==> c - b <= c - a:num`) THEN
  ASM_SIMP_TAC[SPL_Y_INCREASES]);;

let SPL_Y_UPPERBOUND = prove
 (`!a n. ypell a (n + 1) <= (2 * a) EXP n`,
  GEN_TAC THEN INDUCT_TAC THEN
  REWRITE_TAC[EXP; ADD_CLAUSES; SPL_Y_CLAUSES; LE_REFL] THEN
  REWRITE_TAC[ARITH_RULE `SUC(n + 1) = n + 2`; SPL_Y_CLAUSES] THEN
  MATCH_MP_TAC(ARITH_RULE `a <= b ==> a - c <= b:num`) THEN
  ASM_REWRITE_TAC[MULT_ASSOC; LE_MULT_LCANCEL]);;

(* ------------------------------------------------------------------------- *)
(* Now a key congruence.                                                     *)
(* ------------------------------------------------------------------------- *)

let SPL_XY_Y3_CONGRUENCE = prove
 (`!a n k. ~(a = 0)
           ==> ?q. ypell a (n * k) =
                   k * (xpell a n) EXP (k - 1) * ypell a n +
                   q * (ypell a n) EXP 3`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `k = 0` THENL
   [EXISTS_TAC `0` THEN
    ASM_REWRITE_TAC[SPL_Y_CLAUSES; MULT_CLAUSES; ADD_CLAUSES; SUB_0];
    ALL_TAC] THEN
  ASM_CASES_TAC `a = 1` THENL
   [ASM_REWRITE_TAC[SPL_X_DEGENERATE; SPL_Y_DEGENERATE; EXP_ONE] THEN
    EXISTS_TAC `0` THEN REWRITE_TAC[ADD_CLAUSES; MULT_CLAUSES] THEN
    REWRITE_TAC[MULT_AC]; ALL_TAC] THEN
  ASM_CASES_TAC `k = 1` THENL
   [ASM_REWRITE_TAC[MULT_CLAUSES; SUB_REFL; EXP] THEN
    EXISTS_TAC `0` THEN REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES]; ALL_TAC] THEN
  MP_TAC(SPECL [`a:num`; `n * k:num`] SPL_XY_POWER_POS) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM REAL_POW_POW] THEN
  MP_TAC(SPECL [`a:num`; `n:num`] SPL_XY_POWER_POS) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM REAL_POW_POW] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN `2 <= k` MP_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`~(k = 0)`; `~(k = 1)`] THEN ARITH_TAC;
    ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [LE_EXISTS] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:num`
    (SUBST1_TAC o ONCE_REWRITE_RULE[ADD_SYM])) THEN
  MP_TAC(SPECL [`xpell a n`; `ypell a n`; `a EXP 2 - 1`; `d:num`]
               SPL_BINOMIAL_TRIVIALITY) THEN
  SUBGOAL_THEN `&a pow 2 - &1 = &(a EXP 2 - 1)` (SUBST1_TAC o SYM) THENL
   [REWRITE_TAC[REAL_OF_NUM_POW] THEN MATCH_MP_TAC REAL_OF_NUM_SUB THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_LE; GSYM REAL_OF_NUM_POW] THEN
    ASM_SIMP_TAC[REAL_POW_LE_1; REAL_OF_NUM_LE;
                 ARITH_RULE `~(a = 0) ==> 1 <= a`]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:num` (X_CHOOSE_THEN `q:num` SUBST1_TAC)) THEN
  ONCE_REWRITE_TAC[REAL_ARITH
   `x1 + y1 + x2 + x3 + y2 = (x1 + x2 + x3) + (y1 + y2)`] THEN
  REWRITE_TAC[REAL_MUL_ASSOC; GSYM REAL_ADD_RDISTRIB] THEN
  SUBGOAL_THEN `&a pow 2 - &1 = &(a EXP 2 - 1)` SUBST1_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_POW] THEN MATCH_MP_TAC REAL_OF_NUM_SUB THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_LE; GSYM REAL_OF_NUM_POW] THEN
    ASM_SIMP_TAC[REAL_POW_LE_1; REAL_OF_NUM_LE;
                 ARITH_RULE `~(a = 0) ==> 1 <= a`]; ALL_TAC] THEN
  REWRITE_TAC[REAL_OF_NUM_POW; REAL_OF_NUM_MUL; REAL_OF_NUM_ADD] THEN
  SUBGOAL_THEN `&a pow 2 - &1 = &(a EXP 2 - 1)` (SUBST1_TAC o SYM) THENL
   [REWRITE_TAC[REAL_OF_NUM_POW] THEN MATCH_MP_TAC REAL_OF_NUM_SUB THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_LE; GSYM REAL_OF_NUM_POW] THEN
    ASM_SIMP_TAC[REAL_POW_LE_1; REAL_OF_NUM_LE;
                 ARITH_RULE `~(a = 0) ==> 1 <= a`]; ALL_TAC] THEN
  ASM_SIMP_TAC[SPL_SQRT_LINEAR_EQ;
               ARITH_RULE `~(p = 0) /\ ~(p = 1) ==> 2 <= p`] THEN
  DISCH_THEN(K ALL_TAC) THEN
  REWRITE_TAC[ARITH_RULE `(d + 2) - 1 = d + 1`] THEN
  EXISTS_TAC `q:num` THEN REWRITE_TAC[GSYM MULT_ASSOC]);;

(* ------------------------------------------------------------------------- *)
(* The other key divisibility result.                                        *)
(* ------------------------------------------------------------------------- *)

let SPL_Y2_DIVIDES = prove
 (`!a m n. ~(a = 0)
           ==> (((ypell a m) EXP 2) divides (ypell a n) <=>
                (m * ypell a m) divides n)`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `m = 0` THENL
   [ASM_REWRITE_TAC[SPL_Y_CLAUSES; MULT_CLAUSES; DIVIDES_ZERO; EXP_2] THEN
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
     [GSYM(CONJUNCT1 SPL_Y_CLAUSES)] THEN
    ASM_SIMP_TAC[SPL_Y_INJ]; ALL_TAC] THEN
  SUBGOAL_THEN `~(ypell a m = 0)` ASSUME_TAC THENL
   [GEN_REWRITE_TAC (RAND_CONV o RAND_CONV)
     [GSYM(CONJUNCT1 SPL_Y_CLAUSES)] THEN
    ASM_SIMP_TAC[SPL_Y_INJ]; ALL_TAC] THEN
  MATCH_MP_TAC(TAUT
   `!c. (a ==> c) /\ (b ==> c) /\ (c ==> (a <=> b)) ==> (a <=> b)`) THEN
  EXISTS_TAC `m divides n` THEN REPEAT CONJ_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN `(ypell a m) divides (ypell a n)` MP_TAC THENL
     [ALL_TAC; ASM_SIMP_TAC[SPL_Y_DIVIDES]] THEN
    UNDISCH_TAC `((ypell a m) EXP 2) divides (ypell a n)` THEN
    REWRITE_TAC[divides; EXP_2; GSYM MULT_ASSOC] THEN MESON_TAC[];
    REWRITE_TAC[divides; GSYM MULT_ASSOC] THEN MESON_TAC[];
    ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:num` SUBST1_TAC) THEN
  MP_TAC(SPECL [`a:num`; `m:num`; `k:num`] SPL_XY_Y3_CONGRUENCE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:num` SUBST1_TAC) THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC `((ypell a m) EXP 2) divides
              (k * (xpell a m) EXP (k - 1) * ypell a m)` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[num_CONV `3`; EXP] THEN
    MESON_TAC[DIVIDES_ADD; DIVIDES_ADD_REVL; DIVIDES_LMUL; DIVIDES_REFL];
    ALL_TAC] THEN
  REWRITE_TAC[MULT_ASSOC] THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [MULT_SYM] THEN
  REWRITE_TAC[EXP_2; GSYM MULT_ASSOC] THEN
  ASM_SIMP_TAC[DIVIDES_LMUL2_EQ] THEN
  EQ_TAC THEN SIMP_TAC[DIVIDES_RMUL] THEN
  DISCH_TAC THEN MATCH_MP_TAC COPRIME_DIVPROD THEN
  EXISTS_TAC `xpell a m EXP (k - 1)` THEN
  ONCE_REWRITE_TAC[MULT_SYM] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC COPRIME_EXP THEN
  ONCE_REWRITE_TAC[COPRIME_SYM] THEN ASM_SIMP_TAC[SPL_XY_COPRIME]);;

(* ------------------------------------------------------------------------- *)
(* Some more congruences.                                                    *)
(* ------------------------------------------------------------------------- *)

let SPL_Y_N_MOD2 = prove
 (`!a n. ~(a = 0) ==> ?q. ypell a n = 2 * q + n`,
  GEN_TAC THEN REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN DISCH_TAC THEN
  MATCH_MP_TAC SPL_PELL_INDUCTION THEN REWRITE_TAC[SPL_Y_CLAUSES] THEN
  REPEAT CONJ_TAC THENL
   [EXISTS_TAC `0` THEN REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES];
    EXISTS_TAC `0` THEN REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES];
    ALL_TAC] THEN
  REWRITE_TAC[RIGHT_AND_EXISTS_THM; LEFT_AND_EXISTS_THM;
              LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `q1:num`; `q2:num`] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `n:num` o MATCH_MP SPL_Y_INCREASES) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[ARITH_RULE `2 * q1 + n <= 2 * q2 + n + 1 <=> q1 <= q2`] THEN
  DISCH_TAC THEN
  EXISTS_TAC `(2 * a * q2 - q1) + (a - 1) * (n + 1)` THEN
  MATCH_MP_TAC(ARITH_RULE
    `v <= u /\ y <= x /\ (2 * (x + z) + w + v = 2 * y + u)
     ==> (u - v = 2 * ((x - y) + z) + w)`) THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[LEFT_ADD_DISTRIB] THEN
    MATCH_MP_TAC(ARITH_RULE
     `x <= u /\ y <= v ==> 2 * x + y <= 2 * u + v + w`) THEN
    REWRITE_TAC[MULT_ASSOC] THEN CONJ_TAC THEN
    GEN_REWRITE_TAC LAND_CONV [ARITH_RULE `n = 1 * n`] THENL
     [MATCH_MP_TAC LE_MULT2 THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[LE_MULT_RCANCEL] THEN DISJ1_TAC] THEN
    UNDISCH_TAC `~(a = 0)` THEN ARITH_TAC;
    REWRITE_TAC[MULT_ASSOC] THEN
    GEN_REWRITE_TAC LAND_CONV [ARITH_RULE `n = 1 * n`] THEN
    MATCH_MP_TAC LE_MULT2 THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `~(a = 0)` THEN ARITH_TAC;
    UNDISCH_TAC `~(a = 0)` THEN SPEC_TAC(`a:num`,`a:num`) THEN
    INDUCT_TAC THEN REWRITE_TAC[NOT_SUC] THEN
    REWRITE_TAC[ARITH_RULE `SUC a - 1 = a`] THEN
    REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES] THEN
    ARITH_TAC]);;

let SPL_Y_N_MODA1 = prove
 (`!a n. ~(a = 0) ==> ?q. ypell a n = q * (a - 1) + n`,
  GEN_TAC THEN REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN DISCH_TAC THEN
  ASM_CASES_TAC `a = 1` THENL
   [ASM_REWRITE_TAC[SUB_REFL; SPL_Y_DEGENERATE; MULT_CLAUSES; ADD_CLAUSES];
    ALL_TAC] THEN
  MATCH_MP_TAC SPL_PELL_INDUCTION THEN REWRITE_TAC[SPL_Y_CLAUSES] THEN
  REPEAT CONJ_TAC THENL
   [EXISTS_TAC `0` THEN REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES];
    EXISTS_TAC `0` THEN REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES];
    ALL_TAC] THEN
  REWRITE_TAC[RIGHT_AND_EXISTS_THM; LEFT_AND_EXISTS_THM;
              LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `q1:num`; `q2:num`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `n:num` o MATCH_MP SPL_Y_INCREASES) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[ARITH_RULE `q1 + n <= q2 + n + 1 <=> q1 <= q2 + 1`] THEN
  ASM_CASES_TAC `q2 = 0` THENL
   [ASM_REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES] THEN
    REWRITE_TAC[ARITH_RULE `a <= 1 <=> (a = 0) \/ (a = 1)`] THEN
    ASM_REWRITE_TAC[MULT_EQ_0; MULT_EQ_1] THEN
    ASM_REWRITE_TAC[ARITH_RULE `(a - 1 = 0) <=> (a = 0) \/ (a = 1)`] THEN
    SIMP_TAC[ARITH_RULE `(a - 1 = 1) <=> (a = 2)`] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES] THENL
     [EXISTS_TAC `2 * (n + 1)` THEN
      UNDISCH_TAC `~(a = 0)` THEN SPEC_TAC(`a:num`,`b:num`) THEN
      INDUCT_TAC THEN REWRITE_TAC[NOT_SUC] THEN
      REWRITE_TAC[ARITH_RULE `SUC n - 1 = n`] THEN
      REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES] THEN
      MATCH_MP_TAC(ARITH_RULE `(a + c = b) ==> (b - a = c:num)`) THEN
      ARITH_TAC;
      REWRITE_TAC[MULT_ASSOC; ARITH] THEN
      REWRITE_TAC[ARITH_RULE `4 * (n + 1) - (1 + n) = 3 * (n + 1)`] THEN
      EXISTS_TAC `2 * n + 1` THEN ARITH_TAC];
    ALL_TAC] THEN
  DISCH_THEN(fun th ->
    EXISTS_TAC `2 * (n + 1) + 2 * a * q2 - q1` THEN MP_TAC th) THEN
  UNDISCH_TAC `~(a = 1)` THEN
  UNDISCH_TAC `~(a = 0)` THEN SPEC_TAC(`a:num`,`b:num`) THEN
  INDUCT_TAC THEN REWRITE_TAC[NOT_SUC] THEN
  REWRITE_TAC[ARITH_RULE `(SUC n = 1) <=> (n = 0)`] THEN DISCH_TAC THEN
  REWRITE_TAC[ARITH_RULE `SUC n - 1 = n`] THEN DISCH_TAC THEN
  REWRITE_TAC[RIGHT_ADD_DISTRIB; RIGHT_SUB_DISTRIB] THEN
  MATCH_MP_TAC(ARITH_RULE
    `v <= u /\ y <= x /\ (u + y = z + x + w + v)
     ==> (u - v = (z + (x - y)) + w:num)`) THEN
  REPEAT CONJ_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [ARITH_RULE `a = 1 * a`] THEN
    REWRITE_TAC[MULT_ASSOC] THEN MATCH_MP_TAC LE_MULT2 THEN
    ASM_REWRITE_TAC[ARITH_RULE `q1 + n <= q2 + n + 1 <=> q1 <= q2 + 1`] THEN
    REWRITE_TAC[MULT_CLAUSES] THEN ARITH_TAC;
    MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `q2 * b + 1` THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[ARITH_RULE `a + 1 <= b <=> a < b`] THEN
    ASM_SIMP_TAC[LT_MULT_RCANCEL] THEN
    GEN_REWRITE_TAC LAND_CONV [ARITH_RULE `a = 1 * a`] THEN
    REWRITE_TAC[MULT_ASSOC] THEN
    ASM_SIMP_TAC[LT_MULT_RCANCEL] THEN
    REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES] THEN ARITH_TAC;
    REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES] THEN ARITH_TAC]);;

let SPL_X_CONGRUENT = prove
 (`!a b c n. ~(a = 0) ==> ?q. xpell (a + b * c) n = xpell a n + q * c`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN DISCH_TAC THEN
  ASM_CASES_TAC `b * c = 0` THENL
   [GEN_TAC THEN EXISTS_TAC `0` THEN
    ASM_REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES]; ALL_TAC] THEN
  UNDISCH_TAC `~(b * c = 0)` THEN
  REWRITE_TAC[MULT_EQ_0; DE_MORGAN_THM] THEN STRIP_TAC THEN
  MATCH_MP_TAC SPL_PELL_INDUCTION THEN REWRITE_TAC[SPL_X_CLAUSES] THEN
  REPEAT CONJ_TAC THENL
   [EXISTS_TAC `0` THEN REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES];
    EXISTS_TAC `b:num` THEN REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES];
    ALL_TAC] THEN
  REWRITE_TAC[RIGHT_AND_EXISTS_THM; LEFT_AND_EXISTS_THM;
              LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `q1:num`; `q2:num`] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[ARITH_RULE
   `2 * (x + y) * (u + v) = 2 * x * u + 2 * u * y + 2 * (x + y) * v`] THEN
  EXISTS_TAC `(2 * xpell a (n + 1) * b + 2 * (a + b * c) * q2) - q1` THEN
  MATCH_MP_TAC(ARITH_RULE
   `a <= x /\ b <= y + z:num /\ ((x - a) + ((y + z) - b) = u)
    ==> ((x + y + z) - (a + b) = u)`) THEN
  REWRITE_TAC[RIGHT_SUB_DISTRIB; RIGHT_ADD_DISTRIB; GSYM MULT_ASSOC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `1 * xpell a (n + 1)` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[MULT_CLAUSES; SPL_X_INCREASES]; ALL_TAC] THEN
    REWRITE_TAC[MULT_ASSOC; LE_MULT_RCANCEL] THEN DISJ1_TAC THEN
    UNDISCH_TAC `~(a = 0)` THEN ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `xpell (a + b * c) n` THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[ONCE_REWRITE_RULE[ADD_SYM] LE_ADD]; ALL_TAC] THEN
  MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `xpell (a + b * c) (n + 1)` THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[SPL_X_INCREASES; ADD_EQ_0]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC LE_ADD2 THEN CONJ_TAC THENL
   [GEN_REWRITE_TAC RAND_CONV [MULT_SYM] THEN
    GEN_REWRITE_TAC LAND_CONV [ARITH_RULE `a = a * 1`] THEN
    REWRITE_TAC[GSYM MULT_ASSOC; LE_MULT_LCANCEL] THEN
    ASM_REWRITE_TAC[ARITH_RULE `1 <= x <=> ~(x = 0)`; MULT_EQ_0; ARITH_EQ];
    MATCH_MP_TAC(ARITH_RULE `a <= y ==> a <= 2 * (x + y)`) THEN
    ONCE_REWRITE_TAC[AC MULT_AC `a * b * c * d = (a * b) * (c * d:num)`] THEN
    GEN_REWRITE_TAC LAND_CONV [ARITH_RULE `a = 1 * a`] THEN
    REWRITE_TAC[LE_MULT_RCANCEL] THEN
    ASM_REWRITE_TAC[ARITH_RULE `1 <= x <=> ~(x = 0)`; MULT_EQ_0; ARITH_EQ]]);;

let SPL_Y_CONGRUENT = prove
 (`!a b c n. ~(a = 0) ==> ?q. ypell (a + b * c) n = ypell a n + q * c`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN DISCH_TAC THEN
  ASM_CASES_TAC `b * c = 0` THENL
   [GEN_TAC THEN EXISTS_TAC `0` THEN
    ASM_REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES]; ALL_TAC] THEN
  UNDISCH_TAC `~(b * c = 0)` THEN
  REWRITE_TAC[MULT_EQ_0; DE_MORGAN_THM] THEN STRIP_TAC THEN
  MATCH_MP_TAC SPL_PELL_INDUCTION THEN REWRITE_TAC[SPL_Y_CLAUSES] THEN
  REPEAT CONJ_TAC THENL
   [EXISTS_TAC `0` THEN REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES];
    EXISTS_TAC `0` THEN REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES];
    ALL_TAC] THEN
  REWRITE_TAC[RIGHT_AND_EXISTS_THM; LEFT_AND_EXISTS_THM;
              LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `q1:num`; `q2:num`] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[ARITH_RULE
   `2 * (x + y) * (u + v) = 2 * x * u + 2 * u * y + 2 * (x + y) * v`] THEN
  EXISTS_TAC `(2 * ypell a (n + 1) * b + 2 * (a + b * c) * q2) - q1` THEN
  MATCH_MP_TAC(ARITH_RULE
   `a <= x /\ b <= y + z:num /\ ((x - a) + ((y + z) - b) = u)
    ==> ((x + y + z) - (a + b) = u)`) THEN
  REWRITE_TAC[RIGHT_SUB_DISTRIB; RIGHT_ADD_DISTRIB; GSYM MULT_ASSOC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `1 * ypell a (n + 1)` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[MULT_CLAUSES; SPL_Y_INCREASES]; ALL_TAC] THEN
    REWRITE_TAC[MULT_ASSOC; LE_MULT_RCANCEL] THEN DISJ1_TAC THEN
    UNDISCH_TAC `~(a = 0)` THEN ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `ypell (a + b * c) n` THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[ONCE_REWRITE_RULE[ADD_SYM] LE_ADD]; ALL_TAC] THEN
  MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `ypell (a + b * c) (n + 1)` THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[SPL_Y_INCREASES; ADD_EQ_0]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC LE_ADD2 THEN CONJ_TAC THENL
   [GEN_REWRITE_TAC RAND_CONV [MULT_SYM] THEN
    GEN_REWRITE_TAC LAND_CONV [ARITH_RULE `a = a * 1`] THEN
    REWRITE_TAC[GSYM MULT_ASSOC; LE_MULT_LCANCEL] THEN
    ASM_REWRITE_TAC[ARITH_RULE `1 <= x <=> ~(x = 0)`; MULT_EQ_0; ARITH_EQ];
    MATCH_MP_TAC(ARITH_RULE `a <= y ==> a <= 2 * (x + y)`) THEN
    ONCE_REWRITE_TAC[AC MULT_AC `a * b * c * d = (a * b) * (c * d:num)`] THEN
    GEN_REWRITE_TAC LAND_CONV [ARITH_RULE `a = 1 * a`] THEN
    REWRITE_TAC[LE_MULT_RCANCEL] THEN
    ASM_REWRITE_TAC[ARITH_RULE `1 <= x <=> ~(x = 0)`; MULT_EQ_0; ARITH_EQ]]);;

(* ------------------------------------------------------------------------- *)
(* A more important congruence.                                              *)
(* ------------------------------------------------------------------------- *)

let SPL_X_CONGRUENT_2NJ_POS = prove
 (`!a n j. ~(a = 0) ==> ?q. xpell a (2 * n + j) + xpell a j = q * xpell a n`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`a:num`; `n:num`; `n + j:num`] SPL_ADDITION_FORMULA_POS) THEN
  ASM_REWRITE_TAC[ARITH_RULE `n + n + j = 2 * n + j`] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
  MP_TAC(SPECL [`a:num`; `n:num`; `j:num`] SPL_ADDITION_FORMULA_POS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  ONCE_REWRITE_TAC[ARITH_RULE
   `(xn * a + d * yn * (xn * yj + xj * yn)) + xj =
    xn * (a + d * yn * yj) + xj * (d * yn * yn + 1)`] THEN
  ASM_SIMP_TAC[GSYM SPL_XY_ARE_SOLUTIONS; GSYM EXP_2] THEN
  REWRITE_TAC[EXP_2; ARITH_RULE
   `xn * a + xj * xn * xn = (a + xj * xn) * xn:num`] THEN
  MESON_TAC[]);;

let SPL_X_CONGRUENT_4NJ_POS = prove
 (`!a n j. ~(a = 0) ==> ?q. xpell a (4 * n + j) = q * xpell a n + xpell a j`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`a:num`; `n:num`; `2 * n + j`] SPL_X_CONGRUENT_2NJ_POS) THEN
  ASM_REWRITE_TAC[ARITH_RULE `2 * n + 2 * n + j = 4 * n + j`] THEN
  DISCH_THEN(X_CHOOSE_THEN `q1:num` MP_TAC) THEN
  DISCH_THEN(MP_TAC o C AP_THM `xpell a j` o AP_TERM `(+):num->num->num`) THEN
  REWRITE_TAC[GSYM ADD_ASSOC] THEN
  MP_TAC(SPECL [`a:num`; `n:num`; `j:num`] SPL_X_CONGRUENT_2NJ_POS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `q2:num` MP_TAC) THEN
  DISCH_THEN SUBST1_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP (ARITH_RULE
   `(y + q2 = q1 + x) ==> x <= y ==> (y = (q1 - q2) + x:num)`)) THEN
  ASM_SIMP_TAC[SPL_X_INCREASES_LE; ARITH_RULE `j <= 4 * n + j`] THEN
  DISCH_THEN(K ALL_TAC) THEN REWRITE_TAC[GSYM RIGHT_SUB_DISTRIB] THEN
  MESON_TAC[]);;

let SPL_X_CONGRUENT_4MNJ_POS = prove
 (`!a m n j. ~(a = 0)
             ==> ?q. xpell a (4 * m * n + j) = q * xpell a n + xpell a j`,
  GEN_TAC THEN REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN
  DISCH_TAC THEN INDUCT_TAC THEN REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES] THENL
   [REPEAT GEN_TAC THEN EXISTS_TAC `0` THEN
    REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES]; ALL_TAC] THEN
  UNDISCH_TAC
   `!n j. ?q. xpell a (4 * m * n + j) = q * xpell a n + xpell a j` THEN
  REPEAT(MATCH_MP_TAC MONO_FORALL THEN GEN_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `q1:num` ASSUME_TAC) THEN
  MP_TAC(SPECL [`a:num`; `n:num`; `4 * m * n + j`]
    SPL_X_CONGRUENT_4NJ_POS) THEN
  ASM_REWRITE_TAC[ARITH_RULE
   `4 * (m * n + n) + j = 4 * n + 4 * m * n + j`] THEN
  DISCH_THEN(X_CHOOSE_THEN `q2:num` SUBST1_TAC) THEN
  EXISTS_TAC `q2 + q1:num` THEN ARITH_TAC);;

let SPL_X_CONGRUENT_2NJ_NEG_LEMMA = prove
 (`!a n j. ~(a = 0) /\ j <= n
           ==> ?q. xpell a (2 * n - j) + xpell a j = q * xpell a n`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `j = n:num` THENL
   [EXISTS_TAC `2` THEN ASM_REWRITE_TAC[MULT_2; ADD_SUB]; ALL_TAC] THEN
  MP_TAC(SPECL [`a:num`; `n:num`; `n - j:num`] SPL_ADDITION_FORMULA_POS) THEN
  ASM_SIMP_TAC[ARITH_RULE `j <= n ==> (n + n - j = 2 * n - j)`] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`a:num`; `j:num`; `n:num`] SPL_ADDITION_FORMULA_NEG) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  EXISTS_TAC
   `(xpell a j * xpell a n - (a EXP 2 - 1) * ypell a j * ypell a n) +
    (xpell a j * xpell a n - (a EXP 2 - 1) * ypell a j * ypell a n)` THEN
  REWRITE_TAC[ARITH_RULE
   `((xn * a + b) + c = (a + d) * xn) <=> (b + c = xn * d:num)`] THEN
  REWRITE_TAC[LEFT_SUB_DISTRIB] THEN
  MATCH_MP_TAC(ARITH_RULE
   `b <= a /\ e <= d /\ (e + a + c = d + b)
    ==> ((a - b) + c = d - e:num)`) THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[LE_MULT_LCANCEL] THEN REPEAT DISJ2_TAC THEN
    FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP (ARITH_RULE
     `(c = a - b) ==> 1 <= c ==> b <= a`)) THEN
    SUBST1_TAC(SYM(SPEC `a:num` (el 1 (CONJUNCTS SPL_Y_CLAUSES)))) THEN
    MATCH_MP_TAC SPL_Y_INCREASES_LE THEN
    ASM_SIMP_TAC[ARITH_RULE `j <= n ==> (1 <= n - j <=> ~(j = n))`];
    REWRITE_TAC[LE_MULT_LCANCEL] THEN DISJ2_TAC THEN
    FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP (ARITH_RULE
     `(c = a - b) ==> 1 <= c ==> b <= a`)) THEN
    SUBST1_TAC(SYM(SPEC `a:num` (CONJUNCT1 SPL_X_CLAUSES))) THEN
    MATCH_MP_TAC SPL_X_INCREASES_LE THEN ASM_REWRITE_TAC[LE_0];
    REWRITE_TAC[ARITH_RULE
     `xn * a * yj * yn + a * yn * xj * yn + xj =
      xj * (a * yn * yn + 1) + a * yn * xn * yj`] THEN
    ASM_SIMP_TAC[GSYM SPL_XY_ARE_SOLUTIONS; GSYM EXP_2] THEN
    REWRITE_TAC[EXP_2; MULT_AC]]);;

let SPL_X_CONGRUENT_2NJ_NEG = prove
 (`!a n j. ~(a = 0) /\ j <= 2 * n
           ==> ?q. xpell a (2 * n - j) + xpell a j = q * xpell a n`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `j <= n:num` THEN
  ASM_SIMP_TAC[SPL_X_CONGRUENT_2NJ_NEG_LEMMA] THEN
  MP_TAC(SPECL [`a:num`; `n:num`; `2 * n - j`]
    SPL_X_CONGRUENT_2NJ_NEG_LEMMA) THEN
  ASM_SIMP_TAC[ARITH_RULE `~(j <= n) ==> 2 * n - j <= n`] THEN
  ASM_SIMP_TAC[ARITH_RULE `y <= x ==> (x - (x - y) = y:num)`] THEN
  SIMP_TAC[ADD_AC]);;

(* ------------------------------------------------------------------------- *)
(* The cute GCD fact given by Smorynski.                                     *)
(* ------------------------------------------------------------------------- *)

let SPL_XY_GCD_LEMMA = prove
 (`!a m n. ~(a = 0) /\ m < n
           ==> (gcd(ypell a m,ypell a n) = ypell a (gcd(m,n)))`,
  GEN_TAC THEN ASM_CASES_TAC `a = 0` THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `a = 1` THEN ASM_REWRITE_TAC[SPL_Y_DEGENERATE] THEN
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `m:num` THEN DISCH_TAC THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`n:num`; `m:num`] DIVISION) THEN
  ASM_CASES_TAC `m = 0` THEN ASM_REWRITE_TAC[SPL_Y_CLAUSES; GCD_0] THEN
  ABBREV_TAC `q = n DIV m` THEN ABBREV_TAC `r = n MOD m` THEN
  DISCH_THEN(STRIP_ASSUME_TAC o GSYM) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `r:num`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `m:num`) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC EQ_IMP THEN BINOP_TAC THENL
   [EXPAND_TAC "n" THEN ASM_SIMP_TAC[SPL_ADDITION_FORMULA_POS] THEN
    GEN_REWRITE_TAC LAND_CONV [GCD_SYM] THEN MATCH_MP_TAC GCD_EQ THEN
    X_GEN_TAC `d:num` THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC(TAUT
     `(a ==> (b <=> c)) ==> (a /\ b <=> a /\ c)`) THEN
    DISCH_TAC THEN MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `d divides (xpell a (q * m) * ypell a r)` THEN CONJ_TAC THENL
     [SUBGOAL_THEN `d divides (ypell a (q * m))` MP_TAC THENL
       [ASM_MESON_TAC[SPL_Y_DIVIDES; DIVIDES_TRANS; DIVIDES_LMUL;
                      DIVIDES_REFL];
        ALL_TAC] THEN
      MESON_TAC[DIVIDES_ADD; DIVIDES_LMUL; DIVIDES_RMUL; DIVIDES_REFL;
                DIVIDES_ADD_REVL];
      ALL_TAC] THEN
    EQ_TAC THEN SIMP_TAC[DIVIDES_LMUL] THEN
    SUBGOAL_THEN `coprime(d,xpell a (q * m))`
     (fun th -> MESON_TAC[COPRIME_DIVPROD; th]) THEN
    SUBGOAL_THEN `d divides (ypell a (q * m))` MP_TAC THENL
     [ASM_MESON_TAC[SPL_Y_DIVIDES; DIVIDES_TRANS; DIVIDES_LMUL; DIVIDES_REFL];
      ALL_TAC] THEN
    MP_TAC(SPECL [`a:num`; `q * m:num`] SPL_XY_COPRIME) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN DISCH_TAC THEN REWRITE_TAC[coprime] THEN
    X_GEN_TAC `e:num` THEN STRIP_TAC THEN
    UNDISCH_TAC `coprime (xpell a (q * m),ypell a (q * m))` THEN
    REWRITE_TAC[coprime] THEN DISCH_THEN(MP_TAC o SPEC `e:num`) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_MESON_TAC[DIVIDES_TRANS];
    AP_TERM_TAC THEN EXPAND_TAC "n" THEN
    GEN_REWRITE_TAC I [GSYM DIVIDES_ANTISYM] THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN NUMBER_TAC]);;

let SPL_XY_GCD = prove
 (`!a m n. ~(a = 0) ==> (gcd(ypell a m,ypell a n) = ypell a (gcd(m,n)))`,
  REPEAT STRIP_TAC THEN
  REPEAT_TCL DISJ_CASES_THEN ASSUME_TAC
   (SPECL [`m:num`; `n:num`] LT_CASES)
  THENL
   [ASM_SIMP_TAC[SPL_XY_GCD_LEMMA];
    ONCE_REWRITE_TAC[GCD_SYM] THEN ASM_SIMP_TAC[SPL_XY_GCD_LEMMA];
    ASM_REWRITE_TAC[GCD_REFL]]);;

(* ------------------------------------------------------------------------- *)
(* The "step-down" lemma.                                                    *)
(* ------------------------------------------------------------------------- *)

let SPL_STEP_DOWN_LEMMA = prove
 (`!a i j n q.
        ~(a = 0) /\ ~(a = 1) /\
        i <= j /\ j <= 2 * n /\
        (xpell a j = q * xpell a n + xpell a i)
        ==> (i = j) \/ ((a = 2) /\ (n = 1) /\ (i = 0) /\ (j = 2))`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `j <= n:num` THENL
   [ASM_CASES_TAC `i = j:num` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `i < n:num` ASSUME_TAC THENL
     [ASM_MESON_TAC[LTE_TRANS; LT_LE]; ALL_TAC] THEN
    UNDISCH_TAC `xpell a j = q * xpell a n + xpell a i` THEN
    ASM_CASES_TAC `q = 0` THEN
    ASM_SIMP_TAC[ADD_CLAUSES; MULT_CLAUSES; SPL_X_INJ] THEN
    DISCH_TAC THEN
    MP_TAC(SPECL [`a:num`; `j:num`; `n:num`] SPL_X_INCREASES_LE) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(TAUT `~a ==> a ==> b`) THEN
    MATCH_MP_TAC(ARITH_RULE `1 <= b /\ 1 * x <= qx ==> ~(qx + b <= x)`) THEN
    SIMP_TAC[LE_MULT_RCANCEL] THEN
    ASM_SIMP_TAC[ARITH_RULE `~(x = 0) ==> 1 <= x`] THEN
    ONCE_REWRITE_TAC[GSYM(CONJUNCT1 SPL_X_CLAUSES)] THEN
    ASM_SIMP_TAC[SPL_X_INCREASES_LE; LE_0]; ALL_TAC] THEN
  ASM_CASES_TAC `n = 0` THENL
   [UNDISCH_TAC `i <= j:num` THEN UNDISCH_TAC `j <= 2 * n` THEN
    ASM_SIMP_TAC[LE; MULT_CLAUSES]; ALL_TAC] THEN
  ASM_CASES_TAC `i <= n:num` THENL
   [MP_TAC(SPECL [`a:num`; `n:num`; `j:num`] SPL_X_CONGRUENT_2NJ_NEG) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `q1:num` MP_TAC) THEN
    UNDISCH_TAC `xpell a j = q * xpell a n + xpell a i` THEN
    ASM_CASES_TAC `q = 0` THEN
    ASM_SIMP_TAC[ADD_CLAUSES; MULT_CLAUSES; SPL_X_INJ] THEN DISCH_TAC THEN
    DISCH_THEN(MP_TAC o MATCH_MP (ARITH_RULE
     `(a + b + c = d:num) ==> (a + c = d - b)`)) THEN
    REWRITE_TAC[GSYM RIGHT_SUB_DISTRIB] THEN
    ASM_CASES_TAC `i = n:num` THENL
     [ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o MATCH_MP (ARITH_RULE
       `(x + n = q * n) ==> (x = q * n - 1 * n)`)) THEN
      MATCH_MP_TAC(TAUT `~a ==> a ==> b`) THEN
      REWRITE_TAC[GSYM RIGHT_SUB_DISTRIB] THEN
      ASM_CASES_TAC `q1 - q - 1 = 0` THENL
       [ASM_REWRITE_TAC[MULT_CLAUSES; ARITH_RULE `~(n = 0) <=> 1 <= n`] THEN
        ONCE_REWRITE_TAC[GSYM(CONJUNCT1 SPL_X_CLAUSES)] THEN
        ASM_SIMP_TAC[SPL_X_INCREASES_LE; LE_0]; ALL_TAC] THEN
      MATCH_MP_TAC(ARITH_RULE
       `j < n /\ 1 * n <= a * n ==> ~(j = a * n)`) THEN
      ASM_SIMP_TAC[LE_MULT_RCANCEL; ARITH_RULE `~(x = 0) ==> 1 <= x`] THEN
      MATCH_MP_TAC SPL_X_INCREASES_LT THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `~(j <= n:num)` THEN
      UNDISCH_TAC `~(n = 0)` THEN ARITH_TAC; ALL_TAC] THEN
    ASM_CASES_TAC `q1 - q = 0` THENL
     [ASM_REWRITE_TAC[MULT_CLAUSES; ADD_EQ_0] THEN
      MATCH_MP_TAC(TAUT `~c ==> a /\ c ==> b`) THEN
      REWRITE_TAC[ARITH_RULE `~(n = 0) <=> 1 <= n`] THEN
      ONCE_REWRITE_TAC[GSYM(CONJUNCT1 SPL_X_CLAUSES)] THEN
      ASM_SIMP_TAC[SPL_X_INCREASES_LE; LE_0]; ALL_TAC] THEN
    MATCH_MP_TAC(TAUT `(~b ==> a ==> c) ==> a ==> b \/ c`) THEN
    DISCH_TAC THEN DISCH_TAC THEN
    ASM_CASES_TAC `n = 1` THENL
     [UNDISCH_TAC `j <= 2 * n` THEN ASM_REWRITE_TAC[MULT_CLAUSES] THEN
      UNDISCH_TAC `~(j <= n:num)` THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[IMP_IMP] THEN
      DISCH_THEN(MP_TAC o MATCH_MP (ARITH_RULE
       `~(j <= 1) /\ j <= 2 ==> (j = 2)`)) THEN
      DISCH_THEN SUBST_ALL_TAC THEN REWRITE_TAC[] THEN
      UNDISCH_THEN `n = 1` SUBST_ALL_TAC THEN
      SUBGOAL_THEN `i = 0` SUBST_ALL_TAC THENL
       [MAP_EVERY UNDISCH_TAC [`i <= 1`; `~(i = 1)`] THEN ARITH_TAC;
        ALL_TAC] THEN
      UNDISCH_TAC `xpell a (2 * 1 - 2) + xpell a 0 = (q1 - q) * xpell a 1` THEN
      REWRITE_TAC[ARITH; SPL_X_CLAUSES] THEN DISCH_THEN(ASSUME_TAC o SYM) THEN
      MATCH_MP_TAC(ARITH_RULE
       `~(a = 0) /\ ~(a = 1) /\ a <= 2 ==> (a = 2)`) THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_THEN `(q1 - q) * a = 2` (SUBST1_TAC o SYM) THEN
      GEN_REWRITE_TAC LAND_CONV [ARITH_RULE `a = 1 * a`] THEN
      REWRITE_TAC[LE_MULT_RCANCEL] THEN
      ASM_SIMP_TAC[ARITH_RULE `~(q = 0) ==> 1 <= q`]; ALL_TAC] THEN
    UNDISCH_TAC `xpell a (2 * n - j) + xpell a i = (q1 - q) * xpell a n` THEN
    MATCH_MP_TAC(TAUT `~b ==> b ==> a`) THEN
    MATCH_MP_TAC(ARITH_RULE
     `s < x /\ x <= q * x ==> ~(s = q * x:num)`) THEN
    CONJ_TAC THENL
     [ALL_TAC;
      GEN_REWRITE_TAC LAND_CONV [ARITH_RULE `a = 1 * a`] THEN
      REWRITE_TAC[LE_MULT_RCANCEL] THEN
      ASM_SIMP_TAC[ARITH_RULE `~(q = 0) ==> 1 <= q`]] THEN
    MATCH_MP_TAC LET_TRANS THEN
    EXISTS_TAC `2 * xpell a (n - 1)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC(ARITH_RULE `a <= c /\ b <= c ==> a + b <= 2 * c`) THEN
      CONJ_TAC THEN MATCH_MP_TAC SPL_X_INCREASES_LE THEN
      ASM_REWRITE_TAC[] THENL
       [UNDISCH_TAC `~(n = 0)` THEN UNDISCH_TAC `~(j <= n:num)` THEN ARITH_TAC;
        UNDISCH_TAC `~(i = n:num)` THEN UNDISCH_TAC `i <= n:num` THEN
        ARITH_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN `n - 1 = (n - 2) + 1` SUBST1_TAC THENL
     [UNDISCH_TAC `~(n = 0)` THEN UNDISCH_TAC `~(n = 1)` THEN ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `n = (n - 2) + 2`
     (fun th -> GEN_REWRITE_TAC (RAND_CONV o ONCE_DEPTH_CONV) [th])
    THENL
     [UNDISCH_TAC `~(n = 0)` THEN UNDISCH_TAC `~(n = 1)` THEN ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[SPL_X_CLAUSES] THEN
    MATCH_MP_TAC(ARITH_RULE `z < x /\ 3 * x <= y ==> 2 * x < y - z`) THEN
    ASM_SIMP_TAC[SPL_X_INCREASES_LT; ARITH_RULE `n < n + 1`] THEN
    REWRITE_TAC[MULT_ASSOC; LE_MULT_RCANCEL] THEN DISJ1_TAC THEN
    UNDISCH_TAC `~(a = 1)` THEN UNDISCH_TAC `~(a = 0)` THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`a:num`; `n:num`; `j:num`] SPL_X_CONGRUENT_2NJ_NEG) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `q1:num` MP_TAC) THEN
  MP_TAC(SPECL [`a:num`; `n:num`; `i:num`] SPL_X_CONGRUENT_2NJ_NEG) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[LE_TRANS]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `q2:num` MP_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[IMP_IMP] THEN
  DISCH_THEN(MP_TAC o MATCH_MP (ARITH_RULE
   `(a = b) /\ (c = d) ==> (a + d = b + c:num)`)) THEN
  REWRITE_TAC[ARITH_RULE
    `((x + i) + q1 = q2 + y + q3 + i) <=> (x + q1 = y + q2 + q3:num)`] THEN
  DISCH_THEN(MP_TAC o MATCH_MP (ARITH_RULE
   `(x + q1 = y + q2) ==> y <= x ==> (x = y + (q2 - q1:num))`)) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC SPL_X_INCREASES_LE THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `i <= j:num` THEN ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[GSYM RIGHT_ADD_DISTRIB; GSYM RIGHT_SUB_DISTRIB] THEN
  ASM_CASES_TAC `(q2 + q) - q1 = 0` THENL
   [ASM_SIMP_TAC[ADD_CLAUSES; MULT_CLAUSES; SPL_X_INJ] THEN
    MATCH_MP_TAC(TAUT `(a ==> b) ==> (a ==> b \/ c)`) THEN
    UNDISCH_TAC `j <= 2 * n` THEN UNDISCH_TAC `i <= j:num` THEN ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `~a ==> a ==> b`) THEN
  MATCH_MP_TAC(ARITH_RULE
   `1 * xi <= qxn /\ 1 <= xj ==> ~(xi = xj + qxn)`) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC LE_MULT2 THEN
    ASM_REWRITE_TAC[ARITH_RULE `1 <= a <=> ~(a = 0)`] THEN
    MATCH_MP_TAC SPL_X_INCREASES_LE THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `~(i <= n:num)` THEN ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[GSYM(CONJUNCT1 SPL_X_CLAUSES)] THEN
  MATCH_MP_TAC SPL_X_INCREASES_LE THEN ASM_REWRITE_TAC[LE_0]);;

let SPL_STEP_DOWN_LEMMA_4_ASYM = prove
 (`!a i j n q.
        ~(a = 0) /\ ~(a = 1) /\
        0 < i /\ i <= n /\ j < 4 * n /\
        (xpell a i + q * xpell a n = xpell a j)
        ==> (j = i) \/ (j = 4 * n - i)`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `j <= 2 * n` THENL
   [MP_TAC(SPECL [`a:num`; `i:num`; `j:num`; `n:num`; `q:num`]
       SPL_STEP_DOWN_LEMMA) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `xpell a i + q * xpell a n = xpell a j` THEN
      SIMP_TAC[ADD_AC; MULT_AC] THEN DISCH_THEN(ASSUME_TAC o SYM) THEN
      SUBGOAL_THEN `xpell a i <= xpell a j` MP_TAC THENL
       [ASM_REWRITE_TAC[ONCE_REWRITE_RULE[ADD_SYM] LE_ADD]; ALL_TAC] THEN
      ONCE_REWRITE_TAC[TAUT `a ==> b <=> ~b ==> ~a`] THEN
      ASM_SIMP_TAC[SPL_X_INCREASES_LT; NOT_LE]; ALL_TAC] THEN
    ASM_SIMP_TAC[ARITH_RULE `0 < i ==> ~(i = 0)`]; ALL_TAC] THEN
  DISJ_CASES_TAC(SPECL [`i:num`; `4 * n - j`] LE_CASES) THEN
  (MP_TAC(SPECL [`a:num`; `n:num`; `2 * n - (4 * n - j)`]
                SPL_X_CONGRUENT_2NJ_POS) THEN
   MP_TAC(SPECL [`a:num`; `n:num`; `4 * n - j`] SPL_X_CONGRUENT_2NJ_NEG) THEN
   ASM_SIMP_TAC[ARITH_RULE `~(j <= 2 * n) ==> 4 * n - j <= 2 * n`] THEN
   ASM_SIMP_TAC[ARITH_RULE
     `j < 4 * n /\ ~(j <= 2 * n)
      ==> (2 * n + 2 * n - (4 * n - j) = j)`] THEN
   DISCH_THEN(X_CHOOSE_THEN `q1:num` ASSUME_TAC) THEN
   DISCH_THEN(X_CHOOSE_THEN `q2:num` MP_TAC) THEN
   FIND_ASSUM(SUBST1_TAC o SYM) `xpell a i + q * xpell a n = xpell a j` THEN
   UNDISCH_TAC
    `xpell a (2 * n - (4 * n - j)) + xpell a (4 * n - j) = q1 * xpell a n` THEN
   REWRITE_TAC[IMP_IMP] THEN
   DISCH_THEN(MP_TAC o MATCH_MP (ARITH_RULE
     `(a + b = c) /\ (d + a = e) ==> (b + e = c + d:num)`)))
  THENL
   [DISCH_THEN(MP_TAC o MATCH_MP (ARITH_RULE
     `(x + q1 = q2 + y + q3)
      ==> y <= x ==> (x = ((q2 + q3) - q1) + y:num)`));
    DISCH_THEN(MP_TAC o MATCH_MP (ARITH_RULE
     `(x + q1 = q2 + y + q3)
      ==> x <= y ==> (y = (q1 - (q2 + q3)) + x:num)`))] THEN
  REWRITE_TAC[GSYM RIGHT_SUB_DISTRIB; GSYM RIGHT_ADD_DISTRIB] THEN
  ASM_SIMP_TAC[SPL_X_INCREASES_LE] THEN DISCH_TAC THENL
   [MP_TAC(SPECL [`a:num`; `i:num`; `4 * n - j`; `n:num`; `(q1 + q) - q2:num`]
      SPL_STEP_DOWN_LEMMA) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `~(j <= 2 * n)` THEN ARITH_TAC;
      ALL_TAC] THEN
    ASM_SIMP_TAC[ARITH_RULE `0 < i ==> ~(i = 0)`] THEN
    DISCH_TAC THEN DISJ2_TAC THEN UNDISCH_TAC `j < 4 * n` THEN ARITH_TAC;
    MP_TAC(SPECL [`a:num`; `4 * n - j`; `i:num`; `n:num`; `q2:num - (q1 + q)`]
      SPL_STEP_DOWN_LEMMA) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `i <= n:num` THEN ARITH_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[SUB_EQ_0; GSYM NOT_LT] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    DISJ2_TAC THEN UNDISCH_TAC `j < 4 * n` THEN ARITH_TAC]);;

let SPL_STEP_DOWN_LEMMA_4 = prove
 (`!a i j n q1 q2.
        ~(a = 0) /\ ~(a = 1) /\
        0 < i /\ i <= n /\ j < 4 * n /\
        (xpell a i + q1 * xpell a n = xpell a j + q2 * xpell a n)
        ==> (j = i) \/ (j = 4 * n - i)`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `j < i:num` THENL
   [UNDISCH_TAC `xpell a i + q1 * xpell a n = xpell a j + q2 * xpell a n` THEN
    DISCH_THEN(MP_TAC o MATCH_MP (ARITH_RULE
      `(x + q1 = y + q2) ==> y < x ==> (x = y + (q2 - q1:num))`)) THEN
    ASM_SIMP_TAC[SPL_X_INCREASES_LT; GSYM RIGHT_SUB_DISTRIB] THEN
    ASM_CASES_TAC `q2 - q1 = 0` THENL
     [ASM_SIMP_TAC[MULT_CLAUSES; ADD_CLAUSES; SPL_X_INJ]; ALL_TAC] THEN
    MATCH_MP_TAC(TAUT `~a ==> a ==> b`) THEN
    DISCH_THEN(MP_TAC o MATCH_MP (ARITH_RULE
     `(i = j + q * n) ==> 1 <= j /\ 1 * n <= q * n ==> ~(i <= n)`)) THEN
    ASM_SIMP_TAC[SPL_X_INCREASES_LE] THEN
    ASM_SIMP_TAC[LE_MULT_RCANCEL;
                 ARITH_RULE `~(q2 - q1 = 0) ==> 1 <= q2 - q1`] THEN
    ONCE_REWRITE_TAC[GSYM(CONJUNCT1 SPL_X_CLAUSES)] THEN
    ASM_SIMP_TAC[SPL_X_INCREASES_LE; LE_0]; ALL_TAC] THEN
  MP_TAC(SPECL [`a:num`; `i:num`; `j:num`; `n:num`; `q1 - q2:num`]
               SPL_STEP_DOWN_LEMMA_4_ASYM) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[RIGHT_SUB_DISTRIB] THEN
  MATCH_MP_TAC(ARITH_RULE
   `(i + q1 = j + q2) /\ ~(j < i) ==> (i + q1 - q2 = j:num)`) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[NOT_LT]) THEN
  ASM_SIMP_TAC[NOT_LT; SPL_X_INCREASES_LE]);;

let SPL_STEP_DOWN_LEMMA_STRONG_ASYM = prove
 (`!a i j n c.
        ~(a = 0) /\ ~(a = 1) /\
        0 < i /\ i <= n /\
        (xpell a i + c * xpell a n = xpell a j)
        ==> (?q. j = i + 4 * n * q) \/
            (?q. j + i = 4 * n * q)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`j:num`; `4 * n`] DIVISION) THEN
  ABBREV_TAC `q = j DIV (4 * n)` THEN ABBREV_TAC `k = j MOD (4 * n)` THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `0 < i` THEN UNDISCH_TAC `i <= n:num` THEN ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o GSYM) THEN
  MP_TAC(SPECL [`a:num`; `q:num`; `n:num`; `k:num`]
    SPL_X_CONGRUENT_4MNJ_POS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `q1:num` MP_TAC) THEN
  SUBST1_TAC(ARITH_RULE `4 * q * n + k = q * 4 * n + k`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST_ALL_TAC THEN
  ASM_CASES_TAC `k < i:num` THENL
   [UNDISCH_TAC `xpell a i + c * xpell a n = q1 * xpell a n + xpell a k` THEN
    DISCH_THEN(MP_TAC o MATCH_MP (ARITH_RULE
     `(a + q1 = q2 + b) ==> b < a ==> (a = (q2 - q1) + b:num)`)) THEN
    ASM_SIMP_TAC[SPL_X_INCREASES_LT] THEN
    REWRITE_TAC[GSYM RIGHT_SUB_DISTRIB] THEN
    ASM_CASES_TAC `q1 - c = 0` THENL
     [ASM_SIMP_TAC[MULT_CLAUSES; ADD_CLAUSES; SPL_X_INJ] THEN
      DISCH_TAC THEN DISJ1_TAC THEN EXISTS_TAC `q:num` THEN
      FIRST_ASSUM(fun th -> GEN_REWRITE_TAC LAND_CONV [SYM th]) THEN
      REWRITE_TAC[ADD_AC; MULT_AC];
      MATCH_MP_TAC(TAUT `~a ==> a ==> b`) THEN
      MATCH_MP_TAC(ARITH_RULE
       `a <= b /\ 1 <= c ==> ~(a = b + c)`) THEN
      CONJ_TAC THENL
       [GEN_REWRITE_TAC LAND_CONV [ARITH_RULE `n = 1 * n`] THEN
        MATCH_MP_TAC LE_MULT2 THEN
        ASM_REWRITE_TAC[ARITH_RULE `1 <= n <=> ~(n = 0)`] THEN
        ASM_SIMP_TAC[SPL_X_INCREASES_LE; LT_IMP_LE];
        SUBST1_TAC(SYM(SPEC `a:num` (CONJUNCT1 SPL_X_CLAUSES))) THEN
        ASM_SIMP_TAC[SPL_X_INCREASES_LE; LE_0]]];
    MP_TAC(SPECL [`a:num`; `i:num`; `k:num`; `n:num`; `c - q1:num`]
                 SPL_STEP_DOWN_LEMMA_4_ASYM) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `xpell a i + c * xpell a n = q1 * xpell a n + xpell a k` THEN
      DISCH_THEN(MP_TAC o MATCH_MP (ARITH_RULE
       `(a + q1 = q2 + b) ==> ~(b < a) ==> (a + (q1 - q2)= b:num)`)) THEN
      REWRITE_TAC[GSYM RIGHT_SUB_DISTRIB] THEN
      DISCH_THEN MATCH_MP_TAC THEN REWRITE_TAC[NOT_LT] THEN
      MATCH_MP_TAC SPL_X_INCREASES_LE THEN ASM_REWRITE_TAC[GSYM NOT_LT];
      ALL_TAC] THEN
    DISCH_THEN DISJ_CASES_TAC THENL
     [DISJ1_TAC THEN EXISTS_TAC `q:num` THEN
      UNDISCH_THEN `q * 4 * n + k = j` (SUBST1_TAC o SYM) THEN
      ASM_REWRITE_TAC[MULT_AC; ADD_AC];
      DISJ2_TAC THEN EXISTS_TAC `q + 1` THEN
      UNDISCH_THEN `q * 4 * n + k = j` (SUBST1_TAC o SYM) THEN
      REWRITE_TAC[GSYM ADD_ASSOC; LEFT_ADD_DISTRIB; MULT_CLAUSES] THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(ARITH_RULE
       `(a' = a) /\ i <= b ==> (a + (b - i) + i = a' + b:num)`) THEN
      REWRITE_TAC[MULT_AC] THEN
      UNDISCH_TAC `i <= n:num` THEN ARITH_TAC]]);;

let SPL_STEP_DOWN_LEMMA_STRONG = prove
 (`!a i j n c1 c2.
        ~(a = 0) /\ ~(a = 1) /\ 0 < i /\ i <= n /\
        (xpell a i + c1 * xpell a n = xpell a j + c2 * xpell a n)
        ==> (?q. j = i + 4 * n * q) \/
            (?q. j + i = 4 * n * q)`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `j < i:num` THENL
   [UNDISCH_TAC `xpell a i + c1 * xpell a n = xpell a j + c2 * xpell a n` THEN
    DISCH_THEN(MP_TAC o MATCH_MP (ARITH_RULE
      `(x + q1 = y + q2) ==> y < x ==> (x = y + (q2 - q1:num))`)) THEN
    ASM_SIMP_TAC[SPL_X_INCREASES_LT; GSYM RIGHT_SUB_DISTRIB] THEN
    ASM_CASES_TAC `c2 - c1 = 0` THENL
     [ASM_SIMP_TAC[MULT_CLAUSES; ADD_CLAUSES; SPL_X_INJ] THEN
      DISCH_THEN(K ALL_TAC) THEN DISJ1_TAC THEN
      EXISTS_TAC `0` THEN REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES];
      ALL_TAC] THEN
    MATCH_MP_TAC(TAUT `~a ==> a ==> b`) THEN
    DISCH_THEN(MP_TAC o MATCH_MP (ARITH_RULE
     `(i = j + q * n) ==> 1 <= j /\ 1 * n <= q * n ==> ~(i <= n)`)) THEN
    ASM_SIMP_TAC[SPL_X_INCREASES_LE] THEN
    ASM_SIMP_TAC[LE_MULT_RCANCEL;
                 ARITH_RULE `~(q2 - q1 = 0) ==> 1 <= q2 - q1`] THEN
    ONCE_REWRITE_TAC[GSYM(CONJUNCT1 SPL_X_CLAUSES)] THEN
    ASM_SIMP_TAC[SPL_X_INCREASES_LE; LE_0]; ALL_TAC] THEN
  MP_TAC(SPECL [`a:num`; `i:num`; `j:num`; `n:num`; `c1 - c2:num`]
               SPL_STEP_DOWN_LEMMA_STRONG_ASYM) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[RIGHT_SUB_DISTRIB] THEN
  MATCH_MP_TAC(ARITH_RULE
   `(i + q1 = j + q2) /\ ~(j < i) ==> (i + q1 - q2 = j:num)`) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[NOT_LT]) THEN
  ASM_SIMP_TAC[NOT_LT; SPL_X_INCREASES_LE]);;

(* ------------------------------------------------------------------------- *)
(* Diophantine nature of the Y sequence.                                     *)
(* ------------------------------------------------------------------------- *)

let SPL_Y_DIOPH = prove
 (`~(a = 0) /\ ~(a = 1) /\ ~(y = 0)
   ==> ((y = ypell a k) <=>
        ?x u v r b p q s t c d.
                0 < r /\
                (x EXP 2 = (a EXP 2 - 1) * y EXP 2 + 1) /\
                (u EXP 2 = (a EXP 2 - 1) * v EXP 2 + 1) /\
                (s EXP 2 = (b EXP 2 - 1) * t EXP 2 + 1) /\
                (v = r * y EXP 2) /\
                (b = 1 + 4 * p * y) /\
                (b = a + q * u) /\
                (s = x + c * u) /\
                (t = k + 4 * d * y) /\
                k <= y)`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [ALL_TAC;
    DISCH_THEN(STRIP_ASSUME_TAC o GSYM) THEN
    MP_TAC(SPECL [`a:num`; `x:num`; `y:num`] SPL_SOLUTIONS_ARE_XY) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `i:num` (STRIP_ASSUME_TAC o GSYM)) THEN
    MP_TAC(SPECL [`a:num`; `u:num`; `v:num`] SPL_SOLUTIONS_ARE_XY) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `n:num` (STRIP_ASSUME_TAC o GSYM)) THEN
    SUBGOAL_THEN `~(b = 0)` ASSUME_TAC THENL
     [FIND_ASSUM(SUBST1_TAC o SYM) `1 + 4 * p * y = b` THEN
      REWRITE_TAC[ADD_EQ_0; ARITH_EQ]; ALL_TAC] THEN
    MP_TAC(SPECL [`b:num`; `s:num`; `t:num`] SPL_SOLUTIONS_ARE_XY) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `j:num` (STRIP_ASSUME_TAC o GSYM)) THEN
    SUBGOAL_THEN `y <= v:num` ASSUME_TAC THENL
     [FIND_ASSUM(SUBST1_TAC o SYM) `r * y EXP 2 = v` THEN
      REWRITE_TAC[EXP_2] THEN
      GEN_REWRITE_TAC LAND_CONV [ARITH_RULE `y = 1 * y`] THEN
      REWRITE_TAC[MULT_ASSOC; LE_MULT_RCANCEL] THEN DISJ1_TAC THEN
      ASM_REWRITE_TAC[ARITH_RULE `1 <= a <=> ~(a = 0)`; MULT_EQ_0] THEN
      ASM_SIMP_TAC[ARITH_RULE `0 < r ==> ~(r = 0)`]; ALL_TAC] THEN
    SUBGOAL_THEN `i <= n:num` ASSUME_TAC THENL
     [UNDISCH_TAC `y <= v:num` THEN
      FIND_ASSUM(SUBST1_TAC o SYM) `ypell a i = y` THEN
      FIND_ASSUM(SUBST1_TAC o SYM) `ypell a n = v` THEN
      ONCE_REWRITE_TAC[TAUT `a ==> b <=> ~b ==> ~a`] THEN
      ASM_SIMP_TAC[NOT_LE; SPL_Y_INCREASES_LT]; ALL_TAC] THEN
    MP_TAC(SPECL [`a:num`; `q:num`; `u:num`; `j:num`] SPL_X_CONGRUENT) THEN
    MAP_EVERY (FIND_ASSUM(fun th -> REWRITE_TAC[th]))
     [`~(a = 0)`; `a + q * u = b:num`] THEN
    DISCH_THEN(X_CHOOSE_THEN `q1:num` MP_TAC) THEN
    FIND_ASSUM SUBST1_TAC `xpell b j = s` THEN
    FIND_ASSUM(SUBST1_TAC o SYM) `x + c * u = s:num` THEN
    FIND_ASSUM(SUBST1_TAC o SYM) `xpell a i = x` THEN
    FIND_ASSUM(SUBST1_TAC o SYM) `xpell a n = u` THEN DISCH_TAC THEN
    SUBGOAL_THEN `~(i = 0)` ASSUME_TAC THENL
     [UNDISCH_TAC `~(y = 0)` THEN
      REWRITE_TAC[TAUT `~a ==> ~b <=> b ==> a`] THEN
      EXPAND_TAC "y" THEN
      FIND_ASSUM(fun th -> SIMP_TAC[SPL_Y_CLAUSES; th]) `~(a = 0)`;
      ALL_TAC] THEN
    SUBGOAL_THEN `(?q. j = i + 4 * n * q) \/ (?q. j + i = 4 * n * q)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC SPL_STEP_DOWN_LEMMA_STRONG THEN
      MAP_EVERY EXISTS_TAC [`a:num`; `c:num`; `q1:num`] THEN
      ASM_SIMP_TAC[ARITH_RULE `~(i = 0) ==> 0 < i`]; ALL_TAC] THEN
    MP_TAC(SPECL [`a:num`; `i:num`; `n:num`] SPL_Y2_DIVIDES) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o fst o EQ_IMP_RULE) THEN
    REWRITE_TAC[divides; LEFT_IMP_EXISTS_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `r:num`) THEN
    FIND_ASSUM(SUBST1_TAC o SYM) `r * y EXP 2 = v` THEN
    REWRITE_TAC[EQT_INTRO(SPEC_ALL MULT_SYM)] THEN
    DISCH_THEN(X_CHOOSE_THEN `d1:num` (ASSUME_TAC o SYM)) THEN
    UNDISCH_TAC `(?q. j = i + 4 * n * q) \/ (?q. j + i = 4 * n * q:num)` THEN
    UNDISCH_THEN `(i * y) * d1 = n:num` (SUBST1_TAC o SYM) THEN DISCH_TAC THEN
    SUBGOAL_THEN `(?q. j = i + q * 4 * ypell a i) \/
                  (?q. j + i = q * 4 * ypell a i)`
    MP_TAC THENL
     [FIRST_ASSUM(UNDISCH_TAC o check is_disj o concl) THEN
      REWRITE_TAC[OR_EXISTS_THM] THEN
      DISCH_THEN(X_CHOOSE_THEN `d2:num`
       (fun th -> EXISTS_TAC `i * d1 * d2:num` THEN MP_TAC th)) THEN
      FIND_ASSUM SUBST1_TAC `ypell a i = y` THEN REWRITE_TAC[MULT_AC];
      FIRST_X_ASSUM(K ALL_TAC o check (is_disj o concl)) THEN
      DISCH_TAC] THEN
    MP_TAC(SPECL [`b:num`; `j:num`] SPL_Y_N_MODA1) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `d3:num` MP_TAC) THEN
    FIND_ASSUM(SUBST1_TAC o SYM) `1 + 4 * p * y = b` THEN
    REWRITE_TAC[ADD_SUB2] THEN
    FIND_ASSUM(SUBST1_TAC o SYM) `k + 4 * d * y = t` THEN DISCH_TAC THEN
    FIND_ASSUM(SUBST1_TAC o SYM) `ypell a i = y` THEN AP_TERM_TAC THEN
    SUBGOAL_THEN `(?q1 q2. k + q1 * 4 * ypell a i = i + q2 * 4 * ypell a i) \/
                  (?q. i + k = q * 4 * ypell a i)`
    MP_TAC THENL
     [UNDISCH_TAC `(?q. j = i + q * 4 * ypell a i) \/
                   (?q. j + i = q * 4 * ypell a i)` THEN
      MATCH_MP_TAC(TAUT
       `(a1 ==> b1) /\ (a2 ==> b2) ==> a1 \/ a2 ==> b1 \/ b2`) THEN
      CONJ_TAC THEN DISCH_TAC THEN
      UNDISCH_TAC `k + 4 * d * y = d3 * 4 * p * y + j` THENL
       [FIRST_X_ASSUM(X_CHOOSE_THEN `d4:num` SUBST1_TAC) THEN
        DISCH_THEN(fun th ->
          EXISTS_TAC `d:num` THEN
          EXISTS_TAC `d3 * p + d4:num` THEN MP_TAC th) THEN
        FIND_ASSUM(SUBST1_TAC o SYM) `ypell a i = y` THEN
        REWRITE_TAC[RIGHT_ADD_DISTRIB] THEN
        REWRITE_TAC[MULT_AC] THEN REWRITE_TAC[ADD_AC];
        DISCH_THEN(MP_TAC o C AP_THM `i:num` o
          AP_TERM `(+):num->num->num`) THEN
        REWRITE_TAC[GSYM ADD_ASSOC] THEN
        FIRST_X_ASSUM(X_CHOOSE_THEN `d4:num` SUBST1_TAC) THEN
        DISCH_THEN(MP_TAC o MATCH_MP (ARITH_RULE
         `(k + q1 + i = q2) ==> (i + k = q2 - q1:num)`)) THEN
        DISCH_THEN SUBST1_TAC THEN
        FIND_ASSUM(SUBST1_TAC o SYM) `ypell a i = y` THEN
        REWRITE_TAC[GSYM RIGHT_ADD_DISTRIB; MULT_ASSOC;
                    GSYM RIGHT_SUB_DISTRIB] THEN
        REWRITE_TAC[GSYM MULT_ASSOC] THEN
        REWRITE_TAC[ARITH_RULE
         `(d3 * 4 * p + d4 * 4) - 4 * x =
          ((d3 * p + d4) - x) * 4`] THEN REWRITE_TAC[GSYM MULT_ASSOC] THEN
        EXISTS_TAC `(d3 * p + d4) - d:num` THEN REFL_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN `k <= ypell a i` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `i <= ypell a i` ASSUME_TAC THENL
     [MP_TAC(SPECL [`a:num`; `i:num`] SPL_Y_N_MODA1) THEN
      ASM_SIMP_TAC[LEFT_IMP_EXISTS_THM] THEN
      REWRITE_TAC[ONCE_REWRITE_RULE[ADD_SYM] LE_ADD]; ALL_TAC] THEN
    DISCH_THEN(DISJ_CASES_THEN MP_TAC) THENL
     [DISCH_THEN(X_CHOOSE_THEN `q4:num` (X_CHOOSE_THEN `q5:num` MP_TAC)) THEN
      REPEAT_TCL DISJ_CASES_THEN ASSUME_TAC
       (SPECL [`q4:num`; `q5:num`] LT_CASES)
      THENL
       [DISCH_THEN(MP_TAC o MATCH_MP (ARITH_RULE
         `(k + q4 = i + q5) ==> q4 < q5:num ==> (k = i + (q5 - q4))`)) THEN
        REWRITE_TAC[MULT_ASSOC; LT_MULT_RCANCEL; GSYM RIGHT_SUB_DISTRIB] THEN
        ASM_REWRITE_TAC[MULT_EQ_0; ARITH_EQ] THEN
        UNDISCH_TAC `k <= y:num` THEN
        MATCH_MP_TAC(TAUT `(a ==> ~b) ==> b ==> a ==> c`) THEN
        DISCH_THEN SUBST1_TAC THEN
        MATCH_MP_TAC(ARITH_RULE `1 * y < k * y ==> ~(i + k * y <= y)`) THEN
        ASM_REWRITE_TAC[LT_MULT_RCANCEL] THEN
        UNDISCH_TAC `q4 < q5:num` THEN ARITH_TAC;
        DISCH_THEN(MP_TAC o MATCH_MP (ARITH_RULE
         `(k + q4 = i + q5) ==> q5 < q4:num ==> (i = k + (q4 - q5))`)) THEN
        REWRITE_TAC[MULT_ASSOC; LT_MULT_RCANCEL; GSYM RIGHT_SUB_DISTRIB] THEN
        ASM_REWRITE_TAC[MULT_EQ_0; ARITH_EQ] THEN
        UNDISCH_TAC `i <= ypell a i` THEN
        MATCH_MP_TAC(TAUT `(a ==> ~b) ==> b ==> a ==> c`) THEN
        ASM_REWRITE_TAC[] THEN
        DISCH_THEN SUBST1_TAC THEN
        MATCH_MP_TAC(ARITH_RULE `1 * y < k * y ==> ~(i + k * y <= y)`) THEN
        ASM_REWRITE_TAC[LT_MULT_RCANCEL] THEN
        UNDISCH_TAC `q5 < q4:num` THEN ARITH_TAC;
        ASM_SIMP_TAC[EQ_ADD_RCANCEL]];
      DISCH_THEN(X_CHOOSE_THEN `q6:num` MP_TAC) THEN
      ASM_CASES_TAC `q6 = 0` THEN ASM_REWRITE_TAC[MULT_CLAUSES; ADD_EQ_0] THEN
      UNDISCH_TAC `k <= ypell a i` THEN UNDISCH_TAC `i <= ypell a i` THEN
      FIND_ASSUM SUBST1_TAC `ypell a i = y` THEN
      MATCH_MP_TAC(ARITH_RULE
       `2 * y < ay ==> i <= y ==> k <= y ==> (i + k = ay) ==> (i = k)`) THEN
      REWRITE_TAC[MULT_ASSOC; LT_MULT_RCANCEL] THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `~(q6 = 0)` THEN ARITH_TAC]] THEN
  DISCH_THEN(ASSUME_TAC o SYM) THEN ABBREV_TAC `x = xpell a k` THEN
  SUBGOAL_THEN `x EXP 2 = (a EXP 2 - 1) * y EXP 2 + 1` (ASSUME_TAC o SYM) THENL
   [MAP_EVERY EXPAND_TAC ["x"; "y"] THEN
    FIND_ASSUM(fun th -> SIMP_TAC[SPL_XY_ARE_SOLUTIONS; th]) `~(a = 0)`;
    ALL_TAC] THEN
  EXISTS_TAC `x:num` THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `m = 2 * k * ypell a k` THEN
  ABBREV_TAC `u = xpell a m` THEN ABBREV_TAC `v = ypell a m` THEN
  SUBGOAL_THEN `u EXP 2 = (a EXP 2 - 1) * v EXP 2 + 1` (ASSUME_TAC o SYM) THENL
   [MAP_EVERY EXPAND_TAC ["u"; "v"] THEN
    FIND_ASSUM(fun th -> SIMP_TAC[SPL_XY_ARE_SOLUTIONS; th]) `~(a = 0)`;
    ALL_TAC] THEN
  EXISTS_TAC `u:num` THEN EXISTS_TAC `v:num` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(y EXP 2) divides v` MP_TAC THENL
   [FIND_ASSUM(SUBST1_TAC o SYM) `ypell a m = v` THEN
    FIND_ASSUM(SUBST1_TAC o SYM) `ypell a k = y` THEN
    FIND_ASSUM(fun th -> SIMP_TAC[SPL_Y2_DIVIDES; th]) `~(a = 0)` THEN
    FIND_ASSUM(SUBST1_TAC o SYM) `2 * k * ypell a k = m` THEN
    REWRITE_TAC[divides] THEN EXISTS_TAC `2` THEN
    REWRITE_TAC[MULT_AC]; ALL_TAC] THEN
  REWRITE_TAC[divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:num` (ASSUME_TAC o SYM)) THEN
  EXISTS_TAC `r:num` THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `r = 0` THENL
   [UNDISCH_TAC `y EXP 2 * r = v` THEN ASM_REWRITE_TAC[MULT_CLAUSES] THEN
    DISCH_THEN(ASSUME_TAC o SYM) THEN REWRITE_TAC[LT_REFL] THEN
    UNDISCH_TAC `ypell a m = v` THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `m = 0` ASSUME_TAC THENL
     [UNDISCH_TAC `ypell a m = 0` THEN
      ONCE_REWRITE_TAC[GSYM(CONJUNCT1 SPL_Y_CLAUSES)] THEN
      FIND_ASSUM(fun th -> SIMP_TAC[SPL_Y_INJ; th]) `~(a = 0)` THEN
      REWRITE_TAC[SPL_Y_CLAUSES]; ALL_TAC] THEN
    SUBGOAL_THEN `k = 0` ASSUME_TAC THENL
     [UNDISCH_TAC `2 * k * ypell a k = m` THEN
      FIND_ASSUM(fun th -> REWRITE_TAC[th; MULT_EQ_0; ARITH_EQ]) `m = 0` THEN
      ONCE_REWRITE_TAC[GSYM(CONJUNCT1 SPL_Y_CLAUSES)] THEN
      FIND_ASSUM(fun th -> SIMP_TAC[SPL_Y_INJ; th]) `~(a = 0)` THEN
      REWRITE_TAC[SPL_Y_CLAUSES; EQ_SYM]; ALL_TAC] THEN
    UNDISCH_TAC `ypell a k = y` THEN ASM_REWRITE_TAC[SPL_Y_CLAUSES];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ARITH_RULE `~(r = 0) ==> 0 < r`] THEN
  SUBGOAL_THEN `ODD(u)` ASSUME_TAC THENL
   [UNDISCH_TAC `(a EXP 2 - 1) * v EXP 2 + 1 = u EXP 2` THEN
    DISCH_THEN(MP_TAC o AP_TERM `EVEN`) THEN
    REWRITE_TAC[EXP_2; EVEN_ADD; EVEN_MULT; ARITH_EVEN] THEN
    SUBGOAL_THEN `EVEN v` (fun th -> REWRITE_TAC[GSYM NOT_EVEN; th]) THEN
    FIND_ASSUM(SUBST1_TAC o SYM) `ypell a m = v` THEN
    MP_TAC(SPECL [`a:num`; `m:num`] SPL_Y_N_MOD2) THEN
    FIND_ASSUM(fun th -> SIMP_TAC[th; LEFT_IMP_EXISTS_THM]) `~(a = 0)` THEN
    FIND_ASSUM(SUBST1_TAC o SYM) `2 * k * ypell a k = m` THEN
    REWRITE_TAC[EVEN_ADD; EVEN_MULT; ARITH_EVEN]; ALL_TAC] THEN
  SUBGOAL_THEN `?b0 q6 q7. (b0 = 1 + q6 * 4 * y) /\ (b0 = a + q7 * u)`
  MP_TAC THENL
   [MATCH_MP_TAC CHINESE_REMAINDER THEN
    UNDISCH_TAC `ODD u` THEN
    ASM_CASES_TAC `u = 0` THEN ASM_REWRITE_TAC[ARITH_ODD] THEN
    DISCH_TAC THEN ASM_REWRITE_TAC[MULT_EQ_0; ARITH_EQ] THEN
    ONCE_REWRITE_TAC[COPRIME_SYM] THEN MATCH_MP_TAC COPRIME_MUL THEN
    CONJ_TAC THENL
     [SUBST1_TAC(SYM(NUM_REDUCE_CONV `2 * 2`)) THEN
      MATCH_MP_TAC COPRIME_MUL THEN REWRITE_TAC[] THEN
      MP_TAC(SPECL [`u:num`; `2`] PRIME_COPRIME) THEN REWRITE_TAC[PRIME_2] THEN
      MATCH_MP_TAC(TAUT `~b /\ (a ==> d) /\ (c ==> d)
                         ==> a \/ b \/ c ==> d`) THEN
      REPEAT CONJ_TAC THENL
       [UNDISCH_TAC `ODD u` THEN
        ONCE_REWRITE_TAC[TAUT `a ==> b <=> ~b ==> ~a`] THEN
        SIMP_TAC[divides; LEFT_IMP_EXISTS_THM; ODD_MULT; ARITH_ODD];
        ONCE_REWRITE_TAC[COPRIME_SYM] THEN SIMP_TAC[COPRIME_1];
        REWRITE_TAC[COPRIME_SYM]];
      MP_TAC(SPECL [`a:num`; `m:num`] SPL_XY_COPRIME) THEN
      ASM_REWRITE_TAC[] THEN
      FIND_ASSUM(SUBST1_TAC o SYM) `y EXP 2 * r = v` THEN
      REWRITE_TAC[coprime; EXP_2] THEN
      MESON_TAC[DIVIDES_RMUL; DIVIDES_LMUL]]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:num` (X_CHOOSE_THEN `p:num`
        (X_CHOOSE_THEN `q:num` (STRIP_ASSUME_TAC o GSYM)))) THEN
  MAP_EVERY EXISTS_TAC [`b:num`; `p:num`; `q:num`] THEN
  ONCE_REWRITE_TAC[ARITH_RULE `1 + 4 * p * y = 1 + p * 4 * y`] THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `s = xpell b k` THEN ABBREV_TAC `t = ypell b k` THEN
  EXISTS_TAC `s:num` THEN EXISTS_TAC `t:num` THEN
  SUBST1_TAC(ARITH_RULE `r * y EXP 2 = y EXP 2 * r`) THEN
  ASM_REWRITE_TAC[] THEN
  FIND_ASSUM(SUBST1_TAC o SYM) `xpell b k = s` THEN
  FIND_ASSUM(SUBST1_TAC o SYM) `ypell b k = t` THEN
  SUBGOAL_THEN `~(b = 0)` ASSUME_TAC THENL
   [UNDISCH_THEN `1 + p * 4 * y = b` (SUBST1_TAC o SYM) THEN
    ONCE_REWRITE_TAC[TAUT `~b ==> a ==> b ==> ~a`] THEN
    REWRITE_TAC[ADD_EQ_0; ARITH_EQ]; ALL_TAC] THEN
  FIND_ASSUM(fun th -> SIMP_TAC[SPL_XY_ARE_SOLUTIONS; th]) `~(b = 0)` THEN
  MP_TAC(SPECL [`a:num`; `q:num`; `u:num`; `k:num`] SPL_X_CONGRUENT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num` (ASSUME_TAC o SYM)) THEN
  EXISTS_TAC `c:num` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`b:num`; `k:num`] SPL_Y_N_MODA1) THEN
  FIND_ASSUM(SUBST1_TAC o SYM) `1 + p * 4 * y = b` THEN
  REWRITE_TAC[ADD_EQ_0; ADD_SUB2; ARITH_EQ] THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `q8:num` SUBST1_TAC) THEN
  EXISTS_TAC `q8 * p:num` THEN REWRITE_TAC[MULT_AC; ADD_AC] THEN
  MP_TAC(SPECL [`a:num`; `k:num`] SPL_Y_N_MODA1) THEN
  ASM_SIMP_TAC[LEFT_IMP_EXISTS_THM] THEN
  REWRITE_TAC[ONCE_REWRITE_RULE[ADD_SYM] LE_ADD]);;

(* ------------------------------------------------------------------------- *)
(* A ratio approaches a^n for large enough k.                                *)
(* ------------------------------------------------------------------------- *)

let SPL_BINOMIALISH_LEMMA = prove
 (`!m n. m EXP n * (m - n) <= m * (m - 1) EXP n`,
  GEN_TAC THEN INDUCT_TAC THEN
  REWRITE_TAC[EXP; SUB_0; MULT_CLAUSES; LE_REFL] THEN
  MATCH_MP_TAC LE_TRANS THEN
  EXISTS_TAC `(m - 1) * m EXP n * (m - n)` THEN CONJ_TAC THENL
   [REWRITE_TAC[GSYM MULT_ASSOC] THEN
    ONCE_REWRITE_TAC[AC MULT_AC `a * b * c = b * a * c:num`] THEN
    REWRITE_TAC[LE_MULT_LCANCEL] THEN DISJ2_TAC THEN
    REWRITE_TAC[LEFT_SUB_DISTRIB; RIGHT_SUB_DISTRIB; MULT_CLAUSES] THEN
    ONCE_REWRITE_TAC[ARITH_RULE `a - (b + c) = a - c - b:num`] THEN
    MATCH_MP_TAC(ARITH_RULE `c <= b ==> a - b <= a - c:num`) THEN ARITH_TAC;
    GEN_REWRITE_TAC RAND_CONV
     [AC MULT_AC `m * (m - 1) * n = (m - 1) * m * n`] THEN
    ASM_REWRITE_TAC[LE_MULT_LCANCEL]]);;

let SPL_XY_EXP_LEMMA = prove
 (`!a k n.
        ~(a = 0) /\
        2 * n * a EXP n < k
        ==> abs(&(ypell (a * k) (n + 1)) / &(ypell k (n + 1)) - &a pow n)
            < &1 / &2`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(k = 0)` ASSUME_TAC THENL
   [FIRST_ASSUM(ACCEPT_TAC o MATCH_MP (ARITH_RULE
     `a < k ==> ~(k = 0)`)); ALL_TAC] THEN
  SUBGOAL_THEN `0 < ypell k (n + 1)` ASSUME_TAC THENL
   [SUBST1_TAC(SYM(SPEC `k:num` (CONJUNCT1 SPL_Y_CLAUSES))) THEN
    ASM_SIMP_TAC[SPL_Y_INCREASES_LT; ARITH_RULE `0 < n + 1`];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LT_LCANCEL_IMP THEN
  EXISTS_TAC `abs(&(ypell k (n + 1)))` THEN
  REWRITE_TAC[GSYM REAL_ABS_MUL; REAL_SUB_LDISTRIB] THEN
  ASM_SIMP_TAC[REAL_ABS_NUM; REAL_LT_IMP_NZ;
               REAL_OF_NUM_LT; REAL_DIV_LMUL] THEN
  REWRITE_TAC[real_div; REAL_MUL_LID; REAL_MUL_ASSOC] THEN
  SIMP_TAC[GSYM real_div; REAL_OF_NUM_LT; ARITH; REAL_LT_RDIV_EQ] THEN
  MATCH_MP_TAC(REAL_ARITH
   `!lx ly ux uy.
        lx <= x /\ x <= ux /\ ly <= y /\ y <= uy /\
        &2 * uy < &2 * lx + d /\ &2 * ux < &2 * ly + d
        ==> abs(x - y) * &2 < d`) THEN
  MAP_EVERY EXISTS_TAC
   [`&((2 * a * k - 1) EXP n)`; `&((2 * k - 1) EXP n) * &a pow n`;
    `&((2 * a * k) EXP n)`; `&((2 * k) EXP n) * &a pow n`] THEN
  ASM_SIMP_TAC[REAL_OF_NUM_LE; SPL_Y_LOWERBOUND; SPL_Y_UPPERBOUND;
               REAL_LE_RMUL_EQ; REAL_POW_LT; REAL_OF_NUM_LT;
               ARITH_RULE `~(a = 0) ==> 0 < a`] THEN
  REWRITE_TAC[REAL_OF_NUM_ADD; REAL_OF_NUM_POW; REAL_OF_NUM_MUL] THEN
  REWRITE_TAC[REAL_OF_NUM_LT] THEN
  MATCH_MP_TAC(ARITH_RULE
   `!x:num. x <= c /\ a < b + x /\ d < e + x ==> a < b + c /\ d < e + c`) THEN
  EXISTS_TAC `(2 * k - 1) EXP n` THEN REWRITE_TAC[SPL_Y_LOWERBOUND] THEN
  REWRITE_TAC[GSYM MULT_EXP; GSYM MULT_ASSOC] THEN
  REWRITE_TAC[RIGHT_SUB_DISTRIB; GSYM MULT_ASSOC] THEN
  SUBST1_TAC(AC MULT_AC `2 * k * a = 2 * a * k`) THEN
  REWRITE_TAC[MULT_CLAUSES] THEN
  MATCH_MP_TAC(ARITH_RULE
   `b' <= b /\ a < b' + c ==> a < b + c /\ a < b' + c:num`) THEN
  CONJ_TAC THENL
   [REWRITE_TAC[LE_MULT_LCANCEL] THEN DISJ2_TAC THEN
    SPEC_TAC(`n:num`,`m:num`) THEN
    INDUCT_TAC THEN REWRITE_TAC[CONJUNCT1 EXP; LE_REFL] THEN
    REWRITE_TAC[EXP_MONO_LE; NOT_SUC] THEN
    UNDISCH_TAC `~(a = 0)` THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBST1_TAC(AC MULT_AC `2 * a * k = 2 * k * a`) THEN
  GEN_REWRITE_TAC (RAND_CONV o LAND_CONV o RAND_CONV o LAND_CONV o RAND_CONV)
   [ARITH_RULE `a = 1 * a`] THEN
  REWRITE_TAC[MULT_ASSOC; GSYM RIGHT_SUB_DISTRIB] THEN
  REWRITE_TAC[MULT_EXP] THEN
  REWRITE_TAC[ARITH_RULE `2 * e * a + e = (2 * a + 1) * e`] THEN
  REWRITE_TAC[GSYM MULT_EXP; GSYM MULT_ASSOC] THEN
  SUBST1_TAC(AC MULT_AC `2 * k * a = a * 2 * k`) THEN
  ONCE_REWRITE_TAC[MULT_EXP] THEN REWRITE_TAC[MULT_ASSOC] THEN
  SUBGOAL_THEN `(2 * k) * (2 * a EXP n) * (2 * k) EXP n <
                (2 * k) * (2 * a EXP n + 1) * (2 * k - 1) EXP n`
  MP_TAC THENL
   [ALL_TAC; ASM_SIMP_TAC[LT_MULT_LCANCEL; MULT_EQ_0; ARITH_EQ]] THEN
  GEN_REWRITE_TAC RAND_CONV
   [AC MULT_AC `(2 * k) * l * m = l * (2 * k) * m`] THEN
  MATCH_MP_TAC LTE_TRANS THEN
  EXISTS_TAC `(2 * a EXP n + 1) * (2 * k) EXP n * (2 * k - n)` THEN
  CONJ_TAC THENL
   [ALL_TAC; REWRITE_TAC[LE_MULT_LCANCEL; SPL_BINOMIALISH_LEMMA]] THEN
  REWRITE_TAC[ARITH_RULE
   `(2 * k) * (2 * an) * tkn < a2na * tkn * kmn <=>
    tkn * 4 * k * an < tkn * a2na * kmn`] THEN
  ASM_SIMP_TAC[LT_MULT_LCANCEL; EXP_EQ_0; MULT_EQ_0; ARITH_EQ] THEN
  REWRITE_TAC[LEFT_SUB_DISTRIB] THEN
  MATCH_MP_TAC(ARITH_RULE `a + b < c ==> a < c - b:num`) THEN
  REWRITE_TAC[LEFT_ADD_DISTRIB; RIGHT_ADD_DISTRIB; MULT_CLAUSES] THEN
  REWRITE_TAC[GSYM MULT_ASSOC] THEN
  REWRITE_TAC[ARITH_RULE `4 * k * an + x < 2 * an * 2 * k + y <=> x < y`] THEN
  ONCE_REWRITE_TAC[AC MULT_AC `2 * a * n = 2 * n * a`] THEN
  UNDISCH_TAC `2 * n * a EXP n < k` THEN
  MATCH_MP_TAC(ARITH_RULE
   `n * 1 <= x ==> 2 * x < k ==> 2 * x + n < 2 * k`) THEN
  ASM_REWRITE_TAC[LE_MULT_LCANCEL; ARITH_RULE `1 <= n <=> ~(n = 0)`] THEN
  ASM_REWRITE_TAC[EXP_EQ_0]);;

let SPL_ABS_LT_REPRESENTATION = prove
 (`!x y z.
    ~(y = 0)
    ==> (abs(&x / &y - &z) < &1 / &2 <=>
         4 * x EXP 2 + 4 * (y * z) EXP 2 < 8 * x * y * z + y EXP 2)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC `&4 * (&x / &y - &z) pow 2 < &1` THEN CONJ_TAC THENL
   [SIMP_TAC[REAL_LT_RDIV_EQ; REAL_OF_NUM_LT; ARITH] THEN
    SUBST1_TAC(SYM(REAL_RAT_REDUCE_CONV `&2 * &2`)) THEN
    REWRITE_TAC[GSYM REAL_POW_2; GSYM REAL_POW_MUL] THEN
    ONCE_REWRITE_TAC[GSYM REAL_POW2_ABS] THEN
    REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_NUM] THEN EQ_TAC THENL
     [GEN_REWRITE_TAC (RAND_CONV o RAND_CONV)
       [SYM(REAL_RAT_REDUCE_CONV `&1 pow 2`)] THEN
      GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [REAL_MUL_SYM] THEN
      SIMP_TAC[ARITH_EQ; REAL_POW_LT2; REAL_LE_MUL; REAL_POS; REAL_ABS_POS];
      ONCE_REWRITE_TAC[TAUT `a ==> b <=> ~b ==> ~a`] THEN
      REWRITE_TAC[REAL_NOT_LT] THEN
      GEN_REWRITE_TAC (RAND_CONV o LAND_CONV)
       [SYM(REAL_RAT_REDUCE_CONV `&1 pow 2`)] THEN
      GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [REAL_MUL_SYM] THEN
      SIMP_TAC[ARITH_EQ; REAL_POW_LE2; REAL_LE_MUL; REAL_POS; REAL_ABS_POS]];
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC `&4 * (&x - &y * &z) pow 2 < &y pow 2` THEN CONJ_TAC THENL
   [GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [GSYM REAL_POW2_ABS] THEN
    REWRITE_TAC[GSYM REAL_ABS_POW] THEN
    GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [GSYM REAL_MUL_LID] THEN
    ASM_SIMP_TAC[GSYM REAL_LT_LDIV_EQ; GSYM REAL_ABS_NZ; REAL_POW_EQ_0;
                 ARITH_EQ; REAL_OF_NUM_EQ] THEN
    REWRITE_TAC[REAL_ABS_POW; REAL_POW2_ABS] THEN
    REWRITE_TAC[real_div; GSYM REAL_MUL_ASSOC] THEN
    REWRITE_TAC[GSYM real_div; GSYM REAL_POW_DIV] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[real_div; REAL_SUB_RDISTRIB; GSYM REAL_MUL_ASSOC] THEN
    AP_TERM_TAC THEN
    ASM_SIMP_TAC[GSYM real_div; REAL_DIV_LMUL; REAL_OF_NUM_EQ]; ALL_TAC] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_LT; GSYM REAL_OF_NUM_ADD;
              GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_POW] THEN
  REWRITE_TAC[REAL_POW_2] THEN REAL_ARITH_TAC);;

let SPL_Y_EQ_0 = prove
 (`!a n. ~(a = 0) ==> ((ypell a n = 0) <=> (n = 0))`,
  REPEAT STRIP_TAC THEN
  SUBST1_TAC(SYM(SPEC `a:num` (CONJUNCT1 SPL_Y_CLAUSES))) THEN
  ASM_SIMP_TAC[SPL_Y_INJ] THEN REWRITE_TAC[SPL_Y_CLAUSES]);;

let SPL_XY_EXP = prove
 (`~(a = 0)
   ==> ((a EXP n = p) <=>
        ?k x y z. (ypell (a * k) (n + 1) = x) /\
                  (ypell k (n + 1) = y) /\
                  (ypell a (n + 1) = z) /\
                  2 * n * z < k /\
                  4 * x EXP 2 + 4 * (y * p) EXP 2 < 8 * x * y * p + y EXP 2)`,
  let lemma1 = prove
   (`(?x y z. (a:num = x) /\ (b:num = y) /\ (c:num = z) /\ P x y z) <=>
     P a b c`,
    MESON_TAC[])
  and lemma2 =
    CONV_RULE(RAND_CONV(ONCE_DEPTH_CONV SYM_CONV))
             (SPEC_ALL SPL_ABS_LT_REPRESENTATION) in
  REPEAT STRIP_TAC THEN REWRITE_TAC[lemma1] THEN
  GEN_REWRITE_TAC (RAND_CONV o BINDER_CONV o LAND_CONV)
    [ARITH_RULE `n < k <=> n < k /\ ~(k = 0)`] THEN
  ONCE_REWRITE_TAC[TAUT `a /\ b <=> ~(a ==> ~b)`] THEN
  ASM_SIMP_TAC[lemma2; SPL_Y_EQ_0; ADD_EQ_0; ARITH_EQ] THEN
  REWRITE_TAC[NOT_IMP] THEN
  REWRITE_TAC[ARITH_RULE `n < k /\ ~(k = 0) <=> n < k`] THEN
  EQ_TAC THENL
   [DISCH_THEN(SUBST1_TAC o SYM) THEN
    EXISTS_TAC `2 * n * ypell a (n + 1) + 1` THEN
    REWRITE_TAC[ARITH_RULE `c < c + 1`; GSYM REAL_OF_NUM_POW] THEN
    MATCH_MP_TAC SPL_XY_EXP_LEMMA THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(ARITH_RULE `a <= b ==> 2 * a < 2 * b + 1`) THEN
    REWRITE_TAC[LE_MULT_LCANCEL] THEN DISJ2_TAC THEN
    MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `(2 * a - 1) EXP n` THEN
    REWRITE_TAC[SPL_Y_LOWERBOUND] THEN
    SPEC_TAC(`n:num`,`n:num`) THEN INDUCT_TAC THEN
    REWRITE_TAC[CONJUNCT1 EXP; LE_REFL; EXP_MONO_LE; NOT_SUC] THEN
    UNDISCH_TAC `~(a = 0)` THEN ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:num` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  MP_TAC(SPECL [`a:num`; `k:num`; `n:num`] SPL_XY_EXP_LEMMA) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (ARITH_RULE
     `2 * a < k ==> b <= a ==> 2 * b < k`)) THEN
    REWRITE_TAC[LE_MULT_LCANCEL] THEN DISJ2_TAC THEN
    MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `(2 * a - 1) EXP n` THEN
    REWRITE_TAC[SPL_Y_LOWERBOUND] THEN
    SPEC_TAC(`n:num`,`n:num`) THEN INDUCT_TAC THEN
    REWRITE_TAC[CONJUNCT1 EXP; LE_REFL; EXP_MONO_LE; NOT_SUC] THEN
    UNDISCH_TAC `~(a = 0)` THEN ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[IMP_IMP] THEN
  DISCH_THEN(MP_TAC o MATCH_MP (REAL_ARITH
   `abs(x - a) < e1 /\ abs(x - b) < e2 ==> abs(a - b) < e1 + e2`)) THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN
  DISCH_THEN(MP_TAC o MATCH_MP (REAL_ARITH
   `abs(a - b) < &1
    ==> a + &1 <= b \/ (a = b) \/ b + &1 <= a ==> (a = b)`)) THEN
  REWRITE_TAC[REAL_OF_NUM_POW; REAL_OF_NUM_ADD;
              REAL_OF_NUM_EQ; REAL_OF_NUM_LE] THEN
  DISCH_THEN MATCH_MP_TAC THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Lemmas.                                                                   *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Combining theorems for conjunction and disjunction.                       *)
(* ------------------------------------------------------------------------- *)

let SPL_DIOPH_CONJ = prove
 (`(x1 = x2) /\ (y1 = y2) <=>
   (x1 * x1 + x2 * x2 + y1 * y1 + y2 * y2 = 2 * x1 * x2 + 2 * y1 * y2)`,
  REWRITE_TAC[GSYM REAL_OF_NUM_EQ;
    GSYM REAL_OF_NUM_ADD; GSYM REAL_OF_NUM_MUL] THEN
  ONCE_REWRITE_TAC[GSYM REAL_SUB_0] THEN
  REWRITE_TAC[GSYM REAL_SOS_EQ_0] THEN
  REWRITE_TAC[REAL_POW_2] THEN REAL_ARITH_TAC);;

let SPL_DIOPH_DISJ = prove
 (`(x1 = x2) \/ (y1 = y2:num) <=>
   (x1 * y1 + x2 * y2 = x1 * y2 + x2 * y1)`,
  REWRITE_TAC[GSYM REAL_OF_NUM_EQ;
    GSYM REAL_OF_NUM_ADD; GSYM REAL_OF_NUM_MUL] THEN
  ONCE_REWRITE_TAC[GSYM REAL_SUB_0] THEN
  REWRITE_TAC[GSYM REAL_ENTIRE] THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Inequalities.                                                             *)
(* ------------------------------------------------------------------------- *)

let SPL_DIOPH_LE = prove
 (`x <= y <=> ?d:num. x + d = y`,
  REWRITE_TAC[LE_EXISTS] THEN
  AP_TERM_TAC THEN ABS_TAC THEN
  REWRITE_TAC[ADD_AC; EQ_SYM_EQ]);;

let SPL_DIOPH_LT = prove
 (`x < y <=> ?d. x + d + 1 = y`,
  REWRITE_TAC[LT_EXISTS] THEN
  REWRITE_TAC[ADD1] THEN
  AP_TERM_TAC THEN ABS_TAC THEN
  REWRITE_TAC[ADD_AC; EQ_SYM_EQ]);;

let SPL_DIOPH_NE = prove
 (`~(x = y) <=> x < y \/ y < x:num`,
  ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Exponentiation (from the Pell stuff).                                     *)
(* ------------------------------------------------------------------------- *)

let SPL_Y_0 = prove
 (`!k. ypell 0 k = if k = 1 then 1 else 0`,
  INDUCT_TAC THEN REWRITE_TAC[SPL_Y_CLAUSES; ARITH_EQ] THEN
  SPEC_TAC(`k:num`,`k:num`) THEN
  INDUCT_TAC THEN REWRITE_TAC[SPL_Y_CLAUSES; ARITH] THEN
  REWRITE_TAC[ARITH_RULE `SUC(SUC n) = n + 2`; SPL_Y_CLAUSES; ARITH] THEN
  REWRITE_TAC[MULT_CLAUSES; SUB_0; ARITH_RULE `~(k + 2 = 1)`]);;

let SPL_Y_0_TRIV = prove
 (`!k. (ypell 0 k = 0) <=> ~(k = 1)`,
  GEN_TAC THEN REWRITE_TAC[SPL_Y_0] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[ARITH_EQ]);;

let PELL_DIOPH_Y = prove
 (`!a k y:num.
        ypell a k = y <=>
        (a = 0) /\ (k = 1) /\ (y = 1) \/
        (a = 0) /\ ~(k = 1) /\ (y = 0) \/
        (k = 0) /\ (y = 0) \/
        (a = 1) /\ (y = k) \/
        ~(a = 0) /\ ~(k = 0) /\ ~(a = 1) /\ ~(y = 0) /\
        ?x u v r b p q s t c d.
                0 < r /\
                (x EXP 2 = (a EXP 2 - 1) * y EXP 2 + 1) /\
                (u EXP 2 = (a EXP 2 - 1) * v EXP 2 + 1) /\
                (s EXP 2 = (b EXP 2 - 1) * t EXP 2 + 1) /\
                (v = r * y EXP 2) /\
                (b = 1 + 4 * p * y) /\
                (b = a + q * u) /\
                (s = x + c * u) /\
                (t = k + 4 * d * y) /\
                k <= y`,
  REPEAT GEN_TAC THEN
  ASM_CASES_TAC `a = 0` THENL
   [ASM_CASES_TAC `y = 0` THENL
     [ASM_REWRITE_TAC[SPL_Y_0_TRIV; ARITH_EQ] THEN ARITH_TAC; ALL_TAC] THEN
    ASM_CASES_TAC `k = 0` THEN ASM_REWRITE_TAC[SPL_Y_CLAUSES; ARITH_EQ] THEN
    ASM_REWRITE_TAC[ARITH_EQ] THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES] THEN
    REWRITE_TAC[EXP_2; MULT_EQ_1] THEN
    REWRITE_TAC[SPL_Y_0] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[EQ_SYM_EQ]; ALL_TAC] THEN
  ASM_REWRITE_TAC[ARITH_EQ] THEN
  ASM_CASES_TAC `k = 0` THEN ASM_REWRITE_TAC[SPL_Y_CLAUSES] THENL
   [REWRITE_TAC[EQ_SYM_EQ] THEN CONV_TAC(EQT_INTRO o TAUT); ALL_TAC] THEN
  ASM_CASES_TAC `a = 1` THEN ASM_REWRITE_TAC[SPL_Y_DEGENERATE] THENL
   [REWRITE_TAC[EQ_SYM_EQ]; ALL_TAC] THEN
  ASM_CASES_TAC `y = 0` THEN ASM_SIMP_TAC[SPL_Y_EQ_0] THEN
  GEN_REWRITE_TAC LAND_CONV [EQ_SYM_EQ] THEN ASM_SIMP_TAC[SPL_Y_DIOPH]);;

let PELL_DIOPH_EXP = prove
 (`!m n p:num.
        m EXP n = p <=>
        (m = 0) /\ (n = 0) /\ (p = 1) \/
        (m = 0) /\ ~(n = 0) /\ (p = 0) \/
        ~(m = 0) /\
        ?k x y z. (ypell (m * k) (n + 1) = x) /\
                  (ypell k (n + 1) = y) /\
                  (ypell m (n + 1) = z) /\
                  2 * n * z < k /\
                  4 * x EXP 2 + 4 * (y * p) EXP 2 < 8 * x * y * p + y EXP 2`,
  REPEAT GEN_TAC THEN
  ASM_CASES_TAC `m = 0` THEN ASM_REWRITE_TAC[ARITH_EQ] THENL
   [SPEC_TAC(`n:num`,`n:num`) THEN INDUCT_TAC THEN
    REWRITE_TAC[EXP; MULT_CLAUSES; ADD_CLAUSES; NOT_SUC] THEN
    REWRITE_TAC[EQ_SYM_EQ]; ALL_TAC] THEN
  ASM_SIMP_TAC[SPL_XY_EXP]);;

let SPL_DIOPH_EXP =
  let th1 = REWRITE_RULE[PELL_DIOPH_Y] PELL_DIOPH_EXP in
  let th2 = REWRITE_RULE[EXP_2] th1 in
  let th3 = REWRITE_RULE[SPL_DIOPH_NE; SPL_DIOPH_LT; SPL_DIOPH_LE] th2 in
  let th4 = REWRITE_RULE[ADD_CLAUSES; ARITH_EQ; ADD_EQ_0;
    ARITH_RULE `(n + 1 = 1) = (n = 0)`; ADD_ASSOC;
    EQ_ADD_RCANCEL] th3 in
  let th5 = REWRITE_RULE[GSYM ADD_ASSOC] th4 in
  REWRITE_RULE
   [OR_EXISTS_THM; LEFT_OR_EXISTS_THM; RIGHT_OR_EXISTS_THM;
    LEFT_AND_EXISTS_THM; RIGHT_AND_EXISTS_THM] th5;;

(* ------------------------------------------------------------------------- *)
(* Diophantine sets of assignments: equations and inequalities of terms,     *)
(* intersection, union, existential quantification, substitution,            *)
(* finiteness of the support, and exponentiation.                            *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Merging two assignments (even and odd variables) and substitution.        *)
(* ------------------------------------------------------------------------- *)

let sna_merge = new_definition
 `sna_merge (v:num->A) (w:num->A) =
        \i. if EVEN i then v(i DIV 2) else w(i DIV 2)`;;

let SNA_MERGE = prove
 (`!v w:num->A i.
        sna_merge v w i = if EVEN i then v(i DIV 2) else w(i DIV 2)`,
  REWRITE_TAC[sna_merge]);;

let SNA_MERGE_EVEN = prove
 (`!v w:num->A i. sna_merge v w (2 * i) = v i`,
  REWRITE_TAC[SNA_MERGE; EVEN_DOUBLE; HALF_DOUBLE]);;

let SNA_MERGE_ODD = prove
 (`!v w:num->A i. sna_merge v w (2 * i + 1) = w i`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[SNA_MERGE; EVEN_ADD; EVEN_DOUBLE; ARITH_EVEN] THEN
  AP_TERM_TAC THEN MATCH_MP_TAC DIV_UNIQ THEN EXISTS_TAC `1` THEN
  ARITH_TAC);;

let SNA_MERGE_1 = prove
 (`!v w:num->A. sna_merge v w 1 = w 0`,
  MESON_TAC[SNA_MERGE_ODD; ARITH_RULE `1 = 2 * 0 + 1`]);;

let SNA_NDIOPHANTINE = prove
 (`!s. ndiophantine s <=>
       ?p q. !v. v IN s <=>
                 ?w. nval (sna_merge v w) p = nval (sna_merge v w) q`,
  REWRITE_TAC[ndiophantine; sna_merge]);;

let sna_subst = define
 `(sna_subst (f:num->nterm) (Nvar i) = f i) /\
  (sna_subst f (Nconst n) = Nconst n) /\
  (sna_subst f (Nadd s t) = Nadd (sna_subst f s) (sna_subst f t)) /\
  (sna_subst f (Nmul s t) = Nmul (sna_subst f s) (sna_subst f t))`;;

let SNA_NVAL_SUBST = prove
 (`!f v t. nval v (sna_subst f t) = nval (\i. nval v (f i)) t`,
  GEN_TAC THEN GEN_TAC THEN MATCH_MP_TAC nterm_INDUCT THEN
  SIMP_TAC[sna_subst; nval]);;

let SNA_NVAL_DOUBLE = prove
 (`!v w t. nval (sna_merge v w) (sna_subst (\i. Nvar(2 * i)) t) = nval v t`,
  REWRITE_TAC[SNA_NVAL_SUBST; nval; SNA_MERGE_EVEN; ETA_AX]);;

let SNA_NVAL_SPLIT = prove
 (`!v w t.
        nval (sna_merge v w)
             (sna_subst (sna_merge (\i. Nvar(2 * i))
                                   (\j. Nvar(2 * (2 * j) + 1))) t) =
        nval (sna_merge v (\j. w(2 * j))) t /\
        nval (sna_merge v w)
             (sna_subst (sna_merge (\i. Nvar(2 * i))
                                   (\j. Nvar(2 * (2 * j + 1) + 1))) t) =
        nval (sna_merge v (\j. w(2 * j + 1))) t`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SNA_NVAL_SUBST] THEN
  CONJ_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; SNA_MERGE] THEN GEN_TAC THEN
  COND_CASES_TAC THEN REWRITE_TAC[nval; SNA_MERGE_EVEN; SNA_MERGE_ODD]);;

let SNA_NVAL_SHIFT = prove
 (`!v w x t.
        nval (sna_merge v w)
             (sna_subst (sna_merge (\i. if i = x then Nvar 1 else Nvar(2 * i))
                                   (\j. Nvar(2 * (j + 1) + 1))) t) =
        nval (sna_merge (\i. if i = x then w 0 else v i) (\j. w(j + 1))) t`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SNA_NVAL_SUBST] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; SNA_MERGE] THEN GEN_TAC THEN
  COND_CASES_TAC THEN REWRITE_TAC[nval; SNA_MERGE_EVEN; SNA_MERGE_ODD] THEN
  COND_CASES_TAC THEN REWRITE_TAC[nval; SNA_MERGE_EVEN; SNA_MERGE_1]);;

let SNA_NVAL_INST = prove
 (`!v w (f:num->nterm) t.
        nval (sna_merge v w)
             (sna_subst (sna_merge (\i. sna_subst (\k. Nvar(2 * k)) (f i))
                                   (\j. Nvar(2 * j + 1))) t) =
        nval (sna_merge (\i. nval v (f i)) w) t`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SNA_NVAL_SUBST] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; SNA_MERGE] THEN GEN_TAC THEN
  COND_CASES_TAC THEN
  REWRITE_TAC[nval; SNA_MERGE_EVEN; SNA_MERGE_ODD; SNA_NVAL_SUBST; ETA_AX]);;

(* ------------------------------------------------------------------------- *)
(* Two equations as one (Examples/pell.ml, DIOPH_CONJ and DIOPH_DISJ).       *)
(* ------------------------------------------------------------------------- *)

let SNA_CONJ_EQ = prove
 (`!a b c d:num.
        a * a + b * b + c * c + d * d = 2 * (a * b) + 2 * (c * d) <=>
        a = b /\ c = d`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_EQ; GSYM REAL_OF_NUM_ADD;
              GSYM REAL_OF_NUM_MUL] THEN
  ONCE_REWRITE_TAC[GSYM REAL_SUB_0] THEN
  REWRITE_TAC[GSYM REAL_SOS_EQ_0] THEN REAL_ARITH_TAC);;

let SNA_DISJ_EQ = prove
 (`!a b c d:num. a * c + b * d = a * d + b * c <=> a = b \/ c = d`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_EQ; GSYM REAL_OF_NUM_ADD;
              GSYM REAL_OF_NUM_MUL] THEN
  ONCE_REWRITE_TAC[GSYM REAL_SUB_0] THEN
  REWRITE_TAC[GSYM REAL_ENTIRE] THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Splitting and shifting systems of unknowns.                               *)
(* ------------------------------------------------------------------------- *)

let SNA_EXISTS_SPLIT = prove
 (`!P Q. ((?w1:num->num. P w1) /\ (?w2. Q w2) <=>
          ?w. P (\j. w(2 * j)) /\ Q (\j. w(2 * j + 1))) /\
         ((?w1:num->num. P w1) \/ (?w2. Q w2) <=>
          ?w. P (\j. w(2 * j)) \/ Q (\j. w(2 * j + 1)))`,
  REPEAT GEN_TAC THEN CONJ_TAC THEN EQ_TAC THENL
   [DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `w1:num->num`)
                               (X_CHOOSE_TAC `w2:num->num`)) THEN
    EXISTS_TAC `sna_merge (w1:num->num) w2` THEN
    ASM_REWRITE_TAC[SNA_MERGE_EVEN; SNA_MERGE_ODD; ETA_AX];
    MESON_TAC[];
    DISCH_THEN(DISJ_CASES_THEN (X_CHOOSE_TAC `u:num->num`)) THEN
    EXISTS_TAC `sna_merge (u:num->num) u` THEN
    ASM_REWRITE_TAC[SNA_MERGE_EVEN; SNA_MERGE_ODD; ETA_AX];
    MESON_TAC[]]);;

let SNA_EXISTS_SHIFT = prove
 (`!P. (?n (w:num->num). P n w) <=> ?w. P (w 0) (\j. w(j + 1))`,
  GEN_TAC THEN EQ_TAC THENL [ALL_TAC; MESON_TAC[]] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `w:num->num`] THEN DISCH_TAC THEN
  EXISTS_TAC `\j. if j = 0 then n else (w:num->num)(j - 1)` THEN
  ASM_REWRITE_TAC[ADD_EQ_0; ARITH_EQ; ADD_SUB; ETA_AX]);;

let SNA_NDIOPHANTINE_PAIR = prove
 (`!s t. ndiophantine s /\ ndiophantine t
         ==> ?p1 q1 p2 q2.
               !v. (v IN s /\ v IN t <=>
                    ?w. nval (sna_merge v w) p1 = nval (sna_merge v w) q1 /\
                        nval (sna_merge v w) p2 = nval (sna_merge v w) q2) /\
                   (v IN s \/ v IN t <=>
                    ?w. nval (sna_merge v w) p1 = nval (sna_merge v w) q1 \/
                        nval (sna_merge v w) p2 = nval (sna_merge v w) q2)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SNA_NDIOPHANTINE] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `a1:nterm` (X_CHOOSE_TAC `b1:nterm`))
   (X_CHOOSE_THEN `a2:nterm` (X_CHOOSE_TAC `b2:nterm`))) THEN
  MAP_EVERY EXISTS_TAC
   [`sna_subst (sna_merge (\i. Nvar(2 * i))
                          (\j. Nvar(2 * (2 * j) + 1))) a1`;
    `sna_subst (sna_merge (\i. Nvar(2 * i))
                          (\j. Nvar(2 * (2 * j) + 1))) b1`;
    `sna_subst (sna_merge (\i. Nvar(2 * i))
                          (\j. Nvar(2 * (2 * j + 1) + 1))) a2`;
    `sna_subst (sna_merge (\i. Nvar(2 * i))
                          (\j. Nvar(2 * (2 * j + 1) + 1))) b2`] THEN
  ASM_REWRITE_TAC[SNA_NVAL_SPLIT; SNA_EXISTS_SPLIT]);;

(* ------------------------------------------------------------------------- *)
(* Closure properties.                                                       *)
(* ------------------------------------------------------------------------- *)

let NDIOPHANTINE_NTERM_EQ = prove
 (`!s t. ndiophantine {v:num->num | nval v s = nval v t}`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SNA_NDIOPHANTINE; IN_ELIM_THM] THEN
  MAP_EVERY EXISTS_TAC
   [`sna_subst (\i. Nvar(2 * i)) s`; `sna_subst (\i. Nvar(2 * i)) t`] THEN
  REWRITE_TAC[SNA_NVAL_DOUBLE]);;

let NDIOPHANTINE_NTERM_LT = prove
 (`!s t. ndiophantine {v:num->num | nval v s < nval v t}`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SNA_NDIOPHANTINE; IN_ELIM_THM] THEN
  MAP_EVERY EXISTS_TAC
   [`Nadd (sna_subst (\i. Nvar(2 * i)) s) (Nadd (Nvar 1) (Nconst 1))`;
    `sna_subst (\i. Nvar(2 * i)) t`] THEN
  REWRITE_TAC[nval; SNA_NVAL_DOUBLE; SNA_MERGE_1; LT_EXISTS; ADD1] THEN
  GEN_TAC THEN EQ_TAC THEN STRIP_TAC THENL
   [EXISTS_TAC `\i:num. (d:num)` THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
    EXISTS_TAC `(w:num->num) 0` THEN ASM_REWRITE_TAC[] THEN ARITH_TAC]);;

let NDIOPHANTINE_INTER = prove
 (`!s t:(num->num)->bool.
        ndiophantine s /\ ndiophantine t ==> ndiophantine(s INTER t)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP SNA_NDIOPHANTINE_PAIR) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`p1:nterm`; `q1:nterm`; `p2:nterm`; `q2:nterm`] THEN
  DISCH_TAC THEN REWRITE_TAC[SNA_NDIOPHANTINE; IN_INTER] THEN
  MAP_EVERY EXISTS_TAC
   [`Nadd (Nmul p1 p1) (Nadd (Nmul q1 q1) (Nadd (Nmul p2 p2) (Nmul q2 q2)))`;
    `Nadd (Nmul (Nconst 2) (Nmul p1 q1)) (Nmul (Nconst 2) (Nmul p2 q2))`] THEN
  ASM_REWRITE_TAC[nval; SNA_CONJ_EQ]);;

let NDIOPHANTINE_UNION = prove
 (`!s t:(num->num)->bool.
        ndiophantine s /\ ndiophantine t ==> ndiophantine(s UNION t)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP SNA_NDIOPHANTINE_PAIR) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`p1:nterm`; `q1:nterm`; `p2:nterm`; `q2:nterm`] THEN
  DISCH_TAC THEN REWRITE_TAC[SNA_NDIOPHANTINE; IN_UNION] THEN
  MAP_EVERY EXISTS_TAC
   [`Nadd (Nmul p1 p2) (Nmul q1 q2)`; `Nadd (Nmul p1 q2) (Nmul q1 p2)`] THEN
  ASM_REWRITE_TAC[nval; SNA_DISJ_EQ]);;

let NDIOPHANTINE_EXISTS_VAR = prove
 (`!s x. ndiophantine s
        ==> ndiophantine
             {v:num->num | ?n. (\i. if i = x then n else v i) IN s}`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SNA_NDIOPHANTINE; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:nterm` (X_CHOOSE_TAC `q:nterm`)) THEN
  MAP_EVERY EXISTS_TAC
   [`sna_subst (sna_merge (\i. if i = x then Nvar 1 else Nvar(2 * i))
                          (\j. Nvar(2 * (j + 1) + 1))) p`;
    `sna_subst (sna_merge (\i. if i = x then Nvar 1 else Nvar(2 * i))
                          (\j. Nvar(2 * (j + 1) + 1))) q`] THEN
  ASM_REWRITE_TAC[SNA_NVAL_SHIFT] THEN REWRITE_TAC[SNA_EXISTS_SHIFT]);;

let NDIOPHANTINE_SUBST = prove
 (`!s (f:num->nterm).
        ndiophantine s
        ==> ndiophantine {v:num->num | (\i. nval v (f i)) IN s}`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SNA_NDIOPHANTINE; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:nterm` (X_CHOOSE_TAC `q:nterm`)) THEN
  MAP_EVERY EXISTS_TAC
   [`sna_subst (sna_merge (\i. sna_subst (\k. Nvar(2 * k)) (f i))
                          (\j. Nvar(2 * j + 1))) p`;
    `sna_subst (sna_merge (\i. sna_subst (\k. Nvar(2 * k)) (f i))
                          (\j. Nvar(2 * j + 1))) q`] THEN
  ASM_REWRITE_TAC[SNA_NVAL_INST]);;

(* ------------------------------------------------------------------------- *)
(* An ndiophantine set depends on finitely many variables only.              *)
(* ------------------------------------------------------------------------- *)

let sna_vars = define
 `(sna_vars (Nvar i) = {i}) /\
  (sna_vars (Nconst n) = {}) /\
  (sna_vars (Nadd s t) = sna_vars s UNION sna_vars t) /\
  (sna_vars (Nmul s t) = sna_vars s UNION sna_vars t)`;;

let SNA_VARS_FINITE = prove
 (`!t. FINITE(sna_vars t)`,
  MATCH_MP_TAC nterm_INDUCT THEN
  SIMP_TAC[sna_vars; FINITE_SING; FINITE_EMPTY; FINITE_UNION]);;

let SNA_NVAL_LOCAL = prove
 (`!t v v'. (!i. i IN sna_vars t ==> v i = v' i) ==> nval v t = nval v' t`,
  MATCH_MP_TAC nterm_INDUCT THEN
  REWRITE_TAC[sna_vars; nval; IN_SING; NOT_IN_EMPTY; IN_UNION] THEN
  MESON_TAC[]);;

let SNA_NDIOPHANTINE_BOUNDED = prove
 (`!s. ndiophantine s
       ==> ?m p q.
            (!v. v IN s <=>
                 ?w. nval (\i. if EVEN i then v(i DIV 2) else w(i DIV 2)) p =
                     nval (\i. if EVEN i then v(i DIV 2) else w(i DIV 2)) q) /\
            (!v w v' w'.
               (!i. i < m ==> v i = v' i /\ w i = w' i)
               ==> nval (\i. if EVEN i then v(i DIV 2) else w(i DIV 2)) p =
                   nval (\i. if EVEN i then v'(i DIV 2) else w'(i DIV 2)) p /\
                   nval (\i. if EVEN i then v(i DIV 2) else w(i DIV 2)) q =
                   nval (\i. if EVEN i then v'(i DIV 2) else w'(i DIV 2)) q)`,
  GEN_TAC THEN REWRITE_TAC[GSYM sna_merge] THEN
  REWRITE_TAC[SNA_NDIOPHANTINE; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`p:nterm`; `q:nterm`] THEN DISCH_TAC THEN
  MP_TAC(ISPEC `sna_vars p UNION sna_vars q` num_FINITE) THEN
  REWRITE_TAC[FINITE_UNION; SNA_VARS_FINITE; IN_UNION] THEN
  DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN
  MAP_EVERY EXISTS_TAC [`N + 1`; `p:nterm`; `q:nterm`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC SNA_NVAL_LOCAL THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `i DIV 2 < N + 1` (fun th -> ASM_SIMP_TAC[th; SNA_MERGE]) THEN
  (SUBGOAL_THEN `(i:num) <= N` MP_TAC THENL [ASM_MESON_TAC[]; ALL_TAC]) THEN
  MP_TAC(SPECL [`i:num`; `2`] DIV_LE) THEN ARITH_TAC);;

let SNA_NDIOPHANTINE_FINITE = prove
 (`!s. ndiophantine s
       ==> ?n. !v v'. (!i. i < n ==> v i = v' i) ==> (v IN s <=> v' IN s)`,
  GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP SNA_NDIOPHANTINE_BOUNDED) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`m:num`; `p:nterm`; `q:nterm`] THEN
  STRIP_TAC THEN EXISTS_TAC `m:num` THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN AP_TERM_TAC THEN ABS_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`v:num->num`; `w:num->num`; `v':num->num`; `w:num->num`]) THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Formulas without bounded universal quantifiers give ndiophantine sets.    *)
(* ------------------------------------------------------------------------- *)

let sna_positive = define
 `(sna_positive (Neq s t) <=> T) /\
  (sna_positive (Nand p q) <=> sna_positive p /\ sna_positive q) /\
  (sna_positive (Nor p q) <=> sna_positive p /\ sna_positive q) /\
  (sna_positive (Nex x p) <=> sna_positive p) /\
  (sna_positive (Nall x t p) <=> F)`;;

let SNA_NHOLDS_NDIOPHANTINE = prove
 (`!p. sna_positive p ==> ndiophantine {v:num->num | nholds v p}`,
  MATCH_MP_TAC nform_INDUCT THEN
  REWRITE_TAC[sna_positive; nholds; NDIOPHANTINE_NTERM_EQ] THEN
  REPEAT CONJ_TAC THEN REPEAT STRIP_TAC THENL
   [REWRITE_TAC[SET_RULE
     `{v:num->num | P v /\ Q v} = {v | P v} INTER {v | Q v}`] THEN
    MATCH_MP_TAC NDIOPHANTINE_INTER THEN ASM_SIMP_TAC[];
    REWRITE_TAC[SET_RULE
     `{v:num->num | P v \/ Q v} = {v | P v} UNION {v | Q v}`] THEN
    MATCH_MP_TAC NDIOPHANTINE_UNION THEN ASM_SIMP_TAC[];
    MP_TAC(ISPECL [`{v:num->num | nholds v a1}`; `a0:num`]
      NDIOPHANTINE_EXISTS_VAR) THEN
    ASM_SIMP_TAC[IN_ELIM_THM]]);;

let SNA_NDIOPHANTINE_NHOLDS = prove
 (`!P p. sna_positive p /\ (!v. nholds v p <=> P v)
         ==> ndiophantine {v | P v}`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP SNA_NHOLDS_NDIOPHANTINE) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Reflection: a goal ndiophantine {v | P v}, P built from equations of      *)
(* polynomials in the v i (i a numeral) by /\, \/ and ?, is reduced to       *)
(* SNA_NDIOPHANTINE_NHOLDS with an explicit formula.                         *)
(* ------------------------------------------------------------------------- *)

let SNA_NDIOPHANTINE_TAC =
  let nvar = `Nvar` and nconst = `Nconst` and nadd = `Nadd`
  and nmul = `Nmul` and neq = `Neq` and nand = `Nand` and nor = `Nor`
  and nex = `Nex` and add_tm = `(+):num->num->num`
  and mul_tm = `( * ):num->num->num` in
  let rec reflect_term v env tm =
    if is_numeral tm then mk_comb(nconst,tm)
    else if is_var tm then mk_comb(nvar,mk_small_numeral(assoc tm env))
    else
      let l,r = dest_comb tm in
      if l = v && is_numeral r then mk_comb(nvar,r) else
      let op,a = dest_comb l in
      let a' = reflect_term v env a and r' = reflect_term v env r in
      if op = add_tm then list_mk_comb(nadd,[a';r'])
      else if op = mul_tm then list_mk_comb(nmul,[a';r'])
      else failwith "SNA_NDIOPHANTINE_TAC: term" in
  let rec reflect_form v env n fm =
    if is_conj fm || is_disj fm then
      let c = if is_conj fm then nand else nor in
      let a = lhand fm and b = rand fm in
      let a',n1 = reflect_form v env n a in
      let b',n2 = reflect_form v env n1 b in
      list_mk_comb(c,[a';b']),n2
    else if is_exists fm then
      let x,bod = dest_exists fm in
      let bod',n1 = reflect_form v ((x,n)::env) (n + 1) bod in
      list_mk_comb(nex,[mk_small_numeral n; bod']),n1
    else if is_eq fm && type_of(lhand fm) = `:num` then
      let l,r = dest_eq fm in
      list_mk_comb(neq,[reflect_term v env l; reflect_term v env r]),n
    else failwith "SNA_NDIOPHANTINE_TAC: formula" in
  let tac (asl,w as gl) =
    let v,bod = dest_forall(rand(snd(dest_exists w))) in
    let fm = rand bod in
    let idx = map (dest_small_numeral o rand)
     (find_terms (fun t -> is_comb t && rator t = v) fm) in
    let p,_ = reflect_form v [] (itlist max idx 0 + 1) fm in
    (EXISTS_TAC p THEN CONJ_TAC THENL
      [REWRITE_TAC[sna_positive];
       GEN_TAC THEN REWRITE_TAC[nholds; nval; ARITH_EQ] THEN
       REFL_TAC]) gl in
  MATCH_MP_TAC SNA_NDIOPHANTINE_NHOLDS THEN tac;;

(* ------------------------------------------------------------------------- *)
(* Exponentiation.                                                           *)
(* ------------------------------------------------------------------------- *)

let SNA_NE0 = prove
 (`!x:num. ~(x = 0) <=> ?d. x = d + 1`,
  GEN_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN EXISTS_TAC `(x:num) - 1` THEN ASM_ARITH_TAC;
    STRIP_TAC THEN ASM_ARITH_TAC]);;

let SNA_NE1 = prove
 (`!x:num. ~(x = 1) <=> x = 0 \/ ?d. x = d + 2`,
  GEN_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN ASM_CASES_TAC `(x:num) = 0` THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `(x:num) - 2` THEN ASM_ARITH_TAC;
    STRIP_TAC THEN ASM_ARITH_TAC]);;

let SNA_SUB1 = prove
 (`!a x y:num.
        x = (a - 1) * y + 1 <=>
        a = 0 /\ x = 1 \/ (?e. a = e + 1 /\ x = e * y + 1)`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `(a:num) = 0` THEN
  ASM_REWRITE_TAC[ARITH_RULE `~(0 = (e:num) + 1)`; SUB_0; MULT_CLAUSES;
                  ADD_CLAUSES] THEN
  EQ_TAC THENL
   [DISCH_TAC THEN EXISTS_TAC `(a:num) - 1` THEN ASM_REWRITE_TAC[] THEN
    ASM_ARITH_TAC;
    STRIP_TAC THEN ASM_REWRITE_TAC[ADD_SUB]]);;

let SNA_EXP_POSITIVE =
  REWRITE_RULE[SPL_DIOPH_LT; SPL_DIOPH_LE; SNA_NE0; SNA_NE1; SNA_SUB1; EXP_2]
   (REWRITE_RULE[PELL_DIOPH_Y] PELL_DIOPH_EXP);;

let NDIOPHANTINE_EXP = prove
 (`ndiophantine {v:num->num | v 0 EXP v 1 = v 2}`,
  REWRITE_TAC[SNA_EXP_POSITIVE] THEN SNA_NDIOPHANTINE_TAC);;

(* ------------------------------------------------------------------------- *)
(* Division with remainder, binomial coefficients, factorials and            *)
(* products of arithmetic progressions (Robinson, Davis).                    *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* A tactic for goals ndiophantine {v | P v}, P built from atoms with        *)
(* /\, \/ and ?. An atom is matched against the given theorems              *)
(* !s t ... ndiophantine {v | R[nval v s,nval v t,...]}, each nval v s       *)
(* standing for a polynomial in the v i (+, *, v i and terms free of v);     *)
(* an existential becomes a fresh variable v i (NDIOPHANTINE_EXISTS_VAR).    *)
(* ------------------------------------------------------------------------- *)

let SBF_NDIOPHANTINE_TRANS = prove
 (`!s t:(num->num)->bool.
        ndiophantine s /\ (!v. v IN t <=> v IN s) ==> ndiophantine t`,
  REWRITE_TAC[GSYM EXTENSION] THEN MESON_TAC[]);;

let sbf_dest_nset tm =
  let gs,ab = dest_comb tm in
  if not (is_const gs && fst(dest_const gs) = "GSPEC")
  then failwith "sbf_dest_nset" else
  let gv,bd = dest_abs ab in
  let v,sp = dest_exists bd in
  match strip_comb sp with
    c,[g;p;v'] when is_const c && fst(dest_const c) = "SETSPEC" &&
                    g = gv && v' = v -> v,p
  | _ -> failwith "sbf_dest_nset";;

let sbf_mk_nset v p =
  let ty = type_of v in
  let gv = genvar ty in
  let gspec = mk_const("GSPEC",[ty,aty])
  and setspec = mk_const("SETSPEC",[ty,aty]) in
  mk_comb(gspec,mk_abs(gv,mk_exists(v,list_mk_comb(setspec,[gv;p;v]))));;

let sbf_nterm_of =
  let nvar = `Nvar` and nconst = `Nconst`
  and nadd = `Nadd` and nmul = `Nmul`
  and add_tm = `(+):num->num->num` and mul_tm = `( * ):num->num->num` in
  fun v ->
    let rec ntm t =
      if not (vfree_in v t) then mk_comb(nconst,t)
      else if is_comb t && rator t = v then mk_comb(nvar,rand t) else
      let op,r = dest_comb t in
      let op',l = dest_comb op in
      if op' = add_tm then mk_comb(mk_comb(nadd,ntm l),ntm r)
      else if op' = mul_tm then mk_comb(mk_comb(nmul,ntm l),ntm r)
      else failwith "sbf_nterm_of" in
    ntm;;

let sbf_atom_rule =
  let nval_tm = `nval` in
  fun v tm th ->
    let xs,bd = strip_forall(concl th) in
    let v',pat = sbf_dest_nset(rand bd) in
    let rec mtch bnd env p t =
      match p with
        Comb(Comb(c,w),x) when c = nval_tm && w = v && mem x xs ->
          if exists (fun (_,b) -> vfree_in b t) bnd
          then failwith "sbf_atom_rule" else
          let n = sbf_nterm_of v t in
          if can (assoc x) env then
            if assoc x env = n then env else failwith "sbf_atom_rule"
          else (x,n)::env
      | Comb(p1,p2) ->
          (match t with
             Comb(t1,t2) -> mtch bnd (mtch bnd env p1 t1) p2 t2
           | _ -> failwith "sbf_atom_rule")
      | Abs(pv,pb) ->
          (match t with
             Abs(tv,tb) when type_of pv = type_of tv ->
               mtch ((pv,tv)::bnd) env pb tb
           | _ -> failwith "sbf_atom_rule")
      | _ -> if (if can (assoc p) bnd then assoc p bnd = t else p = t)
             then env else failwith "sbf_atom_rule" in
    let env = mtch [] [] (vsubst [v,v'] pat) tm in
    SPECL (map (fun x -> assoc x env) xs) th;;

let sbf_fresh_index v tm =
  let ixs = map rand (find_terms (fun t -> is_comb t && rator t = v) tm) in
  itlist (fun t n -> max n (dest_small_numeral t + 1)) ixs 0;;

let SBF_DIOPH_TAC =
  let trans_tac s' tac1 tac2 =
    MATCH_MP_TAC SBF_NDIOPHANTINE_TRANS THEN EXISTS_TAC s' THEN
    CONJ_TAC THENL [tac1; tac2] in
  let rec tac atoms (asl,w as g) =
    let v,bod = sbf_dest_nset(rand w) in
    if is_conj bod || is_disj bod then
      let l,r,th0 = if is_conj bod
                    then let l,r = dest_conj bod in l,r,NDIOPHANTINE_INTER
                    else let l,r = dest_disj bod in l,r,NDIOPHANTINE_UNION in
      let th = ISPECL [sbf_mk_nset v l; sbf_mk_nset v r] th0 in
      trans_tac (rand(rand(concl th)))
        (MATCH_MP_TAC th THEN CONJ_TAC THEN tac atoms)
        (REWRITE_TAC[IN_INTER; IN_UNION; IN_ELIM_THM]) g
    else if is_exists bod then
      let x,b = dest_exists bod in
      let i = mk_small_numeral(sbf_fresh_index v bod) in
      let inner = sbf_mk_nset v (vsubst [mk_comb(v,i),x] b) in
      let th = ISPECL [inner; i] NDIOPHANTINE_EXISTS_VAR in
      trans_tac (rand(rand(concl th)))
        (MATCH_MP_TAC th THEN tac atoms)
        (REWRITE_TAC[IN_ELIM_THM] THEN CONV_TAC NUM_REDUCE_CONV THEN
         REWRITE_TAC[]) g
    else
      let th = tryfind (sbf_atom_rule v bod) atoms in
      trans_tac (rand(concl th)) (ACCEPT_TAC th)
        (REWRITE_TAC[IN_ELIM_THM; nval]) g in
  tac;;

(* ------------------------------------------------------------------------- *)
(* Division with remainder.                                                  *)
(* ------------------------------------------------------------------------- *)

let NDIOPHANTINE_DIVMOD = prove
 (`ndiophantine {v:num->num | 0 < v 1 /\ v 0 DIV v 1 = v 2 /\
                             v 0 MOD v 1 = v 3}`,
  MATCH_MP_TAC SBF_NDIOPHANTINE_TRANS THEN
  EXISTS_TAC `{v:num->num | v 0 = v 2 * v 1 + v 3 /\ v 3 < v 1}` THEN
  CONJ_TAC THENL
   [SBF_DIOPH_TAC [NDIOPHANTINE_NTERM_EQ; NDIOPHANTINE_NTERM_LT];
    X_GEN_TAC `v:num->num` THEN REWRITE_TAC[IN_ELIM_THM] THEN
    EQ_TAC THEN STRIP_TAC THENL
     [REPEAT(FIRST_X_ASSUM(SUBST1_TAC o SYM)) THEN
      MATCH_MP_TAC DIVISION THEN ASM_ARITH_TAC;
      CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC DIVMOD_UNIQ THEN ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* Exponentials with terms as arguments.                                     *)
(* ------------------------------------------------------------------------- *)

let SBF_EXP_NTERM = prove
 (`!s t u. ndiophantine {v:num->num | nval v s EXP nval v t = nval v u}`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`{v:num->num | v 0 EXP v 1 = v 2}`;
                 `\i. if i = 0 then (s:nterm) else if i = 1 then t else u`]
         NDIOPHANTINE_SUBST) THEN
  REWRITE_TAC[NDIOPHANTINE_EXP; IN_ELIM_THM] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Binomial coefficients: with u = 2^n + 1 they are the base-u digits of     *)
(* (u + 1)^n = sum_i binom(n,i) u^i.                                         *)
(* ------------------------------------------------------------------------- *)

let SBF_EXP_MONO = prove
 (`!u m n. 0 < u /\ m <= n ==> u EXP m <= u EXP n`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[LE_EXP] THEN
  COND_CASES_TAC THEN ASM_ARITH_TAC);;

let SBF_NSUM_DIGITS_BOUND = prove
 (`!u d m. (!i. i <= m ==> d i < u)
           ==> nsum(0..m) (\i. d i * u EXP i) < u EXP (m + 1)`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN DISCH_TAC THENL
   [REWRITE_TAC[NSUM_SING_NUMSEG; EXP; ADD_CLAUSES; MULT_CLAUSES; EXP_1] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[LE_REFL];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN ANTS_TAC THENL
   [ASM_MESON_TAC[ARITH_RULE `i <= m ==> i <= SUC m`]; DISCH_TAC] THEN
  SUBGOAL_THEN `(d (SUC m) + 1) * u EXP (m + 1) <= u * u EXP (m + 1)`
  MP_TAC THENL
   [MATCH_MP_TAC LE_MULT2 THEN REWRITE_TAC[LE_REFL] THEN
    REWRITE_TAC[ARITH_RULE `d + 1 <= u <=> d < u`] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[LE_REFL];
    POP_ASSUM MP_TAC] THEN
  REWRITE_TAC[NSUM_CLAUSES_NUMSEG; LE_0; ADD1; EXP_ADD; EXP_1] THEN
  ARITH_TAC);;

let SBF_NSUM_DIGITS = prove
 (`!u d m k.
        (!i. i <= m ==> d i < u)
        ==> ?q r. nsum(0..m) (\i. d i * u EXP i) =
                  q * u EXP (k + 1) + (if k <= m then d k else 0) * u EXP k +
                  r /\
                  r < u EXP k`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THENL
   [X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    REWRITE_TAC[NSUM_SING_NUMSEG; EXP; MULT_CLAUSES; LE] THEN
    ASM_CASES_TAC `(k:num) = 0` THEN ASM_REWRITE_TAC[] THENL
     [MAP_EVERY EXISTS_TAC [`0`; `0`] THEN REWRITE_TAC[EXP] THEN ARITH_TAC;
      MAP_EVERY EXISTS_TAC [`0`; `(d:num->num) 0`] THEN
      REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES] THEN
      MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `u:num` THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `0`) THEN REWRITE_TAC[LE_REFL] THEN
      DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
      GEN_REWRITE_TAC LAND_CONV [GSYM EXP_1] THEN
      MATCH_MP_TAC SBF_EXP_MONO THEN ASM_ARITH_TAC];
    POP_ASSUM(LABEL_TAC "ih") THEN X_GEN_TAC `k:num` THEN
    DISCH_THEN(LABEL_TAC "hyp")] THEN
  SUBGOAL_THEN `!i. i <= m ==> (d:num->num) i < u` ASSUME_TAC THENL
   [USE_THEN "hyp" MP_TAC THEN MESON_TAC[ARITH_RULE `i <= m ==> i <= SUC m`];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[GSYM ADD1] o
              MATCH_MP SBF_NSUM_DIGITS_BOUND) THEN
  USE_THEN "hyp" (MP_TAC o SPEC `SUC m`) THEN REWRITE_TAC[LE_REFL] THEN
  DISCH_TAC THEN REWRITE_TAC[NSUM_CLAUSES_NUMSEG; LE_0] THEN
  ASM_CASES_TAC `(k:num) <= m` THENL
   [REMOVE_THEN "ih" (MP_TAC o SPEC `k:num`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `q:num` (X_CHOOSE_THEN `r:num`
      STRIP_ASSUME_TAC)) THEN
    ASM_SIMP_TAC[ARITH_RULE `k <= m ==> k <= SUC m`] THEN
    MAP_EVERY EXISTS_TAC [`q + d(SUC m) * u EXP (m - k)`; `r:num`] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `u EXP (SUC m) = u EXP (m - k) * u EXP (k + 1)`
    SUBST1_TAC THENL
     [REWRITE_TAC[GSYM EXP_ADD] THEN AP_TERM_TAC THEN
      UNDISCH_TAC `(k:num) <= m` THEN ARITH_TAC;
      ARITH_TAC];
    ALL_TAC] THEN
  ASM_CASES_TAC `(k:num) = SUC m` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    REMOVE_THEN "ih" (MP_TAC o SPEC `SUC m`) THEN
    ASM_REWRITE_TAC[LE_REFL] THEN
    DISCH_THEN(X_CHOOSE_THEN `q:num` (X_CHOOSE_THEN `r:num`
      STRIP_ASSUME_TAC)) THEN
    MAP_EVERY EXISTS_TAC [`q:num`; `r:num`] THEN ASM_REWRITE_TAC[] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(k <= SUC m) /\ SUC(SUC m) <= k` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `~((k:num) <= m)` THEN UNDISCH_TAC `~((k:num) = SUC m)` THEN
    ARITH_TAC;
    ALL_TAC] THEN
  REMOVE_THEN "ih" (MP_TAC o SPEC `k:num`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:num` (X_CHOOSE_THEN `r:num`
    STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`q:num`; `r + d(SUC m) * u EXP (SUC m)`] THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[] THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `0 < u` ASSUME_TAC THENL
   [UNDISCH_TAC `(d:num->num) (SUC m) < u` THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `u * u EXP (SUC m) <= u EXP k` MP_TAC THENL
   [REWRITE_TAC[GSYM(CONJUNCT2 EXP)] THEN MATCH_MP_TAC SBF_EXP_MONO THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(d (SUC m) + 1) * u EXP (SUC m) <= u * u EXP (SUC m)`
  MP_TAC THENL
   [MATCH_MP_TAC LE_MULT2 THEN REWRITE_TAC[LE_REFL] THEN
    UNDISCH_TAC `(d:num->num) (SUC m) < u` THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `r <= nsum (0..m) (\i. d i * u EXP i)` MP_TAC THENL
   [ASM_REWRITE_TAC[] THEN ARITH_TAC; ALL_TAC] THEN
  UNDISCH_TAC `nsum (0..m) (\i. d i * u EXP i) < u EXP SUC m` THEN
  ARITH_TAC);;

let SBF_DECOMP_UNIQ = prove
 (`!u k q z r q' z' r'.
        q * u EXP (k + 1) + z * u EXP k + r =
        q' * u EXP (k + 1) + z' * u EXP k + r' /\
        r < u EXP k /\ r' < u EXP k /\ z < u /\ z' < u
        ==> z = z'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[EXP_ADD; EXP_1] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`q * u EXP k * u + z * u EXP k + r`; `u EXP k`;
                `(q:num) * u + z`; `r:num`; `(q':num) * u + z'`; `r':num`]
         DIVMOD_UNIQ_LEMMA) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN(MP_TAC o CONJUNCT1)] THEN
  DISCH_TAC THEN
  MP_TAC(SPECL [`(q:num) * u + z`; `u:num`; `q:num`; `z:num`; `q':num`;
                `z':num`]
         DIVMOD_UNIQ_LEMMA) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

let SBF_BINOM_LE = prove
 (`!n k. binom(n,k) <= 2 EXP n`,
  INDUCT_TAC THEN INDUCT_TAC THEN REWRITE_TAC[binom; EXP] THENL
   [ARITH_TAC;
    ARITH_TAC;
    MATCH_MP_TAC(ARITH_RULE `~(x = 0) ==> 1 <= 2 * x`) THEN
    REWRITE_TAC[EXP_EQ_0; ARITH_EQ];
    MATCH_MP_TAC(ARITH_RULE `a <= x /\ b <= x ==> a + b <= 2 * x`) THEN
    ASM_REWRITE_TAC[]]);;

let SBF_BINOM_DIGITS = prove
 (`!n k z u.
        u = 2 EXP n + 1
        ==> (binom(n,k) = z <=>
             ?q r. (u + 1) EXP n = q * u EXP (k + 1) + z * u EXP k + r /\
                   r < u EXP k /\ z < u)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `(u + 1) EXP n = nsum(0..n) (\i. binom(n,i) * u EXP i)`
  SUBST1_TAC THENL
   [REWRITE_TAC[BINOMIAL_THEOREM; EXP_ONE; MULT_CLAUSES]; ALL_TAC] THEN
  SUBGOAL_THEN `!i. binom(n,i) < u` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ARITH_RULE `x < y + 1 <=> x <= y`; SBF_BINOM_LE];
    UNDISCH_THEN `u = 2 EXP n + 1` (K ALL_TAC)] THEN
  MP_TAC(SPECL [`u:num`; `\i. binom(n,i)`; `n:num`; `k:num`]
         SBF_NSUM_DIGITS) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(if k <= n then binom(n,k) else 0) = binom(n,k)`
  SUBST1_TAC THENL
   [COND_CASES_TAC THEN REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
    REWRITE_TAC[BINOM_EQ_0] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `q0:num` (X_CHOOSE_THEN `r0:num`
    STRIP_ASSUME_TAC)) THEN
  EQ_TAC THENL
   [DISCH_THEN(SUBST1_TAC o SYM) THEN
    MAP_EVERY EXISTS_TAC [`q0:num`; `r0:num`] THEN ASM_REWRITE_TAC[];
    STRIP_TAC THEN MATCH_MP_TAC SBF_DECOMP_UNIQ THEN
    MAP_EVERY EXISTS_TAC [`u:num`; `k:num`; `q0:num`; `r0:num`;
                          `q:num`; `r:num`] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]]);;

let NDIOPHANTINE_BINOM = prove
 (`ndiophantine {v:num->num | binom(v 0,v 1) = v 2}`,
  MATCH_MP_TAC SBF_NDIOPHANTINE_TRANS THEN
  EXISTS_TAC
   `{v:num->num | ?e u a b c q r. 2 EXP v 0 = e /\ e + 1 = u /\
                                  (u + 1) EXP v 0 = a /\
                                  u EXP (v 1 + 1) = b /\ u EXP v 1 = c /\
                                  a = q * b + v 2 * c + r /\
                                  r < c /\ v 2 < u}` THEN
  CONJ_TAC THENL
   [SBF_DIOPH_TAC [NDIOPHANTINE_NTERM_EQ; NDIOPHANTINE_NTERM_LT;
                   SBF_EXP_NTERM];
    X_GEN_TAC `v:num->num` THEN REWRITE_TAC[IN_ELIM_THM] THEN
    SPEC_TAC(`(v:num->num) 2`,`z:num`) THEN
    SPEC_TAC(`(v:num->num) 1`,`k:num`) THEN
    SPEC_TAC(`(v:num->num) 0`,`n:num`) THEN REPEAT GEN_TAC THEN
    MP_TAC(SPECL [`n:num`; `k:num`; `z:num`; `2 EXP n + 1`]
      SBF_BINOM_DIGITS) THEN
    REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN EQ_TAC THENL
     [STRIP_TAC THEN
      MAP_EVERY EXISTS_TAC
       [`2 EXP n`; `2 EXP n + 1`; `((2 EXP n + 1) + 1) EXP n`;
        `(2 EXP n + 1) EXP (k + 1)`; `(2 EXP n + 1) EXP k`;
        `q:num`; `r:num`] THEN
      ASM_REWRITE_TAC[];
      STRIP_TAC THEN
      REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o
                           check (is_var o rhs o concl))) THEN
      MAP_EVERY EXISTS_TAC [`q:num`; `r:num`] THEN ASM_REWRITE_TAC[]]]);;

let SBF_BINOM_NTERM = prove
 (`!s t u. ndiophantine {v:num->num | binom(nval v s,nval v t) = nval v u}`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`{v:num->num | binom(v 0,v 1) = v 2}`;
                 `\i. if i = 0 then (s:nterm) else if i = 1 then t else u`]
         NDIOPHANTINE_SUBST) THEN
  REWRITE_TAC[NDIOPHANTINE_BINOM; IN_ELIM_THM] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Factorials (Robinson): n! = r^n DIV binom(r,n) once r > n^2 (n! + 1).     *)
(* ------------------------------------------------------------------------- *)

let SBF_LE_MULT_L = prove
 (`!a b c:num. a <= b ==> c * a <= c * b`,
  SIMP_TAC[LE_MULT_LCANCEL]);;

let SBF_FACT_BINOM_SUC = prove
 (`!r n. FACT(SUC n) * binom(r,SUC n) = (r - n) * FACT n * binom(r,n)`,
  REPEAT GEN_TAC THEN MP_TAC(SPECL [`r:num`; `n:num`] BINOM_BOTTOM_STEP) THEN
  REWRITE_TAC[FACT; ADD1] THEN
  DISCH_THEN(MP_TAC o AP_TERM `( * ) (FACT n)`) THEN ARITH_TAC);;

let SBF_FACT_BINOM_LE = prove
 (`!r n. FACT n * binom(r,n) <= r EXP n`,
  GEN_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[FACT; binom; EXP; MULT_CLAUSES; LE_REFL];
    REWRITE_TAC[SBF_FACT_BINOM_SUC; EXP] THEN
    MATCH_MP_TAC LE_MULT2 THEN ASM_REWRITE_TAC[] THEN ARITH_TAC]);;

let SBF_FACT_BINOM_GAP = prove
 (`!r n. n <= r
         ==> r * r EXP n <= r * (FACT n * binom(r,n)) + n * n * r EXP n`,
  GEN_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[FACT; binom; EXP] THEN ARITH_TAC; ALL_TAC] THEN
  DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ANTS_TAC THENL [UNDISCH_TAC `SUC n <= r` THEN ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `r:num` o MATCH_MP SBF_LE_MULT_L) THEN
  MP_TAC(SPECL [`r:num`; `n:num`] SBF_FACT_BINOM_LE) THEN
  DISCH_THEN(MP_TAC o SPEC `r * n:num` o MATCH_MP SBF_LE_MULT_L) THEN
  REWRITE_TAC[SBF_FACT_BINOM_SUC; EXP] THEN
  SPEC_TAC(`FACT n * binom(r,n)`,`b:num`) THEN
  SPEC_TAC(`r EXP n`,`a:num`) THEN
  UNDISCH_TAC `SUC n <= r` THEN
  DISCH_THEN(X_CHOOSE_THEN `d:num` SUBST1_TAC o REWRITE_RULE[LE_EXISTS]) THEN
  REWRITE_TAC[ARITH_RULE `(SUC n + d) - n = d + 1`] THEN ARITH_TAC);;

let SBF_ROBINSON = prove
 (`!r n. n * n * (FACT n + 1) < r ==> r EXP n < (FACT n + 1) * binom(r,n)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(n:num) <= r` ASSUME_TAC THENL
   [MP_TAC(SPEC `n:num` LE_SQUARE_REFL) THEN
    UNDISCH_TAC `n * n * (FACT n + 1) < r` THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`r:num`; `n:num`] SBF_FACT_BINOM_GAP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `FACT n + 1` o MATCH_MP SBF_LE_MULT_L) THEN
  SUBGOAL_THEN `(n * n * (FACT n + 1) + 1) * r EXP n <= r * r EXP n`
  MP_TAC THENL
   [MATCH_MP_TAC LE_MULT2 THEN REWRITE_TAC[LE_REFL] THEN
    UNDISCH_TAC `n * n * (FACT n + 1) < r` THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(r EXP n = 0)` MP_TAC THENL
   [REWRITE_TAC[EXP_EQ_0] THEN
    UNDISCH_TAC `n * n * (FACT n + 1) < r` THEN ARITH_TAC;
    ALL_TAC] THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `r * FACT n * r EXP n < r * FACT n * (FACT n + 1) * binom(r,n)`
  MP_TAC THENL
   [REPEAT(POP_ASSUM MP_TAC) THEN ARITH_TAC;
    REWRITE_TAC[LT_MULT_LCANCEL] THEN SIMP_TAC[]]);;

let NDIOPHANTINE_FACT = prove
 (`ndiophantine {v:num->num | FACT(v 0) = v 1}`,
  MATCH_MP_TAC SBF_NDIOPHANTINE_TRANS THEN
  EXISTS_TAC
   `{v:num->num | ?r a b m. v 0 * v 0 * (v 1 + 1) < r /\ r EXP v 0 = a /\
                            binom(r,v 0) = b /\ a = v 1 * b + m /\ m < b}` THEN
  CONJ_TAC THENL
   [SBF_DIOPH_TAC [NDIOPHANTINE_NTERM_EQ; NDIOPHANTINE_NTERM_LT;
                   SBF_EXP_NTERM; SBF_BINOM_NTERM];
    X_GEN_TAC `v:num->num` THEN REWRITE_TAC[IN_ELIM_THM] THEN
    SPEC_TAC(`(v:num->num) 1`,`z:num`) THEN
    SPEC_TAC(`(v:num->num) 0`,`n:num`) THEN REPEAT GEN_TAC THEN
    EQ_TAC THENL
     [DISCH_THEN(SUBST1_TAC o SYM) THEN
      ABBREV_TAC `r = n * n * (FACT n + 1) + 1` THEN
      MAP_EVERY EXISTS_TAC [`r:num`; `r EXP n`; `binom(r,n)`;
                            `r EXP n - FACT n * binom(r,n)`] THEN
      MP_TAC(SPECL [`r:num`; `n:num`] SBF_FACT_BINOM_LE) THEN
      MP_TAC(SPECL [`r:num`; `n:num`] SBF_ROBINSON) THEN
      SUBGOAL_THEN `n * n * (FACT n + 1) < r` (fun th -> REWRITE_TAC[th])
      THENL [EXPAND_TAC "r" THEN ARITH_TAC; ARITH_TAC];
      STRIP_TAC THEN
      REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o
                           check (is_var o rhs o concl))) THEN
      MP_TAC(SPECL [`r:num`; `n:num`] SBF_FACT_BINOM_LE) THEN DISCH_TAC THEN
      SUBGOAL_THEN `FACT n < z + 1` ASSUME_TAC THENL
       [SUBGOAL_THEN `FACT n * binom(r,n) < (z + 1) * binom(r,n)` MP_TAC
        THENL [ASM_ARITH_TAC; SIMP_TAC[LT_MULT_RCANCEL]];
        ALL_TAC] THEN
      MP_TAC(SPECL [`r:num`; `n:num`] SBF_ROBINSON) THEN ANTS_TAC THENL
       [MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `n * n * (z + 1)` THEN
        ASM_REWRITE_TAC[] THEN REPEAT(MATCH_MP_TAC SBF_LE_MULT_L) THEN
        UNDISCH_TAC `FACT n < z + 1` THEN ARITH_TAC;
        DISCH_TAC] THEN
      SUBGOAL_THEN `z < FACT n + 1` MP_TAC THENL
       [SUBGOAL_THEN `z * binom(r,n) < (FACT n + 1) * binom(r,n)` MP_TAC
        THENL [ASM_ARITH_TAC; SIMP_TAC[LT_MULT_RCANCEL]];
        UNDISCH_TAC `FACT n < z + 1` THEN ARITH_TAC]]]);;

let SBF_FACT_NTERM = prove
 (`!s t. ndiophantine {v:num->num | FACT(nval v s) = nval v t}`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`{v:num->num | FACT(v 0) = v 1}`;
                 `\i. if i = 0 then (s:nterm) else t`]
         NDIOPHANTINE_SUBST) THEN
  REWRITE_TAC[NDIOPHANTINE_FACT; IN_ELIM_THM] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Products of arithmetic progressions (Davis): for b > 0, with              *)
(* M = b (a + b y)^y + 1 and b q = a (mod M), the product is the residue     *)
(* of b^y y! binom(q + y,y) modulo M.                                        *)
(* ------------------------------------------------------------------------- *)

let SBF_NPRODUCT_SHIFT = prove
 (`!q y. nproduct(1..y) (\k. q + k) = FACT y * binom(q + y,y)`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `FACT q * nproduct(1..y) (\k. q + k) = FACT q * FACT y * binom(q + y,y)`
  MP_TAC THENL
   [REWRITE_TAC[BINOM_FACT] THEN SPEC_TAC(`y:num`,`y:num`) THEN
    INDUCT_TAC THEN
    REWRITE_TAC[NPRODUCT_CLAUSES_NUMSEG; ARITH_EQ; ARITH_RULE `1 <= SUC y`;
                ADD_CLAUSES; MULT_CLAUSES; FACT] THEN
    FIRST_X_ASSUM(fun th -> REWRITE_TAC[GSYM th]) THEN ARITH_TAC;
    REWRITE_TAC[EQ_MULT_LCANCEL; FACT_NZ]]);;

let SBF_DAVIS = prove
 (`!a b y q t.
        0 < b /\ b * q = a + (b * (a + b * y) EXP y + 1) * t
        ==> nproduct(1..y) (\k. a + b * k) =
            (b EXP y * FACT y * binom(q + y,y)) MOD
            (b * (a + b * y) EXP y + 1)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `M = b * (a + b * y) EXP y + 1` THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC `nproduct(1..y) (\k. a + b * k) MOD M` THEN CONJ_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC MOD_LT THEN
    MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `(a + b * y) EXP y` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[GSYM NPRODUCT_CONST_NUMSEG_1] THEN
      MATCH_MP_TAC NPRODUCT_LE_NUMSEG THEN REPEAT STRIP_TAC THEN
      ASM_REWRITE_TAC[LE_ADD_LCANCEL; LE_MULT_LCANCEL];
      EXPAND_TAC "M" THEN
      SUBGOAL_THEN `1 * (a + b * y) EXP y <= b * (a + b * y) EXP y`
      MP_TAC THENL
       [REWRITE_TAC[LE_MULT_RCANCEL] THEN UNDISCH_TAC `0 < (b:num)` THEN
        ARITH_TAC;
        ARITH_TAC]];
    REWRITE_TAC[GSYM CONG] THEN
    SUBGOAL_THEN `b EXP y * FACT y * binom(q + y,y) =
                  nproduct(1..y) (\k. b * q + b * k)`
    SUBST1_TAC THENL
     [REWRITE_TAC[GSYM LEFT_ADD_DISTRIB; NPRODUCT_MUL_NUMSEG;
                  NPRODUCT_CONST_NUMSEG_1; SBF_NPRODUCT_SHIFT];
      MATCH_MP_TAC CONG_NPRODUCT THEN REWRITE_TAC[FINITE_NUMSEG] THEN
      X_GEN_TAC `k:num` THEN DISCH_TAC THEN
      UNDISCH_TAC `(b:num) * q = a + M * t` THEN CONV_TAC NUMBER_RULE]]);;

let SBF_DAVIS_EXISTS = prove
 (`!a b y. 0 < b ==> ?q t. b * q = a + (b * (a + b * y) EXP y + 1) * t`,
  REPEAT STRIP_TAC THEN ABBREV_TAC `M = b * (a + b * y) EXP y + 1` THEN
  MP_TAC(SPECL [`b:num`; `a:num`; `M:num`] CONG_SOLVE) THEN ANTS_TAC THENL
   [EXPAND_TAC "M" THEN CONV_TAC NUMBER_RULE; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `x:num`) THEN
  SUBGOAL_THEN `1 <= (b:num) * M` ASSUME_TAC THENL
   [REWRITE_TAC[ARITH_RULE `1 <= n <=> ~(n = 0)`; MULT_EQ_0] THEN
    EXPAND_TAC "M" THEN UNDISCH_TAC `0 < (b:num)` THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`(b:num) * (x + a * M)`; `a:num`; `M:num`] CONG_LE) THEN
  ANTS_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPEC `a:num` o MATCH_MP SBF_LE_MULT_L) THEN
    ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o fst o EQ_IMP_RULE) THEN ANTS_TAC THENL
   [UNDISCH_TAC `((b:num) * x == a) (mod M)` THEN CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `t:num`) THEN
  MAP_EVERY EXISTS_TAC [`(x:num) + a * M`; `t:num`] THEN ASM_REWRITE_TAC[] THEN
  ARITH_TAC);;

let NDIOPHANTINE_PRODUCT_AP = prove
 (`ndiophantine {v:num->num | nproduct(1..v 0) (\k. v 1 + v 2 * k) = v 3}`,
  MATCH_MP_TAC SBF_NDIOPHANTINE_TRANS THEN
  EXISTS_TAC
   `{v:num->num | v 2 = 0 /\ v 1 EXP v 0 = v 3 \/
                  ?p q t e f g c. 0 < v 2 /\ (v 1 + v 2 * v 0) EXP v 0 = p /\
                                  v 2 * q = v 1 + (v 2 * p + 1) * t /\
                                  v 2 EXP v 0 = e /\ FACT(v 0) = f /\
                                  binom(q + v 0,v 0) = g /\
                                  e * f * g = c * (v 2 * p + 1) + v 3 /\
                                  v 3 < v 2 * p + 1}` THEN
  CONJ_TAC THENL
   [SBF_DIOPH_TAC [NDIOPHANTINE_NTERM_EQ; NDIOPHANTINE_NTERM_LT;
                   SBF_EXP_NTERM; SBF_BINOM_NTERM; SBF_FACT_NTERM];
    X_GEN_TAC `v:num->num` THEN REWRITE_TAC[IN_ELIM_THM] THEN
    SPEC_TAC(`(v:num->num) 3`,`z:num`) THEN
    SPEC_TAC(`(v:num->num) 2`,`b:num`) THEN
    SPEC_TAC(`(v:num->num) 1`,`a:num`) THEN
    SPEC_TAC(`(v:num->num) 0`,`y:num`) THEN REPEAT GEN_TAC THEN
    ASM_CASES_TAC `b = 0` THEN ASM_REWRITE_TAC[LT_REFL] THENL
     [REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES; NPRODUCT_CONST_NUMSEG_1];
      ALL_TAC] THEN
    SUBGOAL_THEN `0 < b` ASSUME_TAC THENL
     [UNDISCH_TAC `~(b = 0)` THEN ARITH_TAC; ASM_REWRITE_TAC[]] THEN
    EQ_TAC THENL
     [DISCH_THEN(SUBST1_TAC o SYM) THEN
      MP_TAC(SPECL [`a:num`; `b:num`; `y:num`] SBF_DAVIS_EXISTS) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `q:num` (X_CHOOSE_TAC `t:num`)) THEN
      MP_TAC(SPECL [`a:num`; `b:num`; `y:num`; `q:num`; `t:num`]
        SBF_DAVIS) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      MAP_EVERY EXISTS_TAC
       [`(a + b * y) EXP y`; `q:num`; `t:num`; `b EXP y`; `FACT y`;
        `binom(q + y,y)`;
        `(b EXP y * FACT y * binom(q + y,y)) DIV
         (b * (a + b * y) EXP y + 1)`] THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC DIVISION THEN ARITH_TAC;
      STRIP_TAC THEN
      REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o
                           check (is_var o rhs o concl))) THEN
      MP_TAC(SPECL [`a:num`; `b:num`; `y:num`; `q:num`; `t:num`]
        SBF_DAVIS) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      MATCH_MP_TAC MOD_UNIQ THEN EXISTS_TAC `c:num` THEN
      ASM_REWRITE_TAC[]]]);;

let SBF_PRODUCT_AP_NTERM = prove
 (`!s t u w.
        ndiophantine {v:num->num | nproduct(1..nval v s)
                                     (\k. nval v t + nval v u * k) =
                                   nval v w}`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`{v:num->num | nproduct(1..v 0) (\k. v 1 + v 2 * k) = v 3}`;
                 `\i. if i = 0 then (s:nterm) else if i = 1 then t
                      else if i = 2 then u else w`]
         NDIOPHANTINE_SUBST) THEN
  REWRITE_TAC[NDIOPHANTINE_PRODUCT_AP; IN_ELIM_THM] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Bounded universal quantification (Davis, Putnam, Robinson).               *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* A bound for the variables of a term, and the congruence and monotonicity  *)
(* of term values.                                                           *)
(* ------------------------------------------------------------------------- *)

let sbu_nbound = define
 `(sbu_nbound (Nvar i) = SUC i) /\
  (sbu_nbound (Nconst n) = 0) /\
  (sbu_nbound (Nadd s t) = MAX (sbu_nbound s) (sbu_nbound t)) /\
  (sbu_nbound (Nmul s t) = MAX (sbu_nbound s) (sbu_nbound t))`;;

let SBU_NVAL_CONG = prove
 (`!t (V:num->num) V' m.
        (!k. k < sbu_nbound t ==> (V k == V' k) (mod m))
        ==> (nval V t == nval V' t) (mod m)`,
  MATCH_MP_TAC nterm_INDUCT THEN
  REWRITE_TAC[sbu_nbound; nval; CONG_REFL] THEN
  REWRITE_TAC[ARITH_RULE `k < MAX a b <=> k < a \/ k < b`] THEN
  REPEAT CONJ_TAC THENL
   [MESON_TAC[ARITH_RULE `i < SUC i`];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC CONG_ADD THEN ASM_MESON_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC CONG_MULT THEN ASM_MESON_TAC[]]);;

let SBU_NVAL_MONO = prove
 (`!t (V:num->num) V'.
        (!k. k < sbu_nbound t ==> V k <= V' k)
        ==> nval V t <= nval V' t`,
  MATCH_MP_TAC nterm_INDUCT THEN
  REWRITE_TAC[sbu_nbound; nval; LE_REFL] THEN
  REWRITE_TAC[ARITH_RULE `k < MAX a b <=> k < a \/ k < b`] THEN
  REPEAT CONJ_TAC THENL
   [MESON_TAC[ARITH_RULE `i < SUC i`];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC LE_ADD2 THEN ASM_MESON_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC LE_MULT2 THEN ASM_MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Closure lemmas for ndiophantine sets used below.                          *)
(* ------------------------------------------------------------------------- *)

let SBU_NDIOPH_AND = prove
 (`!P Q. ndiophantine {v:num->num | P v} /\ ndiophantine {v | Q v}
         ==> ndiophantine {v | P v /\ Q v}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `{v:num->num | P v /\ Q v} = {v | P v} INTER {v | Q v}`
  SUBST1_TAC THENL
   [SET_TAC[]; MATCH_MP_TAC NDIOPHANTINE_INTER THEN ASM_REWRITE_TAC[]]);;

let SBU_NDIOPH_TRUE = prove
 (`ndiophantine {v:num->num | T}`,
  MP_TAC(SPECL [`Nconst 0`; `Nconst 0`] NDIOPHANTINE_NTERM_EQ) THEN
  REWRITE_TAC[nval]);;

let SBU_NDIOPH_ALL_LT = prove
 (`!K P. (!i. i < K ==> ndiophantine {v:num->num | P i v:bool})
         ==> ndiophantine {v | !i:num. i < K ==> P i v}`,
  INDUCT_TAC THEN REWRITE_TAC[LT; SBU_NDIOPH_TRUE] THEN GEN_TAC THEN
  REWRITE_TAC[TAUT `(a \/ b ==> c) <=> (a ==> c) /\ (b ==> c)`;
              FORALL_AND_THM; FORALL_UNWIND_THM2] THEN
  STRIP_TAC THEN MATCH_MP_TAC SBU_NDIOPH_AND THEN ASM_SIMP_TAC[]);;

let SBU_NDIOPH_LE = prove
 (`!s t. ndiophantine {v:num->num | nval v s <= nval v t}`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPECL [`s:nterm`; `Nadd t (Nconst 1)`] NDIOPHANTINE_NTERM_LT) THEN
  REWRITE_TAC[nval; ARITH_RULE `a < b + 1 <=> a <= b`]);;

let SBU_NDIOPH_DIVPROD = prove
 (`!r a b c.
        ndiophantine {v:num->num | nval v r divides
                                   nproduct(1..nval v a)
                                           (\k. nval v b + nval v c * k)}`,
  SUBGOAL_THEN
   `ndiophantine {v:num->num | v 4 divides
                               nproduct(1..v 0) (\k. v 1 + v 2 * k)}`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`Nvar 0`; `Nvar 1`; `Nvar 2`; `Nvar 5`]
                  SBF_PRODUCT_AP_NTERM) THEN
    MP_TAC(ISPECL [`Nvar 5`; `Nmul (Nvar 4) (Nvar 6)`]
                  NDIOPHANTINE_NTERM_EQ) THEN
    REWRITE_TAC[IMP_IMP] THEN DISCH_THEN(MP_TAC o MATCH_MP SBU_NDIOPH_AND) THEN
    DISCH_THEN(MP_TAC o SPEC `6` o MATCH_MP NDIOPHANTINE_EXISTS_VAR) THEN
    DISCH_THEN(MP_TAC o SPEC `5` o MATCH_MP NDIOPHANTINE_EXISTS_VAR) THEN
    MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM; nval; ARITH_EQ; divides] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  FIRST_X_ASSUM(MP_TAC o
    SPEC `\i:num. if i = 0 then a else if i = 1 then b
                  else if i = 2 then c else r:nterm` o
    MATCH_MP NDIOPHANTINE_SUBST) THEN
  REWRITE_TAC[IN_ELIM_THM; ARITH_EQ]);;

let SBU_NDIOPH_CONG = prove
 (`!s t r. ndiophantine {v:num->num | (nval v s == nval v t)
                                      (mod (nval v r))}`,
  SUBGOAL_THEN `ndiophantine {v:num->num | (v 0 == v 1) (mod (v 2))}`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`Nadd (Nvar 0) (Nmul (Nvar 2) (Nvar 3))`;
                   `Nadd (Nvar 1) (Nmul (Nvar 2) (Nvar 4))`]
                  NDIOPHANTINE_NTERM_EQ) THEN
    DISCH_THEN(MP_TAC o SPEC `4` o MATCH_MP NDIOPHANTINE_EXISTS_VAR) THEN
    DISCH_THEN(MP_TAC o SPEC `3` o MATCH_MP NDIOPHANTINE_EXISTS_VAR) THEN
    MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM; nval; ARITH_EQ; cong; nat_mod];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  FIRST_X_ASSUM(MP_TAC o
    SPEC `\i:num. if i = 0 then s else if i = 1 then t else r:nterm` o
    MATCH_MP NDIOPHANTINE_SUBST) THEN
  REWRITE_TAC[IN_ELIM_THM; ARITH_EQ]);;

(* ------------------------------------------------------------------------- *)
(* Existential projection onto the odd variables.                            *)
(* ------------------------------------------------------------------------- *)

let sbu_pidx = new_definition
 `sbu_pidx k =
        if EVEN k then
          if EVEN(k DIV 2) then 2 * (k DIV 2 DIV 2)
          else 2 * (2 * (k DIV 2 DIV 2)) + 1
        else 2 * (2 * (k DIV 2) + 1) + 1`;;

let SBU_MERGE_PIDX = prove
 (`!v w W:num->num k. sna_merge v (sna_merge w W) (sbu_pidx k) =
                     sna_merge (sna_merge v w) W k`,
  REPEAT GEN_TAC THEN REWRITE_TAC[sbu_pidx] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
  REWRITE_TAC[SNA_MERGE; EVEN_ADD; EVEN_MULT; ARITH_EVEN;
              ARITH_RULE `(2 * m) DIV 2 = m /\ (2 * m + 1) DIV 2 = m`] THEN
  ASM_REWRITE_TAC[]);;

let SBU_MERGE_SPLIT = prove
 (`!f:num->num. sna_merge (\a. f(2 * a)) (\b. f(2 * b + 1)) = f`,
  REWRITE_TAC[FUN_EQ_THM; SNA_MERGE] THEN GEN_TAC THEN X_GEN_TAC `i:num` THEN
  COND_CASES_TAC THEN AP_TERM_TAC THEN POP_ASSUM MP_TAC THEN
  REWRITE_TAC[EVEN_MOD] THEN ARITH_TAC);;

let SBU_MERGE_PIDX_SPLIT = prove
 (`!v W:num->num.
        sna_merge (sna_merge v (\a. W(2 * a))) (\b. W(2 * b + 1)) =
        (\k. sna_merge v W (sbu_pidx k))`,
  REWRITE_TAC[FUN_EQ_THM; GSYM SBU_MERGE_PIDX; SBU_MERGE_SPLIT]);;

let SBU_NDIOPH_PROJECT = prove
 (`!s. ndiophantine s
       ==> ndiophantine
            {v:num->num | ?w. (\i. if EVEN i then v(i DIV 2) else w(i DIV 2))
                              IN s}`,
  GEN_TAC THEN REWRITE_TAC[ndiophantine; GSYM sna_merge; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:nterm` (X_CHOOSE_TAC `q:nterm`)) THEN
  MAP_EVERY EXISTS_TAC [`sna_subst (\k. Nvar(sbu_pidx k)) p`;
                        `sna_subst (\k. Nvar(sbu_pidx k)) q`] THEN
  ASM_REWRITE_TAC[SNA_NVAL_SUBST; nval] THEN
  X_GEN_TAC `v:num->num` THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `w:num->num` (X_CHOOSE_TAC `W:num->num`)) THEN
    EXISTS_TAC `sna_merge (w:num->num) W` THEN
    ASM_REWRITE_TAC[SBU_MERGE_PIDX; ETA_AX];
    DISCH_THEN(X_CHOOSE_TAC `W:num->num`) THEN
    MAP_EVERY EXISTS_TAC [`\a. (W:num->num)(2 * a)`;
                          `\b. (W:num->num)(2 * b + 1)`] THEN
    ASM_REWRITE_TAC[SBU_MERGE_PIDX_SPLIT]]);;

(* ------------------------------------------------------------------------- *)
(* Elementary number theory: bounds, products, Chinese remainders.           *)
(* ------------------------------------------------------------------------- *)

let SBU_BOUND_EXISTS = prove
 (`!K (f:num->num). ?u. !j. j < K ==> f j <= u`,
  INDUCT_TAC THENL [REWRITE_TAC[LT]; ALL_TAC] THEN
  GEN_TAC THEN FIRST_X_ASSUM(X_CHOOSE_TAC `u:num` o SPEC `f:num->num`) THEN
  EXISTS_TAC `u + (f:num->num) K` THEN X_GEN_TAC `j:num` THEN
  REWRITE_TAC[LT] THEN STRIP_TAC THENL
   [ASM_REWRITE_TAC[] THEN ARITH_TAC;
    FIRST_X_ASSUM(MP_TAC o SPEC `j:num`) THEN ASM_REWRITE_TAC[] THEN
    ARITH_TAC]);;

let SBU_DIVIDES_NPRODUCT = prove
 (`!(f:A->num) s n a. FINITE s /\ a IN s /\ n divides f a
                      ==> n divides nproduct s f`,
  GEN_TAC THEN REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN REWRITE_TAC[NOT_IN_EMPTY] THEN
  SIMP_TAC[IN_INSERT; NPRODUCT_CLAUSES] THEN
  MESON_TAC[DIVIDES_LMUL; DIVIDES_RMUL]);;

let SBU_PRIME_DIVIDES_NPRODUCT = prove
 (`!p s (f:A->num). prime p /\ FINITE s /\ p divides (nproduct s f)
                    ==> ?x. x IN s /\ p divides (f x)`,
  GEN_TAC THEN REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  DISCH_TAC THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[NPRODUCT_CLAUSES; IN_INSERT; NOT_IN_EMPTY] THEN
  ASM_MESON_TAC[PRIME_DIVPROD; DIVIDES_ONE; PRIME_1]);;

let SBU_COPRIME_NPRODUCT = prove
 (`!Y (m:num->num).
        (!k k'. 1 <= k /\ k <= SUC Y /\ 1 <= k' /\ k' <= SUC Y /\ ~(k = k')
                ==> coprime(m k,m k'))
        ==> coprime(nproduct(1..Y) m,m(SUC Y))`,
  REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[COPRIME_SYM] THEN
  MATCH_MP_TAC COPRIME_NPRODUCT THEN REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC);;

let SBU_CONG_NPRODUCT = prove
 (`!Y (m:num->num) a b.
        (!k k'. 1 <= k /\ k <= Y /\ 1 <= k' /\ k' <= Y /\ ~(k = k')
                ==> coprime(m k,m k')) /\
        (!k. 1 <= k /\ k <= Y ==> (a == b) (mod (m k)))
        ==> (a == b) (mod (nproduct(1..Y) m))`,
  INDUCT_TAC THEN
  REWRITE_TAC[NPRODUCT_CLAUSES_NUMSEG; ARITH_EQ; CONG_MOD_1] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "c") (LABEL_TAC "m")) THEN
  REWRITE_TAC[ARITH_RULE `1 <= SUC n`] THEN
  MATCH_MP_TAC CONG_CHINESE THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SBU_COPRIME_NPRODUCT THEN ASM_REWRITE_TAC[];
    FIRST_X_ASSUM MATCH_MP_TAC THEN CONJ_TAC THEN REPEAT STRIP_TAC THENL
     [USE_THEN "c" MATCH_MP_TAC THEN ASM_ARITH_TAC;
      USE_THEN "m" MATCH_MP_TAC THEN ASM_ARITH_TAC];
    USE_THEN "m" MATCH_MP_TAC THEN ARITH_TAC]);;

let SBU_CONG_EQ_ADD_MUL = prove
 (`!x a q n. (x:num) = a + q * n ==> (x == a) (mod n)`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(NUMBER_RULE
   `!a b n m. m divides n ==> (a + b * n == a:num) (mod m)`) THEN
  REWRITE_TAC[DIVIDES_REFL]);;

let SBU_CRT = prove
 (`!Y (m:num->num) (r:num->num).
        (!k. 1 <= k /\ k <= Y ==> ~(m k = 0)) /\
        (!k k'. 1 <= k /\ k <= Y /\ 1 <= k' /\ k' <= Y /\ ~(k = k')
                ==> coprime(m k,m k'))
        ==> ?a. !k. 1 <= k /\ k <= Y ==> (a == r k) (mod (m k))`,
  INDUCT_TAC THENL [MESON_TAC[ARITH_RULE `~(1 <= k /\ k <= 0)`]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "z") (LABEL_TAC "c")) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`m:num->num`; `r:num->num`]) THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
     [USE_THEN "z" MATCH_MP_TAC THEN ASM_ARITH_TAC;
      USE_THEN "c" MATCH_MP_TAC THEN ASM_ARITH_TAC];
    DISCH_THEN(X_CHOOSE_TAC `a:num`)] THEN
  MP_TAC(ISPECL [`nproduct(1..Y) (m:num->num)`; `(m:num->num)(SUC Y)`;
                 `a:num`; `(r:num->num)(SUC Y)`] CHINESE_REMAINDER) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC SBU_COPRIME_NPRODUCT THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[NPRODUCT_EQ_0_NUMSEG] THEN
      DISCH_THEN(X_CHOOSE_THEN `k:num` STRIP_ASSUME_TAC) THEN
      USE_THEN "z" (MP_TAC o SPEC `k:num`) THEN
      ANTS_TAC THENL [ASM_ARITH_TAC; ASM_REWRITE_TAC[]];
      USE_THEN "z" MATCH_MP_TAC THEN ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`x:num`; `q1:num`; `q2:num`] THEN STRIP_TAC THEN
  EXISTS_TAC `x:num` THEN X_GEN_TAC `k:num` THEN STRIP_TAC THEN
  ASM_CASES_TAC `k = SUC Y` THENL
   [FIRST_X_ASSUM SUBST1_TAC THEN MATCH_MP_TAC SBU_CONG_EQ_ADD_MUL THEN
    EXISTS_TAC `q2:num` THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC CONG_TRANS THEN EXISTS_TAC `a:num` THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONG_DIVIDES_MODULUS THEN
    EXISTS_TAC `nproduct(1..Y) (m:num->num)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC SBU_CONG_EQ_ADD_MUL THEN
      EXISTS_TAC `q1:num` THEN FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC SBU_DIVIDES_NPRODUCT THEN EXISTS_TAC `k:num` THEN
      REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG; DIVIDES_REFL] THEN ASM_ARITH_TAC];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC]);;

let SBU_CRT_SHIFT = prove
 (`!Y (m:num->num) (r:num->num) b.
        (!k. 1 <= k /\ k <= Y ==> ~(m k = 0)) /\
        (!k k'. 1 <= k /\ k <= Y /\ 1 <= k' /\ k' <= Y /\ ~(k = k')
                ==> coprime(m k,m k'))
        ==> ?d. !k. 1 <= k /\ k <= Y ==> (d + b == r k) (mod (m k))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `r:num->num` o MATCH_MP SBU_CRT) THEN
  DISCH_THEN(X_CHOOSE_THEN `a:num` (LABEL_TAC "a")) THEN
  SUBGOAL_THEN `?e. nproduct(1..Y) (m:num->num) = SUC e`
  (X_CHOOSE_TAC `e:num`) THENL
   [MP_TAC(SPEC `nproduct(1..Y) (m:num->num)` num_CASES) THEN
    REWRITE_TAC[NPRODUCT_EQ_0_NUMSEG] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `(a:num) + b * e` THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC CONG_TRANS THEN EXISTS_TAC `a:num` THEN CONJ_TAC THENL
   [ALL_TAC; USE_THEN "a" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]] THEN
  MATCH_MP_TAC(NUMBER_RULE
   `!x a b n m. (x:num) = a + b * n /\ m divides n ==> (x == a) (mod m)`) THEN
  MAP_EVERY EXISTS_TAC [`b:num`; `nproduct(1..Y) (m:num->num)`] THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[MULT_SUC] THEN ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC SBU_DIVIDES_NPRODUCT THEN EXISTS_TAC `k:num` THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG; DIVIDES_REFL]);;

let SBU_NPRODUCT_AP = prove
 (`!Y t. 1 <= Y ==> ?c. nproduct(1..Y) (\k. 1 + t * k) = 1 + (c + 1) * t`,
  INDUCT_TAC THEN REWRITE_TAC[ARITH_RULE `~(1 <= 0)`] THEN GEN_TAC THEN
  REWRITE_TAC[NPRODUCT_CLAUSES_NUMSEG; ARITH_RULE `1 <= SUC n`] THEN
  ASM_CASES_TAC `Y = 0` THENL
   [ASM_REWRITE_TAC[NPRODUCT_CLAUSES_NUMSEG; ARITH_EQ] THEN
    EXISTS_TAC `0` THEN ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `t:num`) THEN ASM_SIMP_TAC[LE_1] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num` SUBST1_TAC) THEN
  EXISTS_TAC `(Y + 1) + c + (c + 1) * t * (Y + 1)` THEN
  REWRITE_TAC[ADD1] THEN CONV_TAC NUM_RING);;

let SBU_AP_COPRIME = prove
 (`!Y q k k'. Y <= q /\ 1 <= k /\ k <= Y /\ 1 <= k' /\ k' <= Y /\ ~(k = k')
              ==> coprime(1 + FACT q * k,1 + FACT q * k')`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!k d. 1 <= d /\ d <= q ==> coprime(1 + FACT q * k,1 + FACT q * (k + d))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(NUMBER_RULE
     `!d t k. d divides t ==> coprime(1 + t * k,1 + t * (k + d))`) THEN
    MATCH_MP_TAC DIVIDES_FACT THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(DISJ_CASES_TAC o MATCH_MP
   (ARITH_RULE `~(k:num = k') ==> k < k' \/ k' < k`)) THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL [`k:num`; `k' - k:num`]);
    ONCE_REWRITE_TAC[COPRIME_SYM] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`k':num`; `k - k':num`])] THEN
  (ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC]) THEN
  ASM_SIMP_TAC[ARITH_RULE `a:num < b ==> a + (b - a) = b`]);;

let SBU_FACTOR_LEMMA = prove
 (`!m d u w. w <= u /\ (d + u + 1 == w) (mod m)
             ==> m divides nproduct(1..u + 1) (\k. d + k)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SBU_DIVIDES_NPRODUCT THEN
  EXISTS_TAC `(u + 1) - w` THEN REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN
  CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `d + u + 1 = (d + ((u + 1) - w)) + w` SUBST_ALL_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC(NUMBER_RULE
   `!m x w. (x + w == w:num) (mod m) ==> m divides x`) THEN
  EXISTS_TAC `w:num` THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The Davis-Putnam-Robinson equivalence, for abstract P and Q that depend   *)
(* only on the variables below K and respect congruences (and are monotone). *)
(* ------------------------------------------------------------------------- *)

let SBU_CORE_IMP = prove
 (`!(P:(num->num)->num) (Q:(num->num)->num) K (v:num->num) x Y.
        (!V V' m. (!k. k < K ==> (V k == V' k) (mod m))
                  ==> (P V == P V') (mod m)) /\
        (!V V' m. (!k. k < K ==> (V k == V' k) (mod m))
                  ==> (Q V == Q V') (mod m)) /\
        1 <= Y /\
        (!n. n < Y
             ==> ?w. P(\i. if EVEN i then if i DIV 2 = x then n
                                          else v(i DIV 2)
                           else w(i DIV 2)) =
                     Q(\i. if EVEN i then if i DIV 2 = x then n
                                          else v(i DIV 2)
                           else w(i DIV 2)))
        ==> ?u t c z d.
              Y <= z /\ u <= z /\ (!i. i < K ==> v i <= z) /\
              FACT(P(\k. z) + Q(\k. z) + z + 1) = t /\
              nproduct(1..Y) (\k. 1 + t * k) = 1 + (c + 1) * t /\
              (!j. j < K
                   ==> (1 + (c + 1) * t) divides
                       nproduct(1..u + 1) (\k. d j + k)) /\
              (P(\i. if EVEN i then if i DIV 2 = x then c else v(i DIV 2)
                     else d(i DIV 2) + u + 1) ==
               Q(\i. if EVEN i then if i DIV 2 = x then c else v(i DIV 2)
                     else d(i DIV 2) + u + 1)) (mod (1 + (c + 1) * t))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "KP") (CONJUNCTS_THEN2
   (LABEL_TAC "KQ") (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
  DISCH_THEN(X_CHOOSE_THEN `W:num->num->num` (LABEL_TAC "W") o
    REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
  MP_TAC(GEN `n:num` (ISPECL [`K:num`; `(W:num->num->num) n`]
    SBU_BOUND_EXISTS)) THEN
  REWRITE_TAC[SKOLEM_THM] THEN DISCH_THEN(X_CHOOSE_TAC `U:num->num`) THEN
  MP_TAC(ISPECL [`Y:num`; `U:num->num`] SBU_BOUND_EXISTS) THEN
  DISCH_THEN(X_CHOOSE_TAC `u:num`) THEN
  SUBGOAL_THEN `!n j. n < Y /\ j < K ==> (W:num->num->num) n j <= u`
  (LABEL_TAC "u") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC LE_TRANS THEN
    EXISTS_TAC `(U:num->num) n` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`K:num`; `v:num->num`] SBU_BOUND_EXISTS) THEN
  DISCH_THEN(X_CHOOSE_TAC `a:num`) THEN
  ABBREV_TAC `z = (Y:num) + u + a` THEN
  ABBREV_TAC `t = FACT((P:(num->num)->num) (\k. z) +
                       (Q:(num->num)->num) (\k. z) + z + 1)` THEN
  MP_TAC(ISPECL [`Y:num`; `t:num`] SBU_NPRODUCT_AP) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `c:num`) THEN
  SUBGOAL_THEN
   `!k k'. 1 <= k /\ k <= Y /\ 1 <= k' /\ k' <= Y /\ ~(k = k')
           ==> coprime(1 + t * k,1 + t * k')`
  (LABEL_TAC "cop") THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "t" THEN
    MATCH_MP_TAC SBU_AP_COPRIME THEN EXISTS_TAC `Y:num` THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "z" THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. ?e. !k. 1 <= k /\ k <= Y
                ==> (e + u + 1 == (W:num->num->num) (k - 1) j)
                    (mod (1 + t * k))`
  MP_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`Y:num`; `\k:num. 1 + t * k`;
                   `\k:num. (W:num->num->num) (k - 1) j`; `u + 1`]
                  SBU_CRT_SHIFT) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:num->num` (LABEL_TAC "d")) THEN
  MAP_EVERY EXISTS_TAC [`u:num`; `t:num`; `c:num`; `z:num`; `d:num->num`] THEN
  REPEAT CONJ_TAC THENL
   [EXPAND_TAC "z" THEN ARITH_TAC;
    EXPAND_TAC "z" THEN ARITH_TAC;
    REPEAT STRIP_TAC THEN EXPAND_TAC "z" THEN
    MATCH_MP_TAC(ARITH_RULE `x <= a ==> x <= (y:num) + u + a`) THEN
    ASM_SIMP_TAC[];
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    UNDISCH_TAC `nproduct(1..Y) (\k. 1 + t * k) = 1 + (c + 1) * t` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[GSYM CONG_0_DIVIDES] THEN MATCH_MP_TAC SBU_CONG_NPRODUCT THEN
    REWRITE_TAC[] THEN CONJ_TAC THENL [USE_THEN "cop" ACCEPT_TAC; ALL_TAC] THEN
    X_GEN_TAC `k:num` THEN STRIP_TAC THEN REWRITE_TAC[CONG_0_DIVIDES] THEN
    MATCH_MP_TAC SBU_FACTOR_LEMMA THEN
    EXISTS_TAC `(W:num->num->num) (k - 1) j` THEN CONJ_TAC THENL
     [USE_THEN "u" MATCH_MP_TAC THEN ASM_ARITH_TAC;
      USE_THEN "d" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  UNDISCH_TAC `nproduct(1..Y) (\k. 1 + t * k) = 1 + (c + 1) * t` THEN
  DISCH_THEN(fun th -> SUBST1_TAC(SYM th) THEN ASSUME_TAC th) THEN
  MATCH_MP_TAC SBU_CONG_NPRODUCT THEN REWRITE_TAC[] THEN
  CONJ_TAC THENL [USE_THEN "cop" ACCEPT_TAC; ALL_TAC] THEN
  X_GEN_TAC `k:num` THEN STRIP_TAC THEN
  SUBGOAL_THEN `(c == k - 1) (mod (1 + t * k))` ASSUME_TAC THENL
   [MATCH_MP_TAC(NUMBER_RULE
     `!g c n t. g divides 1 + (c + 1) * t /\ g divides 1 + t * (n + 1)
                ==> (c == n) (mod g)`) THEN
    EXISTS_TAC `t:num` THEN CONJ_TAC THENL
     [UNDISCH_TAC `nproduct(1..Y) (\k. 1 + t * k) = 1 + (c + 1) * t` THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC SBU_DIVIDES_NPRODUCT THEN EXISTS_TAC `k:num` THEN
      ASM_REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG; DIVIDES_REFL];
      SUBGOAL_THEN `k - 1 + 1 = k` SUBST1_TAC THENL
       [ASM_ARITH_TAC; REWRITE_TAC[DIVIDES_REFL]]];
    ALL_TAC] THEN
  USE_THEN "W" (MP_TAC o SPEC `k - 1`) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN(LABEL_TAC "Wk")] THEN
  SUBGOAL_THEN
   `!l. l < K
        ==> ((if EVEN l then if l DIV 2 = x then c else (v:num->num)(l DIV 2)
              else (d:num->num)(l DIV 2) + u + 1) ==
             (if EVEN l then if l DIV 2 = x then k - 1 else v(l DIV 2)
              else (W:num->num->num) (k - 1) (l DIV 2))) (mod (1 + t * k))`
  (LABEL_TAC "pt") THENL
   [X_GEN_TAC `l:num` THEN DISCH_TAC THEN
    ASM_CASES_TAC `EVEN l` THEN ASM_REWRITE_TAC[] THENL
     [COND_CASES_TAC THEN ASM_REWRITE_TAC[CONG_REFL];
      USE_THEN "d" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC CONG_TRANS THEN
  EXISTS_TAC
   `(P:(num->num)->num)
    (\i. if EVEN i then if i DIV 2 = x then k - 1 else (v:num->num)(i DIV 2)
         else (W:num->num->num) (k - 1) (i DIV 2))` THEN
  CONJ_TAC THENL
   [USE_THEN "KP" MATCH_MP_TAC THEN REWRITE_TAC[] THEN
    USE_THEN "pt" ACCEPT_TAC;
    REMOVE_THEN "Wk" SUBST1_TAC THEN ONCE_REWRITE_TAC[CONG_SYM] THEN
    USE_THEN "KQ" MATCH_MP_TAC THEN REWRITE_TAC[] THEN
    USE_THEN "pt" ACCEPT_TAC]);;

let SBU_CORE_REV = prove
 (`!(P:(num->num)->num) (Q:(num->num)->num) K (v:num->num) x Y u t c z d.
        (!V V' m. (!k. k < K ==> (V k == V' k) (mod m))
                  ==> (P V == P V') (mod m)) /\
        (!V V' m. (!k. k < K ==> (V k == V' k) (mod m))
                  ==> (Q V == Q V') (mod m)) /\
        (!V V'. (!k. k < K ==> V k <= V' k) ==> P V <= P V') /\
        (!V V'. (!k. k < K ==> V k <= V' k) ==> Q V <= Q V') /\
        Y <= z /\ u <= z /\ (!i. i < K ==> v i <= z) /\
        FACT(P(\k. z) + Q(\k. z) + z + 1) = t /\
        nproduct(1..Y) (\k. 1 + t * k) = 1 + (c + 1) * t /\
        (!j. j < K
             ==> (1 + (c + 1) * t) divides
                 nproduct(1..u + 1) (\k. d j + k)) /\
        (P(\i. if EVEN i then if i DIV 2 = x then c else v(i DIV 2)
               else d(i DIV 2) + u + 1) ==
         Q(\i. if EVEN i then if i DIV 2 = x then c else v(i DIV 2)
               else d(i DIV 2) + u + 1)) (mod (1 + (c + 1) * t))
        ==> !n. n < Y
                ==> ?w. P(\i. if EVEN i then if i DIV 2 = x then n
                                             else v(i DIV 2)
                              else w(i DIV 2)) =
                        Q(\i. if EVEN i then if i DIV 2 = x then n
                                             else v(i DIV 2)
                              else w(i DIV 2))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "KP") MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "KQ") MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "MP") MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "MQ") MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "vz") MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "t") MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "c") MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "div") (LABEL_TAC "cong")) THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(1 + t * (n + 1)) divides (1 + (c + 1) * t)` ASSUME_TAC THENL
   [USE_THEN "c" (SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC SBU_DIVIDES_NPRODUCT THEN EXISTS_TAC `n + 1` THEN
    REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG; DIVIDES_REFL] THEN
    UNDISCH_TAC `n < (Y:num)` THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(t = 0)` ASSUME_TAC THENL
   [USE_THEN "t" (SUBST1_TAC o SYM) THEN REWRITE_TAC[FACT_NZ]; ALL_TAC] THEN
  MP_TAC(SPEC `1 + t * (n + 1)` PRIME_FACTOR) THEN ANTS_TAC THENL
   [REWRITE_TAC[ARITH_RULE `1 + x = 1 <=> x = 0`; MULT_EQ_0] THEN
    ASM_REWRITE_TAC[ADD_EQ_0; ARITH_EQ];
    DISCH_THEN(X_CHOOSE_THEN `r:num` STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN `~(r divides t)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN `r divides 1` MP_TAC THENL
     [MATCH_MP_TAC(NUMBER_RULE
       `!r t k. r divides 1 + t * k /\ r divides t ==> r divides 1`) THEN
      MAP_EVERY EXISTS_TAC [`t:num`; `n + 1`] THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[DIVIDES_ONE] THEN DISCH_TAC THEN
      UNDISCH_TAC `prime r` THEN ASM_REWRITE_TAC[PRIME_1]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(P:(num->num)->num) (\k. z) + (Q:(num->num)->num) (\k. z) + z + 1 < r`
  ASSUME_TAC THENL
   [MP_TAC(SPEC `r:num` DIVIDES_FACT_PRIME) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC
     `(P:(num->num)->num) (\k. z) + (Q:(num->num)->num) (\k. z) + z + 1`) THEN
    USE_THEN "t" SUBST1_TAC THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(c == n) (mod (r:num))` ASSUME_TAC THENL
   [MATCH_MP_TAC(NUMBER_RULE
     `!g c n t. g divides 1 + (c + 1) * t /\ g divides 1 + t * (n + 1)
                ==> (c == n) (mod g)`) THEN
    EXISTS_TAC `t:num` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC DIVIDES_TRANS THEN EXISTS_TAC `1 + t * (n + 1)` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. ?l. (j:num) < K ==> l <= u /\ ((d:num->num) j + u + 1 == l) (mod r)`
  MP_TAC THENL
   [X_GEN_TAC `j:num` THEN ASM_CASES_TAC `(j:num) < K` THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`r:num`; `1..u + 1`; `\k:num. (d:num->num) j + k`]
                  SBU_PRIME_DIVIDES_NPRODUCT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[FINITE_NUMSEG] THEN MATCH_MP_TAC DIVIDES_TRANS THEN
      EXISTS_TAC `1 + (c + 1) * t` THEN CONJ_TAC THENL
       [MATCH_MP_TAC DIVIDES_TRANS THEN EXISTS_TAC `1 + t * (n + 1)` THEN
        ASM_REWRITE_TAC[];
        USE_THEN "div" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    REWRITE_TAC[IN_NUMSEG] THEN
    DISCH_THEN(X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `(u + 1) - i` THEN CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `(d:num->num) j + u + 1 = (d j + i) + ((u + 1) - i)`
    SUBST1_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC(NUMBER_RULE
     `!r x l. r divides x ==> (x + l == l:num) (mod r)`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `L:num->num` (LABEL_TAC "L")) THEN
  SUBGOAL_THEN
   `!l. l < K
        ==> (if EVEN l then if l DIV 2 = x then n else (v:num->num)(l DIV 2)
             else (L:num->num)(l DIV 2)) <= z`
  (LABEL_TAC "le") THENL
   [X_GEN_TAC `l:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `l DIV 2 < K` ASSUME_TAC THENL
     [UNDISCH_TAC `(l:num) < K` THEN ARITH_TAC; ALL_TAC] THEN
    ASM_CASES_TAC `EVEN l` THEN ASM_REWRITE_TAC[] THENL
     [COND_CASES_TAC THENL
       [UNDISCH_TAC `n < (Y:num)` THEN UNDISCH_TAC `(Y:num) <= z` THEN
        ARITH_TAC;
        USE_THEN "vz" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `u:num` THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!l. l < K
        ==> ((if EVEN l then if l DIV 2 = x then n else (v:num->num)(l DIV 2)
              else (L:num->num)(l DIV 2)) ==
             (if EVEN l then if l DIV 2 = x then c else v(l DIV 2)
              else (d:num->num)(l DIV 2) + u + 1)) (mod r)`
  (LABEL_TAC "pt") THENL
   [X_GEN_TAC `l:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `l DIV 2 < K` ASSUME_TAC THENL
     [UNDISCH_TAC `(l:num) < K` THEN ARITH_TAC; ALL_TAC] THEN
    ASM_CASES_TAC `EVEN l` THEN ASM_REWRITE_TAC[] THENL
     [COND_CASES_TAC THEN REWRITE_TAC[CONG_REFL] THEN
      ONCE_REWRITE_TAC[CONG_SYM] THEN ASM_REWRITE_TAC[];
      ONCE_REWRITE_TAC[CONG_SYM] THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  EXISTS_TAC `L:num->num` THEN MATCH_MP_TAC CONG_IMP_EQ THEN
  EXISTS_TAC `r:num` THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC LET_TRANS THEN
    EXISTS_TAC `(P:(num->num)->num) (\k. z)` THEN CONJ_TAC THENL
     [USE_THEN "MP" MATCH_MP_TAC THEN REWRITE_TAC[] THEN
      USE_THEN "le" ACCEPT_TAC;
      UNDISCH_TAC
       `(P:(num->num)->num) (\k. z) + (Q:(num->num)->num) (\k. z) + z + 1
        < r` THEN ARITH_TAC];
    MATCH_MP_TAC LET_TRANS THEN
    EXISTS_TAC `(Q:(num->num)->num) (\k. z)` THEN CONJ_TAC THENL
     [USE_THEN "MQ" MATCH_MP_TAC THEN REWRITE_TAC[] THEN
      USE_THEN "le" ACCEPT_TAC;
      UNDISCH_TAC
       `(P:(num->num)->num) (\k. z) + (Q:(num->num)->num) (\k. z) + z + 1
        < r` THEN ARITH_TAC];
    MATCH_MP_TAC CONG_TRANS THEN
    EXISTS_TAC
     `(P:(num->num)->num)
      (\i. if EVEN i then if i DIV 2 = x then c else (v:num->num)(i DIV 2)
           else (d:num->num)(i DIV 2) + u + 1)` THEN
    CONJ_TAC THENL
     [USE_THEN "KP" MATCH_MP_TAC THEN REWRITE_TAC[] THEN
      USE_THEN "pt" ACCEPT_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC CONG_TRANS THEN
    EXISTS_TAC
     `(Q:(num->num)->num)
      (\i. if EVEN i then if i DIV 2 = x then c else (v:num->num)(i DIV 2)
           else (d:num->num)(i DIV 2) + u + 1)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC CONG_DIVIDES_MODULUS THEN
      EXISTS_TAC `1 + (c + 1) * t` THEN CONJ_TAC THENL
       [USE_THEN "cong" ACCEPT_TAC;
        MATCH_MP_TAC DIVIDES_TRANS THEN EXISTS_TAC `1 + t * (n + 1)` THEN
        ASM_REWRITE_TAC[]];
      ONCE_REWRITE_TAC[CONG_SYM] THEN USE_THEN "KQ" MATCH_MP_TAC THEN
      REWRITE_TAC[] THEN USE_THEN "pt" ACCEPT_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* The diophantine set of the Davis-Putnam-Robinson conditions. In the       *)
(* merged assignment V, V(2i) = v i, V 1 = u, V 3 = t, V 5 = c, V 7 = z and  *)
(* V(2j + 9) = d j.                                                          *)
(* ------------------------------------------------------------------------- *)

let sbu_bqsub = new_definition
 `sbu_bqsub x l =
        if EVEN l then if l DIV 2 = x then Nvar 5 else Nvar l
        else Nadd (Nvar(l + 8)) (Nadd (Nvar 1) (Nconst 1))`;;

let sbu_bqset = new_definition
 `sbu_bqset p q x y =
    {V:num->num |
       nval V (Nvar(2 * y)) <= nval V (Nvar 7) /\
       nval V (Nvar 1) <= nval V (Nvar 7) /\
       (!i. i < sbu_nbound p + sbu_nbound q
            ==> nval V (Nvar(2 * i)) <= nval V (Nvar 7)) /\
       FACT(nval V (Nadd (sna_subst (\k. Nvar 7) p)
                         (Nadd (sna_subst (\k. Nvar 7) q)
                               (Nadd (Nvar 7) (Nconst 1))))) =
       nval V (Nvar 3) /\
       nproduct(1..nval V (Nvar(2 * y)))
               (\k. nval V (Nconst 1) + nval V (Nvar 3) * k) =
       nval V (Nadd (Nconst 1) (Nmul (Nadd (Nvar 5) (Nconst 1)) (Nvar 3))) /\
       (!j. j < sbu_nbound p + sbu_nbound q
            ==> nval V (Nadd (Nconst 1)
                             (Nmul (Nadd (Nvar 5) (Nconst 1)) (Nvar 3)))
                divides
                nproduct(1..nval V (Nadd (Nvar 1) (Nconst 1)))
                        (\k. nval V (Nvar(2 * j + 9)) +
                             nval V (Nconst 1) * k)) /\
       (nval V (sna_subst (sbu_bqsub x) p) ==
        nval V (sna_subst (sbu_bqsub x) q))
       (mod (nval V (Nadd (Nconst 1)
                          (Nmul (Nadd (Nvar 5) (Nconst 1)) (Nvar 3)))))}`;;

let SBU_BQSET_DIOPH = prove
 (`!p q x y. ndiophantine(sbu_bqset p q x y)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[sbu_bqset] THEN
  REPEAT(MATCH_MP_TAC SBU_NDIOPH_AND THEN CONJ_TAC) THEN
  TRY(MATCH_MP_TAC SBU_NDIOPH_ALL_LT THEN GEN_TAC THEN DISCH_TAC) THEN
  REWRITE_TAC[SBU_NDIOPH_LE; SBF_FACT_NTERM; SBF_PRODUCT_AP_NTERM;
              SBU_NDIOPH_DIVPROD; SBU_NDIOPH_CONG]);;

let SBU_BQSUB_NVAL = prove
 (`!v w x i.
        nval (\i. if EVEN i then v(i DIV 2) else w(i DIV 2)) (sbu_bqsub x i) =
        if EVEN i then if i DIV 2 = x then w 2 else v(i DIV 2)
        else w(i DIV 2 + 4) + w 0 + 1`,
  REPEAT GEN_TAC THEN REWRITE_TAC[sbu_bqsub] THEN
  ASM_CASES_TAC `EVEN i` THEN ASM_REWRITE_TAC[] THENL
   [COND_CASES_TAC THEN ASM_REWRITE_TAC[nval] THEN CONV_TAC NUM_REDUCE_CONV;
    REWRITE_TAC[nval; EVEN_ADD; ARITH_EVEN] THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[ARITH_RULE `(i + 8) DIV 2 = i DIV 2 + 4`]]);;

let SBU_NVAL_BOUNDS = prove
 (`!p q K. sbu_nbound p + sbu_nbound q = K
           ==> (!V V' m. (!k. k < K ==> (V k == V' k) (mod m))
                         ==> (nval V p == nval V' p) (mod m)) /\
               (!V V' m. (!k. k < K ==> (V k == V' k) (mod m))
                         ==> (nval V q == nval V' q) (mod m)) /\
               (!V V'. (!k. k < K ==> V k <= V' k)
                       ==> nval V p <= nval V' p) /\
               (!V V'. (!k. k < K ==> V k <= V' k)
                       ==> nval V q <= nval V' q)`,
  REPEAT GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THENL
   [MATCH_MP_TAC SBU_NVAL_CONG; MATCH_MP_TAC SBU_NVAL_CONG;
    MATCH_MP_TAC SBU_NVAL_MONO; MATCH_MP_TAC SBU_NVAL_MONO] THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC);;

let SBU_BQSET_REP = prove
 (`!p q x y.
        {v | !n. n < v y
                 ==> ?w. nval (\i. if EVEN i then if i DIV 2 = x then n
                                                  else v(i DIV 2)
                                   else w(i DIV 2)) p =
                         nval (\i. if EVEN i then if i DIV 2 = x then n
                                                  else v(i DIV 2)
                                   else w(i DIV 2)) q} =
        {v | v y = 0} UNION
        {v | ?w. (\i. if EVEN i then v(i DIV 2) else w(i DIV 2)) IN
                 sbu_bqset p q x y}`,
  REPEAT GEN_TAC THEN GEN_REWRITE_TAC I [EXTENSION] THEN
  X_GEN_TAC `v:num->num` THEN REWRITE_TAC[IN_UNION; IN_ELIM_THM] THEN
  ASM_CASES_TAC `(v:num->num) y = 0` THEN ASM_REWRITE_TAC[LT] THEN
  REWRITE_TAC[sbu_bqset; IN_ELIM_THM; SNA_NVAL_SUBST; SBU_BQSUB_NVAL;
              nval] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[EVEN_DOUBLE; EVEN_ADD; EVEN_MULT; ARITH_EVEN; MULT_CLAUSES;
              ARITH_RULE `(2 * i) DIV 2 = i /\ (2 * j + 9) DIV 2 = j + 4`] THEN
  ABBREV_TAC `K = sbu_nbound p + sbu_nbound q` THEN
  MP_TAC(ISPECL [`p:nterm`; `q:nterm`; `K:num`] SBU_NVAL_BOUNDS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`\V:num->num. nval V p`; `\V:num->num. nval V q`;
                   `K:num`; `v:num->num`; `x:num`; `(v:num->num) y`]
                  SBU_CORE_IMP) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[ARITH_RULE `1 <= n <=> ~(n = 0)`]; ALL_TAC] THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`u:num`; `t:num`; `c:num`; `z:num`; `d:num->num`] THEN
    STRIP_TAC THEN
    EXISTS_TAC `\k. if k = 0 then u else if k = 1 then t
                    else if k = 2 then c else if k = 3 then z
                    else (d:num->num)(k - 4)` THEN
    REWRITE_TAC[ARITH_EQ; ARITH_RULE
     `~(j + 4 = 0) /\ ~(j + 4 = 1) /\ ~(j + 4 = 2) /\ ~(j + 4 = 3) /\
      (j + 4) - 4 = j`] THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN X_GEN_TAC `w:num->num` THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`\V:num->num. nval V p`; `\V:num->num. nval V q`;
                   `K:num`; `v:num->num`; `x:num`; `(v:num->num) y`;
                   `(w:num->num) 0`; `(w:num->num) 1`; `(w:num->num) 2`;
                   `(w:num->num) 3`; `\j. (w:num->num)(j + 4)`]
                  SBU_CORE_REV) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The theorem of Davis, Putnam and Robinson.                                *)
(* ------------------------------------------------------------------------- *)

let NDIOPHANTINE_BOUNDED_FORALL = prove
 (`!s x y. ndiophantine s
          ==> ndiophantine
               {v:num->num | !n. n < v y
                                 ==> (\i. if i = x then n else v i) IN s}`,
  REPEAT GEN_TAC THEN GEN_REWRITE_TAC LAND_CONV [ndiophantine] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:nterm` (X_CHOOSE_TAC `q:nterm`)) THEN
  ASM_REWRITE_TAC[SBU_BQSET_REP] THEN
  MATCH_MP_TAC NDIOPHANTINE_UNION THEN CONJ_TAC THENL
   [MP_TAC(SPECL [`Nvar y`; `Nconst 0`] NDIOPHANTINE_NTERM_EQ) THEN
    REWRITE_TAC[nval];
    MATCH_MP_TAC SBU_NDIOPH_PROJECT THEN REWRITE_TAC[SBU_BQSET_DIOPH]]);;

(* ------------------------------------------------------------------------- *)
(* The Matiyasevich-Robinson-Davis-Putnam theorem.                           *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The value of a term depends only on finitely many variables, and so does *)
(* membership in a diophantine set of assignments.                          *)
(* ------------------------------------------------------------------------- *)

let SFL_NVAL_SUPPORT = prove
 (`!t. ?N. !v v'. (!i. i < N ==> v i = v' i) ==> nval v t = nval v' t`,
  MATCH_MP_TAC nterm_INDUCT THEN REWRITE_TAC[nval] THEN CONJ_TAC THENL
   [X_GEN_TAC `j:num` THEN EXISTS_TAC `j + 1:num` THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THEN MAP_EVERY X_GEN_TAC [`s:nterm`; `t:nterm`] THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (X_CHOOSE_TAC `M:num`) (X_CHOOSE_TAC `N:num`)) THEN
  EXISTS_TAC `M + N:num` THEN REPEAT STRIP_TAC THEN BINOP_TAC THEN
  FIRST_ASSUM MATCH_MP_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN POP_ASSUM MP_TAC THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* MRDP, by induction on the formula. For Nall x t p the set of p does not *)
(* depend on the variable N (SNA_NDIOPHANTINE_FINITE): quantify over       *)
(* n < v N (NDIOPHANTINE_BOUNDED_FORALL), then substitute t for N.          *)
(* ------------------------------------------------------------------------- *)

let MRDP = prove
 (`!p. ndiophantine {v:num->num | nholds v p}`,
  MATCH_MP_TAC nform_INDUCT THEN REWRITE_TAC[nholds] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[NDIOPHANTINE_NTERM_EQ];
    REPEAT STRIP_TAC THEN
    REWRITE_TAC[SET_RULE
     `{v:num->num | P v /\ Q v} = {v | P v} INTER {v | Q v}`] THEN
    MATCH_MP_TAC NDIOPHANTINE_INTER THEN ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN
    REWRITE_TAC[SET_RULE
     `{v:num->num | P v \/ Q v} = {v | P v} UNION {v | Q v}`] THEN
    MATCH_MP_TAC NDIOPHANTINE_UNION THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`x:num`; `p:nform`] THEN
    DISCH_THEN(MP_TAC o SPEC `x:num` o MATCH_MP NDIOPHANTINE_EXISTS_VAR) THEN
    REWRITE_TAC[IN_ELIM_THM];
    MAP_EVERY X_GEN_TAC [`x:num`; `t:nterm`; `p:nform`] THEN DISCH_TAC THEN
    FIRST_ASSUM(X_CHOOSE_TAC `N:num` o REWRITE_RULE[IN_ELIM_THM] o
      MATCH_MP SNA_NDIOPHANTINE_FINITE) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `\i. if i = N then t else Nvar i` o
      MATCH_MP NDIOPHANTINE_SUBST o SPECL [`x:num`; `N:num`] o
      MATCH_MP NDIOPHANTINE_BOUNDED_FORALL) THEN
    MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `v:num->num` THEN
    REWRITE_TAC[] THEN AP_TERM_TAC THEN ABS_TAC THEN AP_TERM_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[LT_IMP_NE; nval]]);;

(* ------------------------------------------------------------------------- *)
(* Lagrange's four-square theorem: a port of HOL Light's                     *)
(* 100/four_squares.ml by John Harrison. The theorems carry the prefix       *)
(* SSF_; REAL_ARCH_LEAST of Library/analysis.ml is replaced by floor.        *)
(* LAGRANGE_NUM and LAGRANGE_INT of the original are NUM_FOUR_SQUARES        *)
(* and INT_FOUR_SQUARES here.                                                *)
(* ------------------------------------------------------------------------- *)

prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* Definition of involution and various basic lemmas.                        *)
(* ------------------------------------------------------------------------- *)

let ssf_involution = new_definition
  `ssf_involution (f:A->A) s = !x. x IN s ==> f(x) IN s /\ (f(f(x)) = x)`;;

let SSF_INVOLUTION_IMAGE = prove
 (`!f:A->A s. ssf_involution f s ==> (IMAGE f s = s)`,
  REWRITE_TAC[ssf_involution; EXTENSION; IN_IMAGE] THEN MESON_TAC[]);;

let SSF_INVOLUTION_DELETE = prove
 (`ssf_involution (f:A->A) s /\ a IN s /\ (f a = a)
   ==> ssf_involution f (s DELETE a)`,
  REWRITE_TAC[ssf_involution; IN_DELETE] THEN MESON_TAC[]);;

let SSF_INVOLUTION_STEPDOWN = prove
 (`ssf_involution (f:A->A) s /\ a IN s
   ==> ssf_involution f (s DIFF {a, (f a)})`,
  REWRITE_TAC[ssf_involution; IN_DIFF; IN_INSERT; NOT_IN_EMPTY] THEN
  MESON_TAC[]);;

let SSF_INVOLUTION_NOFIXES = prove
 (`ssf_involution (f:A->A) s
   ==> ssf_involution f {x | x IN s /\ ~(f x = x)}`,
  REWRITE_TAC[ssf_involution; IN_ELIM_THM] THEN MESON_TAC[]);;

let SSF_INVOLUTION_SUBSET = prove
 (`!f:A->A s t. ssf_involution f s /\ (!x. x IN t ==> f(x) IN t) /\
                t SUBSET s
                ==> ssf_involution f t`,
  REWRITE_TAC[ssf_involution; SUBSET] THEN MESON_TAC[]);;

let SSF_INVOLUTION_EVEN = prove
 (`!s. FINITE(s) /\ ssf_involution f s /\ (!x:A. x IN s ==> ~(f x = x))
       ==> EVEN(CARD s)`,
  REWRITE_TAC[ssf_involution] THEN SMT_TAC[INVOLUTION_EVEN_NOFIXPOINTS]);;

(* ------------------------------------------------------------------------- *)
(* So an involution with exactly one fixpoint has odd card domain.           *)
(* ------------------------------------------------------------------------- *)

let SSF_INVOLUTION_FIX_ODD = prove
 (`FINITE(s) /\ ssf_involution f s /\ (?!a:A. a IN s /\ (f a = a))
   ==> ODD(CARD s)`,
  REWRITE_TAC[EXISTS_UNIQUE_DEF] THEN STRIP_TAC THEN
  SUBGOAL_THEN `s = (a:A) INSERT (s DELETE a)` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_INSERT; IN_DELETE] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[CARD_CLAUSES; FINITE_DELETE; IN_DELETE; ODD; NOT_ODD] THEN
  MATCH_MP_TAC SSF_INVOLUTION_EVEN THEN
  ASM_SIMP_TAC[SSF_INVOLUTION_DELETE; FINITE_DELETE; IN_DELETE] THEN
  ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* And an involution on a set of odd finite card must have a fixpoint.       *)
(* ------------------------------------------------------------------------- *)

let SSF_INVOLUTION_ODD = prove
 (`!s. FINITE(s) /\ ssf_involution (f:A->A) s /\ ODD(CARD s)
       ==> ?a. a IN s /\ (f a = a)`,
  REWRITE_TAC[GSYM NOT_EVEN] THEN MESON_TAC[SSF_INVOLUTION_EVEN]);;

(* ------------------------------------------------------------------------- *)
(* Consequently, if one involution has a unique fixpoint, other has one.     *)
(* ------------------------------------------------------------------------- *)

let SSF_INVOLUTION_FIX_FIX = prove
 (`!f g (s:A->bool).
        FINITE(s) /\ ssf_involution f s /\ ssf_involution g s /\
        (?!x. x IN s /\ (f x = x)) ==> ?x. x IN s /\ (g x = x)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SSF_INVOLUTION_ODD THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SSF_INVOLUTION_FIX_ODD THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Formalization of Zagier's "one-sentence" proof over the natural numbers.  *)
(* ------------------------------------------------------------------------- *)

let ssf_zset = new_definition
  `ssf_zset(a) = {(x,y,z) | x EXP 2 + 4 * y * z = a}`;;

let ssf_zag = new_definition
  `ssf_zag(x,y,z) =
        if x + z < y then (x + 2 * z,z,y - (x + z))
        else if x < 2 * y then (2 * y - x, y, (x + z) - y)
        else (x - 2 * y,(x + z) - y, y)`;;

let ssf_tag = new_definition
  `ssf_tag((x,y,z):num#num#num) = (x,z,y)`;;

let SSF_ZAG_INVOLUTION_GENERAL = prove
 (`0 < x /\ 0 < y /\ 0 < z ==> (ssf_zag(ssf_zag(x,y,z)) = (x,y,z))`,
  REWRITE_TAC[ssf_zag] THEN REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
  REWRITE_TAC[ssf_zag] THEN REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
  REWRITE_TAC[PAIR_EQ] THEN
  POP_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN ARITH_TAC);;

let SSF_IN_TRIPLE = prove
 (`(a:A,b:B,c:C) IN {(x,y,z) | P x y z} <=> P a b c`,
  REWRITE_TAC[IN_ELIM_THM; PAIR_EQ] THEN MESON_TAC[]);;

let SSF_PRIME_SQUARE = prove
 (`!n. ~prime(n * n)`,
  GEN_TAC THEN ASM_CASES_TAC `n = 0` THEN
  ASM_REWRITE_TAC[PRIME_0; MULT_CLAUSES] THEN
  REWRITE_TAC[prime; NOT_FORALL_THM; DE_MORGAN_THM] THEN
  ASM_CASES_TAC `n = 1` THEN ASM_REWRITE_TAC[ARITH] THEN
  DISJ2_TAC THEN EXISTS_TAC `n:num` THEN
  ASM_SIMP_TAC[DIVIDES_LMUL; DIVIDES_REFL] THEN
  GEN_REWRITE_TAC (RAND_CONV o LAND_CONV) [ARITH_RULE `n = n * 1`] THEN
  ASM_SIMP_TAC[EQ_MULT_LCANCEL]);;

let SSF_PRIME_4X = prove
 (`!n. ~prime(4 * n)`,
  GEN_TAC THEN REWRITE_TAC[prime; NOT_FORALL_THM; DE_MORGAN_THM] THEN
  DISJ2_TAC THEN EXISTS_TAC `2` THEN
  SUBST1_TAC(SYM(NUM_REDUCE_CONV `2 * 2`)) THEN
  ASM_SIMP_TAC[GSYM MULT_ASSOC; DIVIDES_RMUL; DIVIDES_REFL; ARITH_EQ] THEN
  ASM_CASES_TAC `n = 0` THEN POP_ASSUM MP_TAC THEN ARITH_TAC);;

let SSF_PRIME_XYZ_NONZERO = prove
 (`prime(x EXP 2 + 4 * y * z) ==> 0 < x /\ 0 < y /\ 0 < z`,
  CONV_TAC CONTRAPOS_CONV THEN
  REWRITE_TAC[DE_MORGAN_THM; ARITH_RULE `~(0 < x) = (x = 0)`] THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
  REWRITE_TAC[EXP_2; MULT_CLAUSES; ADD_CLAUSES; SSF_PRIME_SQUARE;
              SSF_PRIME_4X]);;

let SSF_ZAG_INVOLUTION = prove
 (`!p. prime(p) ==> ssf_involution ssf_zag (ssf_zset(p))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ssf_involution; FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`x:num`; `y:num`; `z:num`] THEN
  REWRITE_TAC[ssf_zset; SSF_IN_TRIPLE] THEN
  DISCH_THEN(SUBST_ALL_TAC o SYM) THEN CONJ_TAC THENL
   [REWRITE_TAC[ssf_zag] THEN REPEAT COND_CASES_TAC THEN
    ASM_REWRITE_TAC[SSF_IN_TRIPLE] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[NOT_LT]) THEN
    ASM_SIMP_TAC[GSYM INT_OF_NUM_EQ; GSYM INT_OF_NUM_ADD; EXP_2;
                 GSYM INT_OF_NUM_MUL; GSYM INT_OF_NUM_SUB; LT_IMP_LE] THEN
    INT_ARITH_TAC;
    MATCH_MP_TAC SSF_ZAG_INVOLUTION_GENERAL THEN
    ASM_MESON_TAC[SSF_PRIME_XYZ_NONZERO]]);;

let SSF_TAG_INVOLUTION = prove
 (`!a. ssf_involution ssf_tag (ssf_zset a)`,
  REWRITE_TAC[ssf_involution; ssf_tag; ssf_zset; FORALL_PAIR_THM] THEN
  REWRITE_TAC[SSF_IN_TRIPLE] THEN REWRITE_TAC[MULT_AC]);;

let SSF_ZAG_LEMMA = prove
 (`(ssf_zag(x,y,z) = (x,y,z)) ==> (y = x)`,
  REWRITE_TAC[ssf_zag; INT_POW_2] THEN
  REPEAT(COND_CASES_TAC THEN ASM_SIMP_TAC[PAIR_EQ]) THEN
  POP_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN ARITH_TAC);;

let SSF_ZSET_BOUND = prove
 (`0 < y /\ 0 < z /\ (x EXP 2 + 4 * y * z = p)
   ==> x <= p /\ y <= p /\ z <= p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN CONJ_TAC THENL
   [MESON_TAC[EXP_2; LE_SQUARE_REFL; ARITH_RULE `(a <= b ==> a <= b + c)`];
    CONJ_TAC THEN MATCH_MP_TAC(ARITH_RULE `y <= z ==> y <= x + z`) THENL
     [GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [MULT_SYM]; ALL_TAC] THEN
    REWRITE_TAC[ARITH_RULE `y <= 4 * a * y <=> 1 * y <= (4 * a) * y`] THEN
    ASM_REWRITE_TAC[LE_MULT_RCANCEL] THEN
    ASM_SIMP_TAC[ARITH_RULE `0 < a ==> 1 <= 4 * a`]]);;

let SSF_ZSET_FINITE = prove
 (`!p. prime(p) ==> FINITE(ssf_zset p)`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC `p + 1` FINITE_NUMSEG_LT) THEN
  DISCH_THEN(fun th ->
    MP_TAC(funpow 2 (MATCH_MP FINITE_PRODUCT o CONJ th) th)) THEN
  MATCH_MP_TAC(REWRITE_RULE[TAUT `a /\ b ==> c <=> b ==> a ==> c`]
    FINITE_SUBSET) THEN
  REWRITE_TAC[ssf_zset; SUBSET; FORALL_PAIR_THM; SSF_IN_TRIPLE] THEN
  MAP_EVERY X_GEN_TAC [`x:num`; `y:num`; `z:num`] THEN
  REWRITE_TAC[IN_ELIM_THM; EXISTS_PAIR_THM; PAIR_EQ] THEN
  REWRITE_TAC[ARITH_RULE `x < p + 1 <=> x <= p`; PAIR_EQ] THEN
  DISCH_TAC THEN MAP_EVERY EXISTS_TAC [`x:num`; `y:num`; `z:num`] THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[RIGHT_AND_EXISTS_THM] THEN
  MAP_EVERY EXISTS_TAC [`y:num`; `z:num`] THEN REWRITE_TAC[] THEN
  ASM_MESON_TAC[SSF_ZSET_BOUND; SSF_PRIME_XYZ_NONZERO]);;

let SSF_SUM_OF_TWO_SQUARES = prove
 (`!p k. prime(p) /\ (p = 4 * k + 1) ==> ?x y. p = x EXP 2 + y EXP 2`,
  SIMP_TAC[] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `?t. t IN ssf_zset(p) /\ (ssf_tag(t) = t)` MP_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[LEFT_IMP_EXISTS_THM; FORALL_PAIR_THM; ssf_tag; PAIR_EQ] THEN
    REWRITE_TAC[ssf_zset; SSF_IN_TRIPLE; EXP_2] THEN
    ASM_MESON_TAC[ARITH_RULE `4 * x * y = (2 * x) * (2 * y)`]] THEN
  MATCH_MP_TAC SSF_INVOLUTION_FIX_FIX THEN EXISTS_TAC `ssf_zag` THEN
  ASM_SIMP_TAC[SSF_ZAG_INVOLUTION; SSF_TAG_INVOLUTION; SSF_ZSET_FINITE] THEN
  REWRITE_TAC[EXISTS_UNIQUE_ALT] THEN EXISTS_TAC `1,1,k:num` THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`x:num`; `y:num`; `z:num`] THEN EQ_TAC THENL
   [ALL_TAC;
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[ssf_zset; ssf_zag; SSF_IN_TRIPLE; ARITH] THEN
    REWRITE_TAC[MULT_CLAUSES; ARITH_RULE `~(1 + k < 1)`; PAIR_EQ] THEN
    ARITH_TAC] THEN
  REWRITE_TAC[ssf_zset; SSF_IN_TRIPLE] THEN STRIP_TAC THEN
  FIRST_ASSUM(SUBST_ALL_TAC o MATCH_MP SSF_ZAG_LEMMA) THEN
  UNDISCH_TAC `x EXP 2 + 4 * x * z = 4 * k + 1` THEN
  REWRITE_TAC[EXP_2; ARITH_RULE `x * x + 4 * x * z = x * (4 * z + x)`] THEN
  DISCH_THEN(ASSUME_TAC o SYM) THEN UNDISCH_TAC `prime p` THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[prime] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPEC `x:num`)) THEN
  SIMP_TAC[DIVIDES_RMUL; DIVIDES_REFL] THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC MP_TAC) THENL
   [UNDISCH_TAC `4 * k + 1 = 1 * (4 * z + 1)` THEN
    REWRITE_TAC[MULT_CLAUSES; PAIR_EQ] THEN ARITH_TAC;
    ONCE_REWRITE_TAC[ARITH_RULE `(a = a * b) = (a * b = a * 1)`] THEN
    ASM_SIMP_TAC[EQ_MULT_LCANCEL] THEN STRIP_TAC THENL
     [UNDISCH_TAC `4 * k + 1 = x * (4 * z + x)` THEN
      ASM_REWRITE_TAC[MULT_CLAUSES; ADD_EQ_0; ARITH_EQ];
      UNDISCH_TAC `4 * z + x = 1` THEN REWRITE_TAC[PAIR_EQ] THEN
      ASM_CASES_TAC `z = 0` THENL
       [ALL_TAC; UNDISCH_TAC `~(z = 0)` THEN ARITH_TAC] THEN
      UNDISCH_TAC `4 * k + 1 = x * (4 * z + x)` THEN
      ASM_REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES] THEN
      ASM_CASES_TAC `x = 1` THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[MULT_CLAUSES] THEN ARITH_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* General pigeonhole lemma.                                                 *)
(* ------------------------------------------------------------------------- *)

let SSF_PIGEONHOLE_LEMMA = prove
 (`!f:A->B g s t.
        FINITE(s) /\ FINITE(t) /\
        (!x. x IN s ==> f(x) IN t) /\
        (!x y. x IN s /\ y IN s /\ (f x = f y) ==> (x = y)) /\
        (!x. x IN s ==> g(x) IN t) /\
        (!x y. x IN s /\ y IN s /\ (g x = g y) ==> (x = y)) /\
        CARD(t) < 2 * CARD(s)
        ==> ?x y. x IN s /\ y IN s /\ (f x = g y)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`IMAGE (f:A->B) s`; `IMAGE (g:A->B) s`] CARD_UNION) THEN
  SUBGOAL_THEN `(CARD(IMAGE (f:A->B) s) = CARD s) /\
                (CARD(IMAGE (g:A->B) s) = CARD s)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[CARD_IMAGE_INJ]; ALL_TAC] THEN
  ASM_SIMP_TAC[FINITE_IMAGE] THEN
  MATCH_MP_TAC(TAUT `(~a ==> c) /\ ~b ==> (a ==> b) ==> c`) THEN CONJ_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_INSERT; IN_INTER; IN_IMAGE; NOT_IN_EMPTY] THEN
    MESON_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC(ARITH_RULE `!t. t < 2 * s /\ p <= t ==> ~(p = s + s)`) THEN
  EXISTS_TAC `CARD(t:B->bool)` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC CARD_SUBSET THEN REWRITE_TAC[SUBSET; IN_UNION; IN_IMAGE] THEN
  ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* In particular, consider functions out of 0...(p-1)/2, mod p.              *)
(* ------------------------------------------------------------------------- *)

let SSF_PIGEONHOLE_LEMMA_P12 = prove
 (`!f g p.
        ODD(p) /\
        (!x. 2 * x < p ==> f(x) < p) /\
        (!x y. 2 * x < p /\ 2 * y < p /\ (f x = f y) ==> (x = y)) /\
        (!x. 2 * x < p ==> g(x) < p) /\
        (!x y. 2 * x < p /\ 2 * y < p /\ (g x = g y) ==> (x = y))
        ==> ?x y. 2 * x < p /\ 2 * y < p /\ (f x = g y)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ODD_EXISTS] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `k:num` SUBST1_TAC) THEN
  MP_TAC(ISPECL [`f:num->num`; `g:num->num`;
                 `{x:num | 2 * x < 2 * k + 1}`; `{x:num | x < 2 * k + 1}`]
         SSF_PIGEONHOLE_LEMMA) THEN
  REWRITE_TAC[ADD1; ARITH_RULE `2 * x < 2 * k + 1 <=> x < k + 1`] THEN
  REWRITE_TAC[FINITE_NUMSEG_LT; CARD_NUMSEG_LT] THEN
  REWRITE_TAC[IN_ELIM_THM; ARITH_RULE `2 * k + 1 < 2 * (k + 1)`]);;

(* ------------------------------------------------------------------------- *)
(* Show that \x. x^2 + a (mod p) satisfies the conditions.                   *)
(* ------------------------------------------------------------------------- *)

let SSF_SQUAREMOD_INJ_LEMMA = prove
 (`!p x d. prime(p) /\ 2 * (x + d) < p /\
           ((x + d) * (x + d) + m * p = x * x + n * p)
           ==> (d = 0)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `p divides d \/ p divides (2 * x + d)` MP_TAC THENL
   [MATCH_MP_TAC PRIME_DIVPROD THEN ASM_REWRITE_TAC[divides] THEN
    EXISTS_TAC `n - m:num` THEN REWRITE_TAC[LEFT_SUB_DISTRIB] THEN
    MATCH_MP_TAC(ARITH_RULE `!a:num. (a + b + d = a + c) ==> (b = c - d)`) THEN
    EXISTS_TAC `x * x:num` THEN ONCE_REWRITE_TAC[MULT_SYM] THEN
    FIRST_ASSUM(SUBST1_TAC o SYM) THEN ARITH_TAC;
    DISCH_THEN(DISJ_CASES_THEN(MP_TAC o MATCH_MP DIVIDES_LE)) THEN
    SIMP_TAC[ADD_EQ_0] THEN UNDISCH_TAC `2 * (x + d) < p` THEN ARITH_TAC]);;

let SSF_SQUAREMOD_INJ = prove
 (`!p. prime(p)
   ==> (!x. 2 * x < p ==> (x EXP 2 + a) MOD p < p) /\
       (!x y. 2 * x < p /\ 2 * y < p /\
              ((x EXP 2 + a) MOD p = (y EXP 2 + a) MOD p)
              ==> (x = y))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP(ARITH_RULE `x < a ==> ~(a = 0)`)) THEN
  ASM_SIMP_TAC[DIVISION] THEN
  SUBGOAL_THEN
   `(x EXP 2 + a = (x EXP 2 + a) DIV p * p + (x EXP 2 + a) MOD p) /\
    (y EXP 2 + a = (y EXP 2 + a) DIV p * p + (y EXP 2 + a) MOD p)`
  MP_TAC THENL [ASM_SIMP_TAC[DIVISION]; ALL_TAC] THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP (ARITH_RULE
   `(x2 + a = xp + b:num) /\ (y2 + a = yp + b)
    ==> (x2 + yp = y2 + xp)`)) THEN
  DISJ_CASES_THEN MP_TAC (SPECL [`x:num`; `y:num`] LE_CASES) THEN
  DISCH_THEN(X_CHOOSE_THEN `d:num` SUBST_ALL_TAC o
    REWRITE_RULE[LE_EXISTS])
  THENL [ONCE_REWRITE_TAC[EQ_SYM_EQ]; ALL_TAC] THEN
  REWRITE_TAC[EXP_2; ARITH_RULE `(x + d = x) = (d = 0)`] THEN
  ASM_MESON_TAC[SSF_SQUAREMOD_INJ_LEMMA]);;

(* ------------------------------------------------------------------------- *)
(* Show that also a reflection mod p retains this property.                  *)
(* ------------------------------------------------------------------------- *)

let SSF_REFLECT_INJ = prove
 (`(!x. 2 * x < p ==> f(x) < p) /\
   (!x y. 2 * x < p /\ 2 * y < p /\ (f x = f y) ==> (x = y))
   ==> (!x. 2 * x < p ==> p - 1 - f(x) < p) /\
       (!x y. 2 * x < p /\ 2 * y < p /\ (p - 1 - f(x) = p - 1 - f(y))
              ==> (x = y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[ARITH_RULE `2 * x < p ==> p - 1 - y < p`] THEN
  REPEAT STRIP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(ARITH_RULE
   `x < p /\ y < p /\ (p - 1 - x = p - 1 - y) ==> (x = y)`) THEN
  ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Hence the main result.                                                    *)
(* ------------------------------------------------------------------------- *)

let SSF_LAGRANGE_LEMMA_ODD = prove
 (`!a p. prime(p) /\ ODD(p)
         ==> ?n x y. 2 * x < p /\ 2 * y < p /\
                     (n * p = x EXP 2 + y EXP 2 + a + 1)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL [ASM_MESON_TAC[ODD]; ALL_TAC] THEN
  MP_TAC(ISPECL [`\x. (x EXP 2 + a) MOD p`;
                 `\x. p - 1 - (x EXP 2 + 0) MOD p`; `p:num`]
                SSF_PIGEONHOLE_LEMMA_P12) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC(TAUT
     `(a /\ b) /\ (c /\ d) ==> a /\ b /\ c /\ d`) THEN
    CONJ_TAC THENL
     [ALL_TAC; MATCH_MP_TAC SSF_REFLECT_INJ] THEN
    ASM_MESON_TAC[SSF_SQUAREMOD_INJ]; ALL_TAC] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP (ARITH_RULE
   `(x = p - 1 - y) ==> y < p ==> (x + y + 1 = p)`)) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[DIVISION]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o C AP_THM `p:num` o AP_TERM `(MOD)`) THEN
  SUBGOAL_THEN
   `((x EXP 2 + a) MOD p + (y EXP 2 + 0) MOD p + 1) MOD p =
    (x EXP 2 + y EXP 2 + a + 1) MOD p`
  SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC MOD_EQ THEN
    EXISTS_TAC `(x EXP 2 + a) DIV p + (y EXP 2) DIV p` THEN
    REWRITE_TAC[ADD_CLAUSES] THEN
    MATCH_MP_TAC(ARITH_RULE
      `(x2 + a = xd * p + xm) /\ (y2 = yd * p + ym)
       ==> (x2 + y2 + a + 1 = (xm + ym + 1) + (xd + yd) * p)`) THEN
    ASM_MESON_TAC[DIVISION]; ALL_TAC] THEN
  SUBGOAL_THEN `p MOD p = 0` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_UNIQ THEN EXISTS_TAC `1` THEN
    UNDISCH_TAC `~(p = 0)` THEN ARITH_TAC; ALL_TAC] THEN
  DISCH_TAC THEN MAP_EVERY EXISTS_TAC
   [`(x EXP 2 + y EXP 2 + a + 1) DIV p`; `x:num`; `y:num`] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(MP_TAC o SPEC `x EXP 2 + y EXP 2 + a + 1` o
    MATCH_MP DIVISION) THEN
  ASM_REWRITE_TAC[ADD_CLAUSES; MULT_CLAUSES] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Avoid the additional conditions.                                          *)
(* ------------------------------------------------------------------------- *)

let SSF_LAGRANGE_LEMMA = prove
 (`!a p. prime(p)
         ==> ?n x y. 2 * x <= p /\ 2 * y <= p /\
                     (n * p = x EXP 2 + y EXP 2 + a)`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `EVEN(p)` THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [prime]) THEN
    DISCH_THEN(MP_TAC o SPEC `2` o CONJUNCT2) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[EVEN_EXISTS; divides]; ALL_TAC] THEN
    REWRITE_TAC[ARITH_EQ] THEN DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
    ASM_CASES_TAC `EVEN(a)` THENL
     [UNDISCH_TAC `EVEN a` THEN REWRITE_TAC[EVEN_EXISTS] THEN
      DISCH_THEN(X_CHOOSE_THEN `k:num` SUBST_ALL_TAC) THEN
      MAP_EVERY EXISTS_TAC [`k:num`; `0`; `0`] THEN
      REWRITE_TAC[ARITH; ADD_CLAUSES] THEN ARITH_TAC;
      UNDISCH_TAC `~(EVEN(a))` THEN REWRITE_TAC[NOT_EVEN; ODD_EXISTS] THEN
      DISCH_THEN(X_CHOOSE_THEN `k:num` SUBST_ALL_TAC) THEN
      MAP_EVERY EXISTS_TAC [`k + 1`; `1`; `0`] THEN
      REWRITE_TAC[ARITH; ADD_CLAUSES] THEN ARITH_TAC];
    ASM_CASES_TAC `a = 0` THENL
     [MAP_EVERY EXISTS_TAC [`0`; `0`; `0`] THEN
      ASM_REWRITE_TAC[LE_0; ADD_CLAUSES; MULT_CLAUSES; EXP_2]; ALL_TAC] THEN
    FIRST_ASSUM(SUBST1_TAC o MATCH_MP (ARITH_RULE
     `~(a = 0) ==> (a = (a - 1) + 1)`)) THEN
    MP_TAC(SPECL [`a - 1`; `p:num`] SSF_LAGRANGE_LEMMA_ODD) THEN
    ASM_REWRITE_TAC[GSYM NOT_EVEN] THEN MESON_TAC[LT_IMP_LE]]);;

(* ------------------------------------------------------------------------- *)
(* Aubrey's lemma showing that rationals suffice for sums of 4 squares.      *)
(* ------------------------------------------------------------------------- *)

prioritize_real();;

let SSF_REAL_INTEGER_CLOSURES = prove
 (`(!n. ?p. abs(&n) = &p) /\
   (!x y. (?m. abs(x) = &m) /\ (?n. abs(y) = &n) ==> ?p. abs(x + y) = &p) /\
   (!x y. (?m. abs(x) = &m) /\ (?n. abs(y) = &n) ==> ?p. abs(x - y) = &p) /\
   (!x y. (?m. abs(x) = &m) /\ (?n. abs(y) = &n) ==> ?p. abs(x * y) = &p) /\
   (!x r. (?n. abs(x) = &n) ==> ?p. abs(x pow r) = &p) /\
   (!x. (?n. abs(x) = &n) ==> ?p. abs(--x) = &p) /\
   (!x. (?n. abs(x) = &n) ==> ?p. abs(abs x) = &p)`,
  MATCH_MP_TAC(TAUT
   `x /\ c /\ d /\ e /\ f /\ (a /\ e ==> b) /\ a
    ==> x /\ a /\ b /\ c /\ d /\ e /\ f`) THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[REAL_ABS_NUM] THEN MESON_TAC[];
    REWRITE_TAC[REAL_ABS_MUL] THEN MESON_TAC[REAL_OF_NUM_MUL];
    REWRITE_TAC[REAL_ABS_POW] THEN MESON_TAC[REAL_OF_NUM_POW];
    REWRITE_TAC[REAL_ABS_NEG]; REWRITE_TAC[REAL_ABS_ABS];
    REWRITE_TAC[real_sub] THEN MESON_TAC[]; ALL_TAC] THEN
  SIMP_TAC[REAL_ARITH `&0 <= a ==> ((abs(x) = a) <=> (x = a) \/ (x = --a))`;
           REAL_POS] THEN
  REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[GSYM REAL_NEG_ADD; REAL_OF_NUM_ADD] THENL
   [MESON_TAC[]; ALL_TAC; ALL_TAC; MESON_TAC[]] THEN
  REWRITE_TAC[REAL_ARITH `(--a + b = c) <=> (a + c = b)`;
              REAL_ARITH `(a + --b = c) <=> (b + c = a)`] THEN
  REWRITE_TAC[REAL_OF_NUM_ADD; REAL_OF_NUM_EQ] THEN
  MESON_TAC[LE_EXISTS; ADD_SYM; LE_CASES]);;

let SSF_REAL_NUM_ROUND = prove
 (`!x. &0 <= x ==> ?n. abs(x - &n) <= &1 / &2`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_TAC `n:num` o MATCH_MP FLOOR_POS) THEN
  MP_TAC(CONJUNCT2(SPEC `x:real` FLOOR)) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP (REAL_ARITH
    `a <= x /\ x < a + &1
     ==> abs(x - a) * &2 <= &1 \/ abs(x - (a + &1)) * &2 <= &1`)) THEN
  SIMP_TAC[REAL_LE_RDIV_EQ; REAL_OF_NUM_LT; ARITH] THEN
  MESON_TAC[REAL_OF_NUM_ADD]);;

let SSF_REAL_POS_ABS_MIDDLE = prove
 (`!x n. &0 <= x /\ (abs(x - &n) = &1 / &2)
         ==> (x = &(n - 1) + &1 / &2) \/ (x = &n + &1 / &2)`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPECL [`1`; `n:num`] REAL_OF_NUM_SUB) THEN
  DISJ_CASES_TAC(ARITH_RULE `(n = 0) \/ 1 <= n`) THEN
  ASM_REWRITE_TAC[ARITH] THENL
   [MP_TAC(REAL_RAT_REDUCE_CONV `&0 <= &1 / &2`) THEN REAL_ARITH_TAC;
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[REAL_ARITH `n - &1 + a = n - (&1 - a)`] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN REAL_ARITH_TAC]);;

let SSF_REAL_RAT_ABS_MIDDLE = prove
 (`!m n p. (abs(&m / &p - &n) = &1 / &2)
         ==> (&m / &p = &(n - 1) + &1 / &2) \/ (&m / &p = &n + &1 / &2)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SSF_REAL_POS_ABS_MIDDLE THEN
  ASM_SIMP_TAC[REAL_LE_DIV; REAL_POS]);;

(* ------------------------------------------------------------------------- *)
(* Apply a theorem-list tactic to the assumptions with given conclusions.    *)
(* ------------------------------------------------------------------------- *)

let SSF_HYPS_TAC (tms:term list) (ttac:thm list -> tactic) : tactic =
  fun (asl,_ as g) ->
    let hyp tm = snd(find (fun (_,th) -> aconv (concl th) tm) asl) in
    ttac (map hyp tms) g;;

let SSF_AUBREY_LEMMA_4 = prove
 (`!m n p q r.
        ~(m = 0) /\ ~(m = 1) /\
        ((&n / &m) pow 2 + (&p / &m) pow 2 +
         (&q / &m) pow 2 + (&r / &m) pow 2 = &N)
        ==> ?m' n' p' q' r'.
               ~(m' = 0) /\ m' < m /\
               ((&n' / &m') pow 2 + (&p' / &m') pow 2 +
                (&q' / &m') pow 2 + (&r' / &m') pow 2 = &N)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `(~p ==> p) ==> p`) THEN
  REWRITE_TAC[NOT_EXISTS_THM] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `?n' p' q' r'.
        (&n / &m - &n') pow 2 + (&p / &m - &p') pow 2 +
        (&q / &m - &q') pow 2 + (&r / &m - &r') pow 2 < &1 \/
        (((&n / &m - &n') pow 2 + (&p / &m - &p') pow 2 +
          (&q / &m - &q') pow 2 + (&r / &m - &r') pow 2 = &1) /\
         (m = 2) /\ (EVEN(n' + p' + q' + r') = EVEN(N)))`
  MP_TAC THENL
   [ASM_CASES_TAC
     `?n' p' q' r'. (&n / &m = &n' + &1 / &2) /\
                    (&p / &m = &p' + &1 / &2) /\
                    (&q / &m = &q' + &1 / &2) /\
                    (&r / &m = &r' + &1 / &2)` THENL
     [FIRST_X_ASSUM(CHOOSE_THEN STRIP_ASSUME_TAC) THEN
      MAP_EVERY EXISTS_TAC [`n':num`; `p':num`; `q':num`] THEN
      SUBGOAL_THEN `m = 2` SUBST_ALL_TAC THENL
       [FIRST_X_ASSUM(MP_TAC o SPECL
         [`2`; `2 * n' + 1`; `2 * p' + 1`; `2 * q' + 1`; `2 * r' + 1`]) THEN
        REWRITE_TAC[ARITH_EQ; GSYM REAL_OF_NUM_ADD; GSYM REAL_OF_NUM_MUL] THEN
        REWRITE_TAC[real_div; REAL_ADD_RDISTRIB; GSYM REAL_MUL_ASSOC] THEN
        REWRITE_TAC[GSYM real_div] THEN
        SIMP_TAC[REAL_DIV_LMUL; REAL_OF_NUM_EQ; ARITH_EQ] THEN
        REPEAT(FIRST_X_ASSUM(SUBST1_TAC o SYM)) THEN
        REWRITE_TAC[] THEN POP_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN
        ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN `(EVEN(n' + p' + q' + r') <=> EVEN(N)) \/
                    (EVEN(n' + p' + q' + r' + 1) <=> EVEN(N))`
      DISJ_CASES_TAC THENL
       [REWRITE_TAC[EVEN_ADD; ARITH_EVEN] THEN CONV_TAC TAUT;
        EXISTS_TAC `r':num` THEN DISJ2_TAC THEN ASM_REWRITE_TAC[] THEN
        REWRITE_TAC[REAL_ARITH `(a + b) - a = b`] THEN
        CONV_TAC REAL_RAT_REDUCE_CONV;
        EXISTS_TAC `r' + 1` THEN DISJ2_TAC THEN ASM_REWRITE_TAC[] THEN
        REWRITE_TAC[REAL_ARITH `(a + b) - a = b`] THEN
        REWRITE_TAC[GSYM REAL_OF_NUM_ADD] THEN
        REWRITE_TAC[REAL_ARITH `(a + b) - (a + c) = b - c`] THEN
        CONV_TAC REAL_RAT_REDUCE_CONV];
      ALL_TAC] THEN
    MAP_EVERY (fun t -> MP_TAC(SPEC t SSF_REAL_NUM_ROUND))
     [`&n / &m`; `&p / &m`; `&q / &m`; `&r / &m`] THEN
    SIMP_TAC[REAL_LE_DIV; REAL_POS] THEN
    MAP_EVERY (fun t -> DISCH_THEN(X_CHOOSE_TAC t))
     [`r':num`; `q':num`; `p':num`; `n':num`] THEN
    MAP_EVERY EXISTS_TAC [`n':num`; `p':num`; `q':num`; `r':num`] THEN
    DISJ1_TAC THEN
    MATCH_MP_TAC(REAL_ARITH
     `!m. a <= m /\ b <= m /\ c <= m /\ d <= m /\
          ~((a = m) /\ (b = m) /\ (c = m) /\ (d = m)) /\
          &4 * m <= &1
          ==> a + b + c + d < &1`) THEN
    EXISTS_TAC `(&1 / &2) pow 2` THEN
    ONCE_REWRITE_TAC[SYM(SPEC `a - b` REAL_POW2_ABS)] THEN
    ASM_SIMP_TAC[REAL_POW_LE2; REAL_ABS_POS; REAL_LE_DIV; REAL_POS] THEN
    CONV_TAC(RAND_CONV REAL_RAT_REDUCE_CONV) THEN REWRITE_TAC[] THEN
    REWRITE_TAC[REAL_POW_2; REAL_ARITH
     `(a * a = b * b) <=> ((a + b) * (a - b) = &0)`] THEN
    REWRITE_TAC[REAL_ENTIRE] THEN
    SIMP_TAC[REAL_ARITH `&0 <= x /\ &0 < y ==> ~(x + y = &0)`;
             REAL_ABS_POS; REAL_LT_DIV; REAL_OF_NUM_LT; ARITH] THEN
    REWRITE_TAC[REAL_SUB_0] THEN
    FIRST_ASSUM(MP_TAC o check (is_neg o concl)) THEN
    REWRITE_TAC[TAUT `~b ==> ~a <=> a ==> b`] THEN
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN
     (MP_TAC o MATCH_MP SSF_REAL_RAT_ABS_MIDDLE)) THEN MESON_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (is_forall o concl)) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`n':num`; `p':num`; `q':num`; `r':num`] THEN
  DISCH_TAC THEN
  ABBREV_TAC `s = &n - &m * &n'` THEN
  ABBREV_TAC `t = &p - &m * &p'` THEN
  ABBREV_TAC `u = &q - &m * &q'` THEN
  ABBREV_TAC `v = &r - &m * &r'` THEN
  ABBREV_TAC `N' = n' EXP 2 + p' EXP 2 + q' EXP 2 + r' EXP 2` THEN
  UNDISCH_TAC `n' EXP 2 + p' EXP 2 + q' EXP 2 + r' EXP 2 = N'` THEN
  DISCH_THEN(ASSUME_TAC o REWRITE_RULE
   [GSYM REAL_OF_NUM_EQ; GSYM REAL_OF_NUM_ADD; GSYM REAL_OF_NUM_POW]) THEN
  ABBREV_TAC `M = 2 * (n * n' + p * p' + q * q' + r * r')` THEN
  UNDISCH_TAC `2 * (n * n' + p * p' + q * q' + r * r') = M` THEN
  DISCH_THEN(ASSUME_TAC o REWRITE_RULE
   [GSYM REAL_OF_NUM_EQ; GSYM REAL_OF_NUM_ADD; GSYM REAL_OF_NUM_MUL;
    GSYM REAL_OF_NUM_POW]) THEN
  ASM_CASES_TAC `(&n / &m = &n') /\ (&p / &m = &p') /\
                 (&q / &m = &q') /\ (&r / &m = &r')` THENL
   [MAP_EVERY EXISTS_TAC [`1`; `n':num`; `p':num`; `q':num`; `r':num`] THEN
    REWRITE_TAC[ARITH_EQ; REAL_DIV_1] THEN CONJ_TAC THENL
     [UNDISCH_TAC `~(m = 0)` THEN UNDISCH_TAC `~(m = 1)` THEN ARITH_TAC;
      UNDISCH_THEN
        `(&n / &m) pow 2 + (&p / &m) pow 2 +
         (&q / &m) pow 2 + (&r / &m) pow 2 = &N`
        (SUBST1_TAC o SYM) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < (&n / &m - &n') pow 2 + (&p / &m - &p') pow 2 +
                     (&q / &m - &q') pow 2 + (&r / &m - &r') pow 2`
  MP_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH
     `&0 <= w /\ &0 <= x /\ &0 <= y /\ &0 <= z /\
      ~((w = &0) /\ (x = &0) /\ (y = &0) /\ (z = &0))
      ==> &0 < w + x + y + z`) THEN
    REWRITE_TAC[REAL_POW_2; REAL_ENTIRE; REAL_LE_SQUARE] THEN
    ASM_REWRITE_TAC[REAL_SUB_0];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_disj o concl)) THEN
  SUBGOAL_THEN
   `(&n / &m - &n') pow 2 + (&p / &m - &p') pow 2 +
    (&q / &m - &q') pow 2 + (&r / &m - &r') pow 2 =
    (s pow 2 + t pow 2 + u pow 2 + v pow 2) / &m pow 2`
  MP_TAC THENL
   [MATCH_MP_TAC REAL_EQ_RCANCEL_IMP THEN EXISTS_TAC `&m pow 2` THEN
    ASM_SIMP_TAC[REAL_POW_EQ_0; REAL_DIV_RMUL; REAL_OF_NUM_EQ] THEN
    REWRITE_TAC[REAL_ADD_RDISTRIB; GSYM REAL_POW_MUL; REAL_SUB_RDISTRIB] THEN
    ASM_SIMP_TAC[REAL_POW_EQ_0; REAL_DIV_RMUL; REAL_OF_NUM_EQ] THEN
    ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(&n / &m - &n') pow 2 + (&p / &m - &p') pow 2 +
                (&q / &m - &q') pow 2 + (&r / &m - &r') pow 2 =
                (&N + &N') - &M / &m`
  ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_EQ_RCANCEL_IMP THEN EXISTS_TAC `&m pow 2` THEN
    ASM_SIMP_TAC[REAL_POW_EQ_0; REAL_DIV_RMUL; REAL_OF_NUM_EQ] THEN
    SSF_HYPS_TAC
     [`(&n / &m) pow 2 + (&p / &m) pow 2 +
       (&q / &m) pow 2 + (&r / &m) pow 2 = &N`;
      `&n' pow 2 + &p' pow 2 + &q' pow 2 + &r' pow 2 = &N'`;
      `&2 * (&n * &n' + &p * &p' + &q * &q' + &r * &r') = &M`]
     (REWRITE_TAC o map GSYM) THEN
    REWRITE_TAC[REAL_ADD_RDISTRIB; GSYM REAL_POW_MUL; REAL_SUB_RDISTRIB] THEN
    REWRITE_TAC[REAL_POW_2;  REAL_MUL_ASSOC] THEN
    SSF_HYPS_TAC [`~(m = 0)`]
     (fun ths -> SIMP_TAC([REAL_DIV_RMUL; REAL_OF_NUM_EQ] @ ths)) THEN
    REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN
    SSF_HYPS_TAC [`~(m = 0)`]
     (fun ths -> SIMP_TAC([REAL_DIV_RMUL; REAL_OF_NUM_EQ] @ ths)) THEN
    REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[REAL_ARITH `(a + b) - c < &1 <=> (a + b) - &1 < c`;
              REAL_ARITH `((a + b) - c = &1) <=> ((a + b) - &1 = c)`;
              REAL_ARITH `&0 < a - b <=> b < a`] THEN
  SSF_HYPS_TAC [`~(m = 0)`]
   (fun ths -> SIMP_TAC([REAL_LT_LDIV_EQ; REAL_LT_RDIV_EQ; REAL_EQ_RDIV_EQ;
                         REAL_OF_NUM_LT; ARITH_RULE `0 < n <=> ~(n = 0)`] @
                        ths)) THEN
  REWRITE_TAC[REAL_ARITH `(a - &1) * m < M <=> a * m - M < m`;
              REAL_ARITH `((a - &1) * m = M) <=> (a * m - M = m)`] THEN
  REPEAT DISCH_TAC THEN
  UNDISCH_TAC `(&N + &N') - &M / &m =
               (s pow 2 + t pow 2 + u pow 2 + v pow 2) / &m pow 2` THEN
  ASM_SIMP_TAC[REAL_EQ_RDIV_EQ; REAL_POW_LT; REAL_OF_NUM_LT;
               ARITH_RULE `0 < a <=> ~(a = 0)`] THEN
  REWRITE_TAC[REAL_POW_2; REAL_SUB_RDISTRIB; REAL_MUL_ASSOC] THEN
  ASM_SIMP_TAC[REAL_DIV_RMUL; REAL_OF_NUM_EQ; GSYM REAL_POW_2] THEN
  ABBREV_TAC `m':num = (N + N') * m - M` THEN
  SUBGOAL_THEN `(&N + &N') * &m - &M = &m'`
   (fun th -> SUBST_ALL_TAC th THEN ASSUME_TAC th)
  THENL
   [EXPAND_TAC "m'" THEN
    REWRITE_TAC[REAL_OF_NUM_ADD; REAL_OF_NUM_MUL] THEN
    MATCH_MP_TAC REAL_OF_NUM_SUB THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_LE; GSYM REAL_OF_NUM_ADD; GSYM
                REAL_OF_NUM_MUL] THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE]; ALL_TAC] THEN
  ASM_REWRITE_TAC[GSYM REAL_SUB_RDISTRIB] THEN
  DISCH_THEN(ASSUME_TAC o GSYM) THEN
  SUBGOAL_THEN `~(m' = 0)` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM REAL_OF_NUM_EQ] THEN
    SSF_HYPS_TAC [`(&N + &N') * &m - &M = &m'`] (REWRITE_TAC o map GSYM) THEN
    MATCH_MP_TAC(REAL_ARITH `b < a ==> ~(a - b = &0)`) THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. (&n' + s * z) pow 2 + (&p' + t * z) pow 2 +
        (&q' + u * z) pow 2 + (&r' + v * z) pow 2 - &N =
        (&m * z - &1) * (&m' * z + &N - &N')`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `&m * &m' * z pow 2 + (&M - &2 * &m * &N') * z + &N' - &N` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[REAL_POW_2; REAL_ARITH
       `(n + s * z) * (n + s * z) + (p + t * z) * (p + t * z) +
        (q + u * z) * (q + u * z) + (r + v * z) * (r + v * z) - N =
        (s * s + t * t + u * u + v * v) * (z * z) +
        (&2 * (n * s + p * t + q * u + r * v)) * z +
        ((n * n + p * p + q * q + r * r) - N)`] THEN
      ASM_REWRITE_TAC[GSYM REAL_POW_2] THEN
      MATCH_MP_TAC(REAL_ARITH
       `(a = c) /\ (b = d) ==> (a + b + n - m = c + d + n - m)`) THEN
      CONJ_TAC THENL [REWRITE_TAC[REAL_MUL_AC]; ALL_TAC] THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN
      SSF_HYPS_TAC
       [`&n' pow 2 + &p' pow 2 + &q' pow 2 + &r' pow 2 = &N'`;
        `&2 * (&n * &n' + &p * &p' + &q * &q' + &r * &r') = &M`]
       (REWRITE_TAC o map GSYM) THEN
      MAP_EVERY EXPAND_TAC ["s"; "t"; "u"; "v"] THEN
      REWRITE_TAC[REAL_POW_2] THEN REAL_ARITH_TAC;
      REWRITE_TAC[REAL_POW_2; REAL_ARITH
        `(m * z - &1) * (m' * z + nn) = m * m' * z * z +
                                        (m * z * nn - m' * z) - nn`] THEN
      REWRITE_TAC[REAL_EQ_ADD_LCANCEL] THEN
      REWRITE_TAC[REAL_ARITH `(a + n' - n = b - (n - n')) <=> (a = b)`] THEN
      REWRITE_TAC[REAL_ARITH `a * z * b - c * z = (a * b - c) * z`] THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN
      SSF_HYPS_TAC [`(&N + &N') * &m - &M = &m'`]
       (REWRITE_TAC o map GSYM) THEN
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  ABBREV_TAC `w = &n' + s * (&N' - &N) / &m'` THEN
  ABBREV_TAC `x = &p' + t * (&N' - &N) / &m'` THEN
  ABBREV_TAC `y = &q' + u * (&N' - &N) / &m'` THEN
  ABBREV_TAC `z = &r' + v * (&N' - &N) / &m'` THEN
  SUBGOAL_THEN `w pow 2 + x pow 2 + y pow 2 + z pow 2 = &N`
  (SUBST1_TAC o SYM) THENL
   [MAP_EVERY EXPAND_TAC ["w"; "x"; "y"; "z"] THEN
    ONCE_REWRITE_TAC[REAL_ARITH
      `(a + b + c + d = e) <=> (a + b + c + d - e = &0)`] THEN
    FIRST_ASSUM(SUBST1_TAC o SPEC `(&N' - &N) / &m'`) THEN
    REWRITE_TAC[REAL_ENTIRE] THEN DISJ2_TAC THEN
    ASM_SIMP_TAC[REAL_DIV_LMUL; REAL_OF_NUM_EQ] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN2 ASSUME_TAC MP_TAC) THENL
   [EXISTS_TAC `m':num` THEN
    SUBGOAL_THEN
     `?a b c d. (abs(&n' * &m' + s * (&N' - &N)) = &a) /\
                (abs(&p' * &m' + t * (&N' - &N)) = &b) /\
                (abs(&q' * &m' + u * (&N' - &N)) = &c) /\
                (abs(&r' * &m' + v * (&N' - &N)) = &d)`
    MP_TAC THENL
     [MAP_EVERY EXPAND_TAC ["s"; "t"; "u"; "v"] THEN
      REWRITE_TAC[RIGHT_EXISTS_AND_THM; LEFT_EXISTS_AND_THM] THEN
      SMT_TAC[SSF_REAL_INTEGER_CLOSURES]; ALL_TAC] THEN
    MAP_EVERY (fun t -> MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC t)
     [`a:num`; `b:num`; `c:num`; `d:num`] THEN
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN (SUBST1_TAC o SYM)) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[REAL_OF_NUM_LT]) THEN
    REWRITE_TAC[REAL_POW_DIV; REAL_POW2_ABS] THEN
    REWRITE_TAC[GSYM REAL_POW_DIV] THEN
    REWRITE_TAC[real_div; REAL_ADD_RDISTRIB; GSYM REAL_MUL_ASSOC] THEN
    ASM_SIMP_TAC[REAL_MUL_RINV; REAL_OF_NUM_EQ] THEN
    REWRITE_TAC[GSYM real_div; REAL_MUL_RID] THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[REAL_OF_NUM_EQ] THEN
  REPEAT(DISCH_THEN(CONJUNCTS_THEN2 SUBST_ALL_TAC MP_TAC)) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `?n. abs((&N' - &N) / &2) = &n` ASSUME_TAC THENL
   [SSF_HYPS_TAC [`&n' pow 2 + &p' pow 2 + &q' pow 2 + &r' pow 2 = &N'`]
     (REWRITE_TAC o map GSYM) THEN
    REWRITE_TAC[REAL_OF_NUM_POW; REAL_OF_NUM_ADD] THEN
    SUBGOAL_THEN `EVEN(n' EXP 2 + p' EXP 2 + q' EXP 2 + r' EXP 2) =
                  EVEN N`
    MP_TAC THENL
     [FIRST_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
      REWRITE_TAC[EVEN_ADD; EVEN_EXP; ARITH_EQ];
      ALL_TAC] THEN
    DISJ_CASES_THEN MP_TAC (TAUT `EVEN(N) \/ ~EVEN(N)`) THEN SIMP_TAC[] THEN
    REWRITE_TAC[NOT_EVEN; EVEN_EXISTS; ODD_EXISTS] THEN
    REPEAT(DISCH_THEN(CHOOSE_THEN SUBST1_TAC)) THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_SUC; GSYM REAL_OF_NUM_MUL] THEN
    REWRITE_TAC[REAL_ARITH `(&2 * x + &1) - (&2 * y + &1) = &2 * (x - y)`] THEN
    REWRITE_TAC[GSYM REAL_SUB_LDISTRIB] THEN
    ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN
    REWRITE_TAC[real_div; GSYM REAL_MUL_ASSOC] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN
    REWRITE_TAC[REAL_MUL_RID] THEN SMT_TAC[SSF_REAL_INTEGER_CLOSURES];
    ALL_TAC] THEN
  EXISTS_TAC `1` THEN REWRITE_TAC[ARITH_EQ] THEN
  SUBGOAL_THEN
    `?a b c d. (abs(&n' + s * (&N' - &N) / &2) = &a) /\
               (abs(&p' + t * (&N' - &N) / &2) = &b) /\
               (abs(&q' + u * (&N' - &N) / &2) = &c) /\
               (abs(&r' + v * (&N' - &N) / &2) = &d)`
  MP_TAC THENL
   [MAP_EVERY EXPAND_TAC ["s"; "t"; "u"; "v"] THEN
    REWRITE_TAC[RIGHT_EXISTS_AND_THM; LEFT_EXISTS_AND_THM] THEN
    UNDISCH_TAC `?n. abs ((&N' - &N) / &2) = &n` THEN
    SMT_TAC[SSF_REAL_INTEGER_CLOSURES]; ALL_TAC] THEN
  REWRITE_TAC[ARITH; REAL_DIV_1] THEN
  MAP_EVERY (fun t -> MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC t)
     [`a:num`; `b:num`; `c:num`; `d:num`] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN (SUBST1_TAC o SYM)) THEN
  ASM_REWRITE_TAC[REAL_POW2_ABS]);;

(* ------------------------------------------------------------------------- *)
(* Hence the main result.                                                    *)
(* ------------------------------------------------------------------------- *)

let SSF_AUBREY_THM_4 = prove
 (`(?q. ~(q = 0) /\
       ?a b c d.
            (&a / &q) pow 2 + (&b / &q) pow 2 +
            (&c / &q) pow 2 + (&d / &q) pow 2 = &N)
   ==> ?a b c d. &a pow 2 + &b pow 2 + &c pow 2 + &d pow 2 = &N`,
  GEN_REWRITE_TAC LAND_CONV [num_WOP] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` MP_TAC) THEN
  ASM_CASES_TAC `m = 1` THENL
   [ASM_REWRITE_TAC[REAL_DIV_1; ARITH_EQ] THEN MESON_TAC[];
    STRIP_TAC THEN MP_TAC(SPEC `m:num` SSF_AUBREY_LEMMA_4) THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The algebraic lemma.                                                      *)
(* ------------------------------------------------------------------------- *)

let SSF_LAGRANGE_IDENTITY = REAL_ARITH
  `(w1 pow 2 + x1 pow 2 + y1 pow 2 + z1 pow 2) *
   (w2 pow 2 + x2 pow 2 + y2 pow 2 + z2 pow 2) =
   (w1 * w2 - x1 * x2 - y1 * y2 - z1 * z2) pow 2 +
   (w1 * x2 + x1 * w2 + y1 * z2 - z1 * y2) pow 2 +
   (w1 * y2 - x1 * z2 + y1 * w2 + z1 * x2) pow 2 +
   (w1 * z2 + x1 * y2 - y1 * x2 + z1 * w2) pow 2`;;

(* ------------------------------------------------------------------------- *)
(* Now sum of 4 squares.                                                     *)
(* ------------------------------------------------------------------------- *)

let SSF_LAGRANGE_REAL_NUM = prove
 (`!n. ?w x y z. &n = &w pow 2 + &x pow 2 + &y pow 2 + &z pow 2`,
  let lemma = prove
   (`(?a. abs(w) = &a) /\ (?b. abs(x) = &b) /\
     (?c. abs(y) = &c) /\ (?d. abs(z) = &d)
     ==> ?a b c d. w pow 2 + x pow 2 + y pow 2 + z pow 2 =
                   &a pow 2 + &b pow 2 + &c pow 2 + &d pow 2`,
    STRIP_TAC THEN ONCE_REWRITE_TAC[GSYM REAL_POW2_ABS] THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[REAL_ABS_NUM] THEN
    MESON_TAC[]) in
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  ASM_CASES_TAC `n = 0` THENL
   [REPEAT(EXISTS_TAC `0`) THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV;
    ALL_TAC] THEN
  ASM_CASES_TAC `n = 1` THENL
   [EXISTS_TAC `1` THEN REPEAT(EXISTS_TAC `0`) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC REAL_RAT_REDUCE_CONV;
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_FACTOR) THEN
  DISCH_THEN(X_CHOOSE_THEN `p:num` STRIP_ASSUME_TAC) THEN
  UNDISCH_TAC `p divides n` THEN REWRITE_TAC[divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` MP_TAC) THEN
  ASM_CASES_TAC `m = 1` THENL
   [ALL_TAC;
    DISCH_THEN SUBST_ALL_TAC THEN
    FIRST_X_ASSUM(fun th ->
     MP_TAC(SPEC `p:num` th) THEN MP_TAC(SPEC `m:num` th)) THEN
    ONCE_REWRITE_TAC[ARITH_RULE `m < p * m <=> 1 * m < p * m`] THEN
    REWRITE_TAC[LT_MULT_RCANCEL] THEN
    ONCE_REWRITE_TAC[ARITH_RULE `p < p * m <=> p * 1 < p * m`] THEN
    REWRITE_TAC[LT_MULT_LCANCEL] THEN
    UNDISCH_TAC `~(p * m = 0)` THEN REWRITE_TAC[MULT_EQ_0] THEN
    ASM_CASES_TAC `p = 0` THEN ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `m = 0` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `~(p = 1)` ASSUME_TAC THENL
     [ASM_MESON_TAC[PRIME_1]; ALL_TAC] THEN
    ASM_REWRITE_TAC[ARITH_RULE `1 < x <=> ~(x = 0) /\ ~(x = 1)`] THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`w1:num`; `x1:num`; `y1:num`; `z1:num`] THEN
    DISCH_TAC THEN
    MAP_EVERY X_GEN_TAC [`w2:num`; `x2:num`; `y2:num`; `z2:num`] THEN
    DISCH_TAC THEN ASM_REWRITE_TAC[GSYM REAL_OF_NUM_MUL] THEN
    REWRITE_TAC[SSF_LAGRANGE_IDENTITY] THEN
    MATCH_MP_TAC lemma THEN REWRITE_TAC[REAL_OF_NUM_MUL] THEN
    SMT_TAC[SSF_REAL_INTEGER_CLOSURES]] THEN
  UNDISCH_TAC `m = 1` THEN DISCH_THEN SUBST_ALL_TAC THEN
  REWRITE_TAC[MULT_CLAUSES] THEN DISCH_THEN SUBST_ALL_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP SSF_LAGRANGE_LEMMA) THEN
  DISCH_THEN(MP_TAC o SPEC `1 EXP 2 + 0 EXP 2`) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`q:num`; `x:num`; `y:num`] THEN STRIP_TAC THEN
  CONV_TAC(ONCE_DEPTH_CONV SYM_CONV) THEN MATCH_MP_TAC SSF_AUBREY_THM_4 THEN
  SUBGOAL_THEN `q * p < p EXP 2` MP_TAC THENL
   [ASM_REWRITE_TAC[EXP_2; MULT_CLAUSES; ADD_CLAUSES] THEN
    MATCH_MP_TAC(ARITH_RULE
     `(2 * x) * (2 * x) <= p * p /\ (2 * y) * (2 * y) <= p * p /\
      2 * 2 <= p * p
      ==> x * x + y * y + 1 < p * p`) THEN
    REPEAT CONJ_TAC THEN MATCH_MP_TAC LE_MULT2 THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY UNDISCH_TAC [`~(p = 0)`; `~(p = 1)`] THEN ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[EXP_2; LT_MULT_RCANCEL] THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `q:num`) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`a:num`; `b:num`; `c:num`; `d:num`] THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(q = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `0 * p = x EXP 2 + y EXP 2 + 1 EXP 2 + 0 EXP 2` THEN
    DISCH_THEN(MP_TAC o SYM) THEN REWRITE_TAC[MULT_CLAUSES; EXP_2] THEN
    REWRITE_TAC[ADD_EQ_0; ARITH_EQ]; ALL_TAC] THEN
  SUBGOAL_THEN `&p = &q * &(q * p) / &q pow 2` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM REAL_OF_NUM_MUL; REAL_MUL_ASSOC; real_div] THEN
    ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN
    REWRITE_TAC[GSYM REAL_POW_2] THEN
    SSF_HYPS_TAC [`~(q = 0)`]
     (fun ths -> SIMP_TAC([REAL_MUL_ASSOC; REAL_POW_EQ_0; REAL_MUL_LINV;
                           REAL_MUL_LID] @ ths @ [REAL_OF_NUM_EQ]));
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_ADD; GSYM REAL_OF_NUM_POW] THEN
  REWRITE_TAC[real_div; REAL_MUL_ASSOC; SSF_LAGRANGE_IDENTITY] THEN
  SSF_HYPS_TAC [`&q = &a pow 2 + &b pow 2 + &c pow 2 + &d pow 2`]
   (MAP_EVERY (SUBST1_TAC o SYM)) THEN
  REWRITE_TAC[REAL_ADD_RDISTRIB] THEN
  REWRITE_TAC[GSYM real_div; GSYM REAL_POW_DIV] THEN
  EXISTS_TAC `q:num` THEN SSF_HYPS_TAC [`~(q = 0)`] REWRITE_TAC THEN
  REWRITE_TAC[REAL_POW_DIV] THEN
  REWRITE_TAC[real_div; GSYM REAL_ADD_RDISTRIB] THEN
  REWRITE_TAC[REAL_EQ_MUL_RCANCEL] THEN
  SSF_HYPS_TAC [`~(q = 0)`]
   (fun ths -> REWRITE_TAC([REAL_INV_EQ_0; REAL_POW_EQ_0; REAL_OF_NUM_EQ] @
                           ths)) THEN
  CONV_TAC(ONCE_DEPTH_CONV SYM_CONV) THEN MATCH_MP_TAC lemma THEN
  REWRITE_TAC[REAL_OF_NUM_MUL] THEN SMT_TAC[SSF_REAL_INTEGER_CLOSURES]);;

(* ------------------------------------------------------------------------- *)
(* Also prove it for the natural numbers.                                    *)
(* ------------------------------------------------------------------------- *)

let NUM_FOUR_SQUARES = prove
 (`!n. ?w x y z. n = w EXP 2 + x EXP 2 + y EXP 2 + z EXP 2`,
  GEN_TAC THEN MP_TAC(SPEC `n:num` SSF_LAGRANGE_REAL_NUM) THEN
  REWRITE_TAC[REAL_POS; REAL_OF_NUM_POW; REAL_OF_NUM_ADD; REAL_OF_NUM_EQ]);;

(* ------------------------------------------------------------------------- *)
(* And for the integers.                                                     *)
(* ------------------------------------------------------------------------- *)

let INT_FOUR_SQUARES = prove
 (`!a:int. &0 <= a <=> ?w x y z. a = w pow 2 + x pow 2 + y pow 2 + z pow 2`,
  GEN_TAC THEN EQ_TAC THENL
   [SPEC_TAC(`a:int`,`a:int`) THEN REWRITE_TAC[GSYM INT_FORALL_POS] THEN
    X_GEN_TAC `n:num` THEN MP_TAC(SPEC `n:num` SSF_LAGRANGE_REAL_NUM) THEN
    REWRITE_TAC[REAL_OF_NUM_POW; REAL_OF_NUM_ADD; REAL_OF_NUM_EQ] THEN
    SIMP_TAC[GSYM INT_OF_NUM_EQ; GSYM INT_OF_NUM_POW; GSYM INT_OF_NUM_ADD] THEN
    MESON_TAC[];
    STRIP_TAC THEN ASM_SIMP_TAC[INT_LE_SQUARE; INT_LE_ADD; INT_POW_2]]);;

prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* Hilbert's tenth problem over rings of integers: sets of natural           *)
(* numbers defined by formulas are diophantine over O_k whenever Z is.       *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Terms depend on finitely many variables, and over any ring they are      *)
(* polynomial functions commuting with ring_of_num.                         *)
(* ------------------------------------------------------------------------- *)

let SOK_NVAL_POLYFUN = prove
 (`!(r:A ring) t.
        ?f. ring_polyfun r (f:(num->A)->A) /\
            !v. f (\i. ring_of_num r (v i)) = ring_of_num r (nval v t)`,
  GEN_TAC THEN MATCH_MP_TAC nterm_INDUCT THEN REWRITE_TAC[nval] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `i:num` THEN EXISTS_TAC `\u:num->A. u i` THEN
    REWRITE_TAC[RING_POLYFUN_VAR];
    X_GEN_TAC `n:num` THEN
    EXISTS_TAC `\u:num->A. ring_of_num (r:A ring) n` THEN
    SIMP_TAC[RING_POLYFUN_CONST; RING_OF_NUM];
    ALL_TAC;
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`s:nterm`; `t:nterm`] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `f:(num->A)->A` STRIP_ASSUME_TAC)
   (X_CHOOSE_THEN `g:(num->A)->A` STRIP_ASSUME_TAC)) THENL
   [EXISTS_TAC `\u:num->A. ring_add (r:A ring) (f u) (g u)` THEN
    ASM_SIMP_TAC[RING_POLYFUN_ADD; RING_OF_NUM_ADD];
    EXISTS_TAC `\u:num->A. ring_mul (r:A ring) (f u) (g u)` THEN
    ASM_SIMP_TAC[RING_POLYFUN_MUL; RING_OF_NUM_MUL]]);;

(* ------------------------------------------------------------------------- *)
(* Finitely many coordinates in a diophantine set of R^1, and the natural   *)
(* numbers from the integers by Lagrange's four-square theorem.             *)
(* ------------------------------------------------------------------------- *)

let SOK_DIOPHANTINE_PREIMAGES = prove
 (`!(r:A ring) (t:(1->A)->bool) (g:num->(V->A)->A) N.
        diophantine r t /\ (!j. ring_polyfun r (g j))
        ==> diophantine r {a | (!v. a v IN ring_carrier r) /\
                               !j. j < N ==> (\u:1. g j a) IN t}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN SPEC_TAC(`N:num`,`N:num`) THEN
  INDUCT_TAC THENL [REWRITE_TAC[LT; DIOPHANTINE_UNIV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `{a | (!v. a v IN ring_carrier r) /\
         !j. j < SUC N ==> (\u:1. (g:num->(V->A)->A) j a) IN t} =
    {a | (!v. a v IN ring_carrier r) /\ !j. j < N ==> (\u:1. g j a) IN t}
    INTER {a | (!v. a v IN ring_carrier r) /\ (\u:1. g N a) IN t}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM; LT] THEN MESON_TAC[];
    MATCH_MP_TAC DIOPHANTINE_INTER THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC DIOPHANTINE_PREIMAGE THEN ASM_REWRITE_TAC[ETA_AX]]);;

let SOK_NAT_DIOPHANTINE = prove
 (`!r:A ring.
        diophantine r {y:1->A | ?n. y one = ring_of_int r n}
        ==> diophantine r {y:1->A | ?n. y one = ring_of_num r n}`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `{y:1->A | ?n. y one = ring_of_int r n}`;
                 `\(j:num) (a:(1+num)->A). a (INR j)`; `4`]
    SOK_DIOPHANTINE_PREIMAGES) THEN
  ASM_REWRITE_TAC[RING_POLYFUN_VAR] THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `\a:(1+num)->A.
       ring_sub r (a (INL one))
        (ring_add r (ring_pow r (a (INR 0)) 2)
          (ring_add r (ring_pow r (a (INR 1)) 2)
            (ring_add r (ring_pow r (a (INR 2)) 2)
              (ring_pow r (a (INR 3)) 2))))`]
   DIOPHANTINE_POLYFUN) THEN
  ANTS_TAC THENL
   [REPEAT(FIRST [MATCH_ACCEPT_TAC RING_POLYFUN_VAR; CONJ_TAC;
                  MATCH_MP_TAC RING_POLYFUN_SUB; MATCH_MP_TAC RING_POLYFUN_ADD;
                  MATCH_MP_TAC RING_POLYFUN_POW]);
    ALL_TAC] THEN
  REWRITE_TAC[IMP_IMP] THEN
  DISCH_THEN(MP_TAC o MATCH_MP DIOPHANTINE_INTER) THEN
  DISCH_THEN(MP_TAC o MATCH_MP
   (REWRITE_RULE[IMP_CONJ] DIOPHANTINE_EXISTS)) THEN
  ANTS_TAC THENL [EXISTS_TAC `\j:num. j` THEN REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INTER; dio_join; FORALL_SUM_THM;
              FORALL_ONE_THM] THEN
  X_GEN_TAC `y:1->A` THEN EQ_TAC THENL
   [DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `b:num->A` STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN
     `?m0 m1 m2 m3. (b:num->A) 0 = ring_of_int r m0 /\
                    b 1 = ring_of_int r m1 /\ b 2 = ring_of_int r m2 /\
                    b 3 = ring_of_int r m3`
    STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[ARITH_RULE `(0:num) < 4 /\ (1:num) < 4 /\ (2:num) < 4 /\
                                (3:num) < 4`];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o check
     (can (term_match [] `ring_sub (r:A ring) x y = ring_0 r`) o concl)) THEN
    ASM_REWRITE_TAC[GSYM RING_OF_INT_POW; GSYM RING_OF_INT_ADD] THEN
    ASM_SIMP_TAC[RING_SUB_EQ_0; RING_OF_INT] THEN DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN `&0:int <= m0 pow 2 + m1 pow 2 + m2 pow 2 + m3 pow 2`
    MP_TAC THENL [REWRITE_TAC[INT_FOUR_SQUARES] THEN MESON_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `n:num` SUBST1_TAC o
      REWRITE_RULE[GSYM INT_OF_NUM_EXISTS]) THEN
    EXISTS_TAC `n:num` THEN REWRITE_TAC[RING_OF_INT_OF_NUM];
    DISCH_THEN(X_CHOOSE_TAC `n:num`) THEN ASM_REWRITE_TAC[RING_OF_NUM] THEN
    MP_TAC(SPEC `&n:int` INT_FOUR_SQUARES) THEN REWRITE_TAC[INT_POS] THEN
    DISCH_THEN(X_CHOOSE_THEN `w0:int` (X_CHOOSE_THEN `w1:int`
      (X_CHOOSE_THEN `w2:int` (X_CHOOSE_TAC `w3:int`)))) THEN
    EXISTS_TAC `\j:num. ring_of_int (r:A ring)
                 (if j = 0 then w0 else if j = 1 then w1
                  else if j = 2 then w2 else w3)` THEN
    REWRITE_TAC[RING_OF_INT; ARITH_EQ] THEN
    CONJ_TAC THENL [ALL_TAC; MESON_TAC[]] THEN
    REWRITE_TAC[GSYM RING_OF_INT_POW; GSYM RING_OF_INT_ADD;
                GSYM RING_OF_INT_OF_NUM] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    SIMP_TAC[RING_SUB_REFL; RING_OF_INT]]);;

(* ------------------------------------------------------------------------- *)
(* Over a ring in which ring_of_num is injective and the natural numbers    *)
(* are diophantine, every ndiophantine set gives a diophantine set: the     *)
(* finitely many relevant unknowns are required to be natural numbers.      *)
(* ------------------------------------------------------------------------- *)

let SOK_NDIOPHANTINE_NAT = prove
 (`!(r:A ring) s x.
        (!m n. ring_of_num r m = ring_of_num r n <=> m = n) /\
        diophantine r {y:1->A | ?n. y one = ring_of_num r n} /\
        ndiophantine s
        ==> diophantine r
             {y:1->A | ?n. y one = ring_of_num r n /\
                           (\i. if i = x then n else 0) IN s}`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  REWRITE_TAC[ndiophantine; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`p:nterm`; `q:nterm`] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `?N. !v v'. (!i. i < N ==> v i = v' i)
               ==> nval v p = nval v' p /\ nval v q = nval v' q`
  (X_CHOOSE_TAC `N:num`) THENL
   [X_CHOOSE_TAC `Np:num` (SPEC `p:nterm` SFL_NVAL_SUPPORT) THEN
    X_CHOOSE_TAC `Nq:num` (SPEC `q:nterm` SFL_NVAL_SUPPORT) THEN
    EXISTS_TAC `Np + Nq:num` THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN POP_ASSUM MP_TAC THEN ARITH_TAC;
    ALL_TAC] THEN
  X_CHOOSE_THEN `fp:(num->A)->A` STRIP_ASSUME_TAC
   (ISPECL [`r:A ring`; `p:nterm`] SOK_NVAL_POLYFUN) THEN
  X_CHOOSE_THEN `fq:(num->A)->A` STRIP_ASSUME_TAC
   (ISPECL [`r:A ring`; `q:nterm`] SOK_NVAL_POLYFUN) THEN
  SUBGOAL_THEN
   `!n (w:num->num).
      nval (\i. if i < N then if EVEN i then if i DIV 2 = x then n else 0
                              else w (i DIV 2) else 0) p =
      nval (\i. if EVEN i then if i DIV 2 = x then n else 0
                else w (i DIV 2)) p /\
      nval (\i. if i < N then if EVEN i then if i DIV 2 = x then n else 0
                              else w (i DIV 2) else 0) q =
      nval (\i. if EVEN i then if i DIV 2 = x then n else 0
                else w (i DIV 2)) q`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?U:((1+num)->A)->num->A.
      (!i. ring_polyfun r (\a. U a i)) /\
      (!n (w:num->num) (y:1->A) (b:num->A).
         y one = ring_of_num r n /\ (!j. j < N ==> b j = ring_of_num r (w j))
         ==> U (dio_join y b) =
             (\i. ring_of_num r
                   (if i < N then if EVEN i then if i DIV 2 = x then n else 0
                                  else w (i DIV 2)
                    else 0)))`
  (X_CHOOSE_THEN `U:((1+num)->A)->num->A`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "U"))) THENL
   [EXISTS_TAC
     `\(a:(1+num)->A) (i:num).
        if i < N then if EVEN i then if i DIV 2 = x then a (INL one)
                                     else ring_0 r
                      else a (INR (i DIV 2))
        else ring_0 r` THEN
    REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `i:num` THEN
      MAP_EVERY ASM_CASES_TAC
       [`(i:num) < N`; `EVEN(i:num)`; `(i:num) DIV 2 = x`] THEN
      ASM_REWRITE_TAC[RING_POLYFUN_VAR] THEN
      MATCH_MP_TAC RING_POLYFUN_CONST THEN REWRITE_TAC[RING_0];
      REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
      X_GEN_TAC `i:num` THEN
      MAP_EVERY ASM_CASES_TAC
       [`(i:num) < N`; `EVEN(i:num)`; `x = (i:num) DIV 2`] THEN
      ASM_REWRITE_TAC[dio_join; RING_OF_NUM_0] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      UNDISCH_TAC `(i:num) < N` THEN ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n (w:num->num) (y:1->A) (b:num->A).
      y one = ring_of_num r n /\ (!j. j < N ==> b j = ring_of_num r (w j))
      ==> (ring_sub r ((fp:(num->A)->A) (U (dio_join y b)))
                      ((fq:(num->A)->A) (U (dio_join y b))) =
           ring_0 r <=>
           nval (\i. if EVEN i then if i DIV 2 = x then n else 0
                     else w (i DIV 2)) p =
           nval (\i. if EVEN i then if i DIV 2 = x then n else 0
                     else w (i DIV 2)) q)`
  (LABEL_TAC "key") THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    REMOVE_THEN "U" (MP_TAC o SPECL
     [`n:num`; `w:num->num`; `y:1->A`; `b:num->A`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[RING_SUB_EQ_0; RING_OF_NUM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `{y:1->A | ?n. y one = ring_of_num r n}`;
                 `\(a:(1+num)->A) (u:1). a (INL one)`]
    DIOPHANTINE_PREIMAGE) THEN
  ASM_REWRITE_TAC[RING_POLYFUN_VAR] THEN
  MP_TAC(ISPECL [`r:A ring`; `{y:1->A | ?n. y one = ring_of_num r n}`;
                 `\(j:num) (a:(1+num)->A). a (INR j)`; `N:num`]
    SOK_DIOPHANTINE_PREIMAGES) THEN
  ASM_REWRITE_TAC[RING_POLYFUN_VAR] THEN
  REWRITE_TAC[IMP_IMP] THEN
  DISCH_THEN(MP_TAC o MATCH_MP DIOPHANTINE_INTER) THEN
  MP_TAC(ISPECL [`r:A ring`;
                 `\a:(1+num)->A. ring_sub r ((fp:(num->A)->A) (U a))
                                           ((fq:(num->A)->A) (U a))`]
    DIOPHANTINE_POLYFUN) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC RING_POLYFUN_SUB THEN CONJ_TAC THEN
    MATCH_MP_TAC RING_POLYFUN_COMPOSE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[IMP_IMP] THEN
  DISCH_THEN(MP_TAC o MATCH_MP DIOPHANTINE_INTER) THEN
  DISCH_THEN(MP_TAC o MATCH_MP
   (REWRITE_RULE[IMP_CONJ] DIOPHANTINE_EXISTS)) THEN
  ANTS_TAC THENL [EXISTS_TAC `\j:num. j` THEN REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INTER; dio_join; FORALL_SUM_THM;
              FORALL_ONE_THM] THEN
  X_GEN_TAC `y:1->A` THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[RIGHT_IMP_EXISTS_THM; SKOLEM_THM] THEN EQ_TAC THENL
   [DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `b:num->A`
      (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC))) THEN
    FIRST_X_ASSUM(X_CHOOSE_TAC `n:num` o check (fun th ->
      is_exists(concl th) && is_eq(snd(dest_exists(concl th))))) THEN
    FIRST_X_ASSUM(X_CHOOSE_TAC `c:num->num` o check (is_exists o concl)) THEN
    EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `c:num->num` THEN
    REMOVE_THEN "key" (MP_TAC o SPECL
     [`n:num`; `c:num->num`; `y:1->A`; `b:num->A`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[];
      DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[]];
    DISCH_THEN(X_CHOOSE_THEN `n:num`
      (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `w:num->num`))) THEN
    ASM_REWRITE_TAC[RING_OF_NUM] THEN
    EXISTS_TAC `\j. ring_of_num (r:A ring) ((w:num->num) j)` THEN
    REMOVE_THEN "key" (MP_TAC o SPECL
     [`n:num`; `w:num->num`; `y:1->A`;
      `\j. ring_of_num (r:A ring) ((w:num->num) j)`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[RING_OF_NUM] THEN MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Rings of integers of number fields.                                      *)
(* ------------------------------------------------------------------------- *)

let NDIOPHANTINE_RING_OF_INTEGERS = prove
 (`!k:A ring s x.
        number_field k /\
        diophantine (ring_of_integers k)
                    {y:1->A | ?n. y one = ring_of_int k n} /\
        ndiophantine s
        ==> diophantine (ring_of_integers k)
             {y:1->A | ?n. y one = ring_of_num k n /\
                           (\i. if i = x then n else 0) IN s}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers k:A ring`; `s:(num->num)->bool`; `x:num`]
    SOK_NDIOPHANTINE_NAT) THEN
  REWRITE_TAC[RING_OF_INTEGERS] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[RING_OF_NUM_EQ] THEN CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [number_field]) THEN
    SIMP_TAC[CONG_MOD_0];
    MP_TAC(ISPEC `ring_of_integers k:A ring` SOK_NAT_DIOPHANTINE) THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS]]);;

let MRDP_RING_OF_INTEGERS = prove
 (`!k:A ring p x.
        number_field k /\
        diophantine (ring_of_integers k) {y:1->A | ?n. y one = ring_of_int k n}
        ==> diophantine (ring_of_integers k)
             {y:1->A | ?n. y one = ring_of_num k n /\
                           nholds (\i. if i = x then n else 0) p}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `{v:num->num | nholds v p}`; `x:num`]
    NDIOPHANTINE_RING_OF_INTEGERS) THEN
  ASM_REWRITE_TAC[MRDP; IN_ELIM_THM]);;

(* ------------------------------------------------------------------------- *)
(* The twelve fields of h10examples.ml.                                     *)
(* ------------------------------------------------------------------------- *)

let MRDP_QUADRATIC_EXAMPLES = prove
 (`!d p x.
        d IN {&2, --(&2), &5, --(&5), &10, --(&10), &15, --(&15)}
        ==> diophantine
             (ring_of_integers
               (quadratic_ring rational_field (&0,real_of_int d)))
             {y:1->real#real | ?n. y one = (&n,&0) /\
                                   nholds (\i. if i = x then n else 0) p}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`quadratic_ring rational_field (&0,real_of_int d)`;
                 `p:nform`; `x:num`] MRDP_RING_OF_INTEGERS) THEN
  SIMP_TAC[RING_OF_NUM_QUADRATIC_RING; SQZ_RING_OF_INT_QUADRATIC_RING;
           IN_RATIONAL_FIELD; RATIONAL_NUM; RATIONAL_REAL_OF_INT;
           RATIONAL_FIELD_OPS; RATIONAL_FIELD_OF_INT; RATIONAL_FIELD_CLAUSES;
           IN_ELIM_THM] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[QUADRATIC_INTEGERS_DIOPHANTINE_EXAMPLES] THEN
  MATCH_MP_TAC QUADRATIC_RATIONAL_NUMBER_FIELD THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[IN_INSERT; NOT_IN_EMPTY]) THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
  REWRITE_TAC[INT_ABS_NEG; INT_ABS_NUM; NUM_OF_INT_OF_NUM;
              SQUAREFREE_EXAMPLES] THEN
  CONV_TAC INT_REDUCE_CONV);;

let MRDP_BIQUADRATIC_EXAMPLES = prove
 (`!d1 d2 p x.
        (d1,d2) IN {(&2,&5), (--(&2),&5), (&2,--(&5)), (--(&2),--(&5))}
        ==> diophantine
             (ring_of_integers
               (quadratic_ring (quadratic_ring rational_field
                                  (&0,real_of_int d1))
                               ((&0,&0),(real_of_int d2,&0))))
             {y:1->(real#real)#(real#real) |
                ?n. y one = ((&n,&0),(&0,&0)) /\
                    nholds (\i. if i = x then n else 0) p}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`quadratic_ring (quadratic_ring rational_field (&0,real_of_int d1))
                    ((&0,&0),(real_of_int d2,&0))`;
    `p:nform`; `x:num`] MRDP_RING_OF_INTEGERS) THEN
  SUBGOAL_THEN
   `(&0,&0) IN ring_carrier(quadratic_ring rational_field (&0,real_of_int d1))
    /\ (real_of_int d2,&0) IN
       ring_carrier(quadratic_ring rational_field (&0,real_of_int d1))`
  STRIP_ASSUME_TAC THENL
   [SIMP_TAC[QUADRATIC_RING_CLAUSES; IN_RATIONAL_FIELD; RATIONAL_NUM;
             RATIONAL_REAL_OF_INT];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_OF_NUM_QUADRATIC_RING; SQZ_RING_OF_INT_QUADRATIC_RING] THEN
  SIMP_TAC[RING_OF_NUM_QUADRATIC_RING; SQZ_RING_OF_INT_QUADRATIC_RING;
           QUADRATIC_RING_CLAUSES; IN_RATIONAL_FIELD; RATIONAL_NUM;
           RATIONAL_REAL_OF_INT; RATIONAL_FIELD_OPS; RATIONAL_FIELD_OF_INT;
           RATIONAL_FIELD_CLAUSES; IN_ELIM_THM] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[BIQUADRATIC_INTEGERS_DIOPHANTINE; BIQUADRATIC_NUMBER_FIELD]);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_mrdp_iface;;
type_invention_error := ellport_mrdp_tie;;
