(* ========================================================================= *)
(* Diophantine sets over the ring of integers O_k of a number field k.       *)
(*                                                                           *)
(* Divisibility in O_k: x <> 0 iff x y = (2 z - 1)(3 z - 1) for some y, z in *)
(* O_k (NF_NONZERO_EQ); den(t) divides den(u) (nf_dendiv k t u) iff          *)
(* t = c1 u + c2 with c1, c2 in O_k (NF_DENDIV_ALT); valuations of integers  *)
(* and fractions, divisibility by valuations (NF_DIVIDES_VALUATION), and     *)
(* y in O_k is an integer when c y is one for an integer c <> 0              *)
(* (NF_INTEGRAL_INT_MULTIPLE); the elementary PRODUCT_SHIFT_SQUARE_BAD_PART. *)
(* Valuations of sums and products in the form "x = 0 or c <= v_P(x)"        *)
(* (NF_VALUATION_ADD_LB, _MUL_LB, _SUB_LB, _ADD_DOMINANT, _ADD_STRICT_LB).   *)
(*                                                                           *)
(* Algebraic integers close to integers (NF_NORM_SMALL_INTEGER): if mu in    *)
(* O_k is congruent to an integer modulo a large integer e and mu + 1, ...,  *)
(* mu + n (n = [k:Q]) all divide a fixed nonzero integer M, then mu is an    *)
(* integer. Proof by norms: N(mu + a) is a monic polynomial of degree n in   *)
(* a, bounded at 1, ..., n by M^n, hence small near -mu (Lagrange            *)
(* interpolation), and N((mu - w)/e) is then an integer of absolute value    *)
(* less than 1.                                                              *)
(*                                                                           *)
(* Formulas over k (types ptm and pfm: polynomial terms with integer         *)
(* constants, equations, integrality, nonzeroness, den-divisibility,         *)
(* conjunction and disjunction, with all variables implicitly existential):  *)
(* the values in O_k of the variable 0 over the solutions in k of a formula  *)
(* form a diophantine set over O_k (PSEM_DIOPHANTINE). Terms are quotients   *)
(* of polynomial functions of numerator/denominator pairs                    *)
(* (PFORM_TERM_FRACTION), and each formula agrees with a diophantine set of  *)
(* pairs (PFORM_FORMULA).                                                    *)
(*                                                                           *)
(* Uses the ANT library (number fields, rings of integers, valuations,       *)
(* norms, characteristic polynomials).                                       *)
(* ========================================================================= *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/algebra.ml";;
needs "Elliptic/diophantine.ml";;
needs "ANT/sunits.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_nfdioph_iface = !the_interface;;
let ellport_nfdioph_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Den-divisibility of elements of a number field.                           *)
(* ------------------------------------------------------------------------- *)

(* den(t) | den(u) for t, u in a number field k, in terms of valuations:   *)
(* for every nonzero prime P of O_k, min(0,v_P(u)) <= min(0,v_P(t)).        *)

let nf_dendiv = new_definition
 `nf_dendiv (k:A ring) t u <=>
        !P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
            ==> min (&0) (dedekind_valuation (ring_of_integers k,k) I P u) <=
                min (&0) (dedekind_valuation (ring_of_integers k,k) I P t)`;;

(* ------------------------------------------------------------------------- *)
(* Divisibility, nonzero elements and valuations in O_k (see the file        *)
(* header).                                                                  *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Generic lemmas.                                                           *)
(* ------------------------------------------------------------------------- *)

(* Write |m| = 2^a u with u odd; with Bezout coefficients s t, b c, x y for  *)
(* (u,2^a), (2,u) and (3,2^a), z = x u s + b 2^a t has 2 z = 1 mod u and     *)
(* 3 z = 1 mod 2^a.                                                          *)

let INT_EXISTS_DIVIDES_LINEAR_PRODUCT = prove
 (`!m:int. ~(m = &0) ==> ?z. m divides ((&2 * z - &1) * (&3 * z - &1))`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(num_of_int(abs m) = 0)` MP_TAC THENL
   [REWRITE_TAC[GSYM INT_OF_NUM_EQ] THEN
    ASM_SIMP_TAC[INT_OF_NUM_OF_INT; INT_ABS_POS; INT_ABS_ZERO];
    REWRITE_TAC[GSYM EVEN_ODD_DECOMPOSITION]] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:num` (X_CHOOSE_THEN `u:num`
    STRIP_ASSUME_TAC)) THEN
  ONCE_REWRITE_TAC[GSYM INT_DIVIDES_LABS] THEN
  SUBGOAL_THEN `abs(m:int) = &u * &2 pow a` SUBST1_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o AP_TERM `int_of_num`) THEN
    SIMP_TAC[INT_OF_NUM_OF_INT; INT_ABS_POS; GSYM INT_OF_NUM_MUL;
             GSYM INT_OF_NUM_POW] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[INT_MUL_SYM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `coprime(&u:int,&2 pow a) /\ coprime(&2:int,&u) /\
    coprime(&3:int,&2 pow a)`
  MP_TAC THENL
   [REWRITE_TAC[INT_OF_NUM_POW; GSYM num_coprime; COPRIME_REXP;
                COPRIME_2] THEN
    ASM_REWRITE_TAC[ARITH];
    ALL_TAC] THEN
  SPEC_TAC(`(&2 pow a):int`,`q:int`) THEN SPEC_TAC(`&u:int`,`w:int`) THEN
  REWRITE_TAC[int_coprime] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `s:int` (X_CHOOSE_TAC `t:int`))
    (CONJUNCTS_THEN2 (X_CHOOSE_THEN `b:int` (X_CHOOSE_TAC `c:int`))
                     (X_CHOOSE_THEN `x:int` (X_CHOOSE_TAC `y:int`)))) THEN
  EXISTS_TAC `x * w * s + b * q * t:int` THEN
  MATCH_MP_TAC(INTEGER_RULE
   `!u q a b:int. u divides a /\ q divides b ==> (u * q) divides (a * b)`) THEN
  CONJ_TAC THENL
   [UNDISCH_TAC `&2 * b + w * c = &1:int` THEN
    UNDISCH_TAC `w * s + q * t = &1:int`;
    UNDISCH_TAC `&3 * x + q * y = &1:int` THEN
    UNDISCH_TAC `w * s + q * t = &1:int`] THEN
  CONV_TAC INTEGER_RULE);;

(* ------------------------------------------------------------------------- *)
(* Integers in O and their valuations.                                       *)
(* ------------------------------------------------------------------------- *)

let RING_OF_INTEGERS_ELEMENT = prove
 (`!k x:A. x IN ring_carrier(ring_of_integers k) ==> x IN ring_carrier k`,
  MESON_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]);;

let NF_RING_OF_INT_EQ_0 = prove
 (`!k:A ring n. number_field k ==> (ring_of_int k n = ring_0 k <=> n = &0)`,
  SIMP_TAC[number_field; RING_OF_INT_EQ_0_CHAR_0]);;

let NF_VALUATION_INTEGRAL_POS = prove
 (`!k:A ring P x.
        number_field k /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        x IN ring_carrier(ring_of_integers k) /\ ~(x = ring_0 k)
        ==> &0 <= dedekind_valuation (ring_of_integers k,k) I P x`,
  SIMP_TAC[NUMBER_FIELD_VALUATION_RING_OF_INTEGERS; INT_POS]);;

let NF_INTEGRAL_RATIONAL = prove
 (`!k:A ring x.
        number_field k /\ x IN ring_carrier(ring_of_integers k) /\
        x IN ring_carrier(subfield_generated k {})
        ==> ?m. x = ring_of_int k m`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_PRIME_SUBFIELD) THEN
  ANTS_TAC THENL
   [ASM_MESON_TAC[NUMBER_FIELD_IMP_FIELD; number_field]; ALL_TAC] THEN
  REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM; IN_UNIV] THEN
  DISCH_THEN(MP_TAC o SPEC `x:A`) THEN ASM_REWRITE_TAC[] THEN
  MESON_TAC[]);;

(* If n z = 1 with z in O then z = 1 / n is an integer, so n divides 1.      *)

let NF_INTEGRAL_INT_INVERSE = prove
 (`!k:A ring n z.
        number_field k /\ z IN ring_carrier(ring_of_integers k) /\
        ring_mul k (ring_of_int k n) z = ring_1 k
        ==> n divides &1`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [number_field]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_OF_INTEGERS_ELEMENT) THEN
  SUBGOAL_THEN `~(n:int = &0)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC `ring_mul k (ring_of_int k n) z = ring_1 k:A` THEN
    ASM_SIMP_TAC[RING_OF_INT_0; RING_MUL_LZERO] THEN
    ASM_MESON_TAC[FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `z:A`] NF_INTEGRAL_RATIONAL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `z = ring_div k (ring_of_int k (&1)) (ring_of_int k n):A`
    SUBST1_TAC THENL
     [REWRITE_TAC[ring_div; RING_OF_INT_1] THEN
      ASM_SIMP_TAC[RING_MUL_LID; RING_INV; RING_OF_INT] THEN
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_RINV_UNIQUE THEN
      ASM_REWRITE_TAC[RING_OF_INT];
      ASM_SIMP_TAC[PRIME_SUBFIELD_CHAR_0; IN_ELIM_THM] THEN
      MAP_EVERY EXISTS_TAC [`&1:int`; `n:int`] THEN ASM_REWRITE_TAC[]];
    DISCH_THEN(X_CHOOSE_THEN `j:int` SUBST_ALL_TAC)] THEN
  UNDISCH_TAC
   `ring_mul k (ring_of_int k n) (ring_of_int k j) = ring_1 k:A` THEN
  REWRITE_TAC[RING_OF_INT_CLAUSES] THEN
  ASM_SIMP_TAC[RING_OF_INT_EQ_CHAR_0] THEN
  CONV_TAC INTEGER_RULE);;

let NF_VALUATION_INT_COPRIME = prove
 (`!k:A ring P m n.
        number_field k /\ coprime(m,n) /\ ~(m = &0) /\ ~(n = &0) /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
        ==> dedekind_valuation (ring_of_integers k,k) I P
              (ring_of_int k m) = &0 \/
            dedekind_valuation (ring_of_integers k,k) I P
              (ring_of_int k n) = &0`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(ring_of_int k m IN P /\ ring_of_int k n IN (P:A->bool))`
  MP_TAC THENL
   [STRIP_TAC THEN
    UNDISCH_TAC `coprime(m:int,n)` THEN REWRITE_TAC[int_coprime] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:int` (X_CHOOSE_TAC `y:int`)) THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP RING_1_NOT_IN_PRIME_IDEAL) THEN
    REWRITE_TAC[RING_OF_INTEGERS; GSYM RING_OF_INT_1] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[RING_OF_INT_ADD; RING_OF_INT_MUL] THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_RING_IDEAL) THEN
    MP_TAC(ISPECL [`ring_of_integers k:A ring`; `P:A->bool`;
      `ring_mul k (ring_of_int k m) (ring_of_int k x):A`;
      `ring_mul k (ring_of_int k n) (ring_of_int k y):A`]
      IN_RING_IDEAL_ADD) THEN
    MP_TAC(ISPECL [`ring_of_integers k:A ring`; `P:A->bool`;
      `ring_of_int k m:A`; `ring_of_int k x:A`] IN_RING_IDEAL_RMUL) THEN
    MP_TAC(ISPECL [`ring_of_integers k:A ring`; `P:A->bool`;
      `ring_of_int k n:A`; `ring_of_int k y:A`] IN_RING_IDEAL_RMUL) THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS; RING_OF_INT_IN_RING_OF_INTEGERS] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `ring_of_int k m:A`]
    NUMBER_FIELD_VALUATION_PRIME_IDEAL) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `ring_of_int k n:A`]
    NUMBER_FIELD_VALUATION_PRIME_IDEAL) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `ring_of_int k m:A`]
    NF_VALUATION_INTEGRAL_POS) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `ring_of_int k n:A`]
    NF_VALUATION_INTEGRAL_POS) THEN
  ASM_SIMP_TAC[RING_OF_INT_IN_RING_OF_INTEGERS; NF_RING_OF_INT_EQ_0] THEN
  INT_ARITH_TAC);;

let NF_VALUATION_FRACTION_DEN = prove
 (`!k:A ring m e P.
        number_field k /\ coprime(m,e) /\ ~(m = &0) /\ ~(e = &0) /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
        ==> min (&0) (dedekind_valuation (ring_of_integers k,k) I P
                       (ring_div k (ring_of_int k m) (ring_of_int k e))) =
            --(dedekind_valuation (ring_of_integers k,k) I P
               (ring_of_int k e))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `ring_of_int k m:A`;
                 `ring_of_int k e:A`] NUMBER_FIELD_VALUATION_DIV) THEN
  ASM_SIMP_TAC[RING_OF_INT; NF_RING_OF_INT_EQ_0] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `m:int`; `e:int`]
    NF_VALUATION_INT_COPRIME) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `ring_of_int k m:A`]
    NF_VALUATION_INTEGRAL_POS) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `ring_of_int k e:A`]
    NF_VALUATION_INTEGRAL_POS) THEN
  ASM_SIMP_TAC[RING_OF_INT_IN_RING_OF_INTEGERS; NF_RING_OF_INT_EQ_0] THEN
  INT_ARITH_TAC);;

(* (=>): b / a has nonnegative valuations, so it is in O, and it is in the   *)
(* prime subfield, so it is an integer c with b = a c.                       *)

let NF_VALUATION_INT_DIVIDES = prove
 (`!k:A ring a b.
        number_field k /\ ~(a = &0) /\ ~(b = &0)
        ==> ((!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
                  ==> dedekind_valuation (ring_of_integers k,k) I P
                        (ring_of_int k a) <=
                      dedekind_valuation (ring_of_integers k,k) I P
                        (ring_of_int k b)) <=>
             a divides b)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [number_field]) THEN
  EQ_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`;
                   `ring_div k (ring_of_int k b) (ring_of_int k a):A`]
      NF_INTEGRAL_RATIONAL) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [ASM_SIMP_TAC[NUMBER_FIELD_VALUATION_INTEGRAL; RING_DIV; RING_OF_INT;
                     FIELD_DIV_EQ_0; NF_RING_OF_INT_EQ_0] THEN
        X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
        ASM_SIMP_TAC[NUMBER_FIELD_VALUATION_DIV; RING_OF_INT;
                     NF_RING_OF_INT_EQ_0; INT_SUB_LE];
        ASM_SIMP_TAC[PRIME_SUBFIELD_CHAR_0; IN_ELIM_THM] THEN
        MAP_EVERY EXISTS_TAC [`b:int`; `a:int`] THEN ASM_REWRITE_TAC[]];
      DISCH_THEN(X_CHOOSE_TAC `c:int`)] THEN
    REWRITE_TAC[int_divides] THEN EXISTS_TAC `c:int` THEN
    SUBGOAL_THEN `ring_of_int k b:A = ring_of_int k (a * c)` MP_TAC THENL
     [REWRITE_TAC[RING_OF_INT_MUL] THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC FIELD_DIV_LMUL THEN
      ASM_SIMP_TAC[RING_OF_INT; NF_RING_OF_INT_EQ_0];
      ASM_SIMP_TAC[RING_OF_INT_EQ_CHAR_0]];
    REWRITE_TAC[int_divides] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:int` SUBST_ALL_TAC) THEN
    X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(c:int = &0)` ASSUME_TAC THENL
     [ASM_MESON_TAC[INT_MUL_RZERO]; ALL_TAC] THEN
    REWRITE_TAC[RING_OF_INT_MUL] THEN
    ASM_SIMP_TAC[NUMBER_FIELD_VALUATION_MUL; RING_OF_INT;
                 NF_RING_OF_INT_EQ_0] THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `ring_of_int k c:A`]
      NF_VALUATION_INTEGRAL_POS) THEN
    ASM_SIMP_TAC[RING_OF_INT_IN_RING_OF_INTEGERS; NF_RING_OF_INT_EQ_0] THEN
    INT_ARITH_TAC]);;

(* x / e is in O: at P containing e by hypothesis, elsewhere v_P(e) = 0.     *)

let NF_VALUATION_IN_IDEAL = prove
 (`!k:A ring x e.
        number_field k /\ x IN ring_carrier(ring_of_integers k) /\
        ~(e = &0) /\
        (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
             ring_of_int k e IN P /\ ~(x = ring_0 k)
             ==> dedekind_valuation (ring_of_integers k,k) I P
                   (ring_of_int k e) <=
                 dedekind_valuation (ring_of_integers k,k) I P x)
        ==> ring_divides (ring_of_integers k) (ring_of_int k e) x`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  ASM_CASES_TAC `x:A = ring_0 k` THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`ring_of_integers k:A ring`; `ring_of_int k e:A`]
      RING_DIVIDES_0) THEN
    REWRITE_TAC[RING_OF_INTEGERS; RING_OF_INT_IN_RING_OF_INTEGERS];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_OF_INTEGERS_ELEMENT) THEN
  SUBGOAL_THEN `~(ring_of_int k e:A = ring_0 k)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NF_RING_OF_INT_EQ_0]; ALL_TAC] THEN
  REWRITE_TAC[ring_divides; RING_OF_INTEGERS;
              RING_OF_INT_IN_RING_OF_INTEGERS] THEN
  ASM_REWRITE_TAC[] THEN
  EXISTS_TAC `ring_div k x (ring_of_int k e):A` THEN
  ASM_SIMP_TAC[FIELD_DIV_LMUL; RING_OF_INT] THEN
  ASM_SIMP_TAC[NUMBER_FIELD_VALUATION_INTEGRAL; RING_DIV; RING_OF_INT;
               FIELD_DIV_EQ_0] THEN
  X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[NUMBER_FIELD_VALUATION_DIV; RING_OF_INT; INT_SUB_LE] THEN
  ASM_CASES_TAC `ring_of_int k e IN (P:A->bool)` THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `ring_of_int k e:A`]
    NUMBER_FIELD_VALUATION_PRIME_IDEAL) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `ring_of_int k e:A`]
    NF_VALUATION_INTEGRAL_POS) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `x:A`]
    NF_VALUATION_INTEGRAL_POS) THEN
  ASM_REWRITE_TAC[RING_OF_INT_IN_RING_OF_INTEGERS] THEN
  INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Valuations of products and sums with the convention "x = 0 or a bound     *)
(* on v_P(x)" (v_P(0) is unspecified): the forms of                          *)
(* NUMBER_FIELD_VALUATION_MUL, _ADD and _ADD_STRICT used by the number-field *)
(* files.                                                                    *)
(* ------------------------------------------------------------------------- *)

let NF_VALUATION_MUL_LB = prove
 (`!k:A ring P x y m n.
        number_field k /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        x IN ring_carrier k /\ y IN ring_carrier k /\
        (x = ring_0 k \/ m <=
         dedekind_valuation (ring_of_integers k,k) I P x) /\
        (y = ring_0 k \/ n <= dedekind_valuation (ring_of_integers k,k) I P y)
        ==> ring_mul k x y = ring_0 k \/
            m + n <= dedekind_valuation (ring_of_integers k,k) I P
              (ring_mul k x y)`,
  REPEAT GEN_TAC THEN
  ASM_CASES_TAC `x = ring_0(k:A ring)` THEN
  ASM_SIMP_TAC[RING_MUL_LZERO] THEN
  ASM_CASES_TAC `y = ring_0(k:A ring)` THEN
  ASM_SIMP_TAC[RING_MUL_RZERO] THEN
  STRIP_TAC THEN DISJ2_TAC THEN
  ASM_SIMP_TAC[NUMBER_FIELD_VALUATION_MUL] THEN
  MAP_EVERY UNDISCH_TAC
   [`m <= dedekind_valuation (ring_of_integers k,k) I P (x:A)`;
    `n <= dedekind_valuation (ring_of_integers k,k) I P (y:A)`] THEN
  INT_ARITH_TAC);;

let NF_VALUATION_ADD_LB = prove
 (`!k:A ring P x y m n.
        number_field k /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        x IN ring_carrier k /\ y IN ring_carrier k /\
        (x = ring_0 k \/ m <=
         dedekind_valuation (ring_of_integers k,k) I P x) /\
        (y = ring_0 k \/ n <= dedekind_valuation (ring_of_integers k,k) I P y)
        ==> ring_add k x y = ring_0 k \/
            min m n <= dedekind_valuation (ring_of_integers k,k) I P
              (ring_add k x y)`,
  REPEAT GEN_TAC THEN
  ASM_CASES_TAC `x = ring_0(k:A ring)` THEN
  ASM_SIMP_TAC[RING_ADD_LZERO] THENL
   [STRIP_TAC THEN ASM_REWRITE_TAC[] THEN DISJ2_TAC THEN
    UNDISCH_TAC `n <= dedekind_valuation (ring_of_integers k,k) I P (y:A)` THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `y = ring_0(k:A ring)` THEN
  ASM_SIMP_TAC[RING_ADD_RZERO] THENL
   [STRIP_TAC THEN
    UNDISCH_TAC `m <= dedekind_valuation (ring_of_integers k,k) I P (x:A)` THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  STRIP_TAC THEN
  ASM_CASES_TAC `ring_add k x y = ring_0(k:A ring)` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `x:A`; `y:A`]
    NUMBER_FIELD_VALUATION_ADD) THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY UNDISCH_TAC
   [`m <= dedekind_valuation (ring_of_integers k,k) I P (x:A)`;
    `n <= dedekind_valuation (ring_of_integers k,k) I P (y:A)`] THEN
  INT_ARITH_TAC);;

let NF_VALUATION_SUB_LB = prove
 (`!k:A ring P g d c.
        number_field k /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        g IN ring_carrier k /\ d IN ring_carrier k /\
        ~(ring_sub k g d = ring_0 k) /\
        (g = ring_0 k \/ c <=
         dedekind_valuation (ring_of_integers k,k) I P g) /\
        (d = ring_0 k \/ c <= dedekind_valuation (ring_of_integers k,k) I P d)
        ==> c <= dedekind_valuation (ring_of_integers k,k) I P
              (ring_sub k g d)`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `g:A`; `ring_neg k d:A`;
                 `c:int`; `c:int`] NF_VALUATION_ADD_LB) THEN
  ASM_SIMP_TAC[RING_NEG; RING_NEG_EQ_0; NUMBER_FIELD_VALUATION_NEG;
               GSYM ring_sub; INT_MIN_ACI]);;

let NF_VALUATION_ADD_DOMINANT = prove
 (`!k:A ring P x y.
        number_field k /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        x IN ring_carrier k /\ y IN ring_carrier k /\ ~(x = ring_0 k) /\
        (y = ring_0 k \/
         dedekind_valuation (ring_of_integers k,k) I P x <
         dedekind_valuation (ring_of_integers k,k) I P y)
        ==> ~(ring_add k x y = ring_0 k) /\
            dedekind_valuation (ring_of_integers k,k) I P (ring_add k x y) =
            dedekind_valuation (ring_of_integers k,k) I P x`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `y:A = ring_0 k` THEN
  ASM_SIMP_TAC[RING_ADD_RZERO] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[NUMBER_FIELD_VALUATION_ADD_STRICT; RING_ADD_EQ_0] THEN
  DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
  UNDISCH_TAC
   `dedekind_valuation (ring_of_integers k,k) I P x <
    dedekind_valuation (ring_of_integers k,k) I P (ring_neg k x:A)` THEN
  ASM_SIMP_TAC[NUMBER_FIELD_VALUATION_NEG; INT_LT_REFL]);;

let NF_VALUATION_ADD_STRICT_LB = prove
 (`!k:A ring P x y n.
        number_field k /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        x IN ring_carrier k /\ ~(x = ring_0 k) /\ y IN ring_carrier k /\
        (y = ring_0 k \/ n <=
         dedekind_valuation (ring_of_integers k,k) I P y) /\
        dedekind_valuation (ring_of_integers k,k) I P x < n
        ==> ~(ring_add k x y = ring_0 k) /\
            dedekind_valuation (ring_of_integers k,k) I P (ring_add k x y) =
            dedekind_valuation (ring_of_integers k,k) I P x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC NF_VALUATION_ADD_DOMINANT THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[INT_LTE_TRANS]);;

(* ------------------------------------------------------------------------- *)
(* Nonzero elements of O by a polynomial condition.                          *)
(* ------------------------------------------------------------------------- *)

let NF_NONZERO_EQ = prove
 (`!k:A ring x.
        number_field k /\ x IN ring_carrier(ring_of_integers k)
        ==> (~(x = ring_0 k) <=>
             ?y z. y IN ring_carrier(ring_of_integers k) /\
                   z IN ring_carrier(ring_of_integers k) /\
                   ring_mul k x y =
                   ring_mul k
                    (ring_sub k (ring_mul k (ring_of_int k (&2)) z) (ring_1 k))
                    (ring_sub k (ring_mul k (ring_of_int k (&3)) z)
                                (ring_1 k)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_OF_INTEGERS_ELEMENT) THEN
  EQ_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `ideal_generated (ring_of_integers k) {x:A}`]
      RING_OF_INTEGERS_IDEAL_INTEGER) THEN
    ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN ANTS_TAC THENL
     [MP_TAC(ISPECL [`ring_of_integers k:A ring`; `x:A`]
        IDEAL_GENERATED_EQ_0) THEN
      ASM_REWRITE_TAC[RING_OF_INTEGERS];
      ALL_TAC] THEN
    ASM_SIMP_TAC[IN_IDEAL_GENERATED_SING_EQ] THEN
    REWRITE_TAC[ring_divides; RING_OF_INTEGERS] THEN
    DISCH_THEN(X_CHOOSE_THEN `m:int` (CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `w:A` STRIP_ASSUME_TAC o CONJUNCT2 o CONJUNCT2))) THEN
    MP_TAC(SPEC `m:int` INT_EXISTS_DIVIDES_LINEAR_PRODUCT) THEN
    ASM_REWRITE_TAC[int_divides] THEN
    DISCH_THEN(X_CHOOSE_THEN `z0:int` (X_CHOOSE_TAC `c:int`)) THEN
    MAP_EVERY EXISTS_TAC
     [`ring_mul k w (ring_of_int k c):A`; `ring_of_int k z0:A`] THEN
    REWRITE_TAC[RING_OF_INT_IN_RING_OF_INTEGERS] THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_OF_INTEGERS_ELEMENT) THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`ring_of_integers k:A ring`; `w:A`;
                     `ring_of_int k c:A`] RING_MUL) THEN
      ASM_REWRITE_TAC[RING_OF_INTEGERS; RING_OF_INT_IN_RING_OF_INTEGERS];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS `ring_mul k (ring_of_int k m) (ring_of_int k c):A` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_MUL_ASSOC; RING_OF_INT];
      REWRITE_TAC[RING_OF_INT_CLAUSES] THEN ASM_REWRITE_TAC[]];
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`y:A`; `z:A`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(y:A) IN ring_carrier k /\ (z:A) IN ring_carrier k`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC RING_OF_INTEGERS_ELEMENT THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN SUBST_ALL_TAC THEN
    SUBGOAL_THEN
     `ring_sub k (ring_mul k (ring_of_int k (&2)) z) (ring_1 k) = ring_0 k \/
      ring_sub k (ring_mul k (ring_of_int k (&3)) z) (ring_1 k) = ring_0 k:A`
    MP_TAC THENL
     [ASM_SIMP_TAC[GSYM FIELD_MUL_EQ_0; RING_SUB; RING_MUL; RING_OF_INT;
                   RING_1] THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN
      ASM_SIMP_TAC[RING_MUL_LZERO];
      ALL_TAC] THEN
    DISCH_THEN(DISJ_CASES_THEN MP_TAC) THEN
    ASM_SIMP_TAC[RING_SUB_EQ_0; RING_MUL; RING_OF_INT; RING_1] THEN
    DISCH_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `&2:int`; `z:A`] NF_INTEGRAL_INT_INVERSE);
      MP_TAC(ISPECL [`k:A ring`; `&3:int`; `z:A`] NF_INTEGRAL_INT_INVERSE)]
    THEN ASM_REWRITE_TAC[INT_DIVIDES_ONE] THEN INT_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Divisibility of denominators.                                             *)
(* ------------------------------------------------------------------------- *)

let NF_COMMON_DENOMINATOR = prove
 (`!k:A ring x y.
        number_field k /\ x IN ring_carrier k /\ y IN ring_carrier k
        ==> ?d. d IN ring_carrier(ring_of_integers k) /\ ~(d = ring_0 k) /\
                ring_mul k d x IN ring_carrier(ring_of_integers k) /\
                ring_mul k d y IN ring_carrier(ring_of_integers k)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `{x:A,y}`; `\z:A. z`]
    RING_OF_INTEGERS_COMMON_DENOMINATOR) THEN
  ASM_REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY; FORALL_IN_INSERT;
                  NOT_IN_EMPTY]);;

let NF_PRINCIPAL_IDEAL_NONZERO = prove
 (`!k x:A.
        x IN ring_carrier(ring_of_integers k) /\ ~(x = ring_0 k)
        ==> ring_ideal (ring_of_integers k)
                       (ideal_generated (ring_of_integers k) {x}) /\
            ~(ideal_generated (ring_of_integers k) {x} = {ring_0 k})`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN
  MP_TAC(ISPECL [`ring_of_integers k:A ring`; `x:A`] IDEAL_GENERATED_EQ_0) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS]);;

(* (=>): with d, d u, d t in O, v_P(d t) >= min(v_P(d u),v_P(d)), which is   *)
(* v_P of J = d u O + d O, so d t = d u c1 + d c2 is in J; cancel d.         *)
(* (<=): v_P(c1 u + c2) >= min(v_P(c1) + v_P(u),v_P(c2)) >= min(0,v_P(u)).   *)

let NF_DENDIV_ALT = prove
 (`!k:A ring t u.
        number_field k /\ t IN ring_carrier k /\ u IN ring_carrier k /\
        ~(t = ring_0 k) /\ ~(u = ring_0 k)
        ==> (nf_dendiv k t u <=>
             ?c1 c2. c1 IN ring_carrier(ring_of_integers k) /\
                     c2 IN ring_carrier(ring_of_integers k) /\
                     t = ring_add k (ring_mul k c1 u) c2)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP DEDEKIND_RING_OF_INTEGERS) THEN
  REWRITE_TAC[nf_dendiv] THEN EQ_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `u:A`; `t:A`] NF_COMMON_DENOMINATOR) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `d:A` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `(d:A) IN ring_carrier k` ASSUME_TAC THENL
     [MATCH_MP_TAC RING_OF_INTEGERS_ELEMENT THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `~(ring_mul k d u:A = ring_0 k) /\ ~(ring_mul k d t:A = ring_0 k)`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[FIELD_MUL_EQ_0]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul k d t IN
      ring_setadd (ring_of_integers k)
        (ideal_generated (ring_of_integers k) {ring_mul k d u})
        (ideal_generated (ring_of_integers k) {d:A})`
    MP_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `ring_mul k d u:A`]
        NF_PRINCIPAL_IDEAL_NONZERO) THEN
      MP_TAC(ISPECL [`k:A ring`; `ring_mul k d t:A`]
        NF_PRINCIPAL_IDEAL_NONZERO) THEN
      MP_TAC(ISPECL [`k:A ring`; `d:A`] NF_PRINCIPAL_IDEAL_NONZERO) THEN
      ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
      SUBGOAL_THEN
       `ring_ideal (ring_of_integers k)
          (ring_setadd (ring_of_integers k)
            (ideal_generated (ring_of_integers k) {ring_mul k d u})
            (ideal_generated (ring_of_integers k) {d:A})) /\
        ~(ring_setadd (ring_of_integers k)
            (ideal_generated (ring_of_integers k) {ring_mul k d u})
            (ideal_generated (ring_of_integers k) {d:A}) = {ring_0 k})`
      STRIP_ASSUME_TAC THENL
       [ASM_SIMP_TAC[RING_IDEAL_SETADD] THEN DISCH_TAC THEN
        MP_TAC(ISPECL [`ring_of_integers k:A ring`;
             `ideal_generated (ring_of_integers k) {ring_mul k d u:A}`;
             `ideal_generated (ring_of_integers k) {d:A}`]
          RING_SETADD_SUPERSET_RIGHT) THEN
        ASM_SIMP_TAC[IN_RING_IDEAL_0; IDEAL_GENERATED_SUBSET] THEN
        REWRITE_TAC[SUBSET; IN_SING] THEN
        DISCH_THEN(MP_TAC o SPEC `d:A`) THEN
        ASM_REWRITE_TAC[IN_IDEAL_GENERATED_SELF];
        ALL_TAC] THEN
      MATCH_MP_TAC(SET_RULE
       `!x s t:A->bool. x IN s /\ s SUBSET t ==> x IN t`) THEN
      EXISTS_TAC `ideal_generated (ring_of_integers k) {ring_mul k d t:A}` THEN
      ASM_REWRITE_TAC[IN_IDEAL_GENERATED_SELF] THEN
      MP_TAC(ISPECL [`ring_of_integers k:A ring`;
          `ideal_generated (ring_of_integers k) {ring_mul k d t:A}`;
          `ring_setadd (ring_of_integers k)
             (ideal_generated (ring_of_integers k) {ring_mul k d u})
             (ideal_generated (ring_of_integers k) {d:A})`]
        DEDEKIND_IDEAL_SUBSET_VALUATION) THEN
      ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN DISCH_THEN SUBST1_TAC THEN
      X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`ring_of_integers k:A ring`; `P:A->bool`;
          `ideal_generated (ring_of_integers k) {ring_mul k d u:A}`;
          `ideal_generated (ring_of_integers k) {d:A}`]
        IDEAL_VALUATION_SETADD) THEN
      ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN DISCH_THEN SUBST1_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `ring_mul k d u:A`]
        NUMBER_FIELD_VALUATION_RING_OF_INTEGERS) THEN
      MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `ring_mul k d t:A`]
        NUMBER_FIELD_VALUATION_RING_OF_INTEGERS) THEN
      MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `d:A`]
        NUMBER_FIELD_VALUATION_RING_OF_INTEGERS) THEN
      MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `d:A`; `u:A`]
        NUMBER_FIELD_VALUATION_MUL) THEN
      MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `d:A`; `t:A`]
        NUMBER_FIELD_VALUATION_MUL) THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `P:A->bool`) THEN
      ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[ARITH_RULE `MIN m n <= p <=> m <= p \/ n <= p`;
                  GSYM INT_OF_NUM_LE] THEN
      INT_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[ring_setadd; IN_ELIM_THM; RING_OF_INTEGERS] THEN
    DISCH_THEN(X_CHOOSE_THEN `p:A` (X_CHOOSE_THEN `q:A`
      STRIP_ASSUME_TAC)) THEN
    MP_TAC(ISPECL [`ring_of_integers k:A ring`; `ring_mul k d u:A`; `p:A`]
      IN_IDEAL_GENERATED_SING_EQ) THEN
    MP_TAC(ISPECL [`ring_of_integers k:A ring`; `d:A`; `q:A`]
      IN_IDEAL_GENERATED_SING_EQ) THEN
    ASM_REWRITE_TAC[ring_divides; RING_OF_INTEGERS] THEN
    DISCH_THEN(X_CHOOSE_THEN `c2:A` STRIP_ASSUME_TAC o CONJUNCT2) THEN
    DISCH_THEN(X_CHOOSE_THEN `c1:A` STRIP_ASSUME_TAC o CONJUNCT2) THEN
    MAP_EVERY EXISTS_TAC [`c1:A`; `c2:A`] THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(c1:A) IN ring_carrier k /\ (c2:A) IN ring_carrier k`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC RING_OF_INTEGERS_ELEMENT THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC(ISPECL [`k:A ring`; `d:A`] INTEGRAL_DOMAIN_MUL_LCANCEL) THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_ADD; RING_MUL] THEN
    FIRST_X_ASSUM(SUBST1_TAC o check
     (fun th -> lhs(concl th) = `ring_mul k d t:A`)) THEN
    REPEAT(FIRST_X_ASSUM(SUBST1_TAC o check (is_var o lhs o concl))) THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
    RING_TAC;
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`c1:A`; `c2:A`] THEN STRIP_TAC THEN
    X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(c1:A) IN ring_carrier k /\ (c2:A) IN ring_carrier k`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC RING_OF_INTEGERS_ELEMENT THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_CASES_TAC `c1:A = ring_0 k` THENL
     [SUBGOAL_THEN `t:A = c2` SUBST_ALL_TAC THENL
       [ASM_SIMP_TAC[RING_MUL_LZERO; RING_ADD_LZERO]; ALL_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `c2:A`]
        NF_VALUATION_INTEGRAL_POS) THEN
      ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    ASM_CASES_TAC `c2:A = ring_0 k` THENL
     [SUBGOAL_THEN `t = ring_mul k c1 u:A` SUBST_ALL_TAC THENL
       [ASM_SIMP_TAC[RING_ADD_RZERO; RING_MUL]; ALL_TAC] THEN
      ASM_SIMP_TAC[NUMBER_FIELD_VALUATION_MUL] THEN
      MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `c1:A`]
        NF_VALUATION_INTEGRAL_POS) THEN
      ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> lhs(concl th) = `t:A`)) THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `ring_mul k c1 u:A`; `c2:A`]
      NUMBER_FIELD_VALUATION_ADD) THEN
    ASM_SIMP_TAC[RING_MUL; NUMBER_FIELD_VALUATION_MUL] THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `c1:A`]
      NF_VALUATION_INTEGRAL_POS) THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `c2:A`]
      NF_VALUATION_INTEGRAL_POS) THEN
    ASM_REWRITE_TAC[] THEN INT_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* An elementary fact: if D n! divides m then each j in 1..n divides m, so   *)
(* m^2 + j = j (m (m / j) + 1) and the second factors are 1 mod D.           *)
(* ------------------------------------------------------------------------- *)

let PRODUCT_SHIFT_SQUARE_BAD_PART = prove
 (`!D n m. ~(D = 0) /\ (D * FACT n) divides m
          ==> ?U. coprime(U,D) /\
                  nproduct(1..n) (\j. m EXP 2 + j) divides U * FACT n`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC `nproduct(1..n) (\j. m * (m DIV j) + 1)` THEN CONJ_TAC THENL
   [SIMP_TAC[COPRIME_NPRODUCT_EQ; FINITE_NUMSEG] THEN
    UNDISCH_TAC `(D * FACT n) divides m` THEN
    DISCH_THEN(MP_TAC o MATCH_MP (NUMBER_RULE
     `!D f m. D * f divides m ==> !q. coprime(m * q + 1,D)`)) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `nproduct(1..n) (\j. m EXP 2 + j) =
    nproduct(1..n) (\j. j * (m * (m DIV j) + 1))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC NPRODUCT_EQ THEN X_GEN_TAC `j:num` THEN
    REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(j:num) divides m` MP_TAC THENL
     [MATCH_MP_TAC DIVIDES_TRANS THEN EXISTS_TAC `FACT n` THEN
      ASM_SIMP_TAC[DIVIDES_FACT] THEN
      UNDISCH_TAC `(D * FACT n) divides m` THEN
      CONV_TAC NUMBER_RULE;
      REWRITE_TAC[divides] THEN
      DISCH_THEN(X_CHOOSE_THEN `q:num` SUBST1_TAC) THEN
      ASM_SIMP_TAC[DIV_MULT; ARITH_RULE `1 <= j ==> ~(j = 0)`] THEN
      ARITH_TAC];
    SIMP_TAC[NPRODUCT_MUL; FINITE_NUMSEG; NPRODUCT_FACT] THEN
    REWRITE_TAC[MULT_SYM; DIVIDES_REFL]]);;

(* ------------------------------------------------------------------------- *)
(* Divisibility in O_k by valuations, products and integers.                 *)
(* ------------------------------------------------------------------------- *)

let NF_DIVIDES_VALUATION = prove
 (`!k:A ring u w.
        number_field k /\
        u IN ring_carrier(ring_of_integers k) /\ ~(u = ring_0 k) /\
        w IN ring_carrier(ring_of_integers k) /\ ~(w = ring_0 k)
        ==> (ring_divides (ring_of_integers k) u w <=>
             !P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
                 ==> dedekind_valuation (ring_of_integers k,k) I P u <=
                     dedekind_valuation (ring_of_integers k,k) I P w)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `(u:A) IN ring_carrier k /\ (w:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_OF_INTEGERS_ELEMENT]; ALL_TAC] THEN
  REWRITE_TAC[ring_divides] THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPEC `k:A ring` (CONJUNCT1(CONJUNCT2(CONJUNCT2(CONJUNCT2(CONJUNCT2
    RING_OF_INTEGERS)))))) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `q:A` STRIP_ASSUME_TAC) THEN
    X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(q:A) IN ring_carrier k /\ ~(q = ring_0 k)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL [ASM_MESON_TAC[RING_OF_INTEGERS_ELEMENT]; ALL_TAC] THEN
      DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `~(w:A = ring_0 k)` THEN ASM_SIMP_TAC[RING_MUL_RZERO];
      ALL_TAC] THEN
    ASM_SIMP_TAC[NUMBER_FIELD_VALUATION_MUL] THEN
    MATCH_MP_TAC(INT_ARITH `&0:int <= b ==> a <= a + b`) THEN
    MATCH_MP_TAC NF_VALUATION_INTEGRAL_POS THEN ASM_REWRITE_TAC[];
    DISCH_TAC THEN EXISTS_TAC `ring_div k (w:A) u` THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `ring_div k (w:A) u`]
        NUMBER_FIELD_VALUATION_INTEGRAL) THEN
      ASM_SIMP_TAC[RING_DIV; FIELD_DIV_EQ_0] THEN DISCH_THEN SUBST1_TAC THEN
      X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
      ASM_SIMP_TAC[NUMBER_FIELD_VALUATION_DIV] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `P:A->bool`) THEN ASM_REWRITE_TAC[] THEN
      INT_ARITH_TAC;
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC FIELD_DIV_LMUL THEN
      ASM_REWRITE_TAC[]]]);;

let NF_PRODUCT_FACTOR_DIVIDES = prove
 (`!k:A ring s (f:num->A) j.
        FINITE s /\ (!i. i IN s ==> f i IN ring_carrier(ring_of_integers k)) /\
        j IN s
        ==> ring_divides (ring_of_integers k) (f j) (ring_product k s f)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!t. (!i. i IN t ==> (f:num->A) i IN
                        ring_carrier(ring_of_integers k))
                    ==> ring_product k t f IN ring_carrier(ring_of_integers k)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC IN_SUBRING_PRODUCT THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS_SUBRING];
    ALL_TAC] THEN
  REWRITE_TAC[ring_divides] THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    EXISTS_TAC `ring_product k (s DELETE j) (f:num->A)` THEN CONJ_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[IN_DELETE];
      REWRITE_TAC[RING_OF_INTEGERS] THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC RING_PRODUCT_DELETE THEN ASM_REWRITE_TAC[] THEN
      ASM_MESON_TAC[RING_OF_INTEGERS_ELEMENT]]]);;

let NF_RING_DIVIDES_NUM = prove
 (`!k:A ring a b.
        number_field k /\ ~(a = 0) /\ ~(b = 0)
        ==> (ring_divides (ring_of_integers k) (ring_of_num k a)
                          (ring_of_num k b) <=>
             a divides b)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_of_num k a:A`; `ring_of_num k b:A`]
    NF_DIVIDES_VALUATION) THEN
  REWRITE_TAC[GSYM RING_OF_INT_OF_NUM] THEN
  ASM_SIMP_TAC[RING_OF_INT_IN_RING_OF_INTEGERS; NF_RING_OF_INT_EQ_0;
               INT_OF_NUM_EQ] THEN
  DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[NF_VALUATION_INT_DIVIDES; INT_OF_NUM_EQ; GSYM num_divides]);;

let NF_INTEGRAL_INT_MULTIPLE = prove
 (`!k:A ring y c M.
        number_field k /\ y IN ring_carrier(ring_of_integers k) /\
        ~(c = &0) /\ ring_mul k (ring_of_int k c) y = ring_of_int k M
        ==> ?n. y = ring_of_int k n`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `(y:A) IN ring_carrier k` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_OF_INTEGERS_ELEMENT THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `M:int = &0` THENL
   [EXISTS_TAC `&0:int` THEN
    UNDISCH_TAC
     `ring_mul (k:A ring) (ring_of_int k c) y = ring_of_int k M` THEN
    ASM_SIMP_TAC[RING_OF_INT_0; FIELD_MUL_EQ_0; RING_OF_INT;
                 NF_RING_OF_INT_EQ_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `(c:int) divides M` MP_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `c:int`; `M:int`]
      NF_VALUATION_INT_DIVIDES) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`k:A ring`; `ring_of_int k c:A`; `ring_of_int k M:A`]
      NF_DIVIDES_VALUATION) THEN
    ASM_SIMP_TAC[RING_OF_INT_IN_RING_OF_INTEGERS; NF_RING_OF_INT_EQ_0] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[ring_divides; RING_OF_INT_IN_RING_OF_INTEGERS] THEN
    EXISTS_TAC `y:A` THEN ASM_REWRITE_TAC[RING_OF_INTEGERS];
    ALL_TAC] THEN
  REWRITE_TAC[int_divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:int` SUBST_ALL_TAC) THEN
  EXISTS_TAC `t:int` THEN
  MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
  MAP_EVERY EXISTS_TAC [`k:A ring`; `ring_of_int k c:A`] THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_OF_INT; NF_RING_OF_INT_EQ_0;
               GSYM RING_OF_INT_MUL]);;

(* ------------------------------------------------------------------------- *)
(* Algebraic integers close to integers (NF_NORM_SMALL_INTEGER).             *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Real polynomial functions: products of linear factors, polynomials of     *)
(* degree at most n vanishing at 1, ..., n + 1, Lagrange interpolation.      *)
(* ------------------------------------------------------------------------- *)

let REAL_PRODUCT_SUB_POLYFUN = prove
 (`!(a:K->real) s.
        FINITE s
        ==> ?d. d(CARD s) = &1 /\
                !x. product s (\i. x - a i) =
                    sum(0..CARD s) (\i. d i * x pow i)`,
  GEN_TAC THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [EXISTS_TAC `\i:num. &1` THEN
    REWRITE_TAC[CARD_CLAUSES; PRODUCT_CLAUSES; SUM_SING_NUMSEG] THEN
    REWRITE_TAC[real_pow; REAL_MUL_RID];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`b:K`; `s:K->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `d:num->real` STRIP_ASSUME_TAC)
    STRIP_ASSUME_TAC) THEN
  ASM_SIMP_TAC[CARD_CLAUSES; PRODUCT_CLAUSES] THEN
  ABBREV_TAC `m = CARD(s:K->bool)` THEN
  EXISTS_TAC `\i. (if i = 0 then &0 else d(i - 1)) -
                  (a:K->real) b * (if i <= m then d i else &0)` THEN
  REWRITE_TAC[NOT_SUC; SUC_SUB1; ARITH_RULE `~(SUC m <= m)`] THEN
  ASM_REWRITE_TAC[REAL_MUL_RZERO; REAL_SUB_RZERO] THEN
  X_GEN_TAC `x:real` THEN
  REWRITE_TAC[REAL_SUB_RDISTRIB; SUM_SUB_NUMSEG] THEN
  SUBGOAL_THEN
   `sum (0..SUC m) (\i. (if i = 0 then &0 else d (i - 1)) * x pow i) =
    x * sum (0..m) (\i. d i * x pow i)`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [MATCH_MP SUM_CLAUSES_LEFT (SPEC_ALL LE_0)] THEN
    REWRITE_TAC[ADD_CLAUSES; REAL_MUL_LZERO; REAL_ADD_LID] THEN
    SIMP_TAC[SUM_OFFSET_0; ARITH_RULE `1 <= SUC m`] THEN
    REWRITE_TAC[ADD_EQ_0; ARITH_EQ; ADD_SUB; ARITH_RULE `SUC m - 1 = m`] THEN
    REWRITE_TAC[GSYM SUM_LMUL; REAL_POW_ADD; REAL_POW_1] THEN
    MATCH_MP_TAC SUM_EQ_NUMSEG THEN REPEAT STRIP_TAC THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `sum (0..SUC m) (\i. ((a:K->real) b * (if i <= m then d i else &0)) *
                        x pow i) =
    a b * sum (0..m) (\i. d i * x pow i)`
  SUBST1_TAC THENL
   [REWRITE_TAC[CONJUNCT2 SUM_CLAUSES_NUMSEG; LE_0] THEN
    REWRITE_TAC[ARITH_RULE `~(SUC m <= m)`; REAL_MUL_RZERO; REAL_MUL_LZERO;
                REAL_ADD_RID; GSYM SUM_LMUL] THEN
    MATCH_MP_TAC SUM_EQ_NUMSEG THEN SIMP_TAC[] THEN REAL_ARITH_TAC;
    REAL_ARITH_TAC]);;

let REAL_POLYFUN_VANISH_NUMSEG = prove
 (`!n c. (!m. 1 <= m /\ m <= SUC n ==> sum(0..n) (\i. c i * &m pow i) = &0)
         ==> !x. sum(0..n) (\i. c i * x pow i) = &0`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_CASES_TAC `!i. i IN 0..n ==> (c:num->real) i = &0` THENL
   [GEN_TAC THEN MATCH_MP_TAC SUM_EQ_0_NUMSEG THEN
    RULE_ASSUM_TAC(REWRITE_RULE[IN_NUMSEG]) THEN
    ASM_SIMP_TAC[REAL_MUL_LZERO];
    ALL_TAC] THEN
  MP_TAC(SPECL [`n:num`; `c:num->real`] REAL_POLYFUN_ROOTBOUND) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`IMAGE (\m. &m) (1..SUC n)`;
                 `{x | sum (0..n) (\i. (c:num->real) i * x pow i) = &0}`]
        CARD_SUBSET) THEN
  ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; IN_NUMSEG] THEN
  SIMP_TAC[CARD_IMAGE_INJ; REAL_OF_NUM_EQ; FINITE_NUMSEG; CARD_NUMSEG_1] THEN
  UNDISCH_TAC
   `CARD {x | sum (0..n) (\i. (c:num->real) i * x pow i) = &0} <= n` THEN
  ARITH_TAC);;

let REAL_POLYFUN_LAGRANGE = prove
 (`!n (c:num->real) x.
        1 <= n /\ c n = &1
        ==> sum(0..n) (\i. c i * x pow i) =
            product(1..n) (\i. x - &i) +
            sum(1..n) (\j. sum(0..n) (\i. c i * &j pow i) /
                           product((1..n) DELETE j) (\i. &j - &i) *
                           product((1..n) DELETE j) (\i. x - &i))`,
  GEN_TAC THEN DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_THEN `N:num` SUBST1_TAC)
   (SPEC `n:num` num_CASES) THEN
  REWRITE_TAC[ARITH_RULE `~(1 <= 0)`; ARITH_RULE `1 <= SUC n`] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`\i:num. &i`; `1..SUC N`] REAL_PRODUCT_SUB_POLYFUN) THEN
  REWRITE_TAC[FINITE_NUMSEG; CARD_NUMSEG_1] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:num->real` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `?e. !j. j IN 1..SUC N
            ==> !x. product((1..SUC N) DELETE j) (\i. x - &i) =
                    sum(0..N) (\i. e j i * x pow i)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`\i:num. &i`; `(1..SUC N) DELETE j`]
      REAL_PRODUCT_SUB_POLYFUN) THEN
    ASM_SIMP_TAC[FINITE_DELETE; FINITE_NUMSEG; CARD_DELETE; CARD_NUMSEG_1;
                 SUC_SUB1] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y x. sum(0..SUC N) (\i. c i * x pow i) -
          (product(1..SUC N) (\i. x - &i) +
           sum(1..SUC N) (\j. y j * product((1..SUC N) DELETE j)
                                            (\i. x - &i))) =
          sum(0..N) (\i. ((c i - d i) - sum(1..SUC N) (\j. y j * e j i)) *
                         x pow i)`
  MP_TAC THENL
   [MAP_EVERY X_GEN_TAC [`y:num->real`; `x:real`] THEN
    SUBGOAL_THEN
     `sum(1..SUC N) (\j. y j * product((1..SUC N) DELETE j) (\i. x - &i)) =
      sum(0..N) (\i. sum(1..SUC N) (\j. y j * e j i) * x pow i)`
    SUBST1_TAC THENL
     [TRANS_TAC EQ_TRANS
       `sum(1..SUC N) (\j. sum(0..N) (\i. y j * e j i * x pow i))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC SUM_EQ_NUMSEG THEN X_GEN_TAC `j:num` THEN
        DISCH_TAC THEN ASM_SIMP_TAC[IN_NUMSEG; GSYM SUM_LMUL];
        REWRITE_TAC[GSYM SUM_RMUL; GSYM REAL_MUL_ASSOC] THEN
        GEN_REWRITE_TAC LAND_CONV [SUM_SWAP_NUMSEG] THEN
        BETA_TAC THEN REFL_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `sum(0..SUC N) (\i. c i * x pow i) =
      sum(0..N) (\i. c i * x pow i) + x pow (SUC N)`
    SUBST1_TAC THENL
     [ASM_REWRITE_TAC[SUM_CLAUSES_NUMSEG; LE_0; REAL_MUL_LID]; ALL_TAC] THEN
    SUBGOAL_THEN
     `product(1..SUC N) (\i. x - &i) =
      sum(0..N) (\i. d i * x pow i) + x pow (SUC N)`
    SUBST1_TAC THENL
     [ASM_REWRITE_TAC[SUM_CLAUSES_NUMSEG; LE_0; REAL_MUL_LID]; ALL_TAC] THEN
    REWRITE_TAC[REAL_SUB_RDISTRIB; SUM_SUB_NUMSEG] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC
   `\j. sum(0..SUC N) (\i. (c:num->real) i * &j pow i) /
        product((1..SUC N) DELETE j) (\i. &j - &i)`) THEN
  REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "D") THEN
  MATCH_MP_TAC(REAL_ARITH `a - b = &0 ==> a = b`) THEN
  USE_THEN "D" (fun th -> REWRITE_TAC[th]) THEN
  SPEC_TAC(`x:real`,`x:real`) THEN
  MATCH_MP_TAC REAL_POLYFUN_VANISH_NUMSEG THEN
  X_GEN_TAC `m:num` THEN STRIP_TAC THEN
  REMOVE_THEN "D" (fun th -> REWRITE_TAC[GSYM th]) THEN
  SUBGOAL_THEN `product(1..SUC N) (\i. &m - &i) = &0` SUBST1_TAC THENL
   [REWRITE_TAC[PRODUCT_EQ_0_NUMSEG] THEN EXISTS_TAC `m:num` THEN
    ASM_REWRITE_TAC[REAL_SUB_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `sum(1..SUC N)
     (\j. sum(0..SUC N) (\i. c i * &j pow i) /
          product((1..SUC N) DELETE j) (\i. &j - &i) *
          product((1..SUC N) DELETE j) (\i. &m - &i)) =
    sum(1..SUC N)
     (\j. if j = m then sum(0..SUC N) (\i. c i * &m pow i) else &0)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC SUM_EQ_NUMSEG THEN X_GEN_TAC `j:num` THEN STRIP_TAC THEN
    BETA_TAC THEN COND_CASES_TAC THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN MATCH_MP_TAC REAL_DIV_RMUL THEN
      SIMP_TAC[PRODUCT_EQ_0; FINITE_DELETE; FINITE_NUMSEG; IN_DELETE;
               REAL_SUB_0; REAL_OF_NUM_EQ] THEN
      MESON_TAC[];
      REWRITE_TAC[REAL_ENTIRE] THEN DISJ2_TAC THEN
      SIMP_TAC[PRODUCT_EQ_0; FINITE_DELETE; FINITE_NUMSEG] THEN
      EXISTS_TAC `m:num` THEN
      ASM_REWRITE_TAC[IN_DELETE; IN_NUMSEG; REAL_SUB_REFL]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[SUM_DELTA; IN_NUMSEG] THEN REAL_ARITH_TAC);;

let REAL_ABS_PRODUCT_SUB_LE = prove
 (`!s x n. FINITE s /\ (!i. i IN s ==> i <= n)
           ==> abs(product s (\i. x - &i)) <= (abs x + &n) pow (CARD s)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[GSYM PRODUCT_ABS; GSYM PRODUCT_CONST] THEN
  MATCH_MP_TAC PRODUCT_LE THEN ASM_REWRITE_TAC[REAL_ABS_POS] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN
  ASM_REWRITE_TAC[GSYM REAL_OF_NUM_LE] THEN
  MP_TAC(SPEC `i:num` REAL_POS) THEN REAL_ARITH_TAC);;

let REAL_POLYFUN_LAGRANGE_BOUND = prove
 (`!n (c:num->real) b.
        1 <= n /\ c n = &1 /\
        (!j. 1 <= j /\ j <= n ==> abs(sum(0..n) (\i. c i * &j pow i)) <= b)
        ==> !x. abs(sum(0..n) (\i. c i * x pow i)) <=
                (abs x + &n) pow (n - 1) * (abs x + &n + &n * b)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`n:num`; `c:num->real`; `x:real`] REAL_POLYFUN_LAGRANGE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN `&0 <= b` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `1`) THEN ASM_REWRITE_TAC[LE_REFL] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`1..n`; `x:real`; `n:num`] REAL_ABS_PRODUCT_SUB_LE) THEN
  REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG; CARD_NUMSEG_1] THEN
  ANTS_TAC THENL [ARITH_TAC; DISCH_TAC] THEN
  SUBGOAL_THEN
   `abs(sum(1..n) (\j. sum(0..n) (\i. c i * &j pow i) /
                       product((1..n) DELETE j) (\i. &j - &i) *
                       product((1..n) DELETE j) (\i. x - &i))) <=
    &n * (b * (abs x + &n) pow (n - 1))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `sum(1..n) (\j. b * (abs x + &n) pow (n - 1))` THEN
    CONJ_TAC THENL
     [ALL_TAC; REWRITE_TAC[SUM_CONST_NUMSEG; ADD_SUB; REAL_LE_REFL]] THEN
    MATCH_MP_TAC SUM_ABS_LE THEN REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN
    X_GEN_TAC `j:num` THEN STRIP_TAC THEN
    REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_DIV] THEN
    SUBGOAL_THEN
     `&1 <= abs(product((1..n) DELETE j) (\i. &j - &i))`
    ASSUME_TAC THENL
     [SIMP_TAC[GSYM PRODUCT_ABS; FINITE_DELETE; FINITE_NUMSEG] THEN
      GEN_REWRITE_TAC LAND_CONV
       [GSYM(ISPEC `(1..n) DELETE j` PRODUCT_ONE)] THEN
      MATCH_MP_TAC PRODUCT_LE THEN
      SIMP_TAC[FINITE_DELETE; FINITE_NUMSEG; IN_DELETE; REAL_POS] THEN
      X_GEN_TAC `i:num` THEN STRIP_TAC THEN
      REWRITE_TAC[REAL_ARITH `&1 <= abs(a - b) <=> a + &1 <= b \/ b + &1 <= a`;
                  REAL_OF_NUM_ADD; REAL_OF_NUM_LE] THEN
      ASM_ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_DIV THEN REWRITE_TAC[REAL_ABS_POS];
      ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_ARITH `&1 <= x ==> &0 < x`] THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `b:real` THEN
      ASM_SIMP_TAC[] THEN
      GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[REAL_ABS_POS];
      MP_TAC(ISPECL [`(1..n) DELETE j`; `x:real`; `n:num`]
        REAL_ABS_PRODUCT_SUB_LE) THEN
      ASM_SIMP_TAC[FINITE_DELETE; FINITE_NUMSEG; IN_DELETE; IN_NUMSEG;
                   CARD_DELETE; CARD_NUMSEG_1]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(abs x + &n) pow n = (abs x + &n) * (abs x + &n) pow (n - 1)`
  SUBST_ALL_TAC THENL
   [ASM_SIMP_TAC[GSYM(CONJUNCT2 real_pow);
                 ARITH_RULE `1 <= n ==> SUC(n - 1) = n`];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `(abs x + &n) * (abs x + &n) pow (n - 1) +
              &n * (b * (abs x + &n) pow (n - 1))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH
     `abs p <= u /\ abs s <= v ==> abs(p + s) <= u + v`) THEN
    ASM_REWRITE_TAC[];
    REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The final estimate, balanced residues, and sums in real_ring.             *)
(* ------------------------------------------------------------------------- *)

let NF_NORM_SMALL_INEQ = prove
 (`!n w e b.
        1 <= n /\ &0 <= w /\ &1 <= b /\ &2 * w <= e /\ &4 * &n * b < e
        ==> (w + &n) pow (n - 1) * (w + &n + &n * b) < e pow n`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&n <= &n * b` ASSUME_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_POS];
    ALL_TAC] THEN
  MP_TAC(SPEC `n:num` REAL_POS) THEN DISCH_TAC THEN
  SUBGOAL_THEN `w + &n + &n * b < e` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `e pow n = e pow (n - 1) * e` SUBST1_TAC THENL
   [MP_TAC(SPECL [`e:real`; `n - 1`; `1`] REAL_POW_ADD) THEN
    ASM_SIMP_TAC[SUB_ADD; REAL_POW_1];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LET_TRANS THEN
  EXISTS_TAC `e pow (n - 1) * (w + &n + &n * b)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC];
    MATCH_MP_TAC REAL_LT_LMUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_POW_LT THEN ASM_REAL_ARITH_TAC]);;

let INT_BALANCED_RESIDUE = prove
 (`!e w:int. ~(e = &0) ==> ?q r. w = e * q + r /\ &2 * abs r <= abs e`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`w:int`; `e:int`] INT_DIVISION) THEN ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`w rem e`,`r0:int`) THEN SPEC_TAC(`w div e`,`q0:int`) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `&2 * r0 <= abs(e:int)` THENL
   [MAP_EVERY EXISTS_TAC [`q0:int`; `r0:int`] THEN
    CONJ_TAC THEN ASM_INT_ARITH_TAC;
    DISJ_CASES_TAC(INT_ARITH `&0 <= e:int \/ e < &0`) THENL
     [MAP_EVERY EXISTS_TAC [`q0 + &1:int`; `r0 - e:int`];
      MAP_EVERY EXISTS_TAC [`q0 - &1:int`; `r0 + e:int`]] THEN
    CONJ_TAC THEN ASM_INT_ARITH_TAC]);;

let REAL_OF_INT_ABS_GE_1 = prove
 (`!m. ~(m = &0) ==> &1 <= abs(real_of_int m)`,
  GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[GSYM int_abs_th; GSYM int_of_num_th; GSYM int_le] THEN
  ASM_INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* N(mu + a), a in the prime subfield, as a monic polynomial in h(a): the    *)
(* characteristic polynomial of the multiplication matrix of -mu at a        *)
(* (ALGEBRA_NORM_SUB_CHARPOLY), mapped by h.                                 *)
(* ------------------------------------------------------------------------- *)

let ALGEBRA_NORM_ADD_POLYFUN = prove
 (`!(kq:A ring) (k:A ring) (h:A->real) n g mu.
        ring_homomorphism(kq,k) I /\ free_basis (kq,k) I n g /\
        ring_homomorphism(kq,real_ring) h /\ ~(ring_1 kq = ring_0 kq) /\
        mu IN ring_carrier k
        ==> ?c. c n = &1 /\
                !a. a IN ring_carrier kq
                    ==> h(algebra_norm (kq,k) I (ring_add k mu a)) =
                        sum(0..n) (\i. c i * h a pow i)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `chi = ring_charpoly kq {i:num | i < n}
                     (mul_matrix (kq,k) I n (g:num->A) (ring_neg k mu))` THEN
  MP_TAC(ISPECL [`kq:A ring`; `{i:num | i < n}`;
                 `mul_matrix (kq,k) I n (g:num->A) (ring_neg k mu)`]
    RING_CHARPOLY_MONIC) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG_LT; CARD_NUMSEG_LT; IN_ELIM_THM; RING_NEG;
               MUL_MATRIX_IN_CARRIER; monic] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (fun th -> SUBST_ALL_TAC th THEN ASSUME_TAC th)) THEN
  EXISTS_TAC `\i. (h:A->real)(coeff i (chi:(1->num)->A))` THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`kq:A ring`; `real_ring`; `h:A->real`]
      RING_HOMOMORPHISM_1) THEN
    ASM_REWRITE_TAC[REAL_RING_CLAUSES];
    ALL_TAC] THEN
  X_GEN_TAC `a:A` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(a:A) IN ring_carrier k` ASSUME_TAC THENL
   [UNDISCH_TAC `ring_homomorphism(kq,k) (I:A->A)` THEN
    REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE; I_THM] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_add k mu a = ring_sub k (I a) (ring_neg k mu):A`
  SUBST1_TAC THENL
   [REWRITE_TAC[I_THM] THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN RING_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`I:A->A`; `kq:A ring`; `k:A ring`; `n:num`; `g:num->A`;
                 `a:A`; `ring_neg k mu:A`] ALGEBRA_NORM_SUB_CHARPOLY) THEN
  ASM_SIMP_TAC[RING_NEG] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `(chi:(1->num)->A) IN ring_carrier(poly_ring kq (:1))`
  ASSUME_TAC THENL [EXPAND_TAC "chi" THEN REWRITE_TAC[RING_CHARPOLY];
                    ALL_TAC] THEN
  MP_TAC(ISPECL [`kq:A ring`; `real_ring`; `a:A`; `h:A->real`;
                 `chi:(1->num)->A`] POLY_EVAL_HOMOMORPHIC_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`kq:A ring`; `real_ring`; `h:A->real`;
                 `\v:1. (h:A->real) a`; `chi:(1->num)->A`]
    POLY_EXTEND_EVALUATE) THEN
  ASM_REWRITE_TAC[poly_eval] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[POLY_EXTEND_UNIVARIATE; REAL_FIELD_CLAUSES; IN_UNIV;
               REAL_RING_SUM]);;

let NF_NORM_ADD_POLYFUN = prove
 (`!k:A ring h mu.
        number_field k /\
        ring_homomorphism(subfield_generated k {},real_ring) h /\
        mu IN ring_carrier k
        ==> ?c. c(extension_degree (subfield_generated k {},k) I) =
                &1 /\
                !a. a IN ring_carrier(subfield_generated k {})
                    ==> h(algebra_norm (subfield_generated k {},k) I
                            (ring_add k mu a)) =
                        sum(0..extension_degree
                                 (subfield_generated k {},k) I)
                           (\i. c i * h a pow i)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_TAC `g:num->A` o MATCH_MP NUMBER_FIELD_FREE_BASIS) THEN
  MP_TAC(ISPECL [`subfield_generated (k:A ring) {}`; `k:A ring`;
                 `h:A->real`;
                 `extension_degree (subfield_generated (k:A ring) {},k) I`;
                 `g:num->A`; `mu:A`] ALGEBRA_NORM_ADD_POLYFUN) THEN
  ASM_REWRITE_TAC[RING_HOMOMORPHISM_SUBFIELD_INCLUSION;
                  CONJUNCT2 SUBFIELD_GENERATED] THEN
  ANTS_TAC THENL
   [ASM_MESON_TAC[FIELD_NONTRIVIAL; NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `c:num->real` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `a:A` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `a:A`) THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Norms of multiples of integers and of divisors of integers in O_k.        *)
(* ------------------------------------------------------------------------- *)

let NF_NORM_MUL_INT = prove
 (`!k:A ring e t.
        number_field k /\ t IN ring_carrier(ring_of_integers k)
        ==> ?b. algebra_norm (subfield_generated k {},k) I
                  (ring_mul k (ring_of_int k e) t) =
                ring_of_int k
                 (e pow
                  extension_degree (subfield_generated k {},k) I *
                  b) /\
                (b = &0 ==> t = ring_0 k)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `t:A`] NUMBER_FIELD_NORM_INTEGRAL_Q) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `b:int` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(t:A) IN ring_carrier k` ASSUME_TAC THENL
   [MATCH_MP_TAC(REWRITE_RULE[SUBSET]
      (ISPEC `k:A ring` RING_OF_INTEGERS_SUBSET)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[NUMBER_FIELD_NORM_MUL; RING_OF_INT; NUMBER_FIELD_NORM_RATIONAL;
               RING_OF_INT_IN_SUBFIELD_GENERATED; RING_OF_INT_MUL;
               RING_OF_INT_POW] THEN
  DISCH_THEN SUBST_ALL_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `t:A`] NUMBER_FIELD_NORM_EQ_0) THEN
  ASM_REWRITE_TAC[RING_OF_INT_0]);;

let NF_NORM_DIVIDES_INT = prove
 (`!k:A ring x M.
        number_field k /\ ~(M = &0) /\
        ring_divides (ring_of_integers k) x (ring_of_int k M)
        ==> ?a. algebra_norm (subfield_generated k {},k) I x =
                ring_of_int k a /\
                abs a <=
                abs M pow
                extension_degree (subfield_generated k {},k) I`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC
   `n = extension_degree (subfield_generated (k:A ring) {},k) I` THEN
  REWRITE_TAC[ring_divides; RING_OF_INTEGERS] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `t:A`
    (CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o SYM))) THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier k /\ (t:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN
    MATCH_MP_TAC(REWRITE_RULE[SUBSET]
      (ISPEC `k:A ring` RING_OF_INTEGERS_SUBSET)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `x:A`] NUMBER_FIELD_NORM_INTEGRAL_Q) THEN
  MP_TAC(ISPECL [`k:A ring`; `t:A`] NUMBER_FIELD_NORM_INTEGRAL_Q) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `d:int`) THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `a:int` THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(M:int) pow n = a * d` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `x:A`; `t:A`] NUMBER_FIELD_NORM_MUL) THEN
    MP_TAC(ISPECL [`k:A ring`; `ring_of_int k M:A`]
      NUMBER_FIELD_NORM_RATIONAL) THEN
    ASM_REWRITE_TAC[RING_OF_INT_IN_SUBFIELD_GENERATED] THEN
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[GSYM RING_OF_INT_MUL; GSYM RING_OF_INT_POW] THEN
    SUBGOAL_THEN `ring_char(k:A ring) = 0` ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [number_field]) THEN
      SIMP_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[RING_OF_INT_EQ; INT_CONG_MOD_0];
    ALL_TAC] THEN
  MP_TAC(SPECL [`a:int`; `(M:int) pow n`] INT_DIVIDES_LE) THEN
  ASM_REWRITE_TAC[INT_ABS_POW; INT_POW_EQ_0] THEN
  DISCH_THEN MATCH_MP_TAC THEN REWRITE_TAC[int_divides] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The main theorem.                                                         *)
(* ------------------------------------------------------------------------- *)

let NF_NORM_SMALL_INTEGER = prove
 (`!k:A ring.
        number_field k
        ==> ?C. !mu M e w.
                  mu IN ring_carrier(ring_of_integers k) /\ ~(M = &0) /\
                  (!j. 1 <= j /\
                       j <= extension_degree
                              (subfield_generated k {},k) I
                       ==> ring_divides (ring_of_integers k)
                            (ring_add k mu (ring_of_num k j))
                            (ring_of_int k M)) /\
                  ring_divides (ring_of_integers k) (ring_of_int k e)
                    (ring_sub k mu (ring_of_int k w)) /\
                  C * abs(real_of_int M) pow
                      (extension_degree (subfield_generated k {},k)
                                        I) <
                  abs(real_of_int e)
                  ==> ?m. mu = ring_of_int k m`,
  GEN_TAC THEN DISCH_TAC THEN
  ABBREV_TAC
   `n = extension_degree (subfield_generated (k:A ring) {},k) I` THEN
  EXISTS_TAC `&4 * &n` THEN
  MAP_EVERY X_GEN_TAC [`mu:A`; `M:int`; `e:int`; `w:int`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `1 <= n` ASSUME_TAC THENL
   [MP_TAC(ISPEC `k:A ring` NUMBER_FIELD_DEGREE_POS) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `ring_char(k:A ring) = 0` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [number_field]) THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(mu:A) IN ring_carrier k` ASSUME_TAC THENL
   [MATCH_MP_TAC(REWRITE_RULE[SUBSET]
      (ISPEC `k:A ring` RING_OF_INTEGERS_SUBSET)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `real_ring`]
    PRIME_SUBFIELD_HOMOMORPHISM_EXISTS) THEN
  ASM_REWRITE_TAC[FIELD_REAL_RING; REAL_RING_CHAR] THEN
  DISCH_THEN(X_CHOOSE_TAC `h:A->real`) THEN
  SUBGOAL_THEN `!m. (h:A->real)(ring_of_int k m) = real_of_int m`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `{}:A->bool`]
      RING_OF_INT_SUBFIELD_GENERATED) THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    FIRST_ASSUM(fun th ->
      REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_INT th]) THEN
    REWRITE_TAC[REAL_RING_OF_INT];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `h:A->real`; `mu:A`] NF_NORM_ADD_POLYFUN) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num->real`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "poly"))) THEN
  MP_TAC(ISPECL [`n:num`; `c:num->real`; `abs(real_of_int M) pow n`]
    REAL_POLYFUN_LAGRANGE_BOUND) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `j:num` THEN STRIP_TAC THEN
    USE_THEN "poly" (MP_TAC o SPEC `ring_of_int k (&j):A`) THEN
    REWRITE_TAC[RING_OF_INT_IN_SUBFIELD_GENERATED] THEN
    ASM_REWRITE_TAC[int_of_num_th; RING_OF_INT_OF_NUM] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`k:A ring`; `ring_add k mu (ring_of_num k j):A`; `M:int`]
      NF_NORM_DIVIDES_INT) THEN
    ASM_SIMP_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:int` STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[GSYM int_abs_th; GSYM int_pow_th; GSYM int_le];
    DISCH_THEN(LABEL_TAC "bound")] THEN
  SUBGOAL_THEN `~(e:int = &0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC
     `(&4 * &n) * abs(real_of_int M) pow n < abs(real_of_int(&0))` THEN
    REWRITE_TAC[int_of_num_th; REAL_ABS_0; REAL_NOT_LT] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN
    SIMP_TAC[REAL_POW_LE; REAL_ABS_POS; REAL_LE_MUL; REAL_POS];
    ALL_TAC] THEN
  MP_TAC(SPECL [`e:int`; `w:int`] INT_BALANCED_RESIDUE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:int` (X_CHOOSE_THEN `r:int`
    (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC))) THEN
  EXISTS_TAC `r:int` THEN
  UNDISCH_TAC
   `ring_divides (ring_of_integers k) (ring_of_int (k:A ring) e)
                 (ring_sub k mu (ring_of_int k (e * q + r)))` THEN
  REWRITE_TAC[ring_divides; RING_OF_INTEGERS] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:A` STRIP_ASSUME_TAC o CONJUNCT2 o CONJUNCT2) THEN
  SUBGOAL_THEN `(t:A) IN ring_carrier k` ASSUME_TAC THENL
   [MATCH_MP_TAC(REWRITE_RULE[SUBSET]
      (ISPEC `k:A ring` RING_OF_INTEGERS_SUBSET)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `xi = ring_add k t (ring_of_int k q):A` THEN
  SUBGOAL_THEN `(xi:A) IN ring_carrier(ring_of_integers k)` ASSUME_TAC THENL
   [EXPAND_TAC "xi" THEN
    MP_TAC(ISPECL [`ring_of_integers k:A ring`; `t:A`; `ring_of_int k q:A`]
      RING_ADD) THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS; RING_OF_INT_IN_RING_OF_INTEGERS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_add k mu (ring_of_int k (--r)) =
    ring_mul (k:A ring) (ring_of_int k e) xi`
  ASSUME_TAC THENL
   [EXPAND_TAC "xi" THEN
    UNDISCH_TAC `ring_sub k mu (ring_of_int k (e * q + r)) =
                 ring_mul k (ring_of_int k e) (t:A)` THEN
    REWRITE_TAC[RING_OF_INT_ADD; RING_OF_INT_MUL; RING_OF_INT_NEG] THEN
    MATCH_MP_TAC(RING_RULE
     `ring_sub (k:A ring) mu (ring_add k (ring_mul k e q) r) =
      ring_mul k e t
      ==> ring_add k mu (ring_neg k r) = ring_mul k e (ring_add k t q)`) THEN
    ASM_REWRITE_TAC[RING_OF_INT];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `e:int`; `xi:A`] NF_NORM_MUL_INT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:int` STRIP_ASSUME_TAC) THEN
  ASM_CASES_TAC `b:int = &0` THENL
   [FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    UNDISCH_TAC
     `ring_add k mu (ring_of_int k (--r)) =
      ring_mul (k:A ring) (ring_of_int k e) xi` THEN
    ASM_REWRITE_TAC[RING_OF_INT_NEG] THEN
    MATCH_MP_TAC(RING_RULE
     `ring_add (k:A ring) mu (ring_neg k r) = ring_mul k e (ring_0 k)
      ==> mu = r`) THEN
    ASM_REWRITE_TAC[RING_OF_INT];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `F ==> p`) THEN
  USE_THEN "poly" (MP_TAC o SPEC `ring_of_int k (--r):A`) THEN
  REWRITE_TAC[RING_OF_INT_IN_SUBFIELD_GENERATED] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  USE_THEN "bound" (MP_TAC o SPEC `real_of_int(--r)`) THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[int_mul_th; int_pow_th; int_neg_th; REAL_ABS_MUL;
              REAL_ABS_POW; REAL_ABS_NEG] THEN
  MP_TAC(SPECL [`n:num`; `abs(real_of_int r)`; `abs(real_of_int e)`;
                `abs(real_of_int M) pow n`] NF_NORM_SMALL_INEQ) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[REAL_ABS_POS; REAL_MUL_ASSOC] THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE_1 THEN ASM_SIMP_TAC[REAL_OF_INT_ABS_GE_1];
      REWRITE_TAC[GSYM int_abs_th; GSYM int_of_num_th; GSYM int_mul_th;
                  GSYM int_le] THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(SPEC `b:int` REAL_OF_INT_ABS_GE_1) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `abs(real_of_int e) pow n <= abs(real_of_int e) pow n * abs(real_of_int b)`
  MP_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_POW_LE; REAL_ABS_POS];
    REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Formulas with polynomial terms over a number field.                       *)
(* ------------------------------------------------------------------------- *)

let ptm_INDUCT,ptm_RECURSION = define_type
 "ptm = Pvar num | Pconst int | Padd ptm ptm | Psub ptm ptm | Pmul ptm ptm";;

let pfm_INDUCT,pfm_RECURSION = define_type
 "pfm = Peq ptm ptm | Pint ptm | Pnz ptm | Pdd ptm ptm
      | Pand pfm pfm | Por pfm pfm";;

let pev = define
 `(pev (k:A ring) (Pvar i) z = z i) /\
  (pev k (Pconst n) z = ring_of_int k n) /\
  (pev k (Padd s t) z = ring_add k (pev k s z) (pev k t z)) /\
  (pev k (Psub s t) z = ring_sub k (pev k s z) (pev k t z)) /\
  (pev k (Pmul s t) z = ring_mul k (pev k s z) (pev k t z))`;;

let psem = define
 `(psem (k:A ring) (Peq s t) z <=> pev k s z = pev k t z) /\
  (psem k (Pint t) z <=> pev k t z IN ring_carrier(ring_of_integers k)) /\
  (psem k (Pnz t) z <=> ~(pev k t z = ring_0 k)) /\
  (psem k (Pdd s t) z <=>
        ~(pev k s z = ring_0 k) /\ ~(pev k t z = ring_0 k) /\
        nf_dendiv k (pev k s z) (pev k t z)) /\
  (psem k (Pand p q) z <=> psem k p z /\ psem k q z) /\
  (psem k (Por p q) z <=> psem k p z \/ psem k q z)`;;

let ptvars = define
 `(ptvars (Pvar i) = {i}) /\
  (ptvars (Pconst n) = {}) /\
  (ptvars (Padd s t) = ptvars s UNION ptvars t) /\
  (ptvars (Psub s t) = ptvars s UNION ptvars t) /\
  (ptvars (Pmul s t) = ptvars s UNION ptvars t)`;;

let pvars = define
 `(pvars (Peq s t) = ptvars s UNION ptvars t) /\
  (pvars (Pint t) = ptvars t) /\
  (pvars (Pnz t) = ptvars t) /\
  (pvars (Pdd s t) = ptvars s UNION ptvars t) /\
  (pvars (Pand p q) = pvars p UNION pvars q) /\
  (pvars (Por p q) = pvars p UNION pvars q)`;;

(* ------------------------------------------------------------------------- *)
(* Field identities for clearing denominators.                               *)
(* ------------------------------------------------------------------------- *)

let PFORM_FIELD_DENDIV = prove
 (`!f a1 b1 a2 b2 c1 c2:A.
        field f /\
        a1 IN ring_carrier f /\ b1 IN ring_carrier f /\
        a2 IN ring_carrier f /\ b2 IN ring_carrier f /\
        c1 IN ring_carrier f /\ c2 IN ring_carrier f /\
        ~(b1 = ring_0 f) /\ ~(b2 = ring_0 f)
        ==> (ring_div f a1 b1 =
             ring_add f (ring_mul f c1 (ring_div f a2 b2)) c2 <=>
             ring_mul f a1 b2 =
             ring_add f (ring_mul f c1 (ring_mul f a2 b1))
                        (ring_mul f c2 (ring_mul f b1 b2)))`,
  FIELD_TAC);;

let PFORM_FIELD_MUL_DIV = prove
 (`!f b u:A.
        field f /\ b IN ring_carrier f /\ u IN ring_carrier f /\
        ~(b = ring_0 f)
        ==> ring_div f (ring_mul f b u) b = u`,
  FIELD_TAC);;

(* ------------------------------------------------------------------------- *)
(* Polynomial equations and projections.                                     *)
(* ------------------------------------------------------------------------- *)

let PFORM_POLYFUN_TAC =
  REPEAT(CONJ_TAC ORELSE
         MATCH_MP_TAC RING_POLYFUN_ADD ORELSE
         MATCH_MP_TAC RING_POLYFUN_SUB ORELSE
         MATCH_MP_TAC RING_POLYFUN_MUL) THEN
  REWRITE_TAC[RING_POLYFUN_VAR; RING_POLYFUN_OF_INT] THEN
  TRY(MATCH_MP_TAC RING_POLYFUN_CONST THEN REWRITE_TAC[RING_1]);;

let PFORM_DIOPHANTINE_EQ = prove
 (`!(r:A ring) (f:(V->A)->A) g.
        ring_polyfun r f /\ ring_polyfun r g
        ==> diophantine r {a | (!v. a v IN ring_carrier r) /\ f a = g a}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `\x:V->A. ring_sub r ((f:(V->A)->A) x) ((g:(V->A)->A) x)`]
   DIOPHANTINE_POLYFUN) THEN
  ASM_SIMP_TAC[RING_POLYFUN_SUB] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `a:V->A` THEN
  ASM_CASES_TAC `!v:V. (a:V->A) v IN ring_carrier r` THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_SUB_EQ_0 THEN
  ASM_MESON_TAC[RING_POLYFUN_IN_CARRIER]);;

let PFORM_EQ_TAC = MATCH_MP_TAC PFORM_DIOPHANTINE_EQ THEN PFORM_POLYFUN_TAC;;

let PFORM_JOIN_IN = prove
 (`!r (a:V->A) (b:W->A) P.
        (!w. b w IN ring_carrier r) /\
        dio_join a b IN {e | (!x. e x IN ring_carrier r) /\ P e} <=>
        (!v. a v IN ring_carrier r) /\ (!w. b w IN ring_carrier r) /\
        P (dio_join a b)`,
  REWRITE_TAC[IN_ELIM_THM; FORALL_SUM_THM; dio_join] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Nonzero elements and nonzero denominators.                                *)
(* ------------------------------------------------------------------------- *)

let PFORM_NONZERO = prove
 (`!k:A ring v:num+num.
        number_field k
        ==> diophantine (ring_of_integers k)
             {ab | (!x. ab x IN ring_carrier(ring_of_integers k)) /\
                   ~(ab v = ring_0 k)}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`ring_of_integers k:A ring`;
    `{e:((num+num)+num)->A |
        (!x. e x IN ring_carrier(ring_of_integers k)) /\
        ring_mul (ring_of_integers k) (e(INL v)) (e(INR 0)) =
        ring_mul (ring_of_integers k)
         (ring_sub (ring_of_integers k)
           (ring_mul (ring_of_integers k)
             (ring_of_int (ring_of_integers k) (&2)) (e(INR 1)))
           (ring_1(ring_of_integers k)))
         (ring_sub (ring_of_integers k)
           (ring_mul (ring_of_integers k)
             (ring_of_int (ring_of_integers k) (&3)) (e(INR 1)))
           (ring_1(ring_of_integers k)))}`]
   DIOPHANTINE_EXISTS) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [PFORM_EQ_TAC; EXISTS_TAC `\n:num. n` THEN MESON_TAC[]];
    MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC] THEN
  REWRITE_TAC[PFORM_JOIN_IN] THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; RING_OF_INTEGERS; dio_join] THEN
  X_GEN_TAC `ab:(num+num)->A` THEN
  ASM_CASES_TAC `!x. (ab:(num+num)->A) x IN ring_carrier(ring_of_integers k)`
  THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `(ab:(num+num)->A) v`] NF_NONZERO_EQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `b:num->A` STRIP_ASSUME_TAC) THEN
    MAP_EVERY EXISTS_TAC [`(b:num->A) 0`; `(b:num->A) 1`] THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`y:A`; `z:A`] THEN STRIP_TAC THEN
    EXISTS_TAC `\n:num. if n = 0 then y else z:A` THEN
    ASM_REWRITE_TAC[ARITH_EQ] THEN GEN_TAC THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[]]);;

let PFORM_DENOMS = prove
 (`!k:A ring N.
        number_field k
        ==> diophantine (ring_of_integers k)
             {ab:(num+num)->A |
                (!x. ab x IN ring_carrier(ring_of_integers k)) /\
                (!i. i <= N ==> ~(ab(INR i) = ring_0 k))}`,
  GEN_TAC THEN REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN DISCH_TAC THEN
  INDUCT_TAC THEN REWRITE_TAC[LE; FORALL_UNWIND_THM2] THEN
  ASM_SIMP_TAC[PFORM_NONZERO] THEN
  SUBGOAL_THEN
   `{ab:(num+num)->A |
       (!x. ab x IN ring_carrier(ring_of_integers k)) /\
       (!i. i = SUC N \/ i <= N ==> ~(ab(INR i) = ring_0 k))} =
    {ab | (!x. ab x IN ring_carrier(ring_of_integers k)) /\
          (!i. i <= N ==> ~(ab(INR i) = ring_0 k))} INTER
    {ab | (!x. ab x IN ring_carrier(ring_of_integers k)) /\
          ~(ab(INR(SUC N)) = ring_0 k)}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM] THEN MESON_TAC[];
    MATCH_MP_TAC DIOPHANTINE_INTER THEN ASM_SIMP_TAC[PFORM_NONZERO]]);;

(* ------------------------------------------------------------------------- *)
(* Formulas define diophantine sets over O_k.                                *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Field identities for fractions.                                           *)
(* ------------------------------------------------------------------------- *)

let PFORM_FIELD_ADD = prove
 (`!f a1 b1 a2 b2:A.
        field f /\
        a1 IN ring_carrier f /\ b1 IN ring_carrier f /\
        a2 IN ring_carrier f /\ b2 IN ring_carrier f /\
        ~(b1 = ring_0 f) /\ ~(b2 = ring_0 f)
        ==> ring_add f (ring_div f a1 b1) (ring_div f a2 b2) =
            ring_div f (ring_add f (ring_mul f a1 b2) (ring_mul f a2 b1))
                       (ring_mul f b1 b2)`,
  FIELD_TAC);;

let PFORM_FIELD_SUB = prove
 (`!f a1 b1 a2 b2:A.
        field f /\
        a1 IN ring_carrier f /\ b1 IN ring_carrier f /\
        a2 IN ring_carrier f /\ b2 IN ring_carrier f /\
        ~(b1 = ring_0 f) /\ ~(b2 = ring_0 f)
        ==> ring_sub f (ring_div f a1 b1) (ring_div f a2 b2) =
            ring_div f (ring_sub f (ring_mul f a1 b2) (ring_mul f a2 b1))
                       (ring_mul f b1 b2)`,
  FIELD_TAC);;

let PFORM_FIELD_MUL = prove
 (`!f a1 b1 a2 b2:A.
        field f /\
        a1 IN ring_carrier f /\ b1 IN ring_carrier f /\
        a2 IN ring_carrier f /\ b2 IN ring_carrier f /\
        ~(b1 = ring_0 f) /\ ~(b2 = ring_0 f)
        ==> ring_mul f (ring_div f a1 b1) (ring_div f a2 b2) =
            ring_div f (ring_mul f a1 a2) (ring_mul f b1 b2)`,
  FIELD_TAC);;

(* ------------------------------------------------------------------------- *)
(* Terms as fractions of polynomial functions over O_k.                      *)
(* ------------------------------------------------------------------------- *)

let PFORM_POLYFUN_IN_K = prove
 (`!k (f:(V->A)->A) x.
        ring_polyfun (ring_of_integers k) f /\
        (!v. x v IN ring_carrier(ring_of_integers k))
        ==> f x IN ring_carrier k`,
  MESON_TAC[RING_POLYFUN_IN_CARRIER; RING_OF_INTEGERS_ELEMENT]);;

let PFORM_TERM_FRACTION = prove
 (`!k:A ring t.
        number_field k
        ==> ?N D. ring_polyfun (ring_of_integers k)
                   (N:((num+num)->A)->A) /\
                  ring_polyfun (ring_of_integers k) D /\
                  !ab. (!x. ab x IN ring_carrier(ring_of_integers k)) /\
                       (!i. i IN ptvars t ==> ~(ab(INR i) = ring_0 k))
                       ==> ~(D ab = ring_0 k) /\
                           pev k t (\i. ring_div k (ab(INL i)) (ab(INR i))) =
                           ring_div k (N ab) (D ab)`,
  GEN_TAC THEN REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  MATCH_MP_TAC ptm_INDUCT THEN
  REWRITE_TAC[ptvars; pev; FORALL_IN_UNION; IN_SING; NOT_IN_EMPTY;
              FORALL_UNWIND_THM2] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `i:num` THEN
    MAP_EVERY EXISTS_TAC
     [`\ab:(num+num)->A. ab(INL i)`; `\ab:(num+num)->A. ab(INR i)`] THEN
    REWRITE_TAC[RING_POLYFUN_VAR] THEN MESON_TAC[];
    X_GEN_TAC `n:int` THEN
    MAP_EVERY EXISTS_TAC
     [`\ab:(num+num)->A. ring_of_int (ring_of_integers k) n:A`;
      `\ab:(num+num)->A. ring_1 (ring_of_integers k):A`] THEN
    SIMP_TAC[RING_POLYFUN_OF_INT; RING_POLYFUN_CONST; RING_1] THEN
    ASM_SIMP_TAC[RING_OF_INTEGERS; RING_DIV_1; RING_OF_INT;
                 FIELD_NONTRIVIAL];
    ALL_TAC; ALL_TAC; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`s:ptm`; `t:ptm`] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `N1:((num+num)->A)->A` (X_CHOOSE_THEN
     `D1:((num+num)->A)->A` (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "s")))))
   (X_CHOOSE_THEN `N2:((num+num)->A)->A` (X_CHOOSE_THEN
     `D2:((num+num)->A)->A` (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "t")))))) THENL
   [MAP_EVERY EXISTS_TAC
     [`\ab. ring_add (ring_of_integers k)
             (ring_mul (ring_of_integers k)
               ((N1:((num+num)->A)->A) ab) ((D2:((num+num)->A)->A) ab))
             (ring_mul (ring_of_integers k)
               ((N2:((num+num)->A)->A) ab) ((D1:((num+num)->A)->A) ab))`;
      `\ab. ring_mul (ring_of_integers k)
             ((D1:((num+num)->A)->A) ab) ((D2:((num+num)->A)->A) ab)`];
    MAP_EVERY EXISTS_TAC
     [`\ab. ring_sub (ring_of_integers k)
             (ring_mul (ring_of_integers k)
               ((N1:((num+num)->A)->A) ab) ((D2:((num+num)->A)->A) ab))
             (ring_mul (ring_of_integers k)
               ((N2:((num+num)->A)->A) ab) ((D1:((num+num)->A)->A) ab))`;
      `\ab. ring_mul (ring_of_integers k)
             ((D1:((num+num)->A)->A) ab) ((D2:((num+num)->A)->A) ab)`];
    MAP_EVERY EXISTS_TAC
     [`\ab. ring_mul (ring_of_integers k)
             ((N1:((num+num)->A)->A) ab) ((N2:((num+num)->A)->A) ab)`;
      `\ab. ring_mul (ring_of_integers k)
             ((D1:((num+num)->A)->A) ab) ((D2:((num+num)->A)->A) ab)`]] THEN
  (CONJ_TAC THENL
    [REPEAT(MATCH_MP_TAC RING_POLYFUN_ADD ORELSE
            MATCH_MP_TAC RING_POLYFUN_SUB ORELSE
            MATCH_MP_TAC RING_POLYFUN_MUL ORELSE CONJ_TAC) THEN
     ASM_REWRITE_TAC[ETA_AX];
     ALL_TAC] THEN
   CONJ_TAC THENL
    [MATCH_MP_TAC RING_POLYFUN_MUL THEN ASM_REWRITE_TAC[ETA_AX];
     ALL_TAC] THEN
   X_GEN_TAC `ab:(num+num)->A` THEN STRIP_TAC THEN
   REMOVE_THEN "s" (MP_TAC o SPEC `ab:(num+num)->A`) THEN
   REMOVE_THEN "t" (MP_TAC o SPEC `ab:(num+num)->A`) THEN
   ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN
   DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
   DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
   SUBGOAL_THEN
    `(N1:((num+num)->A)->A) ab IN ring_carrier k /\
     (D1:((num+num)->A)->A) ab IN ring_carrier k /\
     (N2:((num+num)->A)->A) ab IN ring_carrier k /\
     (D2:((num+num)->A)->A) ab IN ring_carrier k`
   STRIP_ASSUME_TAC THENL
    [REPEAT CONJ_TAC THEN MATCH_MP_TAC PFORM_POLYFUN_IN_K THEN
     ASM_REWRITE_TAC[];
     ASM_SIMP_TAC[FIELD_MUL_EQ_0; PFORM_FIELD_ADD; PFORM_FIELD_SUB;
                  PFORM_FIELD_MUL]]));;

(* ------------------------------------------------------------------------- *)
(* Diophantine sets from polynomial functions.                               *)
(* ------------------------------------------------------------------------- *)

let PFORM_POLYFUN_INL = prove
 (`!(r:A ring) (f:(V->A)->A).
        ring_polyfun r f ==> ring_polyfun r (\e:(V+W)->A. f (\w. e(INL w)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `f:(V->A)->A`;
                 `\(e:(V+W)->A) (w:V). e(INL w)`] RING_POLYFUN_COMPOSE) THEN
  ASM_REWRITE_TAC[RING_POLYFUN_VAR]);;

let PFORM_DIO_NONZERO = prove
 (`!k:A ring (f:((num+num)->A)->A).
        number_field k /\ ring_polyfun (ring_of_integers k) f
        ==> diophantine (ring_of_integers k)
             {ab | (!x. ab x IN ring_carrier(ring_of_integers k)) /\
                   ~(f ab = ring_0 k)}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`ring_of_integers k:A ring`;
    `{ab:(num+num)->A | (!x. ab x IN ring_carrier(ring_of_integers k)) /\
                        ~(ab(INL 0) = ring_0 k)}`;
    `\(ab:(num+num)->A) (w:num+num). (f:((num+num)->A)->A) ab`]
   DIOPHANTINE_PREIMAGE) THEN
  ASM_SIMP_TAC[PFORM_NONZERO; ETA_AX] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
  X_GEN_TAC `ab:(num+num)->A` THEN
  ASM_CASES_TAC
   `!x. (ab:(num+num)->A) x IN ring_carrier(ring_of_integers k)` THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `p ==> (p /\ q <=> q)`) THEN
  MATCH_MP_TAC RING_POLYFUN_IN_CARRIER THEN ASM_REWRITE_TAC[]);;

let PFORM_DIO_MULTIPLE = prove
 (`!k:A ring (f:((num+num)->A)->A) g.
        ring_polyfun (ring_of_integers k) f /\
        ring_polyfun (ring_of_integers k) g
        ==> diophantine (ring_of_integers k)
             {ab | (!x. ab x IN ring_carrier(ring_of_integers k)) /\
                   ?c. c IN ring_carrier(ring_of_integers k) /\
                       f ab = ring_mul (ring_of_integers k) c (g ab)}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`ring_of_integers k:A ring`;
    `{e:((num+num)+num)->A |
        (!x. e x IN ring_carrier(ring_of_integers k)) /\
        (f:((num+num)->A)->A) (\w. e(INL w)) =
        ring_mul (ring_of_integers k) (e(INR 0))
         ((g:((num+num)->A)->A) (\w. e(INL w)))}`]
   DIOPHANTINE_EXISTS) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC PFORM_DIOPHANTINE_EQ THEN
      REPEAT(MATCH_MP_TAC RING_POLYFUN_MUL ORELSE CONJ_TAC) THEN
      REWRITE_TAC[RING_POLYFUN_VAR] THEN
      MATCH_MP_TAC PFORM_POLYFUN_INL THEN ASM_REWRITE_TAC[];
      EXISTS_TAC `\n:num. n` THEN MESON_TAC[]];
    MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC] THEN
  REWRITE_TAC[PFORM_JOIN_IN] THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; dio_join; ETA_AX] THEN
  X_GEN_TAC `ab:(num+num)->A` THEN
  ASM_CASES_TAC
   `!x. (ab:(num+num)->A) x IN ring_carrier(ring_of_integers k)` THEN
  ASM_REWRITE_TAC[] THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `c:num->A` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `(c:num->A) 0` THEN ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `\n:num. c:A` THEN ASM_REWRITE_TAC[]]);;

let PFORM_DIO_DENDIV = prove
 (`!k:A ring (f:((num+num)->A)->A) g h.
        ring_polyfun (ring_of_integers k) f /\
        ring_polyfun (ring_of_integers k) g /\
        ring_polyfun (ring_of_integers k) h
        ==> diophantine (ring_of_integers k)
             {ab | (!x. ab x IN ring_carrier(ring_of_integers k)) /\
                   ?c1 c2. c1 IN ring_carrier(ring_of_integers k) /\
                           c2 IN ring_carrier(ring_of_integers k) /\
                           f ab =
                           ring_add (ring_of_integers k)
                            (ring_mul (ring_of_integers k) c1 (g ab))
                            (ring_mul (ring_of_integers k) c2 (h ab))}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`ring_of_integers k:A ring`;
    `{e:((num+num)+num)->A |
        (!x. e x IN ring_carrier(ring_of_integers k)) /\
        (f:((num+num)->A)->A) (\w. e(INL w)) =
        ring_add (ring_of_integers k)
         (ring_mul (ring_of_integers k) (e(INR 0))
           ((g:((num+num)->A)->A) (\w. e(INL w))))
         (ring_mul (ring_of_integers k) (e(INR 1))
           ((h:((num+num)->A)->A) (\w. e(INL w))))}`]
   DIOPHANTINE_EXISTS) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC PFORM_DIOPHANTINE_EQ THEN
      REPEAT(MATCH_MP_TAC RING_POLYFUN_ADD ORELSE
             MATCH_MP_TAC RING_POLYFUN_MUL ORELSE CONJ_TAC) THEN
      REWRITE_TAC[RING_POLYFUN_VAR] THEN
      MATCH_MP_TAC PFORM_POLYFUN_INL THEN ASM_REWRITE_TAC[];
      EXISTS_TAC `\n:num. n` THEN MESON_TAC[]];
    MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC] THEN
  REWRITE_TAC[PFORM_JOIN_IN] THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; dio_join; ETA_AX] THEN
  X_GEN_TAC `ab:(num+num)->A` THEN
  ASM_CASES_TAC
   `!x. (ab:(num+num)->A) x IN ring_carrier(ring_of_integers k)` THEN
  ASM_REWRITE_TAC[] THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `c:num->A` STRIP_ASSUME_TAC) THEN
    MAP_EVERY EXISTS_TAC [`(c:num->A) 0`; `(c:num->A) 1`] THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`c1:A`; `c2:A`] THEN STRIP_TAC THEN
    EXISTS_TAC `\n:num. if n = 0 then c1 else c2:A` THEN
    ASM_REWRITE_TAC[ARITH_EQ] THEN GEN_TAC THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The atomic formulas.                                                      *)
(* ------------------------------------------------------------------------- *)

let PFORM_PEQ = prove
 (`!k:A ring s t.
        number_field k
        ==> ?S. diophantine (ring_of_integers k) S /\
                !ab. (!x. ab x IN ring_carrier(ring_of_integers k)) /\
                     (!i. i IN pvars(Peq s t) ==> ~(ab(INR i) = ring_0 k))
                     ==> (ab IN S <=>
                          psem k (Peq s t)
                           (\i. ring_div k (ab(INL i)) (ab(INR i))))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `s:ptm`] PFORM_TERM_FRACTION) THEN
  MP_TAC(ISPECL [`k:A ring`; `t:ptm`] PFORM_TERM_FRACTION) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`N2:((num+num)->A)->A`; `D2:((num+num)->A)->A`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "t"))) THEN
  MAP_EVERY X_GEN_TAC [`N1:((num+num)->A)->A`; `D1:((num+num)->A)->A`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "s"))) THEN
  EXISTS_TAC
   `{ab:(num+num)->A |
       (!v. ab v IN ring_carrier(ring_of_integers k)) /\
       ring_mul (ring_of_integers k)
        ((N1:((num+num)->A)->A) ab) ((D2:((num+num)->A)->A) ab) =
       ring_mul (ring_of_integers k)
        ((N2:((num+num)->A)->A) ab) ((D1:((num+num)->A)->A) ab)}` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC PFORM_DIOPHANTINE_EQ THEN CONJ_TAC THEN
    MATCH_MP_TAC RING_POLYFUN_MUL THEN ASM_REWRITE_TAC[ETA_AX];
    ALL_TAC] THEN
  X_GEN_TAC `ab:(num+num)->A` THEN
  REWRITE_TAC[pvars; FORALL_IN_UNION] THEN STRIP_TAC THEN
  REMOVE_THEN "s" (MP_TAC o SPEC `ab:(num+num)->A`) THEN
  REMOVE_THEN "t" (MP_TAC o SPEC `ab:(num+num)->A`) THEN
  ASM_REWRITE_TAC[psem; IN_ELIM_THM; RING_OF_INTEGERS] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC FIELD_DIV_EQ_DIV THEN
  ASM_SIMP_TAC[PFORM_POLYFUN_IN_K]);;

let PFORM_PNZ = prove
 (`!k:A ring t.
        number_field k
        ==> ?S. diophantine (ring_of_integers k) S /\
                !ab. (!x. ab x IN ring_carrier(ring_of_integers k)) /\
                     (!i. i IN pvars(Pnz t) ==> ~(ab(INR i) = ring_0 k))
                     ==> (ab IN S <=>
                          psem k (Pnz t)
                           (\i. ring_div k (ab(INL i)) (ab(INR i))))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `t:ptm`] PFORM_TERM_FRACTION) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`N1:((num+num)->A)->A`; `D1:((num+num)->A)->A`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "t"))) THEN
  EXISTS_TAC
   `{ab:(num+num)->A | (!x. ab x IN ring_carrier(ring_of_integers k)) /\
                       ~((N1:((num+num)->A)->A) ab = ring_0 k)}` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC PFORM_DIO_NONZERO THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `ab:(num+num)->A` THEN REWRITE_TAC[pvars] THEN STRIP_TAC THEN
  REMOVE_THEN "t" (MP_TAC o SPEC `ab:(num+num)->A`) THEN
  ASM_REWRITE_TAC[psem; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
  ASM_SIMP_TAC[FIELD_DIV_EQ_0; PFORM_POLYFUN_IN_K]);;

let PFORM_PINT = prove
 (`!k:A ring t.
        number_field k
        ==> ?S. diophantine (ring_of_integers k) S /\
                !ab. (!x. ab x IN ring_carrier(ring_of_integers k)) /\
                     (!i. i IN pvars(Pint t) ==> ~(ab(INR i) = ring_0 k))
                     ==> (ab IN S <=>
                          psem k (Pint t)
                           (\i. ring_div k (ab(INL i)) (ab(INR i))))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `t:ptm`] PFORM_TERM_FRACTION) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`N1:((num+num)->A)->A`; `D1:((num+num)->A)->A`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "t"))) THEN
  EXISTS_TAC
   `{ab:(num+num)->A |
       (!x. ab x IN ring_carrier(ring_of_integers k)) /\
       ?c. c IN ring_carrier(ring_of_integers k) /\
           (N1:((num+num)->A)->A) ab =
           ring_mul (ring_of_integers k) c ((D1:((num+num)->A)->A) ab)}` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC PFORM_DIO_MULTIPLE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `ab:(num+num)->A` THEN REWRITE_TAC[pvars] THEN STRIP_TAC THEN
  REMOVE_THEN "t" (MP_TAC o SPEC `ab:(num+num)->A`) THEN
  ASM_REWRITE_TAC[psem; IN_ELIM_THM; RING_OF_INTEGERS] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
  SUBGOAL_THEN
   `(N1:((num+num)->A)->A) ab IN ring_carrier k /\
    (D1:((num+num)->A)->A) ab IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC PFORM_POLYFUN_IN_K THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `ring_div k ((N1:((num+num)->A)->A) ab) ((D1:((num+num)->A)->A) ab) =
      c`
     (fun th -> ASM_REWRITE_TAC[th]) THEN
    ASM_SIMP_TAC[FIELD_DIV_EQ_RMUL; RING_OF_INTEGERS_ELEMENT];
    DISCH_TAC THEN
    EXISTS_TAC
     `ring_div k ((N1:((num+num)->A)->A) ab) ((D1:((num+num)->A)->A) ab)`
    THEN ASM_SIMP_TAC[GSYM FIELD_DIV_EQ_RMUL; RING_DIV]]);;

let PFORM_PDD = prove
 (`!k:A ring s t.
        number_field k
        ==> ?S. diophantine (ring_of_integers k) S /\
                !ab. (!x. ab x IN ring_carrier(ring_of_integers k)) /\
                     (!i. i IN pvars(Pdd s t) ==> ~(ab(INR i) = ring_0 k))
                     ==> (ab IN S <=>
                          psem k (Pdd s t)
                           (\i. ring_div k (ab(INL i)) (ab(INR i))))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `s:ptm`] PFORM_TERM_FRACTION) THEN
  MP_TAC(ISPECL [`k:A ring`; `t:ptm`] PFORM_TERM_FRACTION) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`N2:((num+num)->A)->A`; `D2:((num+num)->A)->A`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "t"))) THEN
  MAP_EVERY X_GEN_TAC [`N1:((num+num)->A)->A`; `D1:((num+num)->A)->A`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "s"))) THEN
  EXISTS_TAC
   `{ab:(num+num)->A | (!x. ab x IN ring_carrier(ring_of_integers k)) /\
                       ~((N1:((num+num)->A)->A) ab = ring_0 k)} INTER
    {ab:(num+num)->A | (!x. ab x IN ring_carrier(ring_of_integers k)) /\
                       ~((N2:((num+num)->A)->A) ab = ring_0 k)} INTER
    {ab:(num+num)->A |
       (!x. ab x IN ring_carrier(ring_of_integers k)) /\
       ?c1 c2. c1 IN ring_carrier(ring_of_integers k) /\
               c2 IN ring_carrier(ring_of_integers k) /\
               ring_mul (ring_of_integers k)
                ((N1:((num+num)->A)->A) ab) ((D2:((num+num)->A)->A) ab) =
               ring_add (ring_of_integers k)
                (ring_mul (ring_of_integers k) c1
                  (ring_mul (ring_of_integers k)
                    ((N2:((num+num)->A)->A) ab)
                    ((D1:((num+num)->A)->A) ab)))
                (ring_mul (ring_of_integers k) c2
                  (ring_mul (ring_of_integers k)
                    ((D1:((num+num)->A)->A) ab)
                    ((D2:((num+num)->A)->A) ab)))}` THEN
  CONJ_TAC THENL
   [REPEAT(MATCH_MP_TAC DIOPHANTINE_INTER THEN CONJ_TAC) THENL
     [MATCH_MP_TAC PFORM_DIO_NONZERO THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC PFORM_DIO_NONZERO THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC PFORM_DIO_DENDIV THEN REPEAT CONJ_TAC THEN
      MATCH_MP_TAC RING_POLYFUN_MUL THEN ASM_REWRITE_TAC[ETA_AX]];
    ALL_TAC] THEN
  X_GEN_TAC `ab:(num+num)->A` THEN
  REWRITE_TAC[pvars; FORALL_IN_UNION] THEN STRIP_TAC THEN
  REMOVE_THEN "s" (MP_TAC o SPEC `ab:(num+num)->A`) THEN
  REMOVE_THEN "t" (MP_TAC o SPEC `ab:(num+num)->A`) THEN
  ASM_REWRITE_TAC[psem; IN_ELIM_THM; IN_INTER; RING_OF_INTEGERS] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
  SUBGOAL_THEN
   `(N1:((num+num)->A)->A) ab IN ring_carrier k /\
    (D1:((num+num)->A)->A) ab IN ring_carrier k /\
    (N2:((num+num)->A)->A) ab IN ring_carrier k /\
    (D2:((num+num)->A)->A) ab IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC PFORM_POLYFUN_IN_K THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[FIELD_DIV_EQ_0] THEN
  ASM_CASES_TAC `(N1:((num+num)->A)->A) ab = ring_0 k` THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `(N2:((num+num)->A)->A) ab = ring_0 k` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `ring_div k ((N1:((num+num)->A)->A) ab) ((D1:((num+num)->A)->A) ab)`;
    `ring_div k ((N2:((num+num)->A)->A) ab) ((D2:((num+num)->A)->A) ab)`]
   NF_DENDIV_ALT) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_DIV; FIELD_DIV_EQ_0]; DISCH_THEN SUBST1_TAC] THEN
  EQ_TAC THEN REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`c1:A`; `c2:A`] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`c1:A`; `c2:A`] THEN ASM_REWRITE_TAC[] THEN
  POP_ASSUM MP_TAC THEN
  ASM_SIMP_TAC[PFORM_FIELD_DENDIV; RING_OF_INTEGERS_ELEMENT]);;

(* ------------------------------------------------------------------------- *)
(* All formulas, and finiteness of the variable sets.                        *)
(* ------------------------------------------------------------------------- *)

let PFORM_FORMULA = prove
 (`!k:A ring p.
        number_field k
        ==> ?S. diophantine (ring_of_integers k) S /\
                !ab. (!x. ab x IN ring_carrier(ring_of_integers k)) /\
                     (!i. i IN pvars p ==> ~(ab(INR i) = ring_0 k))
                     ==> (ab IN S <=>
                          psem k p (\i. ring_div k (ab(INL i)) (ab(INR i))))`,
  GEN_TAC THEN REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN DISCH_TAC THEN
  MATCH_MP_TAC pfm_INDUCT THEN REPEAT CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_MP_TAC PFORM_PEQ THEN ASM_REWRITE_TAC[];
    REPEAT GEN_TAC THEN MATCH_MP_TAC PFORM_PINT THEN ASM_REWRITE_TAC[];
    REPEAT GEN_TAC THEN MATCH_MP_TAC PFORM_PNZ THEN ASM_REWRITE_TAC[];
    REPEAT GEN_TAC THEN MATCH_MP_TAC PFORM_PDD THEN ASM_REWRITE_TAC[];
    ALL_TAC; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`p:pfm`; `q:pfm`] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `S1:((num+num)->A)->bool`
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "p")))
   (X_CHOOSE_THEN `S2:((num+num)->A)->bool`
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "q")))) THENL
   [EXISTS_TAC `S1 INTER S2:((num+num)->A)->bool` THEN
    ASM_SIMP_TAC[DIOPHANTINE_INTER];
    EXISTS_TAC `S1 UNION S2:((num+num)->A)->bool` THEN
    ASM_SIMP_TAC[DIOPHANTINE_UNION; INTEGRAL_DOMAIN_RING_OF_INTEGERS;
                 NUMBER_FIELD_IMP_FIELD]] THEN
  X_GEN_TAC `ab:(num+num)->A` THEN
  REWRITE_TAC[pvars; FORALL_IN_UNION] THEN STRIP_TAC THEN
  REMOVE_THEN "p" (MP_TAC o SPEC `ab:(num+num)->A`) THEN
  REMOVE_THEN "q" (MP_TAC o SPEC `ab:(num+num)->A`) THEN
  ASM_REWRITE_TAC[psem; IN_INTER; IN_UNION] THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]);;

let PFORM_FINITE_PTVARS = prove
 (`!t. FINITE(ptvars t)`,
  MATCH_MP_TAC ptm_INDUCT THEN
  SIMP_TAC[ptvars; FINITE_UNION; FINITE_SING; FINITE_EMPTY]);;

let PFORM_FINITE_PVARS = prove
 (`!p. FINITE(pvars p)`,
  MATCH_MP_TAC pfm_INDUCT THEN
  SIMP_TAC[pvars; FINITE_UNION; PFORM_FINITE_PTVARS]);;

(* ------------------------------------------------------------------------- *)
(* The main result.                                                          *)
(* ------------------------------------------------------------------------- *)

let PSEM_DIOPHANTINE = prove
 (`!k:A ring p.
        number_field k
        ==> diophantine (ring_of_integers k)
             {a:1->A | a one IN ring_carrier(ring_of_integers k) /\
                       ?z. (!i. z i IN ring_carrier k) /\ z 0 = a one /\
                           psem k p z}`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPEC `p:pfm` PFORM_FINITE_PVARS) THEN
  REWRITE_TAC[num_FINITE] THEN DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN
  SUBGOAL_THEN
   `diophantine (ring_of_integers k)
     {ab:(num+num)->A |
        (!x. ab x IN ring_carrier(ring_of_integers k)) /\
        (!i. i <= N ==> ~(ab(INR i) = ring_0 k)) /\
        psem k p (\i. ring_div k (ab(INL i)) (ab(INR i)))}`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `p:pfm`] PFORM_FORMULA) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `s:((num+num)->A)->bool`
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "s"))) THEN
    SUBGOAL_THEN
     `{ab:(num+num)->A |
        (!x. ab x IN ring_carrier(ring_of_integers k)) /\
        (!i. i <= N ==> ~(ab(INR i) = ring_0 k)) /\
        psem k p (\i. ring_div k (ab(INL i)) (ab(INR i)))} =
      {ab:(num+num)->A |
        (!x. ab x IN ring_carrier(ring_of_integers k)) /\
        (!i. i <= N ==> ~(ab(INR i) = ring_0 k))} INTER s`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM] THEN
      X_GEN_TAC `ab:(num+num)->A` THEN
      ASM_CASES_TAC
       `!x. (ab:(num+num)->A) x IN ring_carrier(ring_of_integers k)` THEN
      ASM_REWRITE_TAC[] THEN
      ASM_CASES_TAC `!i. i <= N ==> ~((ab:(num+num)->A)(INR i) = ring_0 k)`
      THEN ASM_REWRITE_TAC[] THEN
      CONV_TAC SYM_CONV THEN USE_THEN "s" MATCH_MP_TAC THEN
      ASM_MESON_TAC[];
      MATCH_MP_TAC DIOPHANTINE_INTER THEN ASM_SIMP_TAC[PFORM_DENOMS]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`ring_of_integers k:A ring`;
    `{c:(1+(num+num))->A |
        (!v. c v IN ring_carrier(ring_of_integers k)) /\
        (\w. if w = INL 0 then c(INL one)
             else if w = INR 0 then ring_1(ring_of_integers k)
             else c(INR w)) IN
        {ab:(num+num)->A |
           (!x. ab x IN ring_carrier(ring_of_integers k)) /\
           (!i. i <= N ==> ~(ab(INR i) = ring_0 k)) /\
           psem k p (\i. ring_div k (ab(INL i)) (ab(INR i)))}}`]
   DIOPHANTINE_EXISTS) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC DIOPHANTINE_PREIMAGE THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `w:num+num` THEN
      ASM_CASES_TAC `w:num+num = INL 0` THEN
      ASM_REWRITE_TAC[RING_POLYFUN_VAR] THEN
      ASM_CASES_TAC `w:num+num = INR 0` THEN
      ASM_REWRITE_TAC[RING_POLYFUN_VAR] THEN
      MATCH_MP_TAC RING_POLYFUN_CONST THEN REWRITE_TAC[RING_1];
      EXISTS_TAC `dio_join (NUMSUM F) (NUMSUM T)` THEN
      REWRITE_TAC[FORALL_SUM_THM; dio_join; NUMSUM_INJ; sum_INJECTIVE;
                  sum_DISTINCT; GSYM sum_DISTINCT]];
    MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC] THEN
  REWRITE_TAC[PFORM_JOIN_IN] THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; FORALL_ONE_THM; dio_join;
              RING_OF_INTEGERS] THEN
  X_GEN_TAC `a:1->A` THEN
  ASM_CASES_TAC `(a:1->A) one IN ring_carrier(ring_of_integers k)` THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(a:1->A) one IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_OF_INTEGERS_ELEMENT]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_1(k:A ring) IN ring_carrier(ring_of_integers k)`
  ASSUME_TAC THENL
   [MESON_TAC[RING_1; RING_OF_INTEGERS]; ALL_TAC] THEN
  REWRITE_TAC[sum_INJECTIVE; sum_DISTINCT; GSYM sum_DISTINCT] THEN
  EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `b:(num+num)->A` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC
     `\i. ring_div k
           (if i = 0 then (a:1->A) one else (b:(num+num)->A)(INL i))
           (if i = 0 then ring_1 k else b(INR i))` THEN
    ASM_SIMP_TAC[RING_DIV_1] THEN X_GEN_TAC `j:num` THEN
    MATCH_MP_TAC RING_DIV THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[RING_1; RING_OF_INTEGERS_ELEMENT];
    DISCH_THEN(X_CHOOSE_THEN `z:num->A` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `?d:num->A. !j. d j IN ring_carrier(ring_of_integers k) /\
                     ~(d j = ring_0 k) /\
                     ring_mul k (d j) (z j) IN
                     ring_carrier(ring_of_integers k)`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[GSYM SKOLEM_THM] THEN
      ASM_SMT_TAC[RING_OF_INTEGERS_DENOMINATOR];
      ALL_TAC] THEN
    EXISTS_TAC
     `dio_join (\j. ring_mul k ((d:num->A) j) ((z:num->A) j)) d` THEN
    SUBGOAL_THEN
     `!x. dio_join (\j. ring_mul k ((d:num->A) j) ((z:num->A) j)) d x IN
          ring_carrier(ring_of_integers k)`
    ASSUME_TAC THENL
     [ASM_REWRITE_TAC[FORALL_SUM_THM; dio_join]; ALL_TAC] THEN
    ASM_REWRITE_TAC[dio_join] THEN REPEAT CONJ_TAC THENL
     [GEN_TAC THEN REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[];
      GEN_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[FIELD_NONTRIVIAL];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(\i. ring_div k (if i = 0 then (a:1->A) one
                       else ring_mul k ((d:num->A) i) ((z:num->A) i))
                      (if i = 0 then ring_1 k else d i)) = z`
     (fun th -> ASM_REWRITE_TAC[th]) THEN
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `j:num` THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[RING_DIV_1] THEN
    MATCH_MP_TAC PFORM_FIELD_MUL_DIV THEN
    ASM_SIMP_TAC[RING_OF_INTEGERS_ELEMENT]]);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_nfdioph_iface;;
type_invention_error := ellport_nfdioph_tie;;
