(* ========================================================================= *)
(* The discriminant bound: a number field of degree at most 16 whose primes  *)
(* are unramified outside 3 and have ramification index at most 2 above 3    *)
(* has degree at most 2. The route avoids measure theory: (a) a tame bound   *)
(* on the different, (b) d^2 divides 3^n, (c) Hermite's inequality for       *)
(* positive definite real quadratic forms on integer vectors, type-free in   *)
(* the style of ANT/linear_forms.ml, (d) the form sum_l |e_l(x)|^2 of the    *)
(* complex embeddings with AM-GM, (e) the numerical range 3 <= n <= 16       *)
(* (NUMBER_FIELD_TAME_UNRAMIFIED_OUTSIDE_THREE).                             *)
(*                                                                           *)
(* Part (a). If p does not divide e = e(P) then the different is not         *)
(* contained in P^e (NUMBER_FIELD_DIFFERENT_TAME), so with                   *)
(* NUMBER_FIELD_DIFFERENT_SUBSET_RAMIFICATION of ANT/different.ml the        *)
(* exponent of P in the different is exactly e - 1. Route: pO = P^e Q with Q *)
(* the ideal quotient (pO : P^e); Q is not contained in P, P^e + Q = O and   *)
(* P^e INTER Q = pO, so O/pO is O/P^e x O/Q                                  *)
(* (RING_ISOMORPHISM_QUOTIENT_RING_INTER) and the trace of O/pO over Z/pZ is *)
(* the sum of the traces of the factors. On O/P^e the trace is e times the   *)
(* trace of the residue field O/P (DEDEKIND_ALGEBRA_TRACE_QUOTIENT_POW). As  *)
(* p does not divide e and the trace of the finite field O/P is not          *)
(* identically zero, some x IN Q has a trace prime to p                      *)
(* (ALGEBRA_TRACE_INTEGER_MOD_COMAXIMAL_POW, generalizing                    *)
(* ALGEBRA_TRACE_INTEGER_MOD_COMAXIMAL of ANT/ramification.ml from e = 1),   *)
(* and D SUBSET P^e would put x / p in the codifferent, as in                *)
(* NUMBER_FIELD_DIFFERENT_RAMIFIED.                                          *)
(*                                                                           *)
(* The trace of O/P^e. For a uniformizer t (in P but not in P^2) and lifts   *)
(* b(j) of a basis of O/P over Z/pZ, the cosets of t^(s DIV f) b(s MOD f), s *)
(* < f * e, form a basis of O/P^e (DEDEKIND_QUOTIENT_POW_FREE_BASIS), where  *)
(* s DIV f is the level of s. Every element of P^i is a combination of       *)
(* levels i and above modulo P^e (DEDEKIND_IDEAL_POW_LEVEL_SPAN), the        *)
(* level-l coefficients of a combination congruent to t^l a modulo P^(l+1)   *)
(* are the coordinates of a in O/P (DEDEKIND_IDEAL_POW_LEVEL_COEFFS), and    *)
(* those of an element of P^m vanish below level m                           *)
(* (DEDEKIND_IDEAL_POW_LEVEL_INDEPENDENT); all three rest on                 *)
(* DEDEKIND_UNIFORMIZER_CRITERION of ANT/dedekind_valuation.ml. So           *)
(* multiplication by x is block triangular with the matrix of x on O/P on    *)
(* each of the e diagonal blocks.                                            *)
(*                                                                           *)
(* Part (b). If p is an odd prime and every nonzero prime P of O has e(P)    *)
(* <= 2 when p IN P and e(P) <= 1 otherwise, then d_K^2 divides p^n          *)
(* (NUMBER_FIELD_DISCRIMINANT_SQUARE_DIVIDES): by (a) the exponent of P in   *)
(* the different D is at most e(P) - 1 above p and 0 elsewhere               *)
(* (NUMBER_FIELD_DIFFERENT_RAMIFIED), so 2 v_P(D) <= v_P(pO) for all P, pO   *)
(* SUBSET D^2 (DEDEKIND_IDEAL_SUBSET_VALUATION), and the norms N(D)^2 =      *)
(* d_K^2 (NUMBER_FIELD_IDEAL_NORM_DIFFERENT) and N(pO) = p^n                 *)
(* (RING_OF_INTEGERS_IDEAL_NORM_INTEGER) divide.                             *)
(*                                                                           *)
(* Part (c). Hermite's inequality, type-free (HERMITE_INEQUALITY): if A is a *)
(* real symmetric matrix indexed by a finite nonempty set s with n elements  *)
(* and the form Q(x) = sum_i sum_j A i j x_i x_j is positive definite, then  *)
(* some nonzero integer vector x has Q(x)^(2 n) <= (4/3)^(n (n - 1))         *)
(* det(A)^2, that is Q(x) <= (4/3)^((n - 1) / 2) det(A)^(1 / n).             *)
(* Route (Hermite): an integer vector x of least nonzero value m = Q(x)      *)
(* exists (QUADRATIC_FORM_FINITE_INTEGER_POINTS,                             *)
(* QUADRATIC_FORM_MINIMAL_VECTOR) and is primitive                           *)
(* (QUADRATIC_FORM_MINIMAL_PRIMITIVE), so it is the column a of an integer   *)
(* matrix U with |det U| = 1 (INT_PRIMITIVE_UNIMODULAR_COLUMN, Euclid's      *)
(* algorithm on the coordinates). The congruent form B = U^T A U             *)
(* (QUADRATIC_FORM_CHANGE_BASIS, QUADRATIC_FORM_CONGRUENT_POSITIVE) has B a  *)
(* a = m, det B = det A (REAL_DET_CONGRUENT_MATRIX) and the same nonzero     *)
(* integer values. Completing the square at a                                *)
(* (QUADRATIC_FORM_COMPLETE_SQUARE) leaves the Schur complement S on s       *)
(* DELETE a, positive definite (QUADRATIC_FORM_SCHUR_POSITIVE) with det B =  *)
(* m det S (REAL_DET_SCHUR_COMPLEMENT); induction gives a nonzero integer y  *)
(* for S, and rounding the a-coordinate (REAL_INT_ROUND_HALF) gives m <= m / *)
(* 4 + Q_S(y), so ((3 / 4) m)^(2 (n - 1)) <= (4/3)^((n - 1) (n - 2)) (det A  *)
(* / m)^2.                                                                   *)
(*                                                                           *)
(* Part (d). For a number field of degree n, n^(2 n) <= (4/3)^(n (n - 1))    *)
(* d_K^2 (NUMBER_FIELD_DISCRIMINANT_HERMITE_BOUND). For an integral basis w  *)
(* and an enumeration e_0, ..., e_(n-1) of the complex embeddings, G i j =   *)
(* Re(sum_l cnj(e_l(w_i)) e_l(w_j)) is the matrix of the positive definite   *)
(* form sum_l |e_l(x)|^2 (COMPLEX_NORM_POW_2_VSUM_FORM), the sums are real   *)
(* since conjugation permutes the embeddings                                 *)
(* (COMPLEX_EMBEDDINGS_VSUM_CNJ_REAL), and det G = |det(e_l(w_j))|^2 = |d_K| *)
(* (NUMBER_FIELD_EMBEDDING_GRAM_DET, from                                    *)
(* NUMBER_FIELD_DISCRIMINANT_EMBEDDINGS). Hermite gives a nonzero x in O     *)
(* with Q(x)^(2 n) <= (4/3)^(n (n - 1)) d_K^2, and by AM-GM (AGM of          *)
(* Library/agm.ml) Q(x)^n >= n^n (prod_l |e_l(x)|)^2 = n^n N(x)^2 >= n^n     *)
(* (NUMBER_FIELD_EMBEDDINGS_AGM).                                            *)
(*                                                                           *)
(* Part (e). NUMBER_FIELD_TAME_UNRAMIFIED_OUTSIDE_THREE: with p = 3, (b)     *)
(* gives d_K^2 <= 3^n and (d) gives n^(2 n) <= (4/3)^(n (n - 1)) 3^n, which  *)
(* fails for each n with 3 <= n <= 16 (checked numerically; the margin is    *)
(* smallest at n = 16, where 16^32 3^224 > 4^240, and the inequality holds   *)
(* again from n = 17), so n <= 2.                                            *)
(*                                                                           *)
(* Uses: ANT/different.ml (the different and the codifferent; with it        *)
(* ANT/ramification.ml, ANT/finite_field_trace.ml and ANT/trace_form.ml),    *)
(* ANT/dedekind_valuation.ml (DEDEKIND_UNIFORMIZER_CRITERION),               *)
(* Library/ring_det.ml (free bases, coordinates, mul_matrix, algebra_trace,  *)
(* ring_det and its multiplicativity), and through these Library/floor.ml    *)
(* (floor) and Library/isum.ml; ANT/infinite_places.ml (the complex          *)
(* embeddings, NUMBER_FIELD_DISCRIMINANT_EMBEDDINGS,                         *)
(* NUMBER_FIELD_IDEAL_NORM_PRINCIPAL_EMBEDDINGS), Library/agm.ml (AGM),      *)
(* ANT/linear_forms.ml and ANT/minkowski_theory.ml (the quadratic form       *)
(* lemmas and COMPLEX_NORM_POW_2_VSUM_FORM).                                 *)
(* ========================================================================= *)
(* Pruned for this repository: 2 of the 5 theorems of this file are kept.    *)

needs "ANT/different.ml";;
needs "ANT/dedekind_valuation.ml";;
needs "ANT/infinite_places.ml";;
needs "ANT/linear_forms.ml";;
needs "ANT/minkowski_theory.ml";;
needs "Library/ring_det.ml";;
needs "Library/agm.ml";;
needs "ANT/different_exponent.ml";;
needs "ANT/different_extension.ml";;
needs "ANT/hermite.ml";;

(* ------------------------------------------------------------------------- *)
(* Sums over {s | s < f * e} by levels s DIV f.                              *)
(* ------------------------------------------------------------------------- *)

(* The terms of one level l of a sum over {s | s < f * e} (from              *)
(* RING_SUM_MOD_DIV of Library/ring_det.ml).                                 *)


(* ------------------------------------------------------------------------- *)
(* Characteristic of quotients, lifted combinations, sums in ideals.         *)
(* ------------------------------------------------------------------------- *)

(* The coset of an integer combination of lifts b i of elements g i of r/j   *)
(* is the combination of the g i.                                            *)

(* Dropping terms in j from a sum congruent to y modulo j.                   *)


(* ------------------------------------------------------------------------- *)
(* A basis of r/P^e from a basis of r/P over Z/pZ and a uniformizer.         *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The trace of r/P^e is e times the trace of the residue field.             *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Tame ramification and the different.                                      *)
(* ------------------------------------------------------------------------- *)

(* If p does not divide e(P) then the different is not contained in P^e(P):  *)
(* the exponent of P in the different is e(P) - 1 (tame ramification).       *)


(* ------------------------------------------------------------------------- *)
(* The discriminant when the ramification is at most tame of index 2.        *)
(* ------------------------------------------------------------------------- *)

let NUMBER_FIELD_DISCRIMINANT_SQUARE_DIVIDES = prove
 (`!k:A ring p.
        number_field k /\ prime p /\ ~(p = 2) /\
        (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
             ==> ramification_index (integer_ring,ring_of_integers k)
                   (ring_of_int k) P
                 <= (if ring_of_num k p IN P then 2 else 1))
        ==> number_field_discriminant k pow 2 divides
            &p pow extension_degree (subfield_generated k {},k) I`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP DEDEKIND_RING_OF_INTEGERS) THEN
  ABBREV_TAC
   `q = ideal_generated (ring_of_integers k) {ring_of_num k p:A}` THEN
  ABBREV_TAC
   `D = number_field_different (subfield_generated k {},k)
          (I:A->A)` THEN
  SUBGOAL_THEN
   `ring_ideal (ring_of_integers k) (D:A->bool) /\ ~(D = {ring_0 k})`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "D" THEN
    ASM_SIMP_TAC[RING_IDEAL_NUMBER_FIELD_DIFFERENT;
                 NUMBER_FIELD_DIFFERENT_NONZERO; FIELD_SUBFIELD_GENERATED;
                 NUMBER_FIELD_IMP_FIELD; RING_HOMOMORPHISM_SUBFIELD_INCLUSION];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`]
    RING_OF_INTEGERS_IDEAL_GENERATED_PRIME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_ideal (ring_of_integers k) (q:A->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "q" THEN REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED]; ALL_TAC] THEN
  SUBGOAL_THEN `(q:A->bool) SUBSET ideal_pow (ring_of_integers k) D 2`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ring_of_integers k:A ring`; `q:A->bool`;
                   `ideal_pow (ring_of_integers k) (D:A->bool) 2`]
      DEDEKIND_IDEAL_SUBSET_VALUATION) THEN
    ASM_SIMP_TAC[RING_IDEAL_IDEAL_POW; IDEAL_POW_EQ_ZERO;
                 DEDEKIND_IMP_INTEGRAL_DOMAIN; RING_OF_INTEGERS; ARITH_EQ] THEN
    DISCH_THEN SUBST1_TAC THEN X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[IDEAL_VALUATION_IDEAL_POW; RING_OF_INTEGERS] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `P:A->bool` o check (is_forall o concl)) THEN
    ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `ring_of_num k p IN (P:A->bool)` THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THENL
     [MP_TAC(ISPECL [`ring_of_integers k:A ring`; `P:A->bool`; `p:num`]
        RAMIFICATION_INDEX_PRIME) THEN
      ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `p:num`]
        NUMBER_FIELD_DIFFERENT_TAME) THEN
      MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `p:num`]
        NUMBER_FIELD_RAMIFICATION_RESIDUE_BOUNDS_Q) THEN
      ASM_REWRITE_TAC[] THEN
      ABBREV_TAC `e = ramification_index (integer_ring,ring_of_integers k)
                        (ring_of_int k) (P:A->bool)` THEN
      STRIP_TAC THEN ANTS_TAC THENL
       [SUBGOAL_THEN `e = 1 \/ e = 2` MP_TAC THENL
         [ASM_ARITH_TAC; STRIP_TAC THEN ASM_REWRITE_TAC[DIVIDES_ONE]] THEN
        ASM_SMT_TAC[DIVIDES_PRIME_PRIME; PRIME_2; PRIME_1];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`ring_of_integers k:A ring`; `P:A->bool`; `D:A->bool`;
                     `e:num`] DEDEKIND_IDEAL_SUBSET_POW_VALUATION) THEN
      ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_ARITH_TAC;
      MP_TAC(ISPECL [`subfield_generated k {}:A ring`; `k:A ring`;
                     `I:A->A`; `P:A->bool`]
        NUMBER_FIELD_DIFFERENT_RAMIFIED) THEN
      ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED; NUMBER_FIELD_IMP_FIELD;
                   RING_HOMOMORPHISM_SUBFIELD_INCLUSION; PRIME_IMP_RING_IDEAL;
                   RAMIFICATION_INDEX_PRIME_SUBFIELD] THEN
      MP_TAC(ISPECL [`ring_of_integers k:A ring`; `P:A->bool`; `D:A->bool`;
                     `1:num`] DEDEKIND_IDEAL_SUBSET_POW_VALUATION) THEN
      ASM_SIMP_TAC[RING_OF_INTEGERS; IDEAL_POW_1; PRIME_IMP_RING_IDEAL] THEN
      DISCH_THEN SUBST1_TAC THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ring_of_integers k:A ring`; `q:A->bool`;
                 `ideal_pow (ring_of_integers k) (D:A->bool) 2`]
    IDEAL_NORM_SUBSET_DIVIDES) THEN
  ASM_SIMP_TAC[RING_IDEAL_IDEAL_POW; RING_OF_INTEGERS_FINITE_QUOTIENT] THEN
  MP_TAC(ISPECL [`ring_of_integers k:A ring`; `D:A->bool`; `2:num`]
    IDEAL_NORM_IDEAL_POW) THEN
  ASM_SIMP_TAC[RING_OF_INTEGERS_FINITE_QUOTIENT; RING_OF_INTEGERS] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL [`k:A ring`; `&p:int`] RING_OF_INTEGERS_IDEAL_NORM_INTEGER) THEN
  ASM_SIMP_TAC[INT_OF_NUM_EQ; PRIME_IMP_NZ; RING_OF_INT_OF_NUM; INT_ABS_NUM;
               NUM_OF_INT_OF_NUM] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPEC `k:A ring` NUMBER_FIELD_IDEAL_NORM_DIFFERENT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[num_divides; GSYM INT_OF_NUM_POW] THEN
  SIMP_TAC[INT_OF_NUM_OF_INT; INT_ABS_POS; INT_POW2_ABS]);;

(* ------------------------------------------------------------------------- *)
(* Fields of degree at most 16 that are tamely ramified only above 3.        *)
(* ------------------------------------------------------------------------- *)

(* A number field of degree at most 16 whose primes are unramified outside 3 *)
(* and have ramification index at most 2 above 3 has degree at most 2.       *)
let NUMBER_FIELD_TAME_UNRAMIFIED_OUTSIDE_THREE = prove
 (`!k:A ring.
        number_field k /\
        extension_degree (subfield_generated k {},k) I <= 16 /\
        (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
             ==> ramification_index (integer_ring,ring_of_integers k)
                   (ring_of_int k) P
                 <= (if ring_of_num k 3 IN P then 2 else 1))
        ==> extension_degree (subfield_generated k {},k) I <= 2`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` NUMBER_FIELD_DISCRIMINANT_HERMITE_BOUND) THEN
  MP_TAC(ISPECL [`k:A ring`; `3`] NUMBER_FIELD_DISCRIMINANT_SQUARE_DIVIDES) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC(ONCE_DEPTH_CONV PRIME_CONV) THEN
  REWRITE_TAC[ARITH_EQ] THEN
  ABBREV_TAC
   `n = extension_degree (subfield_generated k {},k:A ring) I` THEN
  ABBREV_TAC `d = number_field_discriminant (k:A ring)` THEN
  DISCH_THEN(MP_TAC o MATCH_MP INT_DIVIDES_LE) THEN
  REWRITE_TAC[INT_POW_EQ_0; INT_OF_NUM_EQ; ARITH_EQ] THEN
  REWRITE_TAC[INT_ABS_POW; INT_ABS_NUM] THEN
  REWRITE_TAC[int_le; int_pow_th; int_abs_th; int_of_num_th; REAL_POW2_ABS] THEN
  DISCH_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(&n:real) pow (2 * n) <= (&4 / &3) pow (n * (n - 1)) * &3 pow n`
  MP_TAC THENL
   [TRANS_TAC REAL_LE_TRANS
     `(&4 / &3) pow (n * (n - 1)) * real_of_int d pow 2` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_POW_LE THEN CONV_TAC REAL_RAT_REDUCE_CONV;
    ALL_TAC] THEN
  REWRITE_TAC[GSYM NOT_LT] THEN DISCH_TAC THEN DISCH_TAC THEN
  MP_TAC(ARITH_RULE
   `~(n < 3) /\ n <= 16
    ==> n = 3 \/ n = 4 \/ n = 5 \/ n = 6 \/ n = 7 \/ n = 8 \/ n = 9 \/
        n = 10 \/ n = 11 \/ n = 12 \/ n = 13 \/ n = 14 \/ n = 15 \/
          n = 16`) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  STRIP_TAC THEN
  UNDISCH_TAC
   `(&n:real) pow (2 * n) <= (&4 / &3) pow (n * (n - 1)) * &3 pow n` THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN
  CONV_TAC REAL_RAT_REDUCE_CONV);;
