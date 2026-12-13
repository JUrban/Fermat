(* ========================================================================= *)
(* Integral q-expansions of level one Eisenstein series: for a prime         *)
(* l >= 5 and B_(l-1) = p/q, the series p E_(l-1) has integer                *)
(* coefficients, constant term p and all higher coefficients divisible by    *)
(* l; and Ramanujan's system for P = E2, Q = E4, R = E6 over the             *)
(* integers: 12 q P' = P^2 - Q, 3 q Q' = P Q - R, 2 q R' = P R - Q^2.        *)
(*                                                                           *)
(* Theorems:                                                                 *)
(*   EISNORM_BERNOULLI_NUM_INT                                               *)
(*     (B_(l-1) = p/q for any integers p, q with q <> 0, the power series T  *)
(*     as its coefficient function num->int, the q-expansion as              *)
(*     qcoefficient (&1), E as eisenstein_e)                                 *)
(*   RAMANUJAN_SYSTEM_INT                                                    *)
(*     (the power series P, Q, R over Z as their coefficient functions       *)
(*     num->int, the coefficients of X f' as n f_n and products as Cauchy    *)
(*     sums isum(0..n))                                                      *)
(*                                                                           *)
(* Route: by QCOEFF_EISNORM_BERNOULLI the m-th coefficient of p E_(l-1) is   *)
(* -2(l-1) q sigma_(l-2)(m), and l divides q by BERNOULLI_PRED_PRIME_CONG    *)
(* (EBN_DEN). The Ramanujan system: RAMANUJAN_E2, RAMANUJAN_E4 and           *)
(* RAMANUJAN_E6 on the upper half plane give equal q-coefficients            *)
(* (QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE, QEXP1_QDERIV, QEXP1_MUL; RS_COEFFS), *)
(* and the casts Cx o real_of_int are injective. The helpers are local lets  *)
(* with prefixes EBN_ and RS_.                                               *)
(* ========================================================================= *)
(* Pruned for this repository: 1 of the 2 theorems of this file is kept.     *)

needs "FLT/mf_zetaeven.ml";;
needs "FLT/mf_ramanujanode.ml";;
needs "Library/isum.ml";;

let EISNORM_BERNOULLI_NUM_INT =
  let EBN_DEN = prove
   (`!l (p:int) (q:int).
       prime l /\ 3 <= l /\ ~(q = &0) /\
       bernoulli (l - 1) (&0) = real_of_int p / real_of_int q
       ==> (&l:int) divides q /\ ~(p = &0)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPEC `l:num` BERNOULLI_PRED_PRIME_CONG) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `b:num` (X_CHOOSE_THEN `c:real`
      STRIP_ASSUME_TAC)) THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [CONJUNCT2 int_tybij]) THEN
    SPEC_TAC(`int_of_real c`,`t:int`) THEN GEN_TAC THEN
    DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
    SUBGOAL_THEN `~(real_of_int (q:int) = &0)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[GSYM int_of_num_th; GSYM int_eq]; ALL_TAC] THEN
    SUBGOAL_THEN `(&b:int) * (&l * (p:int) + (q:int)) = &l * (t:int) * q`
    ASSUME_TAC THENL
     [REWRITE_TAC[int_eq; int_add_th; int_mul_th; int_of_num_th] THEN
      FIRST_X_ASSUM(MP_TAC o check (fun th -> let c = concl th in
        is_eq c && type_of(lhs c) = `:real` && free_in `b:num` c)) THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `~(real_of_int (q:int) = &0)` THEN CONV_TAC REAL_FIELD;
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC INT_COPRIME_DIVPROD THEN EXISTS_TAC `&b:int` THEN
      ASM_SIMP_TAC[GSYM num_coprime; PRIME_COPRIME_EQ] THEN
      REWRITE_TAC[int_divides] THEN
      EXISTS_TAC `(t:int) * (q:int) - &b * (p:int)` THEN
      UNDISCH_TAC `(&b:int) * (&l * (p:int) + (q:int)) = &l * (t:int) * q` THEN
      CONV_TAC INT_RING;
      DISCH_TAC THEN UNDISCH_TAC `~((l:num) divides (b:num))` THEN
      REWRITE_TAC[num_divides; int_divides] THEN EXISTS_TAC `t:int` THEN
      SUBGOAL_THEN `(&b:int) * (q:int) = (&l * (t:int)) * q` MP_TAC THENL
       [UNDISCH_TAC `(&b:int) * (&l * (p:int) + (q:int)) = &l *
         (t:int) * q` THEN
        ASM_REWRITE_TAC[] THEN CONV_TAC INT_RING;
        ASM_REWRITE_TAC[INT_EQ_MUL_RCANCEL]]]) in
  prove
   (`!l (p:int) (q:int).
       prime l /\ 5 <= l /\ ~(q = &0) /\
       bernoulli (l - 1) (&0) = real_of_int p / real_of_int q
       ==> ?T:num->int.
             (!m. Cx(real_of_int(T m)) =
                  Cx(real_of_int p) *
                      qcoefficient (&1) (eisenstein_e (l - 1)) m) /\
             T 0 = p /\
             (!m. 1 <= m ==> (&l:int) divides T m)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`l:num`; `p:int`; `q:int`] EBN_DEN) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; STRIP_TAC] THEN
    SUBGOAL_THEN `4 <= (l:num) - 1 /\ EVEN((l:num) - 1)` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      FIRST_ASSUM(DISJ_CASES_TAC o MATCH_MP PRIME_ODD) THENL
       [ASM_ARITH_TAC; ASM_REWRITE_TAC[EVEN_SUB; GSYM NOT_ODD; ARITH]];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(real_of_int (p:int) = &0) /\ ~(real_of_int (q:int) = &0)`
    STRIP_ASSUME_TAC THENL
     [ASM_REWRITE_TAC[GSYM int_of_num_th; GSYM int_eq]; ALL_TAC] THEN
    EXISTS_TAC `\m. if m = 0 then (p:int)
                    else --(&2 * &(l - 1)) * (q:int) * &(divisor_sum (l - 1
                      - 1) m)` THEN
    REWRITE_TAC[] THEN CONJ_TAC THENL
     [GEN_TAC THEN ASM_SIMP_TAC[QCOEFF_EISNORM_BERNOULLI] THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC[COMPLEX_MUL_RID] THEN
      REWRITE_TAC[GSYM CX_MUL; CX_INJ] THEN
      REWRITE_TAC[int_mul_th; int_neg_th; int_of_num_th] THEN
      UNDISCH_TAC `~(real_of_int (p:int) = &0)` THEN
      UNDISCH_TAC `~(real_of_int (q:int) = &0)` THEN CONV_TAC REAL_FIELD;
      REPEAT STRIP_TAC THEN COND_CASES_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC INT_DIVIDES_LMUL THEN MATCH_MP_TAC INT_DIVIDES_RMUL THEN
      ASM_REWRITE_TAC[]]);;
