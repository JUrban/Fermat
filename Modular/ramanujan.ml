(* ========================================================================= *)
(* The Ramanujan tau function; the discriminant and the Eisenstein series as *)
(* eigenfunctions of the Hecke operators.                                    *)
(*                                                                           *)
(*   ramanujan_tau n   the coefficient of q^n, q = nome (&1) z, in the       *)
(*                     q-expansion of modular_discriminant, as an integer.   *)
(*                                                                           *)
(* Write Delta = modular_discriminant, E_k = eisenstein_e k, T_n =           *)
(* hecke_operator n k for the Hecke operator of weight k, tau(n) =           *)
(* ramanujan_tau n and s_j(n) = divisor_sum j n, the sum of the j-th powers  *)
(* of the divisors of n. Main results:                                       *)
(*   RAMANUJAN_TAU: the q-coefficients of Delta are integers,                *)
(*     qcoefficient (&1) modular_discriminant n = Cx(real_of_int(tau(n))),   *)
(*     so that Delta(z) is the sum of the tau(n) q^n                         *)
(*     (MODULAR_DISCRIMINANT_QSERIES_RAMANUJAN_TAU); RAMANUJAN_TAU_0, ...,   *)
(*     RAMANUJAN_TAU_3: tau(0) = 0, tau(1) = 1, tau(2) = -24, tau(3) = 252.  *)
(*   HECKE_OPERATOR_MODULAR_DISCRIMINANT: T_n Delta = tau(n) Delta in weight *)
(*     12, for all n > 0.                                                    *)
(*   RAMANUJAN_TAU_MULTIPLICATIVE, RAMANUJAN_TAU_PRIME_POWER,                *)
(*   RAMANUJAN_TAU_MUL (Mordell): tau(m n) = tau(m) tau(n) for coprime m and *)
(*     n; tau(p^(r+1)) = tau(p) tau(p^r) - p^11 tau(p^(r-1)) for a prime p   *)
(*     and r >= 1; and for all m and n, tau(m) tau(n) is the sum over the    *)
(*     common divisors d of m and n of d^11 tau((m / d) (n / d)).            *)
(*   HECKE_OPERATOR_EISENSTEIN_E: T_n E_k = s_(k-1)(n) E_k in weight k, for  *)
(*     all k >= 1 and n > 0 (E_k is defined by its q-series for every k; for *)
(*     even k >= 4 it is a modular form of level one, so an eigenform).      *)
(*   RAMANUJAN_TAU_DIVISOR_SUM_CONVOLUTION: for all n, with a sum over the m *)
(*     from 1 to n - 1,                                                      *)
(*       756 tau(n) = 65 s_11(n) + 691 (s_5(n) - 252 sum s_5(m) s_5(n - m)). *)
(*   RAMANUJAN_TAU_CONGRUENCE_691 (Ramanujan): tau(n) == s_11(n) (mod 691).  *)
(*                                                                           *)
(* Method. Integrality: let A and B be the sums of the series s_3(n) q^n and *)
(* s_5(n) q^n, so that E_4 = 1 + 240 A and E_6 = 1 - 504 B. Then the         *)
(* identity 1728 Delta = E_4^3 - E_6^2 (MODULAR_DISCRIMINANT_EISENSTEIN_E)   *)
(* reads                                                                     *)
(*                                                                           *)
(*   Delta = (5 A + 7 B) / 12 + 100 A^2 + 8000 A^3 - 147 B^2,                *)
(*                                                                           *)
(* where 12 divides 5 s_3(n) + 7 s_5(n) (DIVIDES_12_DIVISOR_SUM_3_5 of       *)
(* Library/multiplicative.ml). The functions that are sums of q-series with  *)
(* integer coefficients on a half-plane are closed under sums, differences,  *)
(* integer multiples, products and powers (INTEGER_QSERIES_ADD, ...,         *)
(* INTEGER_QSERIES_POW), and their q-coefficients are integers               *)
(* (INTEGER_QSERIES_IMP_QCOEFFICIENT); these lemmas are in                   *)
(* Multivariate/periodic_holomorphic.ml.                                     *)
(*                                                                           *)
(* Eigenforms: T_n Delta is a cusp form of weight 12, so it is a multiple of *)
(* Delta, and the factor is its coefficient of q, which is the coefficient   *)
(* of q^n of Delta (CUSP_FORMS_WEIGHT_TWELVE_QCOEFFICIENT,                   *)
(* QCOEFFICIENT_HECKE_OPERATOR). Mordell's relations are then those between  *)
(* the coefficients of a normalized eigenform                                *)
(* (HECKE_EIGENFORM_QCOEFFICIENT). For E_k the coefficients of T_n E_k are   *)
(* obtained from those of E_k (HECKE_OPERATOR_QSERIES, which needs no        *)
(* modularity), and the eigenvalue equation is the product formula for the   *)
(* divisor sums (DIVISOR_SUM_MUL of Library/multiplicative.ml): for all m    *)
(* and n, s_j(m) s_j(n) is the sum over the common divisors d of m and n of  *)
(* d^j s_j((m / d) (n / d)).                                                 *)
(*                                                                           *)
(* The congruence: E_12 = E_6^2 + (762048 / 691) Delta on the upper          *)
(* half-plane (EISENSTEIN_E_12_EISENSTEIN_E_6 of Modular/level_one.ml, by    *)
(* the Sturm bound). The coefficients of q^n (QCOEFFICIENT_EISENSTEIN_E_MUL  *)
(* for those of E_6^2) give the formula for 756 tau(n), where 756 = 691 + 65 *)
(* and 65 is invertible modulo 691. The values tau(2) and tau(3) are read    *)
(* off from the same formula.                                                *)
(* ========================================================================= *)

needs "Modular/hecke.ml";;
needs "Modular/level_one.ml";;
needs "Library/multiplicative_lemmas.ml";;

prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* The Ramanujan tau function: tau(n) is the coefficient of q^n in the       *)
(* q-expansion of the discriminant, which is an integer. With the sums A and *)
(* B of the series of the divisor_sum 3 n * q^n and divisor_sum 5 n * q^n    *)
(* (so that E_4 = 1 + 240 A and E_6 = 1 - 504 B), the discriminant is        *)
(* (5 A + 7 B) / 12 + 100 A^2 + 8000 A^3 - 147 B^2, where 12 divides         *)
(* 5 * divisor_sum 3 n + 7 * divisor_sum 5 n (DIVIDES_12_DIVISOR_SUM_3_5 of  *)
(* Library/multiplicative.ml), and sums, integer multiples, products and     *)
(* powers of q-series with integer coefficients are again such series (the   *)
(* INTEGER_QSERIES lemmas of Multivariate/periodic_holomorphic.ml).          *)
(* ------------------------------------------------------------------------- *)

let ramanujan_tau = new_definition
 `ramanujan_tau n =
        int_of_real(Re(qcoefficient (&1) modular_discriminant n))`;;

let RAMANUJAN_TAU = prove
 (`!n. qcoefficient (&1) modular_discriminant n =
       Cx(real_of_int(ramanujan_tau n))`,
  let lemma1 = prove
   (`!k z. &0 < Im z
           ==> ((\n. Cx(&(divisor_sum k n)) * nome (&1) z pow n) sums
                infsum (from 1)
                       (\n. Cx(&(divisor_sum k n)) * nome (&1) z pow n))
               (from 0)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`\n. Cx(&(divisor_sum k n)) * nome (&1) z pow n`;
      `infsum (from 1) (\n. Cx(&(divisor_sum k n)) * nome (&1) z pow n)`;
      `1`; `0`] SUMS_OFFSET_REV) THEN
    REWRITE_TAC[ARITH; VSUM_SING_NUMSEG; DIVISOR_SUM_0; COMPLEX_MUL_LZERO;
                COMPLEX_ADD_RID] THEN
    DISCH_THEN MATCH_MP_TAC THEN REWRITE_TAC[SUMS_INFSUM] THEN
    MATCH_MP_TAC SUMMABLE_DIVISOR_SUM_MUL_POW THEN
    ASM_SIMP_TAC[NORM_NOME_LT_1; REAL_LT_01]) in
  let lemma2 = prove
   (`!k. ?a. (!n. integer(a n)) /\
             !z. &0 < Im z
                 ==> ((\n. Cx(a n) * nome (&1) z pow n) sums
                      infsum (from 1)
                             (\n. Cx(&(divisor_sum k n)) *
                                  nome (&1) z pow n))
                     (from 0)`,
    GEN_TAC THEN EXISTS_TAC `\n. &(divisor_sum k n)` THEN
    SIMP_TAC[INTEGER_CLOSED; lemma1]) in
  let lemma3 = prove
   (`?a. (!n. integer(a n)) /\
         !z. &0 < Im z
             ==> ((\n. Cx(a n) * nome (&1) z pow n) sums
                  (Cx(&5) *
                   infsum (from 1)
                          (\n. Cx(&(divisor_sum 3 n)) * nome (&1) z pow n) +
                   Cx(&7) *
                   infsum (from 1)
                          (\n. Cx(&(divisor_sum 5 n)) * nome (&1) z pow n)) /
                  Cx(&12))
                 (from 0)`,
    X_CHOOSE_TAC `r:num->num`
     (REWRITE_RULE[divides; SKOLEM_THM] DIVIDES_12_DIVISOR_SUM_3_5) THEN
    EXISTS_TAC `\n. &((r:num->num) n)` THEN REWRITE_TAC[INTEGER_CLOSED] THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN MATCH_MP_TAC SUMS_EQ THEN
    EXISTS_TAC
     `\n. (Cx(&5) * Cx(&(divisor_sum 3 n)) * nome (&1) z pow n +
           Cx(&7) * Cx(&(divisor_sum 5 n)) * nome (&1) z pow n) /
          Cx(&12)` THEN
    CONJ_TAC THENL
     [X_GEN_TAC `n:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `n:num` o check (is_forall o concl)) THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_EQ; GSYM REAL_OF_NUM_ADD;
                  GSYM REAL_OF_NUM_MUL; GSYM CX_INJ; CX_ADD; CX_MUL] THEN
      CONV_TAC COMPLEX_FIELD;
      MATCH_MP_TAC SERIES_COMPLEX_DIV THEN MATCH_MP_TAC SERIES_ADD THEN
      CONJ_TAC THEN MATCH_MP_TAC SERIES_COMPLEX_LMUL THEN
      ASM_SIMP_TAC[lemma1]]) in
  let lemma4 = prove
   (`!z. &0 < Im z
         ==> modular_discriminant z =
             (Cx(&5) *
              infsum (from 1)
                     (\n. Cx(&(divisor_sum 3 n)) * nome (&1) z pow n) +
              Cx(&7) *
              infsum (from 1)
                     (\n. Cx(&(divisor_sum 5 n)) * nome (&1) z pow n)) /
             Cx(&12) +
             Cx(&100) *
             infsum (from 1)
                    (\n. Cx(&(divisor_sum 3 n)) * nome (&1) z pow n) pow 2 +
             Cx(&8000) *
             infsum (from 1)
                    (\n. Cx(&(divisor_sum 3 n)) * nome (&1) z pow n) pow 3 -
             Cx(&147) *
             infsum (from 1)
                    (\n. Cx(&(divisor_sum 5 n)) * nome (&1) z pow n) pow 2`,
    REWRITE_TAC[GSYM IN_UPPER_HALFPLANE] THEN GEN_TAC THEN
    DISCH_THEN(MP_TAC o MATCH_MP MODULAR_DISCRIMINANT_EISENSTEIN_E) THEN
    REWRITE_TAC[EISENSTEIN_E_4; EISENSTEIN_E_6] THEN
    CONV_TAC COMPLEX_FIELD) in
  let lemma5 = prove
   (`!n. ?x. integer x /\ qcoefficient (&1) modular_discriminant n = Cx x`,
    MATCH_MP_TAC INTEGER_QSERIES_IMP_QCOEFFICIENT THEN
    EXISTS_TAC `&0:real` THEN SIMP_TAC[REAL_LT_01; lemma4] THEN
    MATCH_MP_TAC INTEGER_QSERIES_ADD THEN
    CONJ_TAC THENL [ACCEPT_TAC lemma3; ALL_TAC] THEN
    MATCH_MP_TAC INTEGER_QSERIES_ADD THEN CONJ_TAC THENL
     [ALL_TAC; MATCH_MP_TAC INTEGER_QSERIES_SUB THEN CONJ_TAC] THEN
    MATCH_MP_TAC INTEGER_QSERIES_CMUL THEN REWRITE_TAC[INTEGER_CLOSED] THEN
    MATCH_MP_TAC INTEGER_QSERIES_POW THEN REWRITE_TAC[REAL_LT_01] THEN
    MATCH_ACCEPT_TAC lemma2) in
  GEN_TAC THEN REWRITE_TAC[ramanujan_tau] THEN
  X_CHOOSE_THEN `x:real` STRIP_ASSUME_TAC (SPEC `n:num` lemma5) THEN
  ASM_REWRITE_TAC[RE_CX] THEN AP_TERM_TAC THEN ASM_MESON_TAC[int_rep]);;

let RAMANUJAN_TAU_0 = prove
 (`ramanujan_tau 0 = &0`,
  REWRITE_TAC[ramanujan_tau; QCOEFFICIENT_MODULAR_DISCRIMINANT_0; RE_CX;
              GSYM int_of_num]);;

let RAMANUJAN_TAU_1 = prove
 (`ramanujan_tau 1 = &1`,
  REWRITE_TAC[ramanujan_tau; QCOEFFICIENT_MODULAR_DISCRIMINANT_1; RE_CX;
              GSYM int_of_num]);;

let MODULAR_DISCRIMINANT_QSERIES_RAMANUJAN_TAU = prove
 (`!z. &0 < Im z
       ==> ((\n. Cx(real_of_int(ramanujan_tau n)) * nome (&1) z pow n) sums
            modular_discriminant z) (from 0)`,
  REWRITE_TAC[GSYM RAMANUJAN_TAU; MODULAR_DISCRIMINANT_QSERIES]);;

(* ------------------------------------------------------------------------- *)
(* The discriminant is an eigenfunction of all Hecke operators of weight 12, *)
(* with the eigenvalues tau(n): T_n Delta is a cusp form of weight 12, hence *)
(* a multiple of Delta, and its coefficient of q is tau(n). Mordell's        *)
(* theorems follow: tau is multiplicative, it satisfies the recursion for    *)
(* prime powers, and tau(m) tau(n) is the sum over the common divisors d of  *)
(* m and n of d^11 tau((m DIV d) * (n DIV d)) (also for m = 0 or n = 0).     *)
(* ------------------------------------------------------------------------- *)

let HECKE_OPERATOR_MODULAR_DISCRIMINANT = prove
 (`!n z. ~(n = 0) /\ z IN upper_halfplane
         ==> hecke_operator n (&12) modular_discriminant z =
             Cx(real_of_int(ramanujan_tau n)) * modular_discriminant z`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `hecke_operator n (&12) modular_discriminant`
    CUSP_FORMS_WEIGHT_TWELVE_QCOEFFICIENT) THEN
  ASM_SIMP_TAC[HECKE_OPERATOR_CUSP_FORMS; MODULAR_DISCRIMINANT_CUSP_FORM] THEN
  DISCH_THEN(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  ASM_SIMP_TAC[QCOEFFICIENT_HECKE_OPERATOR; MODULAR_DISCRIMINANT_MODULAR_FORM;
               HECKE_COEFFICIENT_AT_1; RAMANUJAN_TAU]);;

let RAMANUJAN_TAU_MULTIPLICATIVE = prove
 (`!m n. coprime(m,n)
         ==> ramanujan_tau(m * n) = ramanujan_tau m * ramanujan_tau n`,
  MP_TAC(ISPECL
   [`&12:int`; `modular_discriminant`;
    `\n. Cx(real_of_int(ramanujan_tau n))`] HECKE_EIGENFORM_QCOEFFICIENT) THEN
  REWRITE_TAC[MODULAR_DISCRIMINANT_MODULAR_FORM;
              QCOEFFICIENT_MODULAR_DISCRIMINANT_1;
              HECKE_OPERATOR_MODULAR_DISCRIMINANT] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
  REWRITE_TAC[RAMANUJAN_TAU; GSYM CX_MUL; CX_INJ; GSYM int_mul_th;
              GSYM int_eq]);;

let RAMANUJAN_TAU_PRIME_POWER = prove
 (`!p r. prime p /\ 1 <= r
         ==> ramanujan_tau(p EXP (r + 1)) =
             ramanujan_tau p * ramanujan_tau(p EXP r) -
             &p pow 11 * ramanujan_tau(p EXP (r - 1))`,
  MP_TAC(ISPECL
   [`&12:int`; `modular_discriminant`;
    `\n. Cx(real_of_int(ramanujan_tau n))`] HECKE_EIGENFORM_QCOEFFICIENT) THEN
  REWRITE_TAC[MODULAR_DISCRIMINANT_MODULAR_FORM;
              QCOEFFICIENT_MODULAR_DISCRIMINANT_1;
              HECKE_OPERATOR_MODULAR_DISCRIMINANT] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
  REWRITE_TAC[RAMANUJAN_TAU; INT_ARITH `&12 - &1:int = &11`;
              COMPLEX_ZPOW_NUM] THEN
  REWRITE_TAC[GSYM CX_POW; GSYM CX_MUL; GSYM CX_SUB; CX_INJ;
              GSYM int_of_num_th; GSYM int_pow_th; GSYM int_mul_th;
              GSYM int_sub_th; GSYM int_eq]);;

let RAMANUJAN_TAU_MUL = prove
 (`!m n. ramanujan_tau m * ramanujan_tau n =
         isum {d | d divides m /\ d divides n}
              (\d. &d pow 11 * ramanujan_tau((m DIV d) * (n DIV d)))`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `m = 0` THENL
   [ASM_REWRITE_TAC[DIV_0; MULT_CLAUSES; RAMANUJAN_TAU_0; INT_MUL_LZERO;
                    INT_MUL_RZERO; ISUM_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`m:num`; `&12:int`; `modular_discriminant`;
    `Cx(real_of_int(ramanujan_tau m))`]
   HECKE_OPERATOR_EIGENFUNCTION_QCOEFFICIENT) THEN
  ASM_SIMP_TAC[MODULAR_DISCRIMINANT_MODULAR_FORM;
               HECKE_OPERATOR_MODULAR_DISCRIMINANT] THEN
  DISCH_THEN(MP_TAC o SPEC `n:num`) THEN
  REWRITE_TAC[hecke_coefficient; RAMANUJAN_TAU;
              INT_ARITH `&12 - &1:int = &11`; COMPLEX_ZPOW_NUM] THEN
  REWRITE_TAC[GSYM CX_POW; GSYM CX_MUL; VSUM_CX; CX_INJ] THEN
  REWRITE_TAC[GSYM int_of_num_th; GSYM int_pow_th; GSYM int_mul_th;
              GSYM int_isum; GSYM int_eq] THEN
  DISCH_THEN(ACCEPT_TAC o SYM));;

(* ------------------------------------------------------------------------- *)
(* The Eisenstein series E_k is an eigenfunction of all Hecke operators of   *)
(* weight k, with the eigenvalues divisor_sum (k - 1) n, for every k >= 1    *)
(* (not for k = 0: then E_0 = 1 and T_2 E_0 = 3 / 2, but divisor_sum 0 2 =   *)
(* 2). The sequence of its q-coefficients is an eigenvector of               *)
(* hecke_coefficient n (&k): at the index 0 this is the definition of the    *)
(* divisor sum, and at the indices m > 0 it is the product formula. For even *)
(* k >= 4, when E_k is a modular form of level one                           *)
(* (EISENSTEIN_E_MODULAR_FORM), this says that E_k is a Hecke eigenform.     *)
(* ------------------------------------------------------------------------- *)

let HECKE_COEFFICIENT_EISENSTEIN_E = prove
 (`!k n m.
        1 <= k /\ ~(n = 0)
        ==> hecke_coefficient n (&k) (qcoefficient (&1) (eisenstein_e k)) m =
            Cx(&(divisor_sum (k - 1) n)) *
            qcoefficient (&1) (eisenstein_e k) m`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[hecke_coefficient; INT_OF_NUM_SUB; COMPLEX_ZPOW_NUM] THEN
  ASM_CASES_TAC `m = 0` THENL
   [ASM_REWRITE_TAC[DIVIDES_0; DIV_0; MULT_CLAUSES;
                    QCOEFFICIENT_EISENSTEIN_E; COMPLEX_MUL_RID] THEN
    ASM_SIMP_TAC[REAL_OF_NUM_DIVISOR_SUM; GSYM VSUM_CX; CX_POW];
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC
   `--Cx(&2 * &k / bernoulli k (&0)) *
    Cx(&(divisor_sum (k - 1) n * divisor_sum (k - 1) m))` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    ASM_REWRITE_TAC[QCOEFFICIENT_EISENSTEIN_E; GSYM REAL_OF_NUM_MUL;
                    CX_MUL] THEN
    CONV_TAC COMPLEX_RING] THEN
  SUBGOAL_THEN `FINITE {d | d divides n /\ d divides m}` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[FINITE_COMMON_DIVISORS_EQ]; ALL_TAC] THEN
  ASM_SIMP_TAC[DIVISOR_SUM_MUL; REAL_OF_NUM_SUM; GSYM VSUM_CX;
               GSYM VSUM_COMPLEX_LMUL] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `d:num` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(n DIV d * m DIV d = 0)` ASSUME_TAC THENL
   [UNDISCH_TAC `(d:num) divides n` THEN
    DISCH_THEN(X_CHOOSE_THEN `q:num` SUBST_ALL_TAC o
      REWRITE_RULE[divides]) THEN
    UNDISCH_TAC `(d:num) divides m` THEN
    DISCH_THEN(X_CHOOSE_THEN `r:num` SUBST_ALL_TAC o
      REWRITE_RULE[divides]) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[MULT_EQ_0; DE_MORGAN_THM]) THEN
    ASM_SIMP_TAC[DIV_MULT; MULT_EQ_0];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[QCOEFFICIENT_EISENSTEIN_E; GSYM REAL_OF_NUM_MUL;
                  GSYM REAL_OF_NUM_POW; CX_MUL; CX_POW] THEN
  CONV_TAC COMPLEX_RING);;

let HECKE_OPERATOR_EISENSTEIN_E = prove
 (`!k n z.
        1 <= k /\ ~(n = 0) /\ z IN upper_halfplane
        ==> hecke_operator n (&k) (eisenstein_e k) z =
            Cx(&(divisor_sum (k - 1) n)) * eisenstein_e k z`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!w. w IN upper_halfplane
        ==> ((\m. qcoefficient (&1) (eisenstein_e k) m * nome (&1) w pow m)
             sums eisenstein_e k w) (from 0)`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_UPPER_HALFPLANE; QCOEFFICIENT_EISENSTEIN_E;
                EISENSTEIN_E_QSERIES];
    ALL_TAC] THEN
  MATCH_MP_TAC SERIES_UNIQUE THEN
  EXISTS_TAC
   `\m. hecke_coefficient n (&k) (qcoefficient (&1) (eisenstein_e k)) m *
        nome (&1) z pow m` THEN
  EXISTS_TAC `from 0` THEN CONJ_TAC THENL
   [MATCH_MP_TAC(REWRITE_RULE[RIGHT_IMP_FORALL_THM; IMP_IMP]
      HECKE_OPERATOR_QSERIES) THEN
    ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[HECKE_COEFFICIENT_EISENSTEIN_E; GSYM COMPLEX_MUL_ASSOC] THEN
    MATCH_MP_TAC SERIES_COMPLEX_LMUL THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The formula for tau(n) in terms of divisor sums that results from         *)
(* E_12 = E_6^2 + (762048 / 691) Delta (EISENSTEIN_E_12_EISENSTEIN_E_6 of    *)
(* Modular/level_one.ml), the values tau(2) and tau(3), and Ramanujan's      *)
(* congruence modulo 691.                                                    *)
(* ------------------------------------------------------------------------- *)

let RAMANUJAN_TAU_DIVISOR_SUM_CONVOLUTION = prove
 (`!n. &756 * ramanujan_tau n =
       &65 * &(divisor_sum 11 n) +
       &691 *
       (&(divisor_sum 5 n) -
        &252 *
        &(nsum (1..n - 1) (\m. divisor_sum 5 m * divisor_sum 5 (n - m))))`,
  GEN_TAC THEN ASM_CASES_TAC `n = 0` THENL
   [ASM_REWRITE_TAC[DIVISOR_SUM_0; RAMANUJAN_TAU_0] THEN
    SIMP_TAC[NSUM_TRIV_NUMSEG; ARITH] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`&12:int`; `group_carrier modular_group`;
    `\z. eisenstein_e 6 z pow 2`;
    `\z. Cx(&762048 / &691) * modular_discriminant z`; `n:num`]
   QCOEFFICIENT_MODULAR_FORMS_ADD) THEN
  REWRITE_TAC[MODULAR_GROUP_GENERATORS] THEN ANTS_TAC THENL
   [SIMP_TAC[MODULAR_FORMS_CMUL; MODULAR_DISCRIMINANT_MODULAR_FORM] THEN
    MP_TAC(ISPECL
     [`&6:int`; `group_carrier modular_group`; `eisenstein_e 6`; `2`]
     MODULAR_FORMS_POW) THEN
    SIMP_TAC[SUBSET_REFL; EISENSTEIN_E_MODULAR_FORM; ARITH] THEN
    CONV_TAC INT_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `qcoefficient (&1)
     (\z. eisenstein_e 6 z pow 2 +
          Cx(&762048 / &691) * modular_discriminant z) =
    qcoefficient (&1) (eisenstein_e 12)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN
    SIMP_TAC[EISENSTEIN_E_12_EISENSTEIN_E_6];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`&12:int`; `group_carrier modular_group`; `Cx(&762048 / &691)`;
    `modular_discriminant`; `n:num`] QCOEFFICIENT_MODULAR_FORMS_CMUL) THEN
  REWRITE_TAC[MODULAR_GROUP_GENERATORS; MODULAR_DISCRIMINANT_MODULAR_FORM] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[COMPLEX_POW_2] THEN
  ASM_SIMP_TAC[QCOEFFICIENT_EISENSTEIN_E_MUL] THEN
  ASM_REWRITE_TAC[QCOEFFICIENT_EISENSTEIN_E; RAMANUJAN_TAU;
                  BERNOULLI_CONV `bernoulli 6 (&0)`;
                  BERNOULLI_CONV `bernoulli 12 (&0)`] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[GSYM CX_NEG; GSYM CX_MUL; GSYM CX_ADD; CX_INJ] THEN
  REWRITE_TAC[int_eq; int_mul_th; int_add_th; int_sub_th; int_of_num_th] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN REAL_ARITH_TAC);;

let RAMANUJAN_TAU_2 = prove
 (`ramanujan_tau 2 = -- &24`,
  MP_TAC(SPEC `2` RAMANUJAN_TAU_DIVISOR_SUM_CONVOLUTION) THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  CONV_TAC(ONCE_DEPTH_CONV EXPAND_NSUM_CONV) THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  SIMP_TAC[DIVISOR_SUM_PRIME; PRIME_2; DIVISOR_SUM_1] THEN
  CONV_TAC NUM_REDUCE_CONV THEN INT_ARITH_TAC);;

let RAMANUJAN_TAU_3 = prove
 (`ramanujan_tau 3 = &252`,
  MP_TAC(SPEC `3` RAMANUJAN_TAU_DIVISOR_SUM_CONVOLUTION) THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  CONV_TAC(ONCE_DEPTH_CONV EXPAND_NSUM_CONV) THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  SIMP_TAC[DIVISOR_SUM_PRIME; PRIME_2; PRIME_CONV `prime 3`;
           DIVISOR_SUM_1] THEN
  CONV_TAC NUM_REDUCE_CONV THEN INT_ARITH_TAC);;

let RAMANUJAN_TAU_CONGRUENCE_691 = prove
 (`!n. (ramanujan_tau n == &(divisor_sum 11 n)) (mod &691)`,
  GEN_TAC THEN REWRITE_TAC[int_congruent] THEN
  EXISTS_TAC
   `&202 *
    (&(divisor_sum 5 n) -
     &252 *
     &(nsum (1..n - 1) (\m. divisor_sum 5 m * divisor_sum 5 (n - m))) -
     ramanujan_tau n) -
    &19 * (ramanujan_tau n - &(divisor_sum 11 n))` THEN
  MP_TAC(SPEC `n:num` RAMANUJAN_TAU_DIVISOR_SUM_CONVOLUTION) THEN
  INT_ARITH_TAC);;
