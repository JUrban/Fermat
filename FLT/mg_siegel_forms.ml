(* ========================================================================= *)
(* Modular forms on Gamma_1(N) from Siegel functions. The product of the     *)
(* powers siegel_fun N r s z ^ (12 N m(r,s)) over r, s < N, times a power t  *)
(* of the discriminant, is a modular form of weight 12 t for Gamma_1(N) when *)
(* m(r,s+r) = m(r,s) and the orders at all cusps are nonnegative; its slash  *)
(* by a matrix of SL2(Z) is the product for the transformed indices, an      *)
(* exponential times a power series in exp(2 pi i z / N) with algebraic      *)
(* integer coefficients and a constant term that divides a power of N.       *)
(* From such products: a form on Gamma_1(N) that is peaked at the cusp 0     *)
(* (larger order of vanishing there than the decay rate at every cusp that   *)
(* is not equivalent to it), of weight divisible by 12; a form of weight 3   *)
(* from the Eisenstein series of the lattice; and peaked forms of the        *)
(* parity of any weight.                                                     *)
(*                                                                           *)
(* The theorems are                                                          *)
(* SIEGEL_UNIT_EXISTS_MODULAR_FORM_GAMMA1_PROD_MUL_DELTA_POW,                *)
(* SIEGEL_UNIT_QEXPANSION_ONE_COEFF_OF_PROD_MUL_DELTA_POW,                   *)
(* SIEGEL_UNIT_ISINTEGRAL_QEXPANSION_SLASH_S_OF_PROD_MUL_DELTA,              *)
(* SIEGEL_UNIT_EXISTS_GAMMA1_PEAKED_AUXILIARY_FORM_TWELVE_DVD,               *)
(* SIEGEL_UNIT_EXISTS_GAMMA1_WEIGHT_THREE_INTEGRAL_QEXPANSION and            *)
(* EXISTS_GAMMA1_PEAKED_AUXILIARY_FORM. (Weights are natural numbers;        *)
(* integral means complex_algebraic_integer; the q-expansion of width h      *)
(* is qcoefficient (&h); "f = O(exp(-2 pi L Im z)) at i oo" is: there are M, *)
(* c with norm(f z) <= M * exp(--(&2 * pi * L) * Im z) for c <= Im z.)       *)
(*                                                                           *)
(* Route. THETA_SLASH_QEXP: the slash of the product by a matrix of SL2(Z),  *)
(* divided by a root of unity and an exponential, is an integral_qseries     *)
(* of width N (SIEGEL_PROD_QEXP_NESTED of FLT/mg_siegel_qexp.ml for          *)
(* the transformed indices; MF_DELTA_EULER for the discriminant).            *)
(* TWISTED_QSERIES_BOUND and TWISTED_QSERIES_COEFF read off the decay and    *)
(* the coefficients. In the two theorems on coefficients all coefficients    *)
(* are algebraic integers and the inverse of the leading one is integral up  *)
(* to N ^ (12 N sum m). In the peaked form the exponents are scaled by N, so *)
(* that the gap between the orders is at least 1. The weight 3 form is the   *)
(* Eisenstein series of the lattice                                          *)
(* (EISLAT_CONG_MODULAR_FORM, EISLAT_CONG_QCOEFF_EQ, and TSUM_INV_CUBE_      *)
(* CONGR_ONE_NE_ZERO_AND_EXISTS_ISINTEGRAL for the constant term). For an    *)
(* odd weight the peaked form is the product of the two (PEAKED_FORM_MUL,    *)
(* SLASH_PRODUCT_DECAY).                                                     *)
(*                                                                           *)
(* General lemmas: ROOT_OF_UNITY_FACTS, CEXP_ROOT_OF_UNITY_ALGINT,           *)
(* ALGINT_POW_ADD, CAUCHY_ALGINT_SCALED;                                     *)
(* MODULAR_FORM_GAMMA1_BASIC, GAMMA1_SLASH_QEXPANSION; REAL_MUL_EXP_NEG_LE,  *)
(* REAL_MUL_EXP_NEG_MONO; INT_SHIFT_TO_NUM, RESIDUE_NUM.                     *)
(*                                                                           *)
(* Loading: the order of the needs lines and the calls of prioritize         *)
(* between them are chosen so that in a fresh load every file is read under  *)
(* the order of the numeral priorities that a fresh load of the first of     *)
(* these lines that reads it gives it (FLT/mf_siegelunit_bernoulli.ml        *)
(* is named for the order only). type_invention_error is off for the needs   *)
(* lines and on for the text, which is read with the complex numbers first;  *)
(* the interface and the flag are restored at the end.                       *)
(* ========================================================================= *)

let mg_siegel_forms_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_siegel_qexp.ml";;
type_invention_error := false;;
needs "FLT/mf_etaunit.ml";;
type_invention_error := false;;
needs "FLT/mf_wptorspkg.ml";;
type_invention_error := false;;
needs "FLT/mf_g0gens.ml";;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;
type_invention_error := false;;
needs "FLT/mf_siegelunit_bernoulli.ml";;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;
type_invention_error := false;;
needs "FLT/mf_siegelunit_exponent.ml";;
type_invention_error := false;;
needs "FLT/mf_eisgn.ml";;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
prioritize_int();;
type_invention_error := false;;
needs "FLT/mf_eisbernoulli.ml";;
type_invention_error := true;;

let mg_siegel_forms_saved_interface = !the_interface;;

prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* The Siegel function with the index (0,0) is zero, and the indices         *)
(* (r,s) A mod N of a pair (r,s) <> (0,0) with r, s < N and A in SL2(Z)      *)
(* satisfy the conditions of the q-expansion.                                *)
(* ------------------------------------------------------------------------- *)

let SIEGEL_FUN_00 = prove
 (`!N z. siegel_fun N (&0) (&0) z = Cx(&0)`,
  REWRITE_TAC[siegel_fun; int_of_num_th; COMPLEX_MUL_LZERO; COMPLEX_ADD_LID;
              complex_div; COMPLEX_MUL_RZERO; CEXP_0; COMPLEX_SUB_REFL]);;

let SIEGEL_TWISTED_INDEX = prove
 (`!N Bv r s.
     ~(N = 0) /\ Bv IN group_carrier modular_group /\ r < N /\ s < N /\
         ~(r = 0 /\ s = 0)
     ==> &0 <= (&r * Bv$1$1 + &s * Bv$2$1) rem &N /\
         (&r * Bv$1$1 + &s * Bv$2$1) rem &N < &N /\
         ((&r * Bv$1$1 + &s * Bv$2$1) rem &N = &0
          ==> ~(&N divides (&r * Bv$1$2 + &s * Bv$2$2) rem &N))`,
  GEN_TAC THEN
  REWRITE_TAC[FORALL_MAT2; MODULAR_GROUP_CARRIER; IN_ELIM_THM;
              INTEGER_MATRIX_DET_MAT2; RING_MAT2_COMPONENT] THEN
  MAP_EVERY X_GEN_TAC
   [`a:int`; `b:int`; `c:int`; `d:int`; `r:num`; `s:num`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `~(&N:int = &0) /\ &0:int < &N` STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[INT_OF_NUM_EQ; INT_OF_NUM_LT; LT_NZ]; ALL_TAC] THEN
  ASM_SIMP_TAC[INT_REM_POS; INT_LT_REM] THEN
  REWRITE_TAC[GSYM INT_REM_EQ_0; INT_REM_REM] THEN
  REWRITE_TAC[INT_REM_EQ_0] THEN DISCH_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL
   [`a:int`; `b:int`; `c:int`; `d:int`; `&r:int`; `&s:int`; `&N:int`]
   (INTEGER_RULE
    `!a b c d x y n:int.
        a * d - b * c = &1 /\ n divides x * a + y * c /\
        n divides x * b + y * d
        ==> n divides x /\ n divides y`)) THEN
  ASM_REWRITE_TAC[GSYM num_divides] THEN
  DISCH_THEN(CONJUNCTS_THEN (MP_TAC o MATCH_MP DIVIDES_LE)) THEN
  MAP_EVERY UNDISCH_TAC
   [`(r:num) < N`; `(s:num) < N`; `~(r = 0 /\ s = 0)`] THEN
  ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The discriminant as q times the 24th power of the Euler function, and its *)
(* powers over their leading exponential as integral q-series of width N.    *)
(* ------------------------------------------------------------------------- *)

let MF_DELTA_EULER = prove
 (`!z. z IN upper_halfplane
       ==> modular_discriminant z =
           cexp(Cx(&2) * Cx pi * ii * z) *
           euler_function(cexp(Cx(&2) * Cx pi * ii * z)) pow 24`,
  GEN_TAC THEN REWRITE_TAC[IN_UPPER_HALFPLANE] THEN DISCH_TAC THEN
  REWRITE_TAC[MODULAR_DISCRIMINANT_LDELTA; nome; COMPLEX_DIV_1] THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [CEXP_N] THEN
  AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC(ISPEC `sequentially` LIM_UNIQUE) THEN
  EXISTS_TAC `q_pochhammer (cexp(Cx(&2) * Cx pi * ii * z))` THEN
  REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY] THEN
  ASM_SIMP_TAC[Q_POCHHAMMER_LIM; NORM_CEXP_2_PI_II_LT_1] THEN
  MP_TAC(SPEC `cexp(Cx(&2) * Cx pi * ii * z)` CEXP_LDELTA_PRODUCT) THEN
  ASM_SIMP_TAC[NORM_CEXP_2_PI_II_LT_1] THEN
  REWRITE_TAC[GSYM q_pochhammer; ETA_AX]);;

let DELTA_POW_QEXP = prove
 (`!N t. ~(N = 0)
         ==> ?b. integral_qseries (&N)
                  (\z. modular_discriminant z pow t /
                       (Cx(&1) *
                        cexp(Cx(&2) * Cx pi * ii *
                             Cx(real_of_int(&N * &t)) * z / Cx(&N)))) b /\
                 b 0 = Cx(&1)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `N:num` EULER_FUNCTION_QEXPANSION_WIDTH) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:num->complex` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `integral_qseries (&N)
     (\z. euler_function(cexp(Cx(&2) * Cx pi * ii * z))) b`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[integral_qseries]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP
   (ONCE_REWRITE_RULE[IMP_CONJ_ALT] INTEGRAL_QSERIES_POW)) THEN
  ASM_REWRITE_TAC[REAL_OF_NUM_LT; LT_NZ; COMPLEX_POW_ONE] THEN
  DISCH_THEN(MP_TAC o SPEC `24 * t`) THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `d:num->complex` THEN
  MATCH_MP_TAC MONO_AND THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] INTEGRAL_QSERIES_EQ) THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  ASM_SIMP_TAC[MF_DELTA_EULER] THEN
  REWRITE_TAC[COMPLEX_POW_MUL; COMPLEX_POW_POW; COMPLEX_MUL_LID;
              GSYM CEXP_N] THEN
  SUBGOAL_THEN
   `Cx(&2) * Cx pi * ii * Cx(real_of_int(&N * &t)) * z / Cx(&N) =
    Cx(&t) * Cx(&2) * Cx pi * ii * z`
  SUBST1_TAC THENL
   [REWRITE_TAC[int_mul_th; int_of_num_th; CX_MUL] THEN
    SUBGOAL_THEN `~(Cx(&N) = Cx(&0))` MP_TAC THENL
     [ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ]; CONV_TAC COMPLEX_FIELD];
    MP_TAC(SPEC `Cx(&t) * Cx(&2) * Cx pi * ii * z` CEXP_NZ) THEN
    CONV_TAC COMPLEX_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* A function f over a constant times exp(2 pi i L z / N) being an integral  *)
(* q-series, the same holds for f times a power t of the discriminant with   *)
(* the exponent L + N t, and the constant term is unchanged.                 *)
(* ------------------------------------------------------------------------- *)

let TWISTED_QSERIES_MUL_DELTA = prove
 (`!N (f:complex->complex) Cv L d1.
     integral_qseries (&N)
      (\z. f z / (Cv * cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int L) * z /
                           Cx(&N)))) d1
     ==> ~(N = 0)
         ==> !t (gf:complex->complex).
                (!z. z IN upper_halfplane
                 ==> gf z = f z * modular_discriminant z pow t)
                ==> ?d. integral_qseries (&N)
                         (\z. gf z /
                              (Cv * cexp(Cx(&2) * Cx pi * ii *
                                        Cx(real_of_int(L + &N * &t)) * z /
                                        Cx(&N)))) d /\
                        d 0 = d1 0`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`N:num`; `t:num`] DELTA_POW_QEXP) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:num->complex` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `\n. vsum(0..n) (\i. (d1:num->complex) i * b(n - i))` THEN
  ASM_REWRITE_TAC[VSUM_SING_NUMSEG; SUB_REFL; COMPLEX_MUL_RID] THEN
  MATCH_MP_TAC INTEGRAL_QSERIES_EQ THEN EXISTS_TAC
   `\z. ((f:complex->complex) z * modular_discriminant z pow t) /
        ((Cv * Cx(&1)) *
         cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int(L + &N * &t)) * z /
              Cx(&N)))` THEN
  CONJ_TAC THENL
   [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[COMPLEX_MUL_RID];
    MATCH_MP_TAC TWISTED_QSERIES_MUL THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The slash of weight 12 t by a matrix of SL2(Z) of a function F times the  *)
(* power t of the discriminant.                                              *)
(* ------------------------------------------------------------------------- *)

let SLASH_MUL_DELTA_POW = prove
 (`!t (fa:complex->complex) th.
        (!z. z IN upper_halfplane
         ==> th z = fa z * modular_discriminant z pow t)
        ==> !Bv z. Bv IN group_carrier modular_group /\ z IN upper_halfplane
                  ==> modular_slash (&(12 * t)) Bv th z =
                      fa(fractional_linear Bv z) *
                          modular_discriminant z pow t`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[SLASH_APPLY] THEN
  SUBGOAL_THEN `fractional_linear Bv z IN upper_halfplane` ASSUME_TAC THENL
   [MATCH_MP_TAC FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `Bv IN group_carrier modular_group` THEN
    SIMP_TAC[MODULAR_GROUP_CARRIER; IN_ELIM_THM; INT_LT_01];
    ALL_TAC] THEN
  ASM_SIMP_TAC[MODULAR_DISCRIMINANT_FRACTIONAL_LINEAR] THEN
  REWRITE_TAC[COMPLEX_POW_MUL; COMPLEX_POW_POW] THEN
  SUBGOAL_THEN `~(automorphy_factor Bv z pow (12 * t) = Cx(&0))` MP_TAC THENL
   [ASM_SIMP_TAC[COMPLEX_POW_EQ_0; AUTOMORPHY_FACTOR_NONZERO_MODULAR];
    CONV_TAC COMPLEX_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* The slash by a matrix B of SL2(Z) of a function th that is, on the upper  *)
(* half plane, the product of the Siegel functions times a power of the      *)
(* discriminant: over a root of unity times exp(2 pi i (Ord(B) + N t) z / N) *)
(* it is an integral q-series of width N with nonzero constant term d 0, and *)
(* a power of N over d 0 is an algebraic integer.                            *)
(* ------------------------------------------------------------------------- *)

let THETA_SLASH_QEXP = prove
 (`!N (m:num->num->num) t th Bv.
     ~(N = 0) /\ m 0 0 = 0 /\ Bv IN group_carrier modular_group /\
     (!z. z IN upper_halfplane
          ==> th z =
              cproduct (0..N-1)
               (\r. cproduct (0..N-1)
                     (\s. siegel_fun N (&r) (&s) z pow (12 * N * m r s))) *
              modular_discriminant z pow t)
     ==> ?Cv d.
           Cv pow N = Cx(&1) /\
           integral_qseries (&N)
            (\z. modular_slash (&(12 * t)) Bv th z /
                 (Cv * cexp(Cx(&2) * Cx pi * ii *
                           Cx(real_of_int
                               (isum (0..N-1)
                                 (\r. isum (0..N-1)
                                   (\s. &(m r s) *
                                        (&6 * ((&r * Bv$1$1 +
                                                &s * Bv$2$1) rem &N) pow 2 -
                                         &6 * &N * ((&r * Bv$1$1 +
                                                     &s * Bv$2$1) rem &N) +
                                         &N pow 2))) + &N * &t)) *
                           z / Cx(&N)))) d /\
           ~(d 0 = Cx(&0)) /\
           complex_algebraic_integer
            (Cx(&N) pow
             (12 * N * nsum (0..N-1) (\r. nsum (0..N-1) (\s. m r s))) *
             inv(d 0))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[] o MATCH_MP SLASH_MUL_DELTA_POW) THEN
  MP_TAC(ISPECL
   [`N:num`;
    `\(r:num) (s:num). (&r * (Bv:mat2)$1$1 + &s * Bv$2$1) rem &N`;
    `\(r:num) (s:num). (&r * (Bv:mat2)$1$2 + &s * Bv$2$2) rem &N`;
    `m:num->num->num`] SIEGEL_PROD_QEXP_NESTED) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [MAP_EVERY X_GEN_TAC [`r:num`; `s:num`] THEN STRIP_TAC THEN
    ASM_CASES_TAC `r = 0 /\ s = 0` THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISJ2_TAC THEN MATCH_MP_TAC SIEGEL_TWISTED_INDEX THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `Cv:complex` (X_CHOOSE_THEN `d1:num->complex`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (K ALL_TAC) STRIP_ASSUME_TAC))))) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP TWISTED_QSERIES_MUL_DELTA) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`t:num`; `modular_slash (&(12 * t)) Bv th`]) THEN
  ANTS_TAC THENL
   [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[SIEGEL_PROD_SL2Z];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:num->complex` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`Cv:complex`; `d:num->complex`] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Growth: a function g that over C exp(2 pi i e z / N) is a q-series is     *)
(* bounded by a constant times exp(-2 pi (e / N) Im z) near i oo.            *)
(* ------------------------------------------------------------------------- *)

let TWISTED_QSERIES_BOUND = prove
 (`!N (gf:complex->complex) Cv d e.
     ~(N = 0) /\ Cv pow N = Cx(&1) /\
     integral_qseries (&N)
      (\z. gf z / (Cv * cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int e) * z /
                           Cx(&N)))) d
     ==> ?M c. !z. c <= Im z
                   ==> norm(gf z) <=
                       M * exp(--(&2 * pi * real_of_int e / &N) * Im z)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[integral_qseries] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP
   (ONCE_REWRITE_RULE[IMP_CONJ_ALT] QEXPANSION_BOUNDED)) THEN
  ASM_REWRITE_TAC[REAL_OF_NUM_LT; LT_NZ; BOUNDED_AT_INFINITY_ALT] THEN
  DISCH_THEN(X_CHOOSE_THEN `Bv:real` (X_CHOOSE_THEN `c:real` ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`Bv * norm(Cv:complex)`; `c:real`] THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `exp(--(&2 * pi * real_of_int e / &N) * Im z) =
    norm(cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int e) * z / Cx(&N)))`
  SUBST1_TAC THENL
   [SUBGOAL_THEN
     `Cx(&2) * Cx pi * ii * Cx(real_of_int e) * z / Cx(&N) =
      ii * (Cx(&2 * pi * real_of_int e / &N) * z)`
    SUBST1_TAC THENL
     [REWRITE_TAC[CX_MUL; CX_DIV; complex_div] THEN CONV_TAC COMPLEX_RING;
      REWRITE_TAC[NORM_CEXP; RE_MUL_II; IM_MUL_CX; REAL_MUL_LNEG]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(Cv = Cx(&0))` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN UNDISCH_TAC `Cx(&0) pow N = Cx(&1)` THEN
    ASM_REWRITE_TAC[COMPLEX_POW_ZERO; CX_INJ; REAL_OF_NUM_EQ; ARITH_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 < norm(Cv:complex) *
         norm(cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int e) * z / Cx(&N)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[COMPLEX_NORM_NZ; CEXP_NZ];
    ALL_TAC] THEN
  GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [complex_div] THEN
  REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_INV] THEN
  ASM_SIMP_TAC[GSYM real_div; REAL_LE_LDIV_EQ; REAL_MUL_ASSOC]);;

let REAL_MUL_EXP_NEG_LE = prove
 (`!M k y. &0 <= k /\ &0 <= y ==> M * exp(--k * y) <= abs M`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `abs M * exp(--k * y)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN
    REAL_ARITH_TAC;
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_EXP_0] THEN
    REWRITE_TAC[REAL_EXP_MONO_LE; REAL_MUL_LNEG; REAL_NEG_LE0] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Coefficients: if g is holomorphic and bounded at i oo, and g over         *)
(* C exp(2 pi i e z / N), e any integer, is the q-series d, then the         *)
(* coefficients of g of width N are those of d, shifted by e and times C.    *)
(* ------------------------------------------------------------------------- *)

let INT_SHIFT_TO_NUM = prove
 (`!e:int. ?j Kv. &j = e + &Kv`,
  GEN_TAC THEN
  MAP_EVERY EXISTS_TAC [`num_of_int(e + abs e)`; `num_of_int(abs e)`] THEN
  SIMP_TAC[INT_OF_NUM_OF_INT; INT_ABS_POS;
           INT_ARITH `&0 <= e + abs e:int`]);;

let TWISTED_QSERIES_COEFF = prove
 (`!N (gf:complex->complex) Cv d e j Kv.
     ~(N = 0) /\ Cv pow N = Cx(&1) /\ &j = e + &Kv /\
     integral_qseries (&N)
      (\z. gf z / (Cv * cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int e) * z /
                           Cx(&N)))) d /\
     gf holomorphic_on upper_halfplane /\ bounded_at_infinity gf
     ==> !i. qcoefficient (&N) gf i =
             if j <= i + Kv then Cv * d((i + Kv) - j) else Cx(&0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[integral_qseries] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(Cv = Cx(&0))` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN UNDISCH_TAC `Cx(&0) pow N = Cx(&1)` THEN
    ASM_REWRITE_TAC[COMPLEX_POW_ZERO; CX_INJ; REAL_OF_NUM_EQ; ARITH_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int e) * (z + Cx(&N)) /
             Cx(&N)) =
        cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int e) * z / Cx(&N))`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    SUBGOAL_THEN
     `Cx(&2) * Cx pi * ii * Cx(real_of_int e) * (z + Cx(&N)) / Cx(&N) =
      Cx(&2) * Cx pi * ii * Cx(real_of_int e) * z / Cx(&N) +
      Cx(&2) * Cx pi * ii * Cx(real_of_int e)`
    SUBST1_TAC THENL
     [SUBGOAL_THEN `~(Cx(&N) = Cx(&0))` MP_TAC THENL
       [ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ]; CONV_TAC COMPLEX_FIELD];
      REWRITE_TAC[CEXP_ADD] THEN
      SIMP_TAC[CEXP_2_PI_II_INTEGER; INTEGER_REAL_OF_INT;
               COMPLEX_MUL_RID]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int e) * z / Cx(&N)) *
        nome (&N) z pow Kv = nome (&N) z pow j`
  (LABEL_TAC "p2") THENL
   [GEN_TAC THEN REWRITE_TAC[nome; GSYM CEXP_N; GSYM CEXP_ADD] THEN
    AP_TERM_TAC THEN UNDISCH_TAC `&j:int = e + &Kv` THEN
    DISCH_THEN(MP_TAC o AP_TERM `real_of_int`) THEN
    REWRITE_TAC[int_add_th; int_of_num_th] THEN
    DISCH_THEN(MP_TAC o AP_TERM `Cx`) THEN REWRITE_TAC[CX_ADD] THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN `!z. z IN upper_halfplane
      ==> (gf:complex->complex)(z + Cx(&N)) = gf z`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP
     (ONCE_REWRITE_RULE[IMP_CONJ_ALT] QEXPANSION_PERIODIC)) THEN
    ASM_REWRITE_TAC[REAL_OF_NUM_LT; LT_NZ] THEN
    MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `z:complex` THEN
    ASM_CASES_TAC `(z:complex) IN upper_halfplane` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPEC
     `Cx(&2) * Cx pi * ii * Cx(real_of_int e) * z / Cx(&N)` CEXP_NZ) THEN
    UNDISCH_TAC `~(Cv = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`&N:real`; `gf:complex->complex`] QCOEFF) THEN
  ASM_REWRITE_TAC[REAL_OF_NUM_LT; LT_NZ] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`&N:real`; `\z. Cx(&1) * nome (&N) z pow Kv * (gf:complex->complex) z`;
    `\n. if Kv <=
        n then Cx(&1) * qcoefficient (&N) (gf:complex->complex) (n - Kv)
         else Cx(&0)`;
    `\n. if j <= n then Cv * (d:num->complex)(n - j) else Cx(&0)`]
   QEXPANSION_UNIQUE) THEN
  ASM_REWRITE_TAC[REAL_OF_NUM_LT; LT_NZ] THEN ANTS_TAC THENL
   [CONJ_TAC THEN X_GEN_TAC `z:complex` THEN DISCH_TAC THENL
     [MATCH_MP_TAC QEXPANSION_UNSHIFT THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `Cx(&1) * nome (&N) z pow Kv * (gf:complex->complex) z =
      Cv * nome (&N) z pow j *
      (gf z / (Cv * cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int e) * z /
                       Cx(&N))))`
    SUBST1_TAC THENL
     [USE_THEN "p2" (fun th -> REWRITE_TAC[GSYM th]) THEN
      MP_TAC(SPEC
       `Cx(&2) * Cx pi * ii * Cx(real_of_int e) * z / Cx(&N)` CEXP_NZ) THEN
      UNDISCH_TAC `~(Cv = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD;
      MATCH_MP_TAC QEXPANSION_UNSHIFT THEN ASM_SIMP_TAC[]];
    REWRITE_TAC[FUN_EQ_THM] THEN DISCH_TAC THEN X_GEN_TAC `i:num` THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `(i:num) + Kv`) THEN
    REWRITE_TAC[LE_ADDR; ADD_SUB; COMPLEX_MUL_LID]]);;

(* ------------------------------------------------------------------------- *)
(* The modular form: existence and growth of its slashes.                    *)
(* ------------------------------------------------------------------------- *)

let REAL_TWIST_EXPONENT = prove
 (`!N x t. ~(N = 0)
           ==> &2 * pi * real_of_int(x + &N * &t) / &N =
               &2 * pi * (real_of_int x / &N + &t)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[int_add_th; int_mul_th; int_of_num_th] THEN
  SUBGOAL_THEN `~(&N:real = &0)` MP_TAC THENL
   [ASM_REWRITE_TAC[REAL_OF_NUM_EQ]; CONV_TAC REAL_FIELD]);;

let SIEGEL_UNIT_EXISTS_MODULAR_FORM_GAMMA1_PROD_MUL_DELTA_POW = prove
 (`!N (m:num->num->num) t.
     ~(N = 0) /\ m 0 0 = 0 /\
     (!r s. r < N /\ s < N ==> m r ((s + r) MOD N) = m r s) /\
     (!Bv. Bv IN group_carrier modular_group
          ==> &0 <= isum (0..N-1)
                     (\r. isum (0..N-1)
                       (\s. &(m r s) *
                            (&6 * ((&r * Bv$1$1 +
                                    &s * Bv$2$1) rem &N) pow 2 -
                             &6 * &N * ((&r * Bv$1$1 +
                                         &s * Bv$2$1) rem &N) +
                             &N pow 2))) + &N * &t)
     ==> ?th. modular_form (12 * t) (congruence_subgroup_1 N) th /\
              (!z. z IN upper_halfplane
                   ==> th z =
                       cproduct (0..N-1)
                        (\r. cproduct (0..N-1)
                              (\s. siegel_fun N (&r) (&s) z pow
                                   (12 * N * m r s))) *
                       modular_discriminant z pow t) /\
              (!Bv. Bv IN group_carrier modular_group
                   ==> ?M c. !z. c <= Im z
                                 ==> norm(modular_slash (&(12 * t)) Bv th z) <=
                                     M * exp(--(&2 * pi *
                                       (real_of_int
                                         (isum (0..N-1)
                                           (\r. isum (0..N-1)
                                             (\s. &(m r s) *
                                                  (&6 * ((&r * Bv$1$1 +
                                                    &s * Bv$2$1) rem &N)
                                                    pow 2 -
                                                   &6 * &N *
                                                   ((&r * Bv$1$1 +
                                                     &s * Bv$2$1) rem &N) +
                                                   &N pow 2)))) / &N +
                                        &t)) * Im z))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ht")))) THEN
  ABBREV_TAC
   `th0 = \z. cproduct (0..N-1)
               (\r. cproduct (0..N-1)
                     (\s. siegel_fun N (&r) (&s) z pow (12 * N * m r s))) *
              modular_discriminant z pow t` THEN
  SUBGOAL_THEN
   `!z. z IN upper_halfplane
        ==> th0 z =
            cproduct (0..N-1)
             (\r. cproduct (0..N-1)
                   (\s. siegel_fun N (&r) (&s) z pow (12 * N * m r s))) *
            modular_discriminant z pow t`
  ASSUME_TAC THENL [EXPAND_TAC "th0" THEN REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[] o MATCH_MP SLASH_MUL_DELTA_POW) THEN
  EXISTS_TAC `th0:complex->complex` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `b /\ (b ==> a) ==> a /\ b`) THEN CONJ_TAC THENL
   [X_GEN_TAC `Bv:mat2` THEN DISCH_TAC THEN
    MP_TAC(SPECL
     [`N:num`; `m:num->num->num`; `t:num`; `th0:complex->complex`; `Bv:mat2`]
     THETA_SLASH_QEXP) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `Cv:complex`
     (X_CHOOSE_THEN `d:num->complex` STRIP_ASSUME_TAC)) THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP (ONCE_REWRITE_RULE
     [TAUT `a /\ b /\ c ==> d <=> c ==> a /\ b ==> d`]
     TWISTED_QSERIES_BOUND)) THEN
    ASM_SIMP_TAC[REAL_TWIST_EXPONENT];
    DISCH_THEN(LABEL_TAC "bd")] THEN
  REWRITE_TAC[MODULAR_FORM] THEN REPEAT CONJ_TAC THENL
   [EXPAND_TAC "th0" THEN MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC HOLOMORPHIC_ON_CPRODUCT THEN REWRITE_TAC[FINITE_NUMSEG] THEN
      X_GEN_TAC `r:num` THEN DISCH_TAC THEN
      MATCH_MP_TAC HOLOMORPHIC_ON_CPRODUCT THEN REWRITE_TAC[FINITE_NUMSEG] THEN
      X_GEN_TAC `s:num` THEN DISCH_TAC THEN
      MATCH_MP_TAC HOLOMORPHIC_ON_POW THEN
      REWRITE_TAC[ETA_AX; SIEGEL_UNIT_DIFFERENTIABLE_ON_SIEGEL_FUN];
      MATCH_MP_TAC HOLOMORPHIC_ON_POW THEN
      REWRITE_TAC[ETA_AX; HOLOMORPHIC_ON_MODULAR_DISCRIMINANT]];
    MAP_EVERY X_GEN_TAC [`Av:mat2`; `z:complex`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `Av IN group_carrier modular_group` ASSUME_TAC THENL
     [MP_TAC(SPEC `N:num` GAMMA1_SUBSET_SL2Z) THEN REWRITE_TAC[SUBSET] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[SIEGEL_PROD_GAMMA1]];
    X_GEN_TAC `Bv:mat2` THEN DISCH_TAC THEN
    REMOVE_THEN "bd" (MP_TAC o SPEC `Bv:mat2`) THEN
    REMOVE_THEN "ht" (MP_TAC o SPEC `Bv:mat2`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    DISCH_THEN(X_CHOOSE_THEN `M:real` (X_CHOOSE_TAC `c:real`)) THEN
    REWRITE_TAC[BOUNDED_AT_INFINITY_ALT] THEN
    MAP_EVERY EXISTS_TAC [`abs M`; `max c (&0)`] THEN
    X_GEN_TAC `z:complex` THEN
    REWRITE_TAC[REAL_MAX_LE] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(REAL_ARITH `x <= a ==> n <= x ==> n <= a`) THEN
    MATCH_MP_TAC REAL_MUL_EXP_NEG_LE THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[GSYM REAL_TWIST_EXPONENT] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_POS] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN SIMP_TAC[PI_POS_LE] THEN
    MATCH_MP_TAC REAL_LE_DIV THEN REWRITE_TAC[REAL_POS] THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [int_le]) THEN
    REWRITE_TAC[int_of_num_th]]);;

(* ------------------------------------------------------------------------- *)
(* The q-expansion at i oo of a modular form that is the product times the   *)
(* power of the discriminant.                                                *)
(* ------------------------------------------------------------------------- *)

let ROOT_OF_UNITY_FACTS = prove
 (`!Cv N. ~(N = 0) /\ Cv pow N = Cx(&1)
         ==> ~(Cv = Cx(&0)) /\ complex_algebraic_integer Cv /\
             complex_algebraic_integer(inv Cv)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN UNDISCH_TAC `Cx(&0) pow N = Cx(&1)` THEN
    ASM_REWRITE_TAC[COMPLEX_POW_ZERO; CX_INJ; REAL_OF_NUM_EQ; ARITH_EQ];
    MATCH_MP_TAC COMPLEX_ALGEBRAIC_INTEGER_ROOT_OF_UNITY THEN
    EXISTS_TAC `N:num` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC COMPLEX_ALGEBRAIC_INTEGER_ROOT_OF_UNITY THEN
    EXISTS_TAC `N:num` THEN
    ASM_REWRITE_TAC[COMPLEX_POW_INV; COMPLEX_INV_1]]);;

let MODULAR_FORM_GAMMA1_BASIC = prove
 (`!k N f. modular_form k (congruence_subgroup_1 N) f
           ==> f holomorphic_on upper_halfplane /\ bounded_at_infinity f /\
               (!z. z IN upper_halfplane ==> f(z + Cx(&1)) = f z)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC MODULAR_FORM_HOLOMORPHIC THEN
    MAP_EVERY EXISTS_TAC [`k:num`; `congruence_subgroup_1 N`] THEN
    ASM_REWRITE_TAC[];
    FIRST_X_ASSUM(MP_TAC o SPEC `(ring_matrix_1 integer_ring:mat2)` o CONJUNCT2
                  o CONJUNCT2 o
      REWRITE_RULE[MODULAR_FORM]) THEN
    REWRITE_TAC[MAT2_ID_IN_SL2Z; SLASH_ID];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC MODULAR_FORM_TPOW_PERIODIC THEN
    MAP_EVERY EXISTS_TAC [`k:num`; `congruence_subgroup_1 N`] THEN
    ASM_REWRITE_TAC[CONGRUENCE_SUBGROUP_1_TRANSLATION]]);;

let SIEGEL_ORDER_ID = prove
 (`!N (m:num->num->num).
     ~(N = 0)
     ==> isum (0..N-1)
          (\r. isum (0..N-1)
            (\s. &(m r s) *
                 (&6 * ((&r * ((ring_matrix_1 integer_ring:mat2):mat2)$1$1 +
                         &s * ((ring_matrix_1 integer_ring:mat2):mat2)$2$1) rem
                             &N) pow 2 -
                  &6 * &N *
                      ((&r * ((ring_matrix_1 integer_ring:mat2):mat2)$1$1 +
                              &s *
                                  ((ring_matrix_1 integer_ring:mat2):mat2)$2$1)
                                      rem &N) +
                  &N pow 2))) =
         isum (0..N-1)
          (\r. isum (0..N-1)
            (\s. &(m r s) * (&6 * &r pow 2 - &6 * &N * &r + &N pow 2)))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[INTEGER_MATRIX_1_MAT2; RING_MAT2_COMPONENT; INT_MUL_RID;
              INT_MUL_RZERO;
              INT_ADD_RID] THEN
  MATCH_MP_TAC ISUM_EQ_NUMSEG THEN X_GEN_TAC `r:num` THEN STRIP_TAC THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN `(&r:int) rem &N = &r` (fun th -> REWRITE_TAC[th]) THEN
  MATCH_MP_TAC INT_REM_LT THEN REWRITE_TAC[INT_POS; INT_OF_NUM_LT] THEN
  MAP_EVERY UNDISCH_TAC [`r <= N - 1`; `~(N = 0)`] THEN ARITH_TAC);;

let SIEGEL_UNIT_QEXPANSION_ONE_COEFF_OF_PROD_MUL_DELTA_POW = prove
 (`!N (m:num->num->num) t th m0.
     ~(N = 0) /\ m 0 0 = 0 /\
     modular_form (12 * t) (congruence_subgroup_1 N) th /\
     (!z. z IN upper_halfplane
          ==> th z =
              cproduct (0..N-1)
               (\r. cproduct (0..N-1)
                     (\s. siegel_fun N (&r) (&s) z pow (12 * N * m r s))) *
              modular_discriminant z pow t) /\
     &N * &m0 =
     isum (0..N-1)
      (\r. isum (0..N-1)
        (\s. &(m r s) * (&6 * &r pow 2 - &6 * &N * &r + &N pow 2))) +
     &N * &t
     ==> ?a. (!n. n < m0 ==> qcoefficient (&1) th n = Cx(&0)) /\
             ~(qcoefficient (&1) th m0 = Cx(&0)) /\
             complex_algebraic_integer
              (Cx(&N) pow a * inv(qcoefficient (&1) th m0)) /\
             (!n. complex_algebraic_integer
                   (Cx(&N) pow a * qcoefficient (&1) th n))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (ASSUME_TAC o SYM))))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MODULAR_FORM_GAMMA1_BASIC) THEN
  MP_TAC(SPECL
   [`N:num`; `m:num->num->num`; `t:num`; `th:complex->complex`;
    `(ring_matrix_1 integer_ring:mat2)`]
   THETA_SLASH_QEXP) THEN
  ASM_SIMP_TAC[MAT2_ID_IN_SL2Z; SLASH_ID; SIEGEL_ORDER_ID] THEN
  DISCH_THEN(X_CHOOSE_THEN `Cv:complex`
   (X_CHOOSE_THEN `d:num->complex` STRIP_ASSUME_TAC)) THEN
  MP_TAC(SPECL [`Cv:complex`; `N:num`] ROOT_OF_UNITY_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!n. complex_algebraic_integer((d:num->complex) n)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MATCH_ACCEPT_TAC o CONJUNCT1 o
      REWRITE_RULE[integral_qseries]);
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`N:num`; `th:complex->complex`; `Cv:complex`; `d:num->complex`;
    `&N * &m0:int`; `N * m0:num`; `0`] TWISTED_QSERIES_COEFF) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REWRITE_TAC[INT_OF_NUM_MUL; INT_ADD_RID]; DISCH_TAC] THEN
  SUBGOAL_THEN
   `!n. qcoefficient (&1) th n =
        if m0 <= n then Cv * (d:num->complex)(N * n - N * m0) else Cx(&0)`
  ASSUME_TAC THENL
   [X_GEN_TAC `n:num` THEN
    MP_TAC(ISPECL [`th:complex->complex`; `N:num`; `N * n:num`]
      QCOEFF_WIDTH_PERIODIC) THEN
    ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[DIVIDES_RMUL; DIVIDES_REFL; DIV_MULT; ADD_CLAUSES;
                 LE_MULT_LCANCEL] THEN
    DISCH_THEN(ACCEPT_TAC o SYM);
    ALL_TAC] THEN
  EXISTS_TAC
   `12 * N *
    nsum (0..N-1) (\r. nsum (0..N-1) (\s. (m:num->num->num) r s))` THEN
  ASM_REWRITE_TAC[LE_REFL; SUB_REFL; COMPLEX_ENTIRE] THEN
  REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[GSYM NOT_LT];
    REWRITE_TAC[COMPLEX_INV_MUL] THEN
    ONCE_REWRITE_TAC[COMPLEX_RING `a * b * c = b * a * c`] THEN
    MATCH_MP_TAC(el 3 (CONJUNCTS COMPLEX_ALGEBRAIC_INTEGER_CLAUSES)) THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `n:num` THEN COND_CASES_TAC THEN
    REWRITE_TAC[COMPLEX_MUL_RZERO; COMPLEX_ALGEBRAIC_INTEGER_CLAUSES] THEN
    REPEAT(MATCH_MP_TAC
            (el 3 (CONJUNCTS COMPLEX_ALGEBRAIC_INTEGER_CLAUSES)) THEN
           CONJ_TAC) THEN
    ASM_SIMP_TAC[COMPLEX_ALGEBRAIC_INTEGER_POW;
                 COMPLEX_ALGEBRAIC_INTEGER_CLAUSES]]);;

(* ------------------------------------------------------------------------- *)
(* The q-expansion of width N of the slash by S.                             *)
(* ------------------------------------------------------------------------- *)

let TWISTED_QSERIES_COEFF_INTEGRAL = prove
 (`!N (gf:complex->complex) Cv d e.
     ~(N = 0) /\ Cv pow N = Cx(&1) /\
     integral_qseries (&N)
      (\z. gf z / (Cv * cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int e) * z /
                           Cx(&N)))) d /\
     gf holomorphic_on upper_halfplane /\ bounded_at_infinity gf
     ==> !i. complex_algebraic_integer(qcoefficient (&N) gf i)`,
  REPEAT STRIP_TAC THEN
  X_CHOOSE_THEN `j:num` (X_CHOOSE_TAC `Kv:num`)
   (SPEC `e:int` INT_SHIFT_TO_NUM) THEN
  MP_TAC(ISPECL
   [`N:num`; `gf:complex->complex`; `Cv:complex`; `d:num->complex`; `e:int`;
    `j:num`; `Kv:num`] TWISTED_QSERIES_COEFF) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  COND_CASES_TAC THEN REWRITE_TAC[COMPLEX_ALGEBRAIC_INTEGER_CLAUSES] THEN
  MATCH_MP_TAC(el 3 (CONJUNCTS COMPLEX_ALGEBRAIC_INTEGER_CLAUSES)) THEN
  CONJ_TAC THENL
   [MP_TAC(SPECL [`Cv:complex`; `N:num`] ROOT_OF_UNITY_FACTS) THEN
    ASM_SIMP_TAC[];
    FIRST_ASSUM(MATCH_ACCEPT_TAC o CONJUNCT1 o
      REWRITE_RULE[integral_qseries])]);;

let SIEGEL_UNIT_ISINTEGRAL_QEXPANSION_SLASH_S_OF_PROD_MUL_DELTA = prove
 (`!N (m:num->num->num) t th.
     ~(N = 0) /\
     modular_form (12 * t) (congruence_subgroup_1 N) th /\
     (!z. z IN upper_halfplane
          ==> th z =
              cproduct (0..N-1)
               (\r. cproduct (0..N-1)
                     (\s. siegel_fun N (&r) (&s) z pow (12 * N * m r s))) *
              modular_discriminant z pow t)
     ==> ?a. !n. complex_algebraic_integer
                  (Cx(&N) pow a *
                   qcoefficient (&N) (modular_slash (&(12 * t)) sl2_s th) n)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MODULAR_FORM_GAMMA1_BASIC) THEN
  SUBGOAL_THEN
   `modular_slash (&(12 * t)) sl2_s th holomorphic_on upper_halfplane /\
    bounded_at_infinity(modular_slash (&(12 * t)) sl2_s th)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC HOLOMORPHIC_ON_SLASH THEN
      ASM_REWRITE_TAC[sl2_s; INTEGER_MATRIX_DET_MAT2] THEN
      CONV_TAC INT_REDUCE_CONV;
      UNDISCH_TAC `modular_form (12 * t) (congruence_subgroup_1 N) th` THEN
      REWRITE_TAC[MODULAR_FORM] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
      REWRITE_TAC[MAT2_S_IN_SL2Z]];
    ALL_TAC] THEN
  ASM_CASES_TAC `(m:num->num->num) 0 0 = 0` THENL
   [MP_TAC(SPECL
     [`N:num`; `m:num->num->num`; `t:num`; `th:complex->complex`; `sl2_s`]
     THETA_SLASH_QEXP) THEN
    ASM_REWRITE_TAC[MAT2_S_IN_SL2Z] THEN
    DISCH_THEN(X_CHOOSE_THEN `Cv:complex`
     (X_CHOOSE_THEN `d:num->complex` STRIP_ASSUME_TAC)) THEN
    FIRST_ASSUM(MP_TAC o REWRITE_RULE[ETA_AX] o MATCH_MP (ONCE_REWRITE_RULE
     [TAUT `a /\ b /\ c /\ d /\ e ==> f <=> c ==> a /\ b /\ d /\ e ==> f`]
     TWISTED_QSERIES_COEFF_INTEGRAL)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN EXISTS_TAC `0` THEN
    ASM_REWRITE_TAC[complex_pow; COMPLEX_MUL_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN `!z. z IN upper_halfplane ==> (th:complex->complex) z = Cx(&0)`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    REWRITE_TAC[COMPLEX_ENTIRE] THEN DISJ1_TAC THEN
    SIMP_TAC[CPRODUCT_EQ_0; FINITE_NUMSEG] THEN
    EXISTS_TAC `0` THEN REWRITE_TAC[IN_NUMSEG; LE_0] THEN
    EXISTS_TAC `0` THEN REWRITE_TAC[IN_NUMSEG; LE_0] THEN
    ASM_REWRITE_TAC[COMPLEX_POW_EQ_0; SIEGEL_FUN_00; MULT_EQ_0; ARITH_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `qcoefficient (&N) (modular_slash (&(12 * t)) sl2_s th) =
      \n. Cx(&0)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`&N:real`; `modular_slash (&(12 * t)) sl2_s th`; `\z:complex. Cx(&0)`]
     QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE) THEN
    ANTS_TAC THENL
     [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN REWRITE_TAC[SLASH_APPLY] THEN
      SUBGOAL_THEN `(th:complex->complex)(fractional_linear sl2_s z) = Cx(&0)`
       (fun th -> REWRITE_TAC[th; COMPLEX_MUL_RZERO]) THEN
      FIRST_ASSUM MATCH_MP_TAC THEN
      MATCH_MP_TAC FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE THEN
      ASM_REWRITE_TAC[sl2_s; INTEGER_MATRIX_DET_MAT2] THEN
      CONV_TAC INT_REDUCE_CONV;
      DISCH_THEN SUBST1_TAC THEN
      ASM_SIMP_TAC[QCOEFF_CONST; REAL_OF_NUM_LT; LT_NZ] THEN
      REWRITE_TAC[COND_ID]];
    ALL_TAC] THEN
  EXISTS_TAC `0` THEN
  ASM_REWRITE_TAC[COMPLEX_MUL_RZERO; COMPLEX_ALGEBRAIC_INTEGER_CLAUSES]);;

(* ------------------------------------------------------------------------- *)
(* Residues mod N as natural numbers, and the order of the product with the  *)
(* exponents N m(r,s) at the cusp of a matrix B in terms of its first column *)
(* mod N.                                                                    *)
(* ------------------------------------------------------------------------- *)

let RESIDUE_NUM = prove
 (`!N v. 2 <= N
         ==> num_of_int(v rem &N) < N /\
             &(num_of_int(v rem &N)):int = v rem &N /\
             (num_of_int(v rem &N) = 0 <=> (v == &0) (mod &N)) /\
             (num_of_int(v rem &N) = 1 <=> (v == &1) (mod &N)) /\
             (num_of_int(v rem &N) = N - 1 <=> (v == -- &1) (mod &N))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(&N:int = &0) /\ &0:int < &N /\ &1:int < &N`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[INT_OF_NUM_EQ; INT_OF_NUM_LT] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&(num_of_int(v rem &N)):int = v rem &N` ASSUME_TAC THENL
   [MATCH_MP_TAC INT_OF_NUM_OF_INT THEN ASM_SIMP_TAC[INT_REM_POS];
    ALL_TAC] THEN
  SUBGOAL_THEN `(&1:int) rem &N = &1 /\ (-- &1:int) rem &N = &N - &1`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC INT_REM_LT THEN ASM_REWRITE_TAC[INT_POS];
      MATCH_MP_TAC INT_REM_UNIQ THEN EXISTS_TAC `-- &1:int` THEN
      ASM_INT_ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_LT; GSYM INT_OF_NUM_EQ] THEN
  ASM_SIMP_TAC[GSYM INT_OF_NUM_SUB; ARITH_RULE `2 <= N ==> 1 <= N`;
               INT_LT_REM; GSYM INT_REM_EQ; INT_REM_ZERO]);;

let SIEGEL_ORDER_SCALED = prove
 (`!N (m:num->num->num) (ordv:num->num->int) (Bv:mat2).
     2 <= N /\
     (!x y. x < N /\ y < N
            ==> ordv x y =
                isum (0..N-1) (\r. isum (0..N-1) (\s.
                  &(m r s) *
                  (&6 * &((r * x + s * y) MOD N) pow 2 -
                   &6 * &N * &((r * x + s * y) MOD N) + &N pow 2))))
     ==> isum (0..N-1)
          (\r. isum (0..N-1)
            (\s. &(N * m r s) *
                 (&6 * ((&r * Bv$1$1 + &s * Bv$2$1) rem &N) pow 2 -
                  &6 * &N * ((&r * Bv$1$1 + &s * Bv$2$1) rem &N) +
                  &N pow 2))) =
         &N * ordv (num_of_int(Bv$1$1 rem &N))
                   (num_of_int(Bv$2$1 rem &N))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`N:num`; `(Bv:mat2)$1$1`] RESIDUE_NUM) THEN
  MP_TAC(SPECL [`N:num`; `(Bv:mat2)$2$1`] RESIDUE_NUM) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `y = num_of_int((Bv:mat2)$2$1 rem &N)` THEN
  ABBREV_TAC `x = num_of_int((Bv:mat2)$1$1 rem &N)` THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
  REWRITE_TAC[GSYM ISUM_LMUL] THEN
  MATCH_MP_TAC ISUM_EQ_NUMSEG THEN X_GEN_TAC `r:num` THEN STRIP_TAC THEN
  REWRITE_TAC[] THEN
  MATCH_MP_TAC ISUM_EQ_NUMSEG THEN X_GEN_TAC `s:num` THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM INT_OF_NUM_MUL; GSYM INT_MUL_ASSOC] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN
  SUBGOAL_THEN
   `(&r * (Bv:mat2)$1$1 + &s * Bv$2$1) rem &N = &((r * x + s * y) MOD N)`
   (fun th -> REWRITE_TAC[th]) THEN
  ASM_REWRITE_TAC[GSYM INT_OF_NUM_REM; GSYM INT_OF_NUM_ADD;
                  GSYM INT_OF_NUM_MUL] THEN
  CONV_TAC INT_REM_DOWN_CONV THEN REFL_TAC);;

let SIEGEL_PEAK_INDEX = prove
 (`!N Bv. 2 <= N /\ Bv IN group_carrier modular_group /\
         ~(Bv IN congruence_subgroup_1 N) /\
             ~(mat2_neg Bv IN congruence_subgroup_1 N) /\
         (!j.
          ~(ring_matrix_mul integer_ring
            (ring_matrix_mul integer_ring Bv (ring_mat2 (&1) j (&0) (&1)))
                (mat2_adj sl2_s)
                IN congruence_subgroup_1 N) /\
              ~(mat2_neg(ring_matrix_mul integer_ring
                         (ring_matrix_mul integer_ring Bv
                          (ring_mat2 (&1) j (&0) (&1)))
                                  (mat2_adj sl2_s)) IN
                                      congruence_subgroup_1 N))
         ==> (?a b. (a * num_of_int(Bv$1$1 rem &N) +
                     b * num_of_int(Bv$2$1 rem &N)) MOD N = 1) /\
             ~(num_of_int(Bv$2$1 rem &N) = 0 /\
               (num_of_int(Bv$1$1 rem &N) = 1 \/
                num_of_int(Bv$1$1 rem &N) = N - 1)) /\
             ~(num_of_int(Bv$2$1 rem &N) = 1 \/
               num_of_int(Bv$2$1 rem &N) = N - 1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`N:num`; `Bv:mat2`]
    MEM_OR_NEG_MEM_GAMMA1_IFF_AND_EXISTS_T_ZPOW_S_INV_IFF) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   MP_TAC)) THEN
  DISCH_THEN(X_CHOOSE_THEN `x0:int` (X_CHOOSE_THEN `y0:int` MP_TAC)) THEN
  REWRITE_TAC[GSYM INT_REM_EQ] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`N:num`; `(Bv:mat2)$1$1`] RESIDUE_NUM) THEN
  MP_TAC(SPECL [`N:num`; `(Bv:mat2)$2$1`] RESIDUE_NUM) THEN
  MP_TAC(SPECL [`N:num`; `x0:int`] RESIDUE_NUM) THEN
  MP_TAC(SPECL [`N:num`; `y0:int`] RESIDUE_NUM) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY EXISTS_TAC
   [`num_of_int(x0 rem &N)`; `num_of_int(y0 rem &N)`] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_EQ; GSYM INT_OF_NUM_REM; GSYM INT_OF_NUM_ADD;
              GSYM INT_OF_NUM_MUL] THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC INT_REM_DOWN_CONV THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC INT_REM_LT THEN
  REWRITE_TAC[INT_POS; INT_OF_NUM_LT] THEN UNDISCH_TAC `2 <= N` THEN
  ARITH_TAC);;

let REAL_MUL_EXP_NEG_MONO = prove
 (`!M k1 k2 y.
        k2 <= k1 /\ &0 <= y
        ==> M * exp(--(&2 * pi * k1) * y) <=
            abs M * exp(--(&2 * pi * k2) * y)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `abs M * exp(--(&2 * pi * k1) * y)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN
    REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_LE_LMUL THEN
    REWRITE_TAC[REAL_ABS_POS; REAL_EXP_MONO_LE] THEN
    REWRITE_TAC[REAL_MUL_LNEG; REAL_LE_NEG2] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_POS] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[PI_POS_LE]]);;

let ALGINT_POW_ADD = prove
 (`(!N a b z.
        complex_algebraic_integer(Cx(&N) pow a * z)
        ==> complex_algebraic_integer(Cx(&N) pow (a + b) * z)) /\
   (!N a b z.
        complex_algebraic_integer(Cx(&N) pow a * z)
        ==> complex_algebraic_integer(Cx(&N) pow (b + a) * z))`,
  CONJ_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[COMPLEX_POW_ADD] THENL
   [SUBST1_TAC(COMPLEX_RING
     `(Cx(&N) pow a * Cx(&N) pow b) * z =
      Cx(&N) pow b * Cx(&N) pow a * z`);
    SUBST1_TAC(COMPLEX_RING
     `(Cx(&N) pow b * Cx(&N) pow a) * z =
      Cx(&N) pow b * Cx(&N) pow a * z`)] THEN
  MATCH_MP_TAC(el 3 (CONJUNCTS COMPLEX_ALGEBRAIC_INTEGER_CLAUSES)) THEN
  ASM_SIMP_TAC[COMPLEX_ALGEBRAIC_INTEGER_POW;
               COMPLEX_ALGEBRAIC_INTEGER_CLAUSES]);;

(* ------------------------------------------------------------------------- *)
(* The peaked auxiliary form of weight divisible by 12: the exponents of the *)
(* peaked exponent theorem times N, and t so large that all orders are       *)
(* nonnegative. The order at i oo is m0 = ordv 1 0 + t > t, and at the cusps *)
(* that are not above 0 or i oo the order is at least m0 + 1.                *)
(* ------------------------------------------------------------------------- *)

let SIEGEL_UNIT_EXISTS_GAMMA1_PEAKED_AUXILIARY_FORM_TWELVE_DVD = prove
 (`!N. 2 <= N
       ==> ?w m0 a dl th.
              modular_form w (congruence_subgroup_1 N) th /\
              12 divides w /\ w < 12 * m0 /\ &0 < dl /\
              (!n. complex_algebraic_integer
                    (Cx(&N) pow a *
                     qcoefficient (&N) (modular_slash (&w) sl2_s th) n)) /\
              (!n. n < m0 ==> qcoefficient (&1) th n = Cx(&0)) /\
              ~(qcoefficient (&1) th m0 = Cx(&0)) /\
              complex_algebraic_integer
               (Cx(&N) pow a * inv(qcoefficient (&1) th m0)) /\
              (!n. complex_algebraic_integer
                    (Cx(&N) pow a * qcoefficient (&1) th n)) /\
              (!b. b IN group_carrier modular_group /\
                   ~(b IN congruence_subgroup_1 N) /\
                       ~(mat2_neg b IN congruence_subgroup_1 N) /\
                   (!j.
                    ~(ring_matrix_mul integer_ring
                      (ring_matrix_mul integer_ring b
                       (ring_mat2 (&1) j (&0) (&1)))
                                   (mat2_adj sl2_s) IN congruence_subgroup_1 N)
                                       /\
                        ~(mat2_neg(ring_matrix_mul integer_ring
                                   (ring_matrix_mul integer_ring b
                                    (ring_mat2 (&1) j (&0) (&1)))
                                            (mat2_adj sl2_s)) IN
                                                congruence_subgroup_1 N))
                   ==> ?M c. !z. c <= Im z
                                 ==> norm(modular_slash (&w) b th z) <=
                                     M * exp(--(&2 * pi * (&m0 + dl)) *
                                             Im z))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(N = 0)` ASSUME_TAC THENL
   [UNDISCH_TAC `2 <= N` THEN ARITH_TAC; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP SIEGEL_UNIT_EXISTS_PEAKED_EXPONENT) THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num->num->num`
   (X_CHOOSE_THEN `ordv:num->num->int`
     (CONJUNCTS_THEN2 (LABEL_TAC "ord") (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
         (LABEL_TAC "peak"))))))) THEN
  SUBGOAL_THEN
   `?t. !x y. x < N /\ y < N ==> &0 <= (ordv:num->num->int) x y + &t`
   (X_CHOOSE_THEN `t:num` (LABEL_TAC "t")) THENL
   [MP_TAC(ISPECL
     [`\p:num#num. num_of_int(abs((ordv:num->num->int) (FST p) (SND p)))`;
      `{x,y | x IN 0..N-1 /\ y IN 0..N-1}`] UPPER_BOUND_FINITE_SET) THEN
    SIMP_TAC[FINITE_PRODUCT; FINITE_NUMSEG] THEN
    REWRITE_TAC[FORALL_PAIR_THM; IN_ELIM_PAIR_THM; IN_NUMSEG; FST; SND;
                LE_0] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `t:num` THEN DISCH_TAC THEN
    MAP_EVERY X_GEN_TAC [`x:num`; `y:num`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`x:num`; `y:num`]) THEN
    ANTS_TAC THENL
     [MAP_EVERY UNDISCH_TAC [`(x:num) < N`; `(y:num) < N`] THEN ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[GSYM INT_OF_NUM_LE] THEN
    SIMP_TAC[INT_OF_NUM_OF_INT; INT_ABS_POS] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  REMOVE_THEN "ord" (fun th -> FIRST_ASSUM(fun th2 ->
    LABEL_TAC "sc" (MATCH_MP SIEGEL_ORDER_SCALED (CONJ th2 th)))) THEN
  ABBREV_TAC `k = num_of_int((ordv:num->num->int) 1 0)` THEN
  SUBGOAL_THEN `&k:int = ordv 1 0` ASSUME_TAC THENL
   [EXPAND_TAC "k" THEN MATCH_MP_TAC INT_OF_NUM_OF_INT THEN
    ASM_SIMP_TAC[INT_LT_IMP_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `0 < k` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM INT_OF_NUM_LT] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `real_of_int((ordv:num->num->int) 1 0) = &k` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM int_of_num_th] THEN AP_TERM_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `isum (0..N-1)
     (\r. isum (0..N-1)
       (\s. &(N * (m:num->num->num) r s) *
            (&6 * &r pow 2 - &6 * &N * &r + &N pow 2))) = &N * &k`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`N:num`; `\r s. N * (m:num->num->num) r s`]
      SIEGEL_ORDER_ID) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    USE_THEN "sc" (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[INTEGER_MATRIX_1_MAT2; RING_MAT2_COMPONENT] THEN
    SUBGOAL_THEN `(&1:int) rem &N = &1 /\ (&0:int) rem &N = &0`
     (fun th -> REWRITE_TAC[th; NUM_OF_INT_OF_NUM]) THEN
    REWRITE_TAC[INT_REM_ZERO] THEN MATCH_MP_TAC INT_REM_LT THEN
    REWRITE_TAC[INT_POS; INT_OF_NUM_LT] THEN UNDISCH_TAC `2 <= N` THEN
    ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`N:num`; `\r s. N * (m:num->num->num) r s`; `t:num`]
    SIEGEL_UNIT_EXISTS_MODULAR_FORM_GAMMA1_PROD_MUL_DELTA_POW) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[MULT_CLAUSES] THEN X_GEN_TAC `Bv:mat2` THEN DISCH_TAC THEN
    USE_THEN "sc" (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[GSYM INT_ADD_LDISTRIB] THEN MATCH_MP_TAC INT_LE_MUL THEN
    REWRITE_TAC[INT_POS] THEN USE_THEN "t" MATCH_MP_TAC THEN
    MP_TAC(SPECL [`N:num`; `(Bv:mat2)$1$1`] RESIDUE_NUM) THEN
    MP_TAC(SPECL [`N:num`; `(Bv:mat2)$2$1`] RESIDUE_NUM) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `th:complex->complex` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "dec")))) THEN
  MP_TAC(SPECL
   [`N:num`; `\r s. N * (m:num->num->num) r s`; `t:num`;
    `th:complex->complex`; `k + t:num`]
   SIEGEL_UNIT_QEXPANSION_ONE_COEFF_OF_PROD_MUL_DELTA_POW) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[MULT_CLAUSES; GSYM INT_OF_NUM_ADD; INT_ADD_LDISTRIB];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `a1:num` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL
   [`N:num`; `\r s. N * (m:num->num->num) r s`; `t:num`;
    `th:complex->complex`]
   SIEGEL_UNIT_ISINTEGRAL_QEXPANSION_SLASH_S_OF_PROD_MUL_DELTA) THEN
  REWRITE_TAC[] THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `a2:num`) THEN
  MAP_EVERY EXISTS_TAC
   [`12 * t`; `k + t:num`; `a1 + a2:num`; `&1`; `th:complex->complex`] THEN
  ASM_REWRITE_TAC[REAL_LT_01] THEN
  CONJ_TAC THENL [MESON_TAC[DIVIDES_RMUL; DIVIDES_REFL]; ALL_TAC] THEN
  CONJ_TAC THENL [UNDISCH_TAC `0 < k` THEN ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC(CONJUNCT2 ALGINT_POW_ADD) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC(CONJUNCT1 ALGINT_POW_ADD) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC(CONJUNCT1 ALGINT_POW_ADD) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `b:mat2` THEN STRIP_TAC THEN
  MP_TAC(SPECL [`N:num`; `b:mat2`] SIEGEL_PEAK_INDEX) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`N:num`; `(b:mat2)$1$1`] RESIDUE_NUM) THEN
  MP_TAC(SPECL [`N:num`; `(b:mat2)$2$1`] RESIDUE_NUM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  REMOVE_THEN "dec" (MP_TAC o SPEC `b:mat2`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `M:real` (X_CHOOSE_TAC `c:real`)) THEN
  MAP_EVERY EXISTS_TAC [`abs M`; `max c (&0)`] THEN
  X_GEN_TAC `z:complex` THEN REWRITE_TAC[REAL_MAX_LE] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REAL_ARITH `x <= a ==> n <= x ==> n <= a`) THEN
  MATCH_MP_TAC REAL_MUL_EXP_NEG_MONO THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[int_mul_th; int_of_num_th] THEN
  ASM_SIMP_TAC[REAL_FIELD `~(n = &0) ==> (n * r) / n = r`;
               REAL_OF_NUM_EQ] THEN
  REMOVE_THEN "peak" (MP_TAC o SPECL
   [`num_of_int((b:mat2)$1$1 rem &N)`; `num_of_int((b:mat2)$2$1 rem &N)`]) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[INT_LT_DISCRETE; int_le; int_add_th; int_of_num_th;
              GSYM REAL_OF_NUM_ADD] THEN
  ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The Eisenstein series of weight 3 for the classes mod N: 2 / (2 pi i)^3   *)
(* times a coefficient of width N and positive index is an algebraic integer *)
(* over N^3.                                                                 *)
(* ------------------------------------------------------------------------- *)

let CEXP_ROOT_OF_UNITY_ALGINT = prove
 (`!N x. ~(N = 0) /\ integer x
         ==> complex_algebraic_integer
              (cexp(Cx(&2) * Cx pi * ii * Cx x / Cx(&N))) /\
             complex_algebraic_integer
              (cexp(--(Cx(&2) * Cx pi * ii * Cx x / Cx(&N))))`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC COMPLEX_ALGEBRAIC_INTEGER_ROOT_OF_UNITY THEN
  EXISTS_TAC `N:num` THEN ASM_REWRITE_TAC[GSYM CEXP_N] THENL
   [SUBGOAL_THEN
     `Cx(&N) * Cx(&2) * Cx pi * ii * Cx x / Cx(&N) =
      Cx(&2) * Cx pi * ii * Cx x`
    SUBST1_TAC THENL
     [SUBGOAL_THEN `~(Cx(&N) = Cx(&0))` MP_TAC THENL
       [ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ]; CONV_TAC COMPLEX_FIELD];
      MATCH_MP_TAC CEXP_2_PI_II_INTEGER THEN ASM_REWRITE_TAC[]];
    SUBGOAL_THEN
     `Cx(&N) * --(Cx(&2) * Cx pi * ii * Cx x / Cx(&N)) =
      Cx(&2) * Cx pi * ii * Cx(--x)`
    SUBST1_TAC THENL
     [REWRITE_TAC[CX_NEG] THEN
      SUBGOAL_THEN `~(Cx(&N) = Cx(&0))` MP_TAC THENL
       [ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ]; CONV_TAC COMPLEX_FIELD];
      MATCH_MP_TAC CEXP_2_PI_II_INTEGER THEN
      ASM_SIMP_TAC[INTEGER_CLOSED]]]);;

let EIS_DIVISOR_SUM_ALGINT = prove
 (`!N k v0 v1 n.
     ~(N = 0) /\ ~(n = 0)
     ==> complex_algebraic_integer
          (vsum {d | d divides n}
            (\d. Cx(&d) pow (k - 1) *
                 ((if (&N:int) divides (&(n DIV d) - v0)
                   then cexp(Cx(&2) * Cx pi * ii *
                             Cx(&d * real_of_int v1) / Cx(&N))
                   else Cx(&0)) +
                  --Cx(&1) pow k *
                  (if (&N:int) divides (&(n DIV d) + v0)
                   then cexp(--(Cx(&2) * Cx pi * ii *
                                Cx(&d * real_of_int v1) / Cx(&N)))
                   else Cx(&0)))))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC COMPLEX_ALGEBRAIC_INTEGER_VSUM THEN
  ASM_SIMP_TAC[FINITE_DIVISORS] THEN X_GEN_TAC `d:num` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`N:num`; `&d * real_of_int v1`]
    CEXP_ROOT_OF_UNITY_ALGINT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MG_INTEGER_CLOSED_TAC; STRIP_TAC] THEN
  MATCH_MP_TAC(el 3 (CONJUNCTS COMPLEX_ALGEBRAIC_INTEGER_CLAUSES)) THEN
  CONJ_TAC THENL
   [SIMP_TAC[COMPLEX_ALGEBRAIC_INTEGER_POW;
             COMPLEX_ALGEBRAIC_INTEGER_CLAUSES];
    ALL_TAC] THEN
  MATCH_MP_TAC(el 2 (CONJUNCTS COMPLEX_ALGEBRAIC_INTEGER_CLAUSES)) THEN
  CONJ_TAC THENL
   [COND_CASES_TAC THEN ASM_REWRITE_TAC[COMPLEX_ALGEBRAIC_INTEGER_CLAUSES];
    ALL_TAC] THEN
  MATCH_MP_TAC(el 3 (CONJUNCTS COMPLEX_ALGEBRAIC_INTEGER_CLAUSES)) THEN
  CONJ_TAC THENL
   [MESON_TAC[COMPLEX_ALGEBRAIC_INTEGER_POW; COMPLEX_ALGEBRAIC_INTEGER_NEG;
              COMPLEX_ALGEBRAIC_INTEGER_CLAUSES];
    COND_CASES_TAC THEN
    ASM_REWRITE_TAC[COMPLEX_ALGEBRAIC_INTEGER_CLAUSES]]);;

let EIS3_SCALE_IDENTITY = prove
 (`!N vs. ~(N = 0)
          ==> Cx(&N) pow 3 *
              Cx(&2) / (Cx(&2) * Cx pi * ii) pow 3 *
              (--(Cx(&2) * Cx pi * ii)) pow 3 / (Cx(&2) * Cx(&N) pow 3) *
              vs = --vs`,
  REPEAT STRIP_TAC THEN MP_TAC II_NZ THEN
  SUBGOAL_THEN `~(Cx pi = Cx(&0)) /\ ~(Cx(&N) = Cx(&0))` MP_TAC THENL
   [ASM_REWRITE_TAC[CX_INJ; PI_NZ; REAL_OF_NUM_EQ];
    CONV_TAC COMPLEX_FIELD]);;

let EISLAT_CONG_QCOEFF_SCALED = prove
 (`!N v0 v1 n.
     ~(N = 0) /\ ~(n = 0)
     ==> complex_algebraic_integer
          (Cx(&N) pow 3 *
           Cx(&2) / (Cx(&2) * Cx pi * ii) pow 3 *
           qcoefficient (&N)
            (eislat 3 1
              (\m. if (&N:int) divides (m - v0) then Cx(&1) else Cx(&0))
              (\m. if (&N:int) divides (m - v1) then Cx(&1) else Cx(&0)))
            n)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`3`; `N:num`; `v0:int`; `v1:int`; `n:num`]
    EISLAT_CONG_QCOEFF_EQ) THEN
  ASM_REWRITE_TAC[LE_REFL] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPECL [`N:num`; `3`; `v0:int`; `v1:int`; `n:num`]
    EIS_DIVISOR_SUM_ALGINT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP COMPLEX_ALGEBRAIC_INTEGER_NEG) THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN CONV_TAC NUM_REDUCE_CONV THEN
  ASM_SIMP_TAC[EIS3_SCALE_IDENTITY]);;

(* ------------------------------------------------------------------------- *)
(* The constant term of the series for the class (0,1) is the sum of the     *)
(* inverse cubes of the integers d == 1 (mod N).                             *)
(* ------------------------------------------------------------------------- *)

let EIS_CUBE_CONSTANT_TERM = prove
 (`!N sv.
     ~(N = 0) /\
     zsums (\d. if (d == &1) (mod &N) then inv(Cx(real_of_int d) pow 3)
                else Cx(&0)) sv
     ==> family_sum (:int)
          (\j. inv((Cx(real_of_int(&1)) + Cx(&N) * Cx(real_of_int j))
                   pow 3)) = sv`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `fd = \d:int. if (d == &1) (mod &N) then inv(Cx(real_of_int d) pow 3)
                 else Cx(&0)` THEN
  SUBGOAL_THEN `family_summable (:int) (fd:int->complex)` ASSUME_TAC THENL
   [MP_TAC(SPECL
     [`3`; `\n:int. if (n == &1) (mod &N) then Cx(&1) else Cx(&0)`;
      `&0:int`; `ii`] EISLAT_ROW_USUMMABLE) THEN
    REWRITE_TAC[LE_REFL; IN_UPPER_HALFPLANE; IM_II; REAL_LT_01] THEN
    ANTS_TAC THENL
     [GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[COMPLEX_NORM_CX] THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN EXPAND_TAC "fd" THEN
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `d:int` THEN
    REWRITE_TAC[int_of_num_th; COMPLEX_MUL_LZERO; COMPLEX_ADD_LID] THEN
    COND_CASES_TAC THEN REWRITE_TAC[COMPLEX_MUL_LID; COMPLEX_MUL_LZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN `family_sum (:int) (fd:int->complex) = sv` ASSUME_TAC THENL
   [MATCH_MP_TAC ZSUMS_UNIQUE THEN EXISTS_TAC `fd:int->complex` THEN
    ASM_SIMP_TAC[USUM_ZSUM];
    ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN MATCH_MP_TAC FAMILY_SUM_UNIQUE THEN
  SUBGOAL_THEN
   `(\j. inv((Cx(real_of_int(&1)) + Cx(&N) * Cx(real_of_int j)) pow 3)) =
    (fd:int->complex) o (\j. &1 + &N * j)`
  SUBST1_TAC THENL
   [EXPAND_TAC "fd" THEN REWRITE_TAC[FUN_EQ_THM; o_THM] THEN
    X_GEN_TAC `j:int` THEN
    SUBGOAL_THEN `(&1 + &N * (j:int) == &1) (mod &N)`
     (fun th -> REWRITE_TAC[th]) THENL
     [SPEC_TAC(`&N:int`,`n:int`) THEN CONV_TAC INTEGER_RULE;
      REWRITE_TAC[int_add_th; int_mul_th; int_of_num_th; CX_ADD; CX_MUL]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\j:int. &1 + &N * j`; `(:int)`; `fd:int->complex`;
    `family_sum (:int) (fd:int->complex)`] FAMILY_SUMS_REINDEX) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[IN_UNIV; INT_EQ_ADD_LCANCEL; INT_EQ_MUL_LCANCEL;
                    INT_OF_NUM_EQ] THEN
    MESON_TAC[];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MP_TAC(ISPECL
   [`(:int)`; `IMAGE (\j:int. &1 + &N * j) (:int)`; `fd:int->complex`;
    `family_sum (:int) (fd:int->complex)`] FAMILY_SUMS_SUPERSET) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[SUBSET_UNIV; IN_UNIV; IN_IMAGE] THEN X_GEN_TAC `d:int` THEN
    EXPAND_TAC "fd" THEN REWRITE_TAC[] THEN COND_CASES_TAC THEN
    REWRITE_TAC[COMPLEX_VEC_0] THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [int_congruent]) THEN
    DISCH_THEN(X_CHOOSE_TAC `q:int`) THEN
    MATCH_MP_TAC(TAUT `p ==> ~p ==> r`) THEN EXISTS_TAC `q:int` THEN
    ASM_INT_ARITH_TAC;
    DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[USUMS_USUM]]);;

(* ------------------------------------------------------------------------- *)
(* The series of weight 3 for the class (0,1) is a modular form for          *)
(* Gamma_1(N) and has a q-expansion of width N; for a class (v0,v1) with N   *)
(* not dividing v0 all scaled coefficients are algebraic integers.           *)
(* ------------------------------------------------------------------------- *)

let EISLAT_CONG_EXPANSION = prove
 (`!N v0 v1.
     ~(N = 0)
     ==> !z. z IN upper_halfplane
             ==> ((\n. qcoefficient (&N)
                        (eislat 3 1
                          (\m. if (&N:int) divides (m - v0) then Cx(&1)
                               else Cx(&0))
                          (\m. if (&N:int) divides (m - v1) then Cx(&1)
                               else Cx(&0))) n *
                       nome (&N) z pow n) sums
                  eislat 3 1
                   (\m. if (&N:int) divides (m - v0) then Cx(&1) else Cx(&0))
                   (\m. if (&N:int) divides (m - v1) then Cx(&1) else Cx(&0))
                   z) (from 0)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC MODULAR_FORM_QEXPANSION_WIDTH THEN
  MAP_EVERY EXISTS_TAC [`3`; `principal_congruence_subgroup N`] THEN
  MP_TAC(SPECL [`3`; `N:num`; `v0:int`; `v1:int`]
    EISLAT_CONG_MODULAR_FORM) THEN
  ASM_REWRITE_TAC[LE_REFL] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1 th]) THEN CONJ_TAC THENL
   [UNDISCH_TAC `~(N = 0)` THEN ARITH_TAC;
    REWRITE_TAC[IN_GAMMAN] THEN CONJ_TAC THENL
     [INT_ARITH_TAC;
      SPEC_TAC(`&N:int`,`n:int`) THEN CONV_TAC INTEGER_RULE]]);;

let EIS3_INDEX_GAMMA1 = INTEGER_RULE
 `!n c d a b x:int.
        n divides c /\ (d == &1) (mod n)
        ==> (n divides (x - (&0 * a + &1 * c)) ==> n divides (x - &0)) /\
            (n divides (x - &0) ==> n divides (x - (&0 * a + &1 * c))) /\
            (n divides (x - (&0 * b + &1 * d)) ==> n divides (x - &1)) /\
            (n divides (x - &1) ==> n divides (x - (&0 * b + &1 * d)))`;;

let EIS3_GAMMA1_MODULAR_FORM = prove
 (`!N c0.
     ~(N = 0)
     ==> modular_form 3 (congruence_subgroup_1 N)
          (\z. c0 *
               eislat 3 1
                (\m. if (&N:int) divides (m - &0) then Cx(&1) else Cx(&0))
                (\m. if (&N:int) divides (m - &1) then Cx(&1) else Cx(&0))
                z)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`3`; `N:num`; `&0:int`; `&1:int`]
    EISLAT_CONG_MODULAR_FORM) THEN
  ASM_REWRITE_TAC[LE_REFL] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (MP_TAC o SPEC `c0:complex` o MATCH_MP MODULAR_FORM_CMUL)
   (LABEL_TAC "sl")) THEN
  REWRITE_TAC[MODULAR_FORM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (K ALL_TAC) ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[SLASH_CMUL; ETA_AX] THEN
  REWRITE_TAC[FORALL_MAT2; IN_GAMMA1] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`; `z:complex`] THEN
  STRIP_TAC THEN AP_TERM_TAC THEN
  REMOVE_THEN "sl" (MP_TAC o SPECL [`(ring_mat2 a b c d:mat2)`; `z:complex`])
  THEN
  ASM_REWRITE_TAC[IN_MODULAR_GROUP_MAT2; RING_MAT2_COMPONENT] THEN
  DISCH_THEN SUBST1_TAC THEN AP_THM_TAC THEN BINOP_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:int` THEN
  AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  MP_TAC(SPECL [`&N:int`; `c:int`; `d:int`; `a:int`; `b:int`; `x:int`]
    EIS3_INDEX_GAMMA1) THEN
  ASM_REWRITE_TAC[] THEN SMT_TAC[]);;

let EIS3_SCALED_COEFF_ALGINT = prove
 (`!N v0 v1 n.
     ~(N = 0) /\ ~((&N:int) divides v0)
     ==> complex_algebraic_integer
          (Cx(&N) pow 3 *
           Cx(&2) / (Cx(&2) * Cx pi * ii) pow 3 *
           qcoefficient (&N)
            (eislat 3 1
              (\m. if (&N:int) divides (m - v0) then Cx(&1) else Cx(&0))
              (\m. if (&N:int) divides (m - v1) then Cx(&1) else Cx(&0)))
            n)`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `n = 0` THENL
   [MP_TAC(SPECL [`3`; `N:num`; `v0:int`; `v1:int`; `n:num`]
      EISLAT_CONG_QCOEFF_EQ) THEN
    ASM_REWRITE_TAC[LE_REFL] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[COMPLEX_MUL_RZERO; COMPLEX_ALGEBRAIC_INTEGER_CLAUSES];
    MATCH_MP_TAC EISLAT_CONG_QCOEFF_SCALED THEN ASM_REWRITE_TAC[]]);;

let SIEGEL_UNIT_EXISTS_GAMMA1_WEIGHT_THREE_INTEGRAL_QEXPANSION = prove
 (`!N. 3 <= N
       ==> ?ef a.
              modular_form 3 (congruence_subgroup_1 N) ef /\
              (!n. complex_algebraic_integer
                    (Cx(&N) pow a * qcoefficient (&1) ef n)) /\
              ~(qcoefficient (&1) ef 0 = Cx(&0)) /\
              complex_algebraic_integer
               (Cx(&N) pow a * inv(qcoefficient (&1) ef 0)) /\
              (!n. complex_algebraic_integer
                    (Cx(&N) pow a *
                     qcoefficient (&N) (modular_slash (&3) sl2_s ef) n))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(N = 0)` ASSUME_TAC THENL
   [UNDISCH_TAC `3 <= N` THEN ARITH_TAC; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP
    TSUM_INV_CUBE_CONGR_ONE_NE_ZERO_AND_EXISTS_ISINTEGRAL) THEN
  DISCH_THEN(X_CHOOSE_THEN `sv:complex` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `a0:num` STRIP_ASSUME_TAC)))) THEN
  ABBREV_TAC `c0 = Cx(&2) / (Cx(&2) * Cx pi * ii) pow 3` THEN
  ABBREV_TAC
   `g01 = eislat 3 1
           (\m. if (&N:int) divides (m - &0) then Cx(&1) else Cx(&0))
           (\m. if (&N:int) divides (m - &1) then Cx(&1) else Cx(&0))` THEN
  ABBREV_TAC
   `g10 = eislat 3 1
           (\m. if (&N:int) divides
                     (m - (&0 * sl2_s$1$1 + &1 * sl2_s$2$1))
                then Cx(&1) else Cx(&0))
           (\m. if (&N:int) divides
                     (m - (&0 * sl2_s$1$2 + &1 * sl2_s$2$2))
                then Cx(&1) else Cx(&0))` THEN
  SUBGOAL_THEN `~(c0 = Cx(&0))` ASSUME_TAC THENL
   [EXPAND_TAC "c0" THEN
    REWRITE_TAC[COMPLEX_DIV_EQ_0; COMPLEX_POW_EQ_0; COMPLEX_ENTIRE; CX_INJ;
                II_NZ; PI_NZ; REAL_OF_NUM_EQ; ARITH_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `modular_form 3 (congruence_subgroup_1 N)
       (\z. c0 * (g01:complex->complex) z)`
  ASSUME_TAC THENL
   [EXPAND_TAC "g01" THEN MATCH_MP_TAC EIS3_GAMMA1_MODULAR_FORM THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[] o
    MATCH_MP MODULAR_FORM_GAMMA1_BASIC) THEN
  SUBGOAL_THEN
   `qcoefficient (&N) (\z. c0 * (g01:complex->complex) z) =
    \n. c0 * qcoefficient (&N) g01 n`
  ASSUME_TAC THENL
   [MATCH_MP_TAC QCOEFF_CMUL THEN ASM_REWRITE_TAC[REAL_OF_NUM_LT; LT_NZ] THEN
    EXPAND_TAC "g01" THEN MATCH_MP_TAC EISLAT_CONG_EXPANSION THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. qcoefficient (&1) (\z. c0 * (g01:complex->complex) z) n =
        c0 * qcoefficient (&N) g01 (N * n)`
  ASSUME_TAC THENL
   [X_GEN_TAC `n:num` THEN
    MP_TAC(ISPECL [`\z. c0 * (g01:complex->complex) z`; `N:num`; `N * n:num`]
      QCOEFF_WIDTH_PERIODIC) THEN
    ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[DIVIDES_RMUL; DIVIDES_REFL; DIV_MULT] THEN
    DISCH_THEN(ACCEPT_TAC o SYM);
    ALL_TAC] THEN
  SUBGOAL_THEN `qcoefficient (&N) (g01:complex->complex) 0 =
      sv` ASSUME_TAC THENL
   [MP_TAC(SPECL [`3`; `N:num`; `&0:int`; `&1:int`; `0`]
      EISLAT_CONG_QCOEFF_EQ) THEN
    ASM_REWRITE_TAC[LE_REFL; INT_DIVIDES_0] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC EIS_CUBE_CONSTANT_TERM THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN upper_halfplane
        ==> modular_slash (&3) sl2_s (g01:complex->complex) z =
            (g10:complex->complex) z`
  ASSUME_TAC THENL
   [MP_TAC(SPECL [`3`; `N:num`; `&0:int`; `&1:int`]
      EISLAT_CONG_MODULAR_FORM) THEN
    ASM_REWRITE_TAC[LE_REFL] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
    DISCH_THEN(fun th ->
      X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      MP_TAC(SPECL [`sl2_s`; `z:complex`] th)) THEN
    ASM_REWRITE_TAC[MAT2_S_IN_SL2Z];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN upper_halfplane
        ==>
        ((\n. qcoefficient (&N) (g10:complex->complex) n * nome (&N) z pow n)
             sums g10 z) (from 0)`
  ASSUME_TAC THENL
   [EXPAND_TAC "g10" THEN MATCH_MP_TAC EISLAT_CONG_EXPANSION THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `qcoefficient (&N)
       (modular_slash (&3) sl2_s (\z. c0 * (g01:complex->complex) z))
       =
    \n. c0 * qcoefficient (&N) (g10:complex->complex) n`
  ASSUME_TAC THENL
   [MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `qcoefficient (&N) (\z. c0 * (g10:complex->complex) z)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN
      X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      REWRITE_TAC[SLASH_CMUL] THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC QCOEFF_CMUL THEN ASM_REWRITE_TAC[REAL_OF_NUM_LT; LT_NZ]];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`\z. c0 * (g01:complex->complex) z`; `a0 + 3`] THEN
  ASM_REWRITE_TAC[MULT_CLAUSES; COMPLEX_ENTIRE] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `n:num` THEN ASM_CASES_TAC `n = 0` THENL
     [ASM_REWRITE_TAC[MULT_CLAUSES] THEN
      MATCH_MP_TAC(CONJUNCT1 ALGINT_POW_ADD) THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC(CONJUNCT2 ALGINT_POW_ADD) THEN EXPAND_TAC "g01" THEN
      EXPAND_TAC "c0" THEN MATCH_MP_TAC EISLAT_CONG_QCOEFF_SCALED THEN
      ASM_REWRITE_TAC[MULT_EQ_0]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC(CONJUNCT1 ALGINT_POW_ADD) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `n:num` THEN MATCH_MP_TAC(CONJUNCT2 ALGINT_POW_ADD) THEN
  EXPAND_TAC "g10" THEN EXPAND_TAC "c0" THEN
  MATCH_MP_TAC EIS3_SCALED_COEFF_ALGINT THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[sl2_s; RING_MAT2_COMPONENT; INT_MUL_LZERO; INT_MUL_LID;
              INT_ADD_LID; GSYM num_divides; DIVIDES_ONE] THEN
  UNDISCH_TAC `3 <= N` THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The peaked auxiliary form in every parity of the weight: for odd k the    *)
(* form of weight divisible by 12 times the series of weight 3.              *)
(* ------------------------------------------------------------------------- *)

let GAMMA1_SLASH_QEXPANSION = prove
 (`!k N f Av.
     ~(N = 0) /\ modular_form k (congruence_subgroup_1 N) f /\
         Av IN group_carrier modular_group
     ==> !z. z IN upper_halfplane
             ==>
             ((\n. qcoefficient (&N) (modular_slash (&k) Av f) n *
               nome (&N) z pow n)
                  sums modular_slash (&k) Av f z) (from 0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[MODULAR_FORM] THEN STRIP_TAC THEN
  MATCH_MP_TAC QCOEFF THEN ASM_SIMP_TAC[REAL_OF_NUM_LT; LT_NZ] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC HOLOMORPHIC_ON_SLASH THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `Av IN group_carrier modular_group` THEN
    SIMP_TAC[MODULAR_GROUP_CARRIER; IN_ELIM_THM; INT_LT_01];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC SLASH_PERIODIC_GAMMAN THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPEC `N:num` GAMMAN_SUBSET_GAMMA1) THEN REWRITE_TAC[SUBSET] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let CAUCHY_ALGINT_SCALED = prove
 (`!N a1 a2 (u:num->complex) (v:num->complex).
     (!n. complex_algebraic_integer(Cx(&N) pow a1 * u n)) /\
     (!n. complex_algebraic_integer(Cx(&N) pow a2 * v n))
     ==> !n. complex_algebraic_integer
              (Cx(&N) pow (a1 + a2) * vsum(0..n) (\i. u i * v(n - i)))`,
  REPEAT STRIP_TAC THEN
  SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; FINITE_NUMSEG] THEN
  MATCH_MP_TAC COMPLEX_ALGEBRAIC_INTEGER_VSUM THEN
  REWRITE_TAC[FINITE_NUMSEG] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  REWRITE_TAC[COMPLEX_POW_ADD] THEN
  SUBST1_TAC(COMPLEX_RING
   `(Cx(&N) pow a1 * Cx(&N) pow a2) * (u:num->complex) i * v(n - i) =
    (Cx(&N) pow a1 * u i) * (Cx(&N) pow a2 * v(n - i))`) THEN
  MATCH_MP_TAC(el 3 (CONJUNCTS COMPLEX_ALGEBRAIC_INTEGER_CLAUSES)) THEN
  ASM_REWRITE_TAC[]);;

let PEAKED_FORM_MUL = prove
 (`!N w1 w2 a1 a2 m0 th1 ef.
     ~(N = 0) /\
     modular_form w1 (congruence_subgroup_1 N) th1 /\
         modular_form w2 (congruence_subgroup_1 N) ef /\
     (!n. complex_algebraic_integer
           (Cx(&N) pow a1 *
            qcoefficient (&N) (modular_slash (&w1) sl2_s th1) n)) /\
     (!n. n < m0 ==> qcoefficient (&1) th1 n = Cx(&0)) /\
     ~(qcoefficient (&1) th1 m0 = Cx(&0)) /\
     complex_algebraic_integer(Cx(&N) pow a1 * inv(qcoefficient (&1) th1 m0))
         /\
     (!n. complex_algebraic_integer(Cx(&N) pow a1 * qcoefficient (&1) th1 n))
         /\
     (!n. complex_algebraic_integer(Cx(&N) pow a2 * qcoefficient (&1) ef n)) /\
     ~(qcoefficient (&1) ef 0 = Cx(&0)) /\
     complex_algebraic_integer(Cx(&N) pow a2 * inv(qcoefficient (&1) ef 0)) /\
     (!n. complex_algebraic_integer
           (Cx(&N) pow a2 *
            qcoefficient (&N) (modular_slash (&w2) sl2_s ef) n))
     ==> modular_form (w1 + w2) (congruence_subgroup_1 N) (\z. th1 z * ef z) /\
         (!n. complex_algebraic_integer
               (Cx(&N) pow (a1 + a2) *
                qcoefficient (&N)
                 (modular_slash (&(w1 + w2)) sl2_s (\z. th1 z * ef z)) n)) /\
         (!n. n < m0 ==> qcoefficient (&1) (\z. th1 z * ef z) n = Cx(&0)) /\
         ~(qcoefficient (&1) (\z. th1 z * ef z) m0 = Cx(&0)) /\
         complex_algebraic_integer
          (Cx(&N) pow (a1 + a2) *
           inv(qcoefficient (&1) (\z. th1 z * ef z) m0)) /\
         (!n. complex_algebraic_integer
               (Cx(&N) pow (a1 + a2) *
                qcoefficient (&1) (\z. th1 z * ef z) n))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `qcoefficient (&1) (\z. (th1:complex->complex) z * ef z) =
    \n. vsum(0..n)
        (\i. qcoefficient (&1) th1 i * qcoefficient (&1) ef (n - i))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC QCOEFF_MUL THEN REWRITE_TAC[REAL_LT_01] THEN CONJ_TAC THEN
    MATCH_MP_TAC MODULAR_FORM_QEXPANSION_WIDTH THENL
     [MAP_EVERY EXISTS_TAC [`w1:num`; `congruence_subgroup_1 N`];
      MAP_EVERY EXISTS_TAC [`w2:num`; `congruence_subgroup_1 N`]] THEN
    ASM_REWRITE_TAC[LE_REFL; CONGRUENCE_SUBGROUP_1_TRANSLATION];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`qcoefficient (&1) (th1:complex->complex)`;
    `qcoefficient (&1) (ef:complex->complex)`; `m0:num`; `0`]
   VSUM_CAUCHY_LOW) THEN
  ASM_REWRITE_TAC[LT; ADD_CLAUSES] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `qcoefficient (&N)
     (modular_slash (&(w1 + w2)) sl2_s (\z. (th1:complex->complex) z * ef z)) =
    \n. vsum(0..n) (\i. qcoefficient (&N) (modular_slash (&w1) sl2_s th1) i *
                        qcoefficient (&N) (modular_slash (&w2) sl2_s ef)
                            (n - i))`
  ASSUME_TAC THENL
   [REWRITE_TAC[SLASH_PRODUCT] THEN MATCH_MP_TAC QCOEFF_MUL THEN
    ASM_REWRITE_TAC[REAL_OF_NUM_LT; LT_NZ] THEN CONJ_TAC THEN
    MATCH_MP_TAC GAMMA1_SLASH_QEXPANSION THEN
    ASM_REWRITE_TAC[MAT2_S_IN_SL2Z];
    ALL_TAC] THEN
  ASM_SIMP_TAC[MODULAR_FORM_PRODUCT; CAUCHY_ALGINT_SCALED;
               COMPLEX_ENTIRE] THEN
  REWRITE_TAC[COMPLEX_POW_ADD; COMPLEX_INV_MUL] THEN
  ONCE_REWRITE_TAC[COMPLEX_RING
   `(p * q) * x * y:complex = (p * x) * q * y`] THEN
  MATCH_MP_TAC(el 3 (CONJUNCTS COMPLEX_ALGEBRAIC_INTEGER_CLAUSES)) THEN
  ASM_REWRITE_TAC[]);;

let SLASH_PRODUCT_DECAY = prove
 (`!N w1 w2 th1 ef b rate.
     modular_form w2 (congruence_subgroup_1 N) ef /\
         b IN group_carrier modular_group /\
     (?M c. !z. c <= Im z
                ==> norm(modular_slash (&w1) b th1 z) <=
                    M * exp(--rate * Im z))
     ==> ?M c. !z. c <= Im z
                   ==> norm(modular_slash (&(w1 + w2)) b (\z. th1 z * ef z) z)
                       <=
                       M * exp(--rate * Im z)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[MODULAR_FORM] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `b:mat2`) THEN
  ASM_REWRITE_TAC[BOUNDED_AT_INFINITY_ALT] THEN
  DISCH_THEN(X_CHOOSE_THEN `B2:real` (X_CHOOSE_TAC `c2:real`)) THEN
  MAP_EVERY EXISTS_TAC [`M * abs B2`; `max c c2`] THEN
  X_GEN_TAC `z:complex` THEN REWRITE_TAC[REAL_MAX_LE] THEN STRIP_TAC THEN
  REWRITE_TAC[SLASH_PRODUCT; COMPLEX_NORM_MUL] THEN
  ONCE_REWRITE_TAC[REAL_ARITH `(m * b) * e:real = (m * e) * b`] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_SIMP_TAC[NORM_POS_LE] THEN
  MATCH_MP_TAC(REAL_ARITH `x <= b ==> x <= abs b`) THEN ASM_SIMP_TAC[]);;

let EXISTS_GAMMA1_PEAKED_AUXILIARY_FORM = prove
 (`!N k. 2 <= N /\ (ODD k ==> 3 <= N)
         ==> ?w m0 a dl th.
                modular_form w (congruence_subgroup_1 N) th /\
                EVEN(k + w) /\ w < 12 * m0 /\ &0 < dl /\
                (!n. complex_algebraic_integer
                      (Cx(&N) pow a *
                       qcoefficient (&N) (modular_slash (&w) sl2_s th) n)) /\
                (!n. n < m0 ==> qcoefficient (&1) th n = Cx(&0)) /\
                ~(qcoefficient (&1) th m0 = Cx(&0)) /\
                complex_algebraic_integer
                 (Cx(&N) pow a * inv(qcoefficient (&1) th m0)) /\
                (!n. complex_algebraic_integer
                      (Cx(&N) pow a * qcoefficient (&1) th n)) /\
                (!b. b IN group_carrier modular_group /\
                     ~(b IN congruence_subgroup_1 N) /\
                         ~(mat2_neg b IN congruence_subgroup_1 N) /\
                     (!j.
                      ~(ring_matrix_mul integer_ring
                        (ring_matrix_mul integer_ring b
                         (ring_mat2 (&1) j (&0) (&1)))
                                     (mat2_adj sl2_s) IN
                                         congruence_subgroup_1 N) /\
                          ~(mat2_neg(ring_matrix_mul integer_ring
                                     (ring_matrix_mul integer_ring b
                                      (ring_mat2 (&1) j (&0) (&1)))
                                              (mat2_adj sl2_s))
                            IN congruence_subgroup_1 N))
                     ==> ?M c. !z. c <= Im z
                                   ==> norm(modular_slash (&w) b th z) <=
                                       M * exp(--(&2 * pi * (&m0 + dl)) *
                                               Im z))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP
    SIEGEL_UNIT_EXISTS_GAMMA1_PEAKED_AUXILIARY_FORM_TWELVE_DVD) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`w1:num`; `m0:num`; `a1:num`; `dl:real`; `th1:complex->complex`] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `q:num` SUBST_ALL_TAC o
    GEN_REWRITE_RULE I [divides]) THEN
  ASM_CASES_TAC `EVEN k` THENL
   [MAP_EVERY EXISTS_TAC
     [`12 * q`; `m0:num`; `a1:num`; `dl:real`; `th1:complex->complex`] THEN
    ASM_REWRITE_TAC[EVEN_ADD; EVEN_MULT; ARITH];
    ALL_TAC] THEN
  SUBGOAL_THEN `3 <= N` ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[GSYM NOT_EVEN];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP
    SIEGEL_UNIT_EXISTS_GAMMA1_WEIGHT_THREE_INTEGRAL_QEXPANSION) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`ef:complex->complex`; `a2:num`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`N:num`; `12 * q`; `3`; `a1:num`; `a2:num`; `m0:num`;
    `th1:complex->complex`; `ef:complex->complex`] PEAKED_FORM_MUL) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [UNDISCH_TAC `2 <= N` THEN ARITH_TAC; STRIP_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`12 * q + 3`; `m0:num`; `a1 + a2:num`; `dl:real`;
    `\z. (th1:complex->complex) z * ef z`] THEN
  ASM_REWRITE_TAC[EVEN_ADD; EVEN_MULT; ARITH] THEN CONJ_TAC THENL
   [UNDISCH_TAC `12 * q < 12 * m0` THEN
    REWRITE_TAC[LT_MULT_LCANCEL; ARITH_EQ] THEN ARITH_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `b:mat2` THEN STRIP_TAC THEN
  MATCH_MP_TAC SLASH_PRODUCT_DECAY THEN EXISTS_TAC `N:num` THEN
  ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[]);;

the_interface := mg_siegel_forms_saved_interface;;
type_invention_error := mg_siegel_forms_saved_tie;;
