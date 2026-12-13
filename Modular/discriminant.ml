(* ========================================================================= *)
(* The modular discriminant, the cusp form of weight 12 and level one; with  *)
(* the definition and the first properties of the Dedekind eta function.     *)
(*                                                                           *)
(*   modular_eta_log z =                                                     *)
(*     Cx pi * ii * z / Cx(&12) +                                            *)
(*     infsum (from 1) (\n. clog(Cx(&1) - nome (&1) z pow n))                *)
(*   modular_eta z = cexp(modular_eta_log z)                                 *)
(*   modular_discriminant z = modular_eta z pow 24                           *)
(*                                                                           *)
(* The discriminant is defined as the 24th power of the eta function, so     *)
(* this file holds the definition of eta and its first properties too        *)
(* (MODULAR_ETA_EULER_FUNCTION, MODULAR_ETA_NONZERO, MODULAR_ETA_POW_24);    *)
(* the theory of the eta function is in Modular/eta.ml. For z in the upper   *)
(* half-plane, with q = exp(2 pi i z), the two functions have their product  *)
(* forms                                                                     *)
(*   eta(z) = exp(pi i z / 12) prod_{n >= 1} (1 - q^n)                       *)
(*   Delta(z) = q prod_{n >= 1} (1 - q^n)^24                                 *)
(* in terms of Euler's function (Multivariate/qseries.ml):                   *)
(* MODULAR_ETA_EULER_FUNCTION and MODULAR_DISCRIMINANT_EULER_FUNCTION. The   *)
(* definitions are exponentials, and not the products themselves, so that    *)
(* the two functions have no zero at any complex number                      *)
(* (MODULAR_ETA_NONZERO, MODULAR_DISCRIMINANT_NONZERO): the products         *)
(* converge only in the upper half-plane, and at a rational real point,      *)
(* where q is a root of unity, the partial products vanish from some index   *)
(* on.                                                                       *)
(*                                                                           *)
(* Main results, for z in the upper half-plane where nothing else is said:   *)
(*   MODULAR_DISCRIMINANT_NOME_CEXP: for all complex z, Delta(z) is q times  *)
(*     the exponential of 24 times the sum of the clog(1 - q^n);             *)
(*   HAS_COMPLEX_DERIVATIVE_MODULAR_DISCRIMINANT: the derivative of Delta    *)
(*     is 2 pi i E_2(z) Delta(z), where E_2 = eisenstein_e 2 is the          *)
(*     Eisenstein series of weight 2; so Delta is holomorphic                *)
(*     (HOLOMORPHIC_ON_MODULAR_DISCRIMINANT);                                *)
(*   MODULAR_DISCRIMINANT_PERIODIC: Delta(z + 1) = Delta(z), for every z;    *)
(*   MODULAR_DISCRIMINANT_QSERIES: Delta(z) is the sum over n >= 0 of        *)
(*     qcoefficient (&1) modular_discriminant n * q^n; the coefficients are  *)
(*     the Taylor coefficients at 0 of the function q euler_function(q)^24   *)
(*     (QCOEFFICIENT_MODULAR_DISCRIMINANT), they are 0 for n = 0 and 1 for   *)
(*     n = 1, and Delta(z) tends to 0 and Delta(z) / q to 1 at +i oo         *)
(*     (LIM_MODULAR_DISCRIMINANT, LIM_MODULAR_DISCRIMINANT_DIV_NOME);        *)
(*   MODULAR_DISCRIMINANT_INVERSION, MODULAR_DISCRIMINANT_FRACTIONAL_LINEAR: *)
(*     Delta(-1/z) = z^12 Delta(z), and for all matrices of the modular      *)
(*     group Delta((a z + b) / (c z + d)) = (c z + d)^12 Delta(z);           *)
(*   MODULAR_DISCRIMINANT_CUSP_FORM: Delta belongs to                        *)
(*     cusp_forms (&12) (group_carrier modular_group).                       *)
(*                                                                           *)
(* Method. The logarithmic derivative of Euler's function, multiplied by q,  *)
(* is minus the power series of the divisor sums                             *)
(* (COMPLEX_DERIVATIVE_EULER_FUNCTION_DIVISOR_SUM), which gives the          *)
(* logarithmic derivative 2 pi i E_2 of Delta. By the law of E_2             *)
(* (EISENSTEIN_E_2_INVERSION in Modular/eisenstein.ml) the                   *)
(* functions Delta(-1/z) and z^12 Delta(z) have the same logarithmic         *)
(* derivative, so their quotient is constant on the connected upper          *)
(* half-plane, and it is 1 at z = i. The expansion in powers of q is the     *)
(* Taylor series of q euler_function(q)^24 on the unit disc, and it gives    *)
(* the cusp form property by CUSP_FORMS_LEVEL_ONE_QSERIES.                   *)
(* ========================================================================= *)

needs "Modular/eisenstein.ml";;
needs "Multivariate/qseries.ml";;

prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* The definitions, the product formulas, nonvanishing and periodicity.      *)
(* ------------------------------------------------------------------------- *)

let modular_eta_log = new_definition
 `modular_eta_log z =
        Cx pi * ii * z / Cx(&12) +
        infsum (from 1) (\n. clog(Cx(&1) - nome (&1) z pow n))`;;

let modular_eta = new_definition
 `modular_eta z = cexp(modular_eta_log z)`;;

let modular_discriminant = new_definition
 `modular_discriminant z = modular_eta z pow 24`;;

let MODULAR_ETA_EULER_FUNCTION = prove
 (`!z. &0 < Im z
       ==> modular_eta z =
           cexp(Cx pi * ii * z / Cx(&12)) * euler_function(nome (&1) z)`,
  SIMP_TAC[modular_eta; modular_eta_log; CEXP_ADD; EULER_FUNCTION_CEXP;
           NORM_NOME_LT_1; REAL_LT_01]);;

let MODULAR_DISCRIMINANT_EULER_FUNCTION = prove
 (`!z. &0 < Im z
       ==> modular_discriminant z =
           nome (&1) z * euler_function(nome (&1) z) pow 24`,
  SIMP_TAC[modular_discriminant; MODULAR_ETA_EULER_FUNCTION; COMPLEX_POW_MUL;
           GSYM CEXP_N; nome] THEN
  REPEAT STRIP_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  CONV_TAC COMPLEX_FIELD);;

let MODULAR_DISCRIMINANT_NOME_CEXP = prove
 (`!z. modular_discriminant z =
       nome (&1) z *
       cexp(Cx(&24) *
            infsum (from 1) (\n. clog(Cx(&1) - nome (&1) z pow n)))`,
  GEN_TAC THEN
  REWRITE_TAC[modular_discriminant; modular_eta; modular_eta_log; CEXP_ADD;
              COMPLEX_POW_MUL; GSYM CEXP_N; nome] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  CONV_TAC COMPLEX_FIELD);;

let MODULAR_ETA_NONZERO = prove
 (`!z. ~(modular_eta z = Cx(&0))`,
  REWRITE_TAC[modular_eta; CEXP_NZ]);;

let MODULAR_ETA_POW_24 = prove
 (`!z. modular_eta z pow 24 = modular_discriminant z`,
  REWRITE_TAC[modular_discriminant]);;

let MODULAR_DISCRIMINANT_NONZERO = prove
 (`!z. ~(modular_discriminant z = Cx(&0))`,
  REWRITE_TAC[modular_discriminant; COMPLEX_POW_EQ_0; MODULAR_ETA_NONZERO]);;

let MODULAR_DISCRIMINANT_PERIODIC = prove
 (`!z. modular_discriminant(z + Cx(&1)) = modular_discriminant z`,
  SIMP_TAC[MODULAR_DISCRIMINANT_NOME_CEXP; NOME_ADD_PERIOD; REAL_OF_NUM_EQ;
           ARITH_EQ]);;

let HAS_COMPLEX_DERIVATIVE_MODULAR_DISCRIMINANT = prove
 (`!z. &0 < Im z
       ==> (modular_discriminant has_complex_derivative
            Cx(&2) * Cx pi * ii * eisenstein_e 2 z *
            modular_discriminant z) (at z)`,
  let lemma = prove
   (`!z. eisenstein_e 2 z =
         Cx(&1) -
         Cx(&24) *
         infsum (from 1) (\n. Cx(&(divisor_sum 1 n)) * nome (&1) z pow n)`,
    GEN_TAC THEN REWRITE_TAC[eisenstein_e] THEN
    CONV_TAC(ONCE_DEPTH_CONV BERNOULLI_CONV) THEN
    CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
    REFL_TAC) in
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `norm(nome (&1) z) < &1` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NORM_NOME_LT_1; REAL_LT_01]; ALL_TAC] THEN
  MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_TRANSFORM_WITHIN_OPEN THEN
  MAP_EVERY EXISTS_TAC
   [`\z. nome (&1) z * euler_function(nome (&1) z) pow 24`;
    `upper_halfplane`] THEN
  ASM_SIMP_TAC[OPEN_UPPER_HALFPLANE; IN_UPPER_HALFPLANE;
               MODULAR_DISCRIMINANT_EULER_FUNCTION] THEN
  MP_TAC(ISPECL
   [`nome (&1)`; `Cx(&2) * Cx pi * ii / Cx(&1) * nome (&1) z`;
    `\z. euler_function(nome (&1) z) pow 24`;
    `Cx(&24) * euler_function(nome (&1) z) pow 23 *
     complex_derivative euler_function (nome (&1) z) *
     Cx(&2) * Cx pi * ii / Cx(&1) * nome (&1) z`;
    `z:complex`] HAS_COMPLEX_DERIVATIVE_MUL_AT) THEN
  REWRITE_TAC[HAS_COMPLEX_DERIVATIVE_NOME] THEN ANTS_TAC THENL
   [MP_TAC(ISPECL
     [`\z. euler_function(nome (&1) z)`;
      `complex_derivative euler_function (nome (&1) z) *
       Cx(&2) * Cx pi * ii / Cx(&1) * nome (&1) z`;
      `z:complex`; `24`] HAS_COMPLEX_DERIVATIVE_POW_AT) THEN
    CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    MP_TAC(ISPECL
     [`nome (&1)`; `euler_function`;
      `Cx(&2) * Cx pi * ii / Cx(&1) * nome (&1) z`;
      `complex_derivative euler_function (nome (&1) z)`; `z:complex`]
     COMPLEX_DIFF_CHAIN_AT) THEN
    REWRITE_TAC[o_DEF; HAS_COMPLEX_DERIVATIVE_NOME] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[HAS_COMPLEX_DERIVATIVE_DIFFERENTIABLE] THEN
    ASM_SIMP_TAC[COMPLEX_DIFFERENTIABLE_AT_EULER_FUNCTION];
    ALL_TAC] THEN
  MATCH_MP_TAC(MESON[]
   `d = d' ==> (f has_complex_derivative d) net
               ==> (f has_complex_derivative d') net`) THEN
  MP_TAC(SPEC `nome (&1) z` COMPLEX_DERIVATIVE_EULER_FUNCTION_DIVISOR_SUM) THEN
  ASM_REWRITE_TAC[lemma; COMPLEX_DIV_1] THEN
  CONV_TAC COMPLEX_RING);;

let HOLOMORPHIC_ON_MODULAR_DISCRIMINANT = prove
 (`modular_discriminant holomorphic_on upper_halfplane`,
  SIMP_TAC[HOLOMORPHIC_ON_OPEN; OPEN_UPPER_HALFPLANE; IN_UPPER_HALFPLANE] THEN
  MESON_TAC[HAS_COMPLEX_DERIVATIVE_MODULAR_DISCRIMINANT]);;

(* ------------------------------------------------------------------------- *)
(* The expansion in powers of the nome, and the behaviour at +i oo.          *)
(* ------------------------------------------------------------------------- *)

let MODULAR_DISCRIMINANT_POWER_SERIES = prove
 (`!z. &0 < Im z
       ==> ((\n. higher_complex_derivative n
                   (\q. q * euler_function q pow 24) (Cx(&0)) /
                 Cx(&(FACT n)) * nome (&1) z pow n)
            sums modular_discriminant z) (from 0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\q. q * euler_function q pow 24`; `Cx(&0)`; `nome (&1) z`; `&1`]
   HOLOMORPHIC_POWER_SERIES) THEN
  ASM_SIMP_TAC[COMPLEX_IN_BALL_0; NORM_NOME_LT_1; REAL_LT_01;
               COMPLEX_SUB_RZERO; MODULAR_DISCRIMINANT_EULER_FUNCTION] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN REWRITE_TAC[HOLOMORPHIC_ON_ID] THEN
  MATCH_MP_TAC HOLOMORPHIC_ON_POW THEN
  REWRITE_TAC[ETA_AX; HOLOMORPHIC_ON_EULER_FUNCTION]);;

let QCOEFFICIENT_MODULAR_DISCRIMINANT = prove
 (`!n. qcoefficient (&1) modular_discriminant n =
       higher_complex_derivative n (\q. q * euler_function q pow 24)
         (Cx(&0)) / Cx(&(FACT n))`,
  MP_TAC(ISPECL
   [`&1`; `modular_discriminant`;
    `\n. higher_complex_derivative n (\q. q * euler_function q pow 24)
           (Cx(&0)) / Cx(&(FACT n))`; `&0`] QCOEFFICIENT_UNIQUE) THEN
  REWRITE_TAC[REAL_LT_01; MODULAR_DISCRIMINANT_POWER_SERIES] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]);;

let MODULAR_DISCRIMINANT_QSERIES = prove
 (`!z. &0 < Im z
       ==> ((\n. qcoefficient (&1) modular_discriminant n *
                 nome (&1) z pow n)
            sums modular_discriminant z) (from 0)`,
  REWRITE_TAC[QCOEFFICIENT_MODULAR_DISCRIMINANT;
              MODULAR_DISCRIMINANT_POWER_SERIES]);;

let QCOEFFICIENT_MODULAR_DISCRIMINANT_0 = prove
 (`qcoefficient (&1) modular_discriminant 0 = Cx(&0)`,
  REWRITE_TAC[QCOEFFICIENT_MODULAR_DISCRIMINANT; higher_complex_derivative;
              FACT; COMPLEX_DIV_1; COMPLEX_MUL_LZERO]);;

let QCOEFFICIENT_MODULAR_DISCRIMINANT_1 = prove
 (`qcoefficient (&1) modular_discriminant 1 = Cx(&1)`,
  REWRITE_TAC[QCOEFFICIENT_MODULAR_DISCRIMINANT;
              HIGHER_COMPLEX_DERIVATIVE_1] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[COMPLEX_DIV_1] THEN
  MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_DERIVATIVE THEN
  MP_TAC(ISPECL
   [`\q:complex. q`; `Cx(&1)`; `\q. euler_function q pow 24`;
    `Cx(&24) * euler_function(Cx(&0)) pow 23 *
     complex_derivative euler_function (Cx(&0))`;
    `Cx(&0)`] HAS_COMPLEX_DERIVATIVE_MUL_AT) THEN
  REWRITE_TAC[HAS_COMPLEX_DERIVATIVE_ID] THEN ANTS_TAC THENL
   [MP_TAC(ISPECL
     [`euler_function`; `complex_derivative euler_function (Cx(&0))`;
      `Cx(&0)`; `24`] HAS_COMPLEX_DERIVATIVE_POW_AT) THEN
    CONV_TAC NUM_REDUCE_CONV THEN DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[HAS_COMPLEX_DERIVATIVE_DIFFERENTIABLE] THEN
    MATCH_MP_TAC COMPLEX_DIFFERENTIABLE_AT_EULER_FUNCTION THEN
    REWRITE_TAC[COMPLEX_NORM_0; REAL_LT_01];
    REWRITE_TAC[EULER_FUNCTION_0; COMPLEX_MUL_LZERO; COMPLEX_ADD_LID;
                COMPLEX_POW_ONE; COMPLEX_MUL_LID]]);;

let LIM_MODULAR_DISCRIMINANT = prove
 (`(modular_discriminant --> Cx(&0)) at_im_posinfinity`,
  MP_TAC(ISPECL
   [`&1`; `modular_discriminant`; `qcoefficient (&1) modular_discriminant`;
    `&0`] QSERIES_LIMIT) THEN
  REWRITE_TAC[REAL_LT_01; MODULAR_DISCRIMINANT_QSERIES;
              QCOEFFICIENT_MODULAR_DISCRIMINANT_0]);;

let LIM_MODULAR_DISCRIMINANT_DIV_NOME = prove
 (`((\z. modular_discriminant z / nome (&1) z) --> Cx(&1))
   at_im_posinfinity`,
  MATCH_MP_TAC LIM_TRANSFORM_EVENTUALLY THEN
  EXISTS_TAC `\z. euler_function(nome (&1) z) pow 24` THEN CONJ_TAC THENL
   [REWRITE_TAC[EVENTUALLY_AT_IM_POSINFINITY_LT] THEN EXISTS_TAC `&0` THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[MODULAR_DISCRIMINANT_EULER_FUNCTION] THEN
    MP_TAC(SPECL [`&1`; `z:complex`] NOME_NZ) THEN CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`&1`; `\q. euler_function q pow 24`; `Cx(&1)`]
    LIM_AT_IM_POSINFINITY_NOME) THEN
  REWRITE_TAC[REAL_LT_01] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`at(Cx(&0))`; `euler_function`; `Cx(&1)`; `24`]
    LIM_COMPLEX_POW) THEN
  REWRITE_TAC[LIM_EULER_FUNCTION_AT_ZERO; COMPLEX_POW_ONE]);;

(* ------------------------------------------------------------------------- *)
(* The transformation under z |-> -1/z, from the law of E_2, and the         *)
(* discriminant as a cusp form of weight 12.                                 *)
(* ------------------------------------------------------------------------- *)

let MODULAR_DISCRIMINANT_INVERSION = prove
 (`!z. &0 < Im z
       ==> modular_discriminant (--inv z) =
           z pow 12 * modular_discriminant z`,
  let lemma1 = prove
   (`!z. &0 < Im z ==> ~(z = Cx(&0)) /\ &0 < Im(--inv z)`,
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN CONJ_TAC THENL
     [ASM_MESON_TAC[UPPER_HALFPLANE_NONZERO; IN_UPPER_HALFPLANE];
      MP_TAC(SPECL [`sl2_s`; `z:complex`]
        FRACTIONAL_LINEAR_MODULAR_IN_UPPER_HALFPLANE) THEN
      ASM_REWRITE_TAC[MODULAR_GROUP_GENERATORS; FRACTIONAL_LINEAR_S;
                      IN_UPPER_HALFPLANE]]) in
  let lemma2 = prove
   (`!z. &0 < Im z
         ==> ((\z. modular_discriminant(--inv z) /
                   (z pow 12 * modular_discriminant z))
              has_complex_derivative
              (Cx(&2) * Cx pi * ii *
               (eisenstein_e 2 (--inv z) - z pow 2 * eisenstein_e 2 z) -
               Cx(&12) * z) / z pow 2 *
              modular_discriminant(--inv z) /
              (z pow 12 * modular_discriminant z)) (at z)`,
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP lemma1) THEN
    MP_TAC(ISPECL
     [`\z. modular_discriminant(--inv z)`;
      `(Cx(&2) * Cx pi * ii * eisenstein_e 2 (--inv z) *
        modular_discriminant(--inv z)) * inv(z pow 2)`;
      `\z. z pow 12 * modular_discriminant z`;
      `z pow 12 * Cx(&2) * Cx pi * ii * eisenstein_e 2 z *
                  modular_discriminant z +
       (Cx(&12) * z pow 11) * modular_discriminant z`;
      `z:complex`] HAS_COMPLEX_DERIVATIVE_DIV_AT) THEN
    ASM_SIMP_TAC[COMPLEX_ENTIRE; COMPLEX_POW_EQ_0;
                 MODULAR_DISCRIMINANT_NONZERO] THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [MP_TAC(ISPECL
         [`\z:complex. --inv z`; `modular_discriminant`;
          `inv(z pow 2):complex`;
          `Cx(&2) * Cx pi * ii * eisenstein_e 2 (--inv z) *
           modular_discriminant(--inv z)`;
          `z:complex`] COMPLEX_DIFF_CHAIN_AT) THEN
        ASM_SIMP_TAC[HAS_COMPLEX_DERIVATIVE_MODULAR_DISCRIMINANT; o_DEF] THEN
        DISCH_THEN MATCH_MP_TAC THEN
        COMPLEX_DIFF_TAC THEN ASM_REWRITE_TAC[] THEN
        UNDISCH_TAC `~(z = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD;
        MP_TAC(ISPECL
         [`\z:complex. z pow 12`; `Cx(&12) * z pow 11`;
          `modular_discriminant`;
          `Cx(&2) * Cx pi * ii * eisenstein_e 2 z * modular_discriminant z`;
          `z:complex`] HAS_COMPLEX_DERIVATIVE_MUL_AT) THEN
        ASM_SIMP_TAC[HAS_COMPLEX_DERIVATIVE_MODULAR_DISCRIMINANT] THEN
        DISCH_THEN MATCH_MP_TAC THEN
        COMPLEX_DIFF_TAC THEN CONV_TAC NUM_REDUCE_CONV THEN
        CONV_TAC COMPLEX_RING];
      ALL_TAC] THEN
    MATCH_MP_TAC(MESON[]
     `d = d' ==> (f has_complex_derivative d) net
                 ==> (f has_complex_derivative d') net`) THEN
    MP_TAC(SPEC `z:complex` MODULAR_DISCRIMINANT_NONZERO) THEN
    ASM_REWRITE_TAC[] THEN UNDISCH_TAC `~(z = Cx(&0))` THEN
    CONV_TAC COMPLEX_FIELD) in
  MP_TAC EISENSTEIN_E_2_INVERSION THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `?c. !z. z IN upper_halfplane
            ==> modular_discriminant(--inv z) /
                (z pow 12 * modular_discriminant z) = c`
  MP_TAC THENL
   [MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_ZERO_CONNECTED_CONSTANT THEN
    REWRITE_TAC[OPEN_UPPER_HALFPLANE; CONNECTED_UPPER_HALFPLANE;
                IN_UPPER_HALFPLANE] THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP lemma2) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP lemma1) THEN
    ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC(MESON[]
     `d = d' ==> (f has_complex_derivative d) net
                 ==> (f has_complex_derivative d') net`) THEN
    UNDISCH_TAC `~(z = Cx(&0))` THEN
    MP_TAC(REWRITE_RULE[GSYM CX_INJ] PI_NZ) THEN MP_TAC COMPLEX_POW_II_2 THEN
    CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  POP_ASSUM(K ALL_TAC) THEN REWRITE_TAC[IN_UPPER_HALFPLANE] THEN
  DISCH_THEN(X_CHOOSE_TAC `c:complex`) THEN
  SUBGOAL_THEN `c = Cx(&1)` SUBST_ALL_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `ii`) THEN
    REWRITE_TAC[IM_II; REAL_LT_01] THEN
    SUBGOAL_THEN `--inv ii = ii /\ ii pow 12 = Cx(&1)`
     (fun th -> REWRITE_TAC[th])
    THENL
     [REWRITE_TAC[COMPLEX_INV_II; COMPLEX_NEG_NEG] THEN
      REWRITE_TAC[COMPLEX_POW_II_2; ARITH_RULE `12 = 2 * 6`;
                  GSYM COMPLEX_POW_POW] THEN
      CONV_TAC COMPLEX_RING;
      ALL_TAC] THEN
    MP_TAC(SPEC `ii` MODULAR_DISCRIMINANT_NONZERO) THEN
    REWRITE_TAC[IM_II; REAL_LT_01] THEN CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC `z:complex` MODULAR_DISCRIMINANT_NONZERO) THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o MATCH_MP lemma1) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_FIELD);;

let MODULAR_DISCRIMINANT_CUSP_FORM = prove
 (`modular_discriminant IN cusp_forms (&12) (group_carrier modular_group)`,
  MATCH_MP_TAC CUSP_FORMS_LEVEL_ONE_QSERIES THEN
  EXISTS_TAC `qcoefficient (&1) modular_discriminant` THEN
  SIMP_TAC[IN_UPPER_HALFPLANE; MODULAR_DISCRIMINANT_QSERIES;
           MODULAR_DISCRIMINANT_INVERSION;
           QCOEFFICIENT_MODULAR_DISCRIMINANT_0; COMPLEX_ZPOW_NUM]);;

let MODULAR_DISCRIMINANT_MODULAR_FORM = prove
 (`modular_discriminant IN
   modular_forms (&12) (group_carrier modular_group)`,
  SIMP_TAC[CUSP_FORMS_IMP_MODULAR_FORMS; MODULAR_DISCRIMINANT_CUSP_FORM]);;

let MODULAR_DISCRIMINANT_FRACTIONAL_LINEAR = prove
 (`!g z. g IN group_carrier modular_group /\ z IN upper_halfplane
         ==> modular_discriminant (fractional_linear g z) =
             automorphy_factor g z pow 12 * modular_discriminant z`,
  REPEAT STRIP_TAC THEN
  MP_TAC MODULAR_DISCRIMINANT_MODULAR_FORM THEN
  REWRITE_TAC[MODULAR_FORMS_LEVEL_ONE] THEN
  DISCH_THEN(MP_TAC o SPECL [`g:int^2^2`; `z:complex`] o
    CONJUNCT1 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[modular_slash; COMPLEX_ZPOW_NUM] THEN
  SUBGOAL_THEN `~(automorphy_factor g z pow 12 = Cx(&0))` MP_TAC THENL
   [ASM_SIMP_TAC[COMPLEX_POW_EQ_0; AUTOMORPHY_FACTOR_NONZERO_MODULAR];
    CONV_TAC COMPLEX_FIELD]);;
