(* ========================================================================= *)
(* Langlands-Tunnell at 3: the steps from the output of the two cyclic       *)
(* descents with the type at infinity (lt_descent_star, FLT/ltlines.ml) to   *)
(* the classical pair of weight one forms (lt_weight_one_form_pair,          *)
(* FLT/ltweightoneform.ml) (joining of theorems of the tree). The last two   *)
(* steps are stated in FLT/ltlinesproof.ml, behind the two lines:            *)
(*                                                                           *)
(* LT_CENTRAL_CHARACTER_OF_DESCENT_STAR                                      *)
(*     for L, e as in the pinning theorem and (N,a,b) with the body of       *)
(*     lt_descent_star L e, b(lt_rat_prime L p) = chi_-3(p) at almost all    *)
(*     primes p.                                                             *)
(* LT_WEIGHT_ONE_FORM_PAIR_OF_DESCENT_STAR                                   *)
(*     for L, e as in the pinning theorem, lt_descent_star L e ==>           *)
(*     lt_weight_one_form_pair L e.                                          *)
(*                                                                           *)
(* The steps (QQ = rational_field, (p) = ideal_generated (ring_of_integers   *)
(* QQ) {&p}, CC the centre-cut Siegel set, REALW(wt) the hypotheses on one   *)
(* realization that the two lines share, see FLT/ltlinesproof.ml):           *)
(*  T1 LTST_REALIZATION_OF_ARCH_OCCURS, LTST_REALIZATION_OF_STAR_MEMBER:     *)
(*     arch_occurs_in_class_of over subfield_generated real_ring {} at the   *)
(*     general Siegel domain gives a continuous realization at production    *)
(*     pins of QQ with CC of the raw central normalization of an eigensystem *)
(*     (N,a,b) that agrees with (Nr,ar,br) at almost all (p); for the        *)
(*     property of the star: of weight wt, smooth and with Casimir           *)
(*     eigenvalue 1/4 at a real place w of QQ.                               *)
(*  T2 LTST_SCALAR_LAW_AND_CHARACTER: the scalar law and the Dirichlet       *)
(*     character omega of the central character, if a power of b (p) is 1 at *)
(*     almost all p (FLT/ltheckechar.ml). With T1:                           *)
(*     LTST_STAR_MEMBER_REALW, a member of the star gives REALW(wt) with     *)
(*     a1 (p) = c p * a(lt_rat_prime L p) and omega p = b(lt_rat_prime L p)  *)
(*     at almost all primes p.                                               *)
(*  T3 LTST_CHARACTER_DICHOTOMY: omega and b are chi_-3 at almost all        *)
(*     primes, or 1 at almost all primes.                                    *)
(*  T4 LTST_WEIGHT_PARITY, LTST_WEIGHT_CASES: omega = 1 at almost all primes *)
(*     forces wt = 0, omega = chi_-3 forces wt = 1 or -1 (wt among 0, 1,     *)
(*     -1), by complex_zpow (--Cx(&1)) wt = omega(D - 1)                     *)
(*     (FLT/ltdescentweight.ml) and Dirichlet's theorem.                     *)
(*  T5 LTST_EIGENVALUE_BOUND: norm(a(lt_rat_prime L p)) <= C at almost all   *)
(*     primes p, from the K6-agreement.                                      *)
(*  T6, T7: the two theorems above (FLT/ltlinesproof.ml).                    *)
(*                                                                           *)
(* The first section has general lemmas: Dirichlet characters that agree at  *)
(* almost all primes (LTST_DIRICHLET_CHARACTERS_EQ_COPRIME and the values at *)
(* d - 1), roots of quadratics and power sums (LTST_QUADRATIC_ROOTS,         *)
(* LTST_POWER_SUM_BOUND, LTST_SATAKE_POW_BOUND), the transfer of Rankin's    *)
(* estimate (LTST_RANKIN_TRANSFER) and the pins of arch_occurs_in_class_of   *)
(* (LTST_FINITE_ADELIC_GL_SUBGROUP, LTST_PRODUCTION_PINS_OF). The second     *)
(* section has copies of eight local lemmas of                               *)
(* WEIGHT_ONE_EIGENFORM_OF_REALIZATION (FLT/cuspweightone.ml), the passage   *)
(* from the general Siegel domain to the centre-cut Siegel set over the      *)
(* rationals, under the names LTST_CC_BOREL, LTST_MEASURABLE_SUBSET,         *)
(* LTST_LP_SUBSET, LTST_CUSP_FORM_SUBSET, LTST_GSD_CHOICE,                   *)
(* LTST_CC_SUBSET_GSD, LTST_GSD_BOREL, LTST_REALIZATION_CC (there:           *)
(* BR_CC_BOREL, LEMMA_MSUB_452, LEMMA_LPMONO_452, LEMMA_ACF_452, BR_CHOICE,  *)
(* BR_SUBSET, BR_GSD_BOREL, BR_REALIZATION).                                 *)
(*                                                                           *)
(* The file needs FLT/ltweightoneform.ml (with it FLT/lthltreduction.ml      *)
(* and FLT/ltcentralchar.ml), FLT/ltheckechar.ml, FLT/ltdescentweight.ml,    *)
(* FLT/lte3rep.ml and FLT/ltlines.ml (lt_descent_star). It sets its          *)
(* own numeral priorities after the needs lines and restores the interface   *)
(* at the end.                                                               *)
(* ========================================================================= *)
(* Pruned for this repository: 26 of the 27 theorems of this file are kept.  *)

(* FLT/ltweightoneform.ml comes first, so that the files of                  *)
(* FLT/lthltreduction.ml are loaded in the order in which they have been     *)
(* checked, and FLT/ltlines.ml last: after the four needs lines of           *)
(* FLT/ltlines.ml alone, 100/fourier.ml (a library file of that closure      *)
(* that sets no numeral priorities) is read in the priorities left by the    *)
(* files of FLT/archoccurs.ml and does not load.                             *)

needs "FLT/ltweightoneform.ml";;
needs "FLT/ltheckechar.ml";;
needs "FLT/ltdescentweight.ml";;
needs "FLT/lte3rep.ml";;
needs "FLT/ltlines.ml";;

let ltstar_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* General lemmas.                                                           *)
(*                                                                           *)
(* Dirichlet characters (100/dirichlet.ml): two characters that agree at     *)
(* almost all primes agree at every number coprime to both moduli            *)
(* (Dirichlet's theorem on primes in arithmetic progressions); hence the     *)
(* value at d - 1, "the value at -1", of a character modulo d that is 1,     *)
(* respectively chi_-3, at almost all primes.                                *)
(* ------------------------------------------------------------------------- *)

let LTST_DIRICHLET_CHARACTERS_EQ_COPRIME = prove
 (`!d1 d2 (c1:num->complex) (c2:num->complex) (t:num->bool).
        dirichlet_character d1 c1 /\ dirichlet_character d2 c2 /\
        FINITE t /\
        (!p. prime p /\ ~(p IN t) ==> c1 p = c2 p)
        ==> !n. coprime(n,d1 * d2) ==> c1 n = c2 n`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `d1 * d2 = 0` THENL
   [UNDISCH_TAC `coprime(n:num,d1 * d2)` THEN
    ASM_REWRITE_TAC[COPRIME_0] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_MESON_TAC[DIRICHLET_CHARACTER_EQ_1];
    ALL_TAC] THEN
  MP_TAC(SPECL [`d1 * d2:num`; `n:num`] DIRICHLET) THEN
  ASM_REWRITE_TAC[ARITH_RULE `1 <= d <=> ~(d = 0)`] THEN
  DISCH_THEN(MP_TAC o SPEC `t:num->bool` o MATCH_MP
   (REWRITE_RULE[IMP_CONJ] INFINITE_DIFF_FINITE)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o MATCH_MP INFINITE_NONEMPTY) THEN
  REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_DIFF; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:num` STRIP_ASSUME_TAC) THEN
  TRANS_TAC EQ_TRANS `(c1:num->complex) q` THEN CONJ_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC DIRICHLET_CHARACTER_CONG THEN
    EXISTS_TAC `d1:num` THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `((q:num) == n) (mod (d1 * d2))` THEN
    CONV_TAC NUMBER_RULE;
    TRANS_TAC EQ_TRANS `(c2:num->complex) q` THEN CONJ_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC DIRICHLET_CHARACTER_CONG THEN
      EXISTS_TAC `d2:num` THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `((q:num) == n) (mod (d1 * d2))` THEN
      CONV_TAC NUMBER_RULE]]);;

let LTST_DIRICHLET_CHARACTER_TRIVIAL_NEG_1 = prove
 (`!d (c:num->complex) (t:num->bool).
        ~(d = 0) /\ dirichlet_character d c /\ FINITE t /\
        (!p. prime p /\ ~(p IN t) ==> c p = Cx(&1))
        ==> c(d - 1) = Cx(&1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `k:num` SUBST_ALL_TAC o
    REWRITE_RULE[LE_EXISTS] o
    MATCH_MP (ARITH_RULE `~(d = 0) ==> 1 <= d`)) THEN
  REWRITE_TAC[ADD_SUB2] THEN
  MP_TAC(ISPECL
   [`1 + k`; `1`; `c:num->complex`; `(\n. Cx(&1)):num->complex`;
    `t:num->bool`] LTST_DIRICHLET_CHARACTERS_EQ_COPRIME) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REWRITE_TAC[dirichlet_character; COPRIME_1; CX_INJ; REAL_OF_NUM_EQ;
                ARITH_EQ; COMPLEX_MUL_LID];
    DISCH_THEN MATCH_MP_TAC THEN CONV_TAC NUMBER_RULE]);;

let LTST_DIRICHLET_CHARACTER_CHI3_NEG_1 = prove
 (`!d (c:num->complex) (t:num->bool).
        ~(d = 0) /\ dirichlet_character d c /\ FINITE t /\
        (!p. prime p /\ ~(p IN t)
             ==> c p = Cx(real_of_int(chi_neg_three p)))
        ==> c(d - 1) = --Cx(&1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `k:num` SUBST_ALL_TAC o
    REWRITE_RULE[LE_EXISTS] o
    MATCH_MP (ARITH_RULE `~(d = 0) ==> 1 <= d`)) THEN
  REWRITE_TAC[ADD_SUB2] THEN
  MP_TAC(ISPECL
   [`1 + k`; `3`; `c:num->complex`;
    `(\n. Cx(real_of_int(chi_neg_three n))):num->complex`;
    `t:num->bool`] LTST_DIRICHLET_CHARACTERS_EQ_COPRIME) THEN
  ASM_REWRITE_TAC[LTWF_CHI3_DIRICHLET] THEN
  DISCH_THEN(MP_TAC o SPEC `3 * k + 2`) THEN ANTS_TAC THENL
   [CONV_TAC NUMBER_RULE; ALL_TAC] THEN
  REWRITE_TAC[chi_neg_three; MOD_MULT_ADD] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[int_neg_th; int_of_num_th; CX_NEG] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC DIRICHLET_CHARACTER_CONG THEN EXISTS_TAC `1 + k` THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC NUMBER_RULE);;

(* ------------------------------------------------------------------------- *)
(* Complex numbers: a monic quadratic has two roots; if the power sum        *)
(* x^n + y^n is bounded by C and norm(x * y) <= 1, then norm(x + y) <= C + 2 *)
(* (the root of smaller absolute value has absolute value at most 1). Hence  *)
(* a bound for a from a bound for the Satake power sum P_n(a,b) of           *)
(* FLT/automorphic.ml (SATAKE_POW_ADD_POW: P_n(x + y,x * y) = x^n + y^n).    *)
(* ------------------------------------------------------------------------- *)

let LTST_QUADRATIC_ROOTS = prove
 (`!a b:complex. ?x y. x + y = a /\ x * y = b`,
  REPEAT GEN_TAC THEN
  EXISTS_TAC `(a + csqrt(a pow 2 - Cx(&4) * b)) / Cx(&2)` THEN
  EXISTS_TAC `(a - csqrt(a pow 2 - Cx(&4) * b)) / Cx(&2)` THEN
  MP_TAC(SPEC `a pow 2 - Cx(&4) * b` CSQRT) THEN
  CONV_TAC COMPLEX_FIELD);;

let LTST_POWER_SUM_BOUND = prove
 (`!(x:complex) (y:complex) n C.
        ~(n = 0) /\ norm(x * y) <= &1 /\ norm(x pow n + y pow n) <= C
        ==> norm(x + y) <= C + &2`,
  let lemma = prove
   (`!(x:complex) (y:complex) n C.
          norm y <= norm x /\
          ~(n = 0) /\ norm(x * y) <= &1 /\ norm(x pow n + y pow n) <= C
          ==> norm(x + y) <= C + &2`,
    REPEAT GEN_TAC THEN REWRITE_TAC[COMPLEX_NORM_MUL] THEN STRIP_TAC THEN
    SUBGOAL_THEN `norm(y:complex) <= &1` ASSUME_TAC THENL
     [REWRITE_TAC[GSYM REAL_NOT_LT] THEN DISCH_TAC THEN
      MP_TAC(ISPECL
       [`&1:real`; `norm(x:complex)`; `&1:real`; `norm(y:complex)`]
        REAL_LT_MUL2) THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `norm((y:complex) pow n) <= &1` ASSUME_TAC THENL
     [REWRITE_TAC[COMPLEX_NORM_POW] THEN MATCH_MP_TAC REAL_POW_1_LE THEN
      ASM_REWRITE_TAC[NORM_POS_LE];
      ALL_TAC] THEN
    SUBGOAL_THEN `norm((x:complex) pow n) <= C + &1` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`(x:complex) pow n`; `(y:complex) pow n`]
        COMPLEX_NORM_TRIANGLE_SUB) THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `norm(x:complex) <= C + &1` ASSUME_TAC THENL
     [ASM_CASES_TAC `norm(x:complex) <= &1` THENL
       [MP_TAC(ISPEC `(x:complex) pow n + y pow n` NORM_POS_LE) THEN
        ASM_REAL_ARITH_TAC;
        ALL_TAC] THEN
      TRANS_TAC REAL_LE_TRANS `norm((x:complex) pow n)` THEN
      ASM_REWRITE_TAC[COMPLEX_NORM_POW] THEN
      GEN_REWRITE_TAC LAND_CONV [GSYM REAL_POW_1] THEN
      MATCH_MP_TAC REAL_POW_MONO THEN
      ASM_REWRITE_TAC[ARITH_RULE `1 <= n <=> ~(n = 0)`] THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`x:complex`; `y:complex`] NORM_TRIANGLE) THEN
    ASM_REAL_ARITH_TAC) in
  REPEAT STRIP_TAC THEN
  DISJ_CASES_TAC(ISPECL [`norm(y:complex)`; `norm(x:complex)`]
    REAL_LE_TOTAL) THENL
   [MATCH_MP_TAC lemma THEN EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[];
    SUBST1_TAC(ISPECL [`x:complex`; `y:complex`] COMPLEX_ADD_SYM) THEN
    MATCH_MP_TAC lemma THEN EXISTS_TAC `n:num` THEN
    SUBST1_TAC(ISPECL [`y:complex`; `x:complex`] COMPLEX_MUL_SYM) THEN
    SUBST1_TAC(ISPECL [`(y:complex) pow n`; `(x:complex) pow n`]
      COMPLEX_ADD_SYM) THEN
    ASM_REWRITE_TAC[]]);;

let LTST_SATAKE_POW_BOUND = prove
 (`!n (a:complex) (b:complex) C.
        ~(n = 0) /\ norm b <= &1 /\
        norm(satake_pow complex_ring n a b) <= C
        ==> norm a <= C + &2`,
  REPEAT GEN_TAC THEN
  X_CHOOSE_THEN `x:complex` (X_CHOOSE_THEN `y:complex`
    (CONJUNCTS_THEN (SUBST1_TAC o SYM)))
   (SPECL [`a:complex`; `b:complex`] LTST_QUADRATIC_ROOTS) THEN
  MP_TAC(ISPECL [`complex_ring`; `x:complex`; `y:complex`; `n:num`]
    SATAKE_POW_ADD_POW) THEN
  REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV; COMPLEX_RING_POW] THEN
  DISCH_THEN SUBST1_TAC THEN MATCH_ACCEPT_TAC LTST_POWER_SUM_BOUND);;

(* ------------------------------------------------------------------------- *)
(* Rankin's estimate passes from w to v when w is nonnegative and v = w at   *)
(* the primes outside s: LTCC_RANKIN_TRANSFER of FLT/ltcentralchar.ml with   *)
(* an exceptional set s' in the hypothesis as well (there s' is empty).      *)
(* ------------------------------------------------------------------------- *)

let LTST_RANKIN_TRANSFER = prove
 (`!(v:num->real) (w:num->real) (s:num->bool) (s':num->bool) C.
        (!p. prime p ==> &0 <= w p) /\
        (!p. prime p /\ ~(p IN s) ==> v p = w p) /\
        (!x. &1 < x /\ x < &2
             ==> real_summable {p | prime p /\ ~(p IN s')}
                   (\p. w p * &p rpow (--x)) /\
                 real_infsum {p | prime p /\ ~(p IN s')}
                   (\p. w p * &p rpow (--x))
                 <= log(&1 / (x - &1)) + C)
        ==> !x. &1 < x /\ x < &2
                ==> real_summable {p | prime p /\ ~(p IN s UNION s')}
                      (\p. v p * &p rpow (--x)) /\
                    real_infsum {p | prime p /\ ~(p IN s UNION s')}
                      (\p. v p * &p rpow (--x))
                    <= log(&1 / (x - &1)) + C`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `x:real` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:real`) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM REAL_SUMS_INFSUM] THEN
  ABBREV_TAC
   `a = real_infsum {p | prime p /\ ~(p IN s')}
          (\p. (w:num->real) p * &p rpow (--x))` THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\n. if n IN {p | prime p /\ ~(p IN s UNION s')}
         then (v:num->real) n * &n rpow (--x) else &0`;
    `\n. if n IN {p | prime p /\ ~(p IN s')}
         then (w:num->real) n * &n rpow (--x) else &0`;
    `(:num)`; `a:real`] REAL_SERIES_COMPARISON_BOUND) THEN
  ASM_REWRITE_TAC[REAL_SERIES_RESTRICT; IN_UNIV] THEN ANTS_TAC THENL
   [X_GEN_TAC `n:num` THEN
    REWRITE_TAC[IN_ELIM_THM; IN_UNION; DE_MORGAN_THM] THEN
    ASM_CASES_TAC `prime n` THEN
    ASM_REWRITE_TAC[REAL_ABS_NUM; REAL_LE_REFL] THEN
    SUBGOAL_THEN `&0 <= (w:num->real) n * &n rpow (--x)` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[RPOW_POS_LE; REAL_POS];
      ALL_TAC] THEN
    ASM_CASES_TAC `(n:num) IN s'` THEN
    ASM_REWRITE_TAC[REAL_ABS_NUM; REAL_LE_REFL] THEN
    ASM_CASES_TAC `(n:num) IN s` THEN
    ASM_SIMP_TAC[REAL_ABS_NUM] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `l:real` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP REAL_INFSUM_UNIQUE) THEN
  ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The pins of arch_occurs_in_class_of (FLT/archoccurs.ml) are production    *)
(* pins: finite_adelic_gl_subgroup k (FLT/adelicgl2.ml) for matrices of      *)
(* size 2 is the set of matrices with infinite part 1 as production_pins     *)
(* writes it, and the Haar measures and the basis that production_pins_of    *)
(* (FLT/productionpins.ml) picks by choice exist (for the measure on GL2 of  *)
(* the adeles this is a hypothesis; over the rationals it is                 *)
(* EXISTS_HAAR_MEASURE_GL2_ADELE_RATIONAL of FLT/adele_haarprod.ml).         *)
(* ------------------------------------------------------------------------- *)

let LTST_FINITE_ADELIC_GL_SUBGROUP = prove
 (`!k:A ring.
        finite_adelic_gl_subgroup k =
        {g:(((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2 |
             g IN group_carrier(general_linear_group(adele_ring k)) /\
             ((lambda i j. FST(g$i$j)):((A->complex)->complex)^2^2) =
             ring_mat2 (ring_1(infinite_adele_ring k))
                       (ring_0(infinite_adele_ring k))
                       (ring_0(infinite_adele_ring k))
                       (ring_1(infinite_adele_ring k))}`,
  GEN_TAC THEN
  REWRITE_TAC[finite_adelic_gl_subgroup; EXTENSION; IN_ELIM_THM] THEN
  GEN_TAC THEN AP_TERM_TAC THEN
  SIMP_TAC[CART_EQ; LAMBDA_BETA; ring_mat2; DIMINDEX_2] THEN
  REWRITE_TAC[TAUT `a /\ b /\ c /\ d ==> e <=> a /\ b ==> c /\ d ==> e`;
              RIGHT_FORALL_IMP_THM] THEN
  REWRITE_TAC[FORALL_2; ARITH_EQ]);;

let LTST_PRODUCTION_PINS_OF = prove
 (`!(k:A ring) d.
        number_field k /\
        (?m:((((A->complex)->complex)#
              ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
            measure_space.
             haar_measure (general_linear_group(adele_ring k))
               (general_linear_topology (adele_ring k) (adele_topology k))
               m)
        ==> production_pins k d
             (production_pins_of k d
                (\J. adelic_level_one k J INTER finite_adelic_gl_subgroup k)
                (hecke_generator k)
                (adelic_box k
                   (@w. free_basis (integer_ring,ring_of_integers k)
                          (ring_of_int k)
                          (extension_degree (subfield_generated k {},k) I)
                          w)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[production_pins_of; production_pins;
              LTST_FINITE_ADELIC_GL_SUBGROUP] THEN
  CONJ_TAC THENL
   [CONV_TAC SELECT_CONV THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  EXISTS_TAC
   `@h. haar_measure (ring_additive_group(adele_ring (k:A ring)))
          (adele_topology k) h` THEN
  EXISTS_TAC
   `@w. free_basis (integer_ring,ring_of_integers (k:A ring))
          (ring_of_int k)
          (extension_degree (subfield_generated k {},k) I) w` THEN
  REWRITE_TAC[] THEN CONJ_TAC THEN CONV_TAC SELECT_CONV THEN
  ASM_SIMP_TAC[ADELE_RING_HAAR_EXISTS; RING_OF_INTEGERS_FREE]);;

(* ------------------------------------------------------------------------- *)
(* From the general Siegel domain to the centre-cut Siegel set over the      *)
(* rationals: copies of eight local lemmas of                                *)
(* WEIGHT_ONE_EIGENFORM_OF_REALIZATION (FLT/cuspweightone.ml), with new      *)
(* names and at top level, texts otherwise unchanged. The centre-cut Siegel  *)
(* set is a Borel set; measurability, the L^p condition and so               *)
(* adelic_cusp_form pass from a measurable domain to a measurable subset;    *)
(* over the rationals the choice of general_siegel_domain is possible with   *)
(* the single idele 1, so the centre-cut Siegel set lies in the general      *)
(* Siegel domain, both are measurable for a Haar measure, and a smooth       *)
(* cuspidal realization at general production pins is one at the pins with   *)
(* the centre-cut Siegel set.                                                *)
(* ------------------------------------------------------------------------- *)

let LTST_CC_BOREL = prove
 (`!(k:A ring) (c:real) (u:real) (d1:real) (d2:real).
     number_field k /\ &0 < c /\ &0 < d1 /\
     hausdorff_space(general_linear_topology (adele_ring k) (adele_topology k)
       :((((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology)
     ==> borel_in (general_linear_topology (adele_ring k) (adele_topology k))
                  (centre_cut_siegel_set k c u d1 d2)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `centre_cut_siegel_set (k:A ring) c u d1 d2 =
    UNIONS (IMAGE (\e. centre_cut_siegel_set k c u d1 d2 INTER
              {g:(((A->complex)->complex)#
                  ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2 |
               !s. s IN complex_embeddings k
                   ==> arch_local_height (lambda i j. FST(g$i$j) s) <= &e})
            (:num))`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_UNIONS; EXISTS_IN_IMAGE; IN_UNIV] THEN
    BETA_TAC THEN REWRITE_TAC[IN_INTER; IN_ELIM_THM] THEN
    X_GEN_TAC `g:(((A->complex)->complex)#
                  ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` THEN
    EQ_TAC THENL [ALL_TAC; MESON_TAC[]] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`\s:A->complex. arch_local_height
         (lambda i j. FST((g:(((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)$i$j) s)`;
      `complex_embeddings (k:A ring)`] UPPER_BOUND_FINITE_SET_REAL) THEN
    ASM_SIMP_TAC[FINITE_COMPLEX_EMBEDDINGS] THEN
    DISCH_THEN(X_CHOOSE_TAC `a:real`) THEN
    MP_TAC(SPEC `a:real` REAL_ARCH_SIMPLE) THEN
    DISCH_THEN(X_CHOOSE_TAC `e:num`) THEN
    EXISTS_TAC `e:num` THEN ASM_REWRITE_TAC[] THEN
      ASM_MESON_TAC[REAL_LE_TRANS];
    MATCH_MP_TAC BOREL_IN_UNIONS THEN
    SIMP_TAC[COUNTABLE_IMAGE; NUM_COUNTABLE; FORALL_IN_IMAGE; IN_UNIV] THEN
    X_GEN_TAC `e:num` THEN MATCH_MP_TAC CLOSED_IMP_BOREL_IN THEN
    MATCH_MP_TAC COMPACT_IN_IMP_CLOSED_IN THEN
    ASM_SIMP_TAC[CENTRE_CUT_SIEGEL_SET_HEIGHT_CAP_COMPACT]]);;

let LTST_MEASURABLE_SUBSET = prove
 (`!(m:A measure_space) (d:A->bool) (d':A->bool) (h:A->real^N).
     d IN measure_sets m /\ d' IN measure_sets m /\ d' SUBSET d /\
     measure_measurable (restrict_measure m d) h
     ==> measure_measurable (restrict_measure m d') h`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`m:A measure_space`; `d:A->bool`] RESTRICT_MEASURE) THEN
  MP_TAC(ISPECL [`m:A measure_space`; `d':A->bool`] RESTRICT_MEASURE) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  UNDISCH_TAC `measure_measurable (restrict_measure m d) (h:A->real^N)` THEN
  ASM_REWRITE_TAC[measure_measurable; IN_ELIM_THM] THEN
  DISCH_TAC THEN X_GEN_TAC `u:real^N->bool` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `u:real^N->bool`) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `{x:A | x IN d' /\ (h:A->real^N) x IN u} =
                d' INTER {x:A | x IN d /\ h x IN u}` SUBST1_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC MEASURE_SETS_INTER THEN ASM_REWRITE_TAC[]; SET_TAC[]]);;

let LTST_LP_SUBSET = prove
 (`!(m:A measure_space) (d:A->bool) (d':A->bool) (p:real) (f:A->real^N).
     d IN measure_sets m /\ d' IN measure_sets m /\ d' SUBSET d /\
     f IN measure_lp (restrict_measure m d) p
     ==> f IN measure_lp (restrict_measure m d') p`,
  REPEAT GEN_TAC THEN REWRITE_TAC[measure_lp; IN_ELIM_THM] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC LTST_MEASURABLE_SUBSET THEN
    EXISTS_TAC `d:A->bool` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(CONJUNCT1(MP (BETA_RULE(ISPECL
    [`m:A measure_space`; `d':A->bool`;
     `\x:A. norm((f:A->real^N) x) rpow p`] MEASURE_REAL_INTEGRAL_RESTRICT))
    (ASSUME `(d':A->bool) IN measure_sets m`))) THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(CONJUNCT1(MP (BETA_RULE(ISPECL
    [`m:A measure_space`; `d:A->bool`;
     `\x:A. norm((f:A->real^N) x) rpow p`] MEASURE_REAL_INTEGRAL_RESTRICT))
    (ASSUME `(d:A->bool) IN measure_sets m`))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
    [`m:A measure_space`;
     `\x:A. if x IN d' then norm((f:A->real^N) x) rpow p else &0`;
     `\x:A. if x IN d then norm((f:A->real^N) x) rpow p else &0`]
    MEASURE_REAL_INTEGRABLE_POS_MONO) THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(MP (BETA_RULE(ISPECL
      [`m:A measure_space`; `d':A->bool`;
       `\x:A. norm((f:A->real^N) x) rpow p`] MEASURE_MEASURABLE_RESTRICT))
      (ASSUME `(d':A->bool) IN measure_sets m`)) THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC LTST_MEASURABLE_SUBSET THEN
    EXISTS_TAC `d:A->bool` THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MEASURE_REAL_INTEGRABLE_IMP_MEASURABLE THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN BETA_TAC THEN
    REPEAT COND_CASES_TAC THEN
    ASM_SIMP_TAC[RPOW_POS_LE; NORM_POS_LE; REAL_LE_REFL] THEN
    ASM SET_TAC[]]);;

let LTST_CUSP_FORM_SUBSET = prove
 (`!(k:A ring) m d d' z xi n f.
     d IN measure_sets m /\ d' IN measure_sets m /\ d' SUBSET d /\
     adelic_cusp_form k m d z xi n f
     ==> adelic_cusp_form k m d' z xi n f`,
  REPEAT GEN_TAC THEN REWRITE_TAC[adelic_cusp_form; automorphic_function] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[LTST_LP_SUBSET]);;

let LTST_GSD_CHOICE = prove
 (`?t. FINITE t /\
     ring_1(finite_adele_ring(ring_of_integers rational_field)) IN t /\
     (!e. e IN t
          ==> ring_unit (finite_adele_ring(ring_of_integers rational_field))
                e) /\
     (!e. ring_unit (finite_adele_ring(ring_of_integers rational_field)) e
          ==> ?e'. e' IN t /\
                   ?x c. x IN ring_carrier rational_field /\
                         ~(x = ring_0 rational_field) /\
                         c IN group_carrier
                               (divisor_group
                                 (ring_of_integers rational_field)) /\
                         finite_idele_content
                           (ring_of_integers rational_field) e =
                         group_mul
                          (divisor_group(ring_of_integers rational_field))
                          (finite_idele_content
                            (ring_of_integers rational_field) e')
                          (group_mul
                           (divisor_group(ring_of_integers rational_field))
                           (principal_divisor
                             (ring_of_integers
                               rational_field,rational_field) I x)
                           (group_pow
                             (divisor_group
                               (ring_of_integers rational_field)) c 2))) /\
     (!e e'. e IN t /\ e' IN t /\
             (?x c. x IN ring_carrier rational_field /\ ~(x = ring_0
               rational_field) /\
                    c IN group_carrier
                          (divisor_group
                            (ring_of_integers rational_field)) /\
                    finite_idele_content
                      (ring_of_integers rational_field) e =
                    group_mul
                     (divisor_group(ring_of_integers rational_field))
                     (finite_idele_content
                       (ring_of_integers rational_field) e')
                     (group_mul
                      (divisor_group(ring_of_integers rational_field))
                      (principal_divisor
                        (ring_of_integers rational_field,rational_field) I x)
                      (group_pow
                        (divisor_group(ring_of_integers rational_field))
                        c 2)))
             ==> e = e')`,
  EXISTS_TAC `{ring_1(finite_adele_ring(ring_of_integers rational_field))}`
    THEN
  REWRITE_TAC[FINITE_SING; IN_SING; NOT_IN_EMPTY] THEN
  CONJ_TAC THENL [MESON_TAC[RING_UNIT_1]; ALL_TAC] THEN
  CONJ_TAC THENL [ALL_TAC; MESON_TAC[]] THEN
  X_GEN_TAC `e:(real->bool)->(num->real->bool)#(num->real->bool)->bool` THEN
  DISCH_TAC THEN REWRITE_TAC[UNWIND_THM2] THEN
  STRIP_ASSUME_TAC RATIONAL_INTEGERS_DEDEKIND_FRACTIONS THEN
  SUBGOAL_THEN
   `finite_idele_content (ring_of_integers rational_field)
      (ring_1(finite_adele_ring(ring_of_integers rational_field))) = frag_0`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[FINITE_IDELE_CONTENT_EQ_0; RING_UNIT_1] THEN
    MESON_TAC[RING_UNIT_1; SUBRING_GENERATED];
    ALL_TAC] THEN
  ASM_CASES_TAC
   `?P. prime_ideal (ring_of_integers rational_field) P /\
        ~(P = {ring_0(ring_of_integers rational_field)})` THENL
   [FIRST_ASSUM(X_CHOOSE_TAC `P0:real->bool`) THEN
    MP_TAC(GEN `P:real->bool`
     (ISPECL [`(ring_1(infinite_adele_ring rational_field),
               e:(real->bool)->(num->real->bool)#(num->real->bool)->bool)`;
              `P:real->bool`] RAT_IDELE_NORMALIZER_VALUATION)) THEN
    REWRITE_TAC[adele_ring; RING_UNIT_PROD_RING; RING_UNIT_1; SND] THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    EXISTS_TAC `rat_idele_normalizer
                 (ring_1(infinite_adele_ring rational_field),
                  e:(real->bool)->(num->real->bool)#(num->real->bool)->bool)`;
    EXISTS_TAC `&1:real`] THEN
  EXISTS_TAC `group_id(divisor_group(ring_of_integers rational_field))` THEN
  REWRITE_TAC[GROUP_POW_ID; GROUP_ID] THEN
  REWRITE_TAC[GROUP_POW_ID; divisor_group; FREE_ABELIAN_GROUP] THEN
  (SUBGOAL_THEN
   `!d. frag_add frag_0 (frag_add d frag_0) = (d:(real->bool)frag)`
  (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[FRAG_EQ; FUN_EQ_THM; DEST_FRAG_ADD; DEST_FRAG_0] THEN
    REWRITE_TAC[INT_ADD_LID; INT_ADD_RID];
    ALL_TAC]) THEN
  REWRITE_TAC[RATIONAL_FIELD_CLAUSES; IN_ELIM_THM; RATIONAL_NUM] THEN
  REWRITE_TAC[finite_idele_content; principal_divisor; IN_ELIM_THM;
              REAL_OF_NUM_EQ; ARITH_EQ] THEN
  REPEAT(CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC]) THEN
  AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `P:real->bool` THEN
  COND_CASES_TAC THEN ASM_MESON_TAC[]);;

let LTST_CC_SUBSET_GSD = prove
 (`centre_cut_siegel_set rational_field (&1 / &2) (&1) (&1 / &2) (&2) SUBSET
   general_siegel_domain rational_field`,
  MP_TAC(SELECT_RULE LTST_GSD_CHOICE) THEN STRIP_TAC THEN
  REWRITE_TAC[general_siegel_domain; SUBSET; IN_UNIONS; EXISTS_IN_IMAGE] THEN
  X_GEN_TAC `g:(((real->complex)->complex)#
                ((real->bool)->(num->real->bool)#
                 (num->real->bool)->bool))^2^2` THEN
  DISCH_TAC THEN
  EXISTS_TAC `ring_1(finite_adele_ring(ring_of_integers rational_field))` THEN
  ASM_REWRITE_TAC[IN_IMAGE] THEN
  EXISTS_TAC `g:(((real->complex)->complex)#
                ((real->bool)->(num->real->bool)#
                 (num->real->bool)->bool))^2^2` THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(g:(((real->complex)->complex)#
         ((real->bool)->(num->real->bool)#(num->real->bool)->bool))^2^2) IN
           group_carrier(general_linear_group(adele_ring rational_field))`
  MP_TAC THENL
   [UNDISCH_TAC
     `(g:(((real->complex)->complex)#
         ((real->bool)->(num->real->bool)#(num->real->bool)->bool))^2^2) IN
      centre_cut_siegel_set rational_field (&1 / &2) (&1) (&1 / &2) (&2)` THEN
    SIMP_TAC[centre_cut_siegel_set; adelic_level_zero; IN_ELIM_THM];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP GROUP_MUL_RID) THEN
  REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN DISCH_THEN(fun th ->
    GEN_REWRITE_TAC LAND_CONV [GSYM th]) THEN
  AP_TERM_TAC THEN
  SIMP_TAC[CART_EQ; LAMBDA_BETA; ring_mat2; ring_matrix_1; DIMINDEX_2;
    FORALL_2;
           ARITH_EQ] THEN
  REWRITE_TAC[adele_ring; PROD_RING]);;

let LTST_GSD_BOREL = prove
 (`!m:((((real->complex)->complex)#
          ((real->bool)->(num->real->bool)#(num->real->bool)->bool))^2^2)
        measure_space.
       haar_measure (general_linear_group(adele_ring rational_field))
         (general_linear_topology (adele_ring rational_field)
            (adele_topology rational_field)) m
       ==> centre_cut_siegel_set rational_field (&1 / &2) (&1) (&1 / &2) (&2)
             IN measure_sets m /\
           general_siegel_domain rational_field IN measure_sets m`,
  GEN_TAC THEN REWRITE_TAC[haar_measure; radon_measure] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `borel_in (general_linear_topology (adele_ring rational_field)
                (adele_topology rational_field))
      (centre_cut_siegel_set rational_field (&1 / &2) (&1) (&1 / &2) (&2))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC LTST_CC_BOREL THEN
    ASM_REWRITE_TAC[NUMBER_FIELD_RATIONAL_FIELD_COMPAT] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV;
    ALL_TAC] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `borel_in (general_linear_topology (adele_ring rational_field)
                (adele_topology rational_field))
      (general_siegel_domain rational_field)`
  (fun th -> ASM_MESON_TAC[th]) THEN
  MP_TAC(SELECT_RULE LTST_GSD_CHOICE) THEN STRIP_TAC THEN
  REWRITE_TAC[general_siegel_domain] THEN MATCH_MP_TAC BOREL_IN_UNIONS THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_IMP_COUNTABLE THEN
    REPEAT(MATCH_MP_TAC FINITE_IMAGE) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[FORALL_IN_IMAGE] THEN
  X_GEN_TAC `e:(real->bool)->(num->real->bool)#(num->real->bool)->bool` THEN
  DISCH_TAC THEN MATCH_MP_TAC BOREL_IN_HOMEOMORPHIC_MAP_IMAGE THEN
  EXISTS_TAC `general_linear_topology (adele_ring rational_field)
                (adele_topology rational_field)
               :((((real->complex)->complex)#
                  ((real->bool)->(num->real->bool)#
                   (num->real->bool)->bool))^2^2)
                topology` THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(ring_1(infinite_adele_ring rational_field),
     e:(real->bool)->(num->real->bool)#(num->real->bool)->bool) IN
    ring_carrier(adele_ring rational_field) /\
    ring_unit (adele_ring rational_field)
     (ring_1(infinite_adele_ring rational_field),e)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[adele_ring; RING_UNIT_PROD_RING; RING_UNIT_1; PROD_RING;
                IN_CROSS; RING_1] THEN
    ASM_MESON_TAC[ring_unit];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`general_linear_group(adele_ring rational_field)
      :((((real->complex)->complex)#
         ((real->bool)->(num->real->bool)#
          (num->real->bool)->bool))^2^2)group`;
    `general_linear_topology (adele_ring rational_field)
       (adele_topology rational_field)
      :((((real->complex)->complex)#
         ((real->bool)->(num->real->bool)#(num->real->bool)->bool))^2^2)
       topology`;
    `ring_mat2 (ring_1(infinite_adele_ring rational_field),
                e:(real->bool)->(num->real->bool)#(num->real->bool)->bool)
               (ring_0(adele_ring rational_field))
               (ring_0(adele_ring rational_field))
               (ring_1(adele_ring rational_field))`]
   TOPOLOGICAL_GROUP_HOMEOMORPHIC_MAPS) THEN
  ASM_REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_MATRIX_DET_MAT2; RING_0; RING_1; RING_MUL_RID;
                 RING_MUL_LZERO; RING_SUB_RZERO] THEN
    SIMP_TAC[ring_matrix; ring_mat2; LAMBDA_BETA; DIMINDEX_2] THEN
    REPEAT STRIP_TAC THEN REPEAT COND_CASES_TAC THEN
    ASM_REWRITE_TAC[RING_0; RING_1];
    SIMP_TAC[]]);;

let LTST_REALIZATION_CC = prove
 (`!(m:((((real->complex)->complex)#
         ((real->bool)->(num->real->bool)#(num->real->bool)->bool))^2^2)
       measure_space) d z u gen n (N:real->bool) (a:(real->bool)->complex)
    (b:(real->bool)->complex) f xi (s:(real->bool)->bool).
     production_pins rational_field (general_siegel_domain rational_field)
       (m,d,z,u,gen,n) /\
     smooth_cusp_realization_at rational_field (m,d,z,u,gen,n) (N,a,b)
       (f,xi,s)
     ==> production_pins rational_field
           (centre_cut_siegel_set rational_field (&1 / &2) (&1) (&1 / &2)
             (&2))
           (m,centre_cut_siegel_set rational_field (&1 / &2) (&1) (&1 / &2)
             (&2),
            z,u,gen,n) /\
         smooth_cusp_realization_at rational_field
           (m,centre_cut_siegel_set rational_field (&1 / &2) (&1) (&1 / &2)
             (&2),
            z,u,gen,n) (N,a,b) (f,xi,s)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[production_pins] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  ASM_REWRITE_TAC[smooth_cusp_realization_at] THEN
  MATCH_MP_TAC(TAUT
   `(d ==> d') ==> a /\ b /\ c /\ d /\ e ==> a /\ b /\ c /\ d' /\ e`) THEN
  DISCH_TAC THEN MATCH_MP_TAC LTST_CUSP_FORM_SUBSET THEN
  EXISTS_TAC `general_siegel_domain rational_field` THEN
  ASM_REWRITE_TAC[LTST_CC_SUBSET_GSD] THEN ASM_MESON_TAC[LTST_GSD_BOREL]);;

(* ------------------------------------------------------------------------- *)
(* T1. From arch_occurs_in_class_of over Qr = subfield_generated real_ring   *)
(* {} at the general Siegel domain to one realization at production pins of  *)
(* rational_field with the centre-cut Siegel set. The definition gives a     *)
(* complex eigensystem (N,a,b) that agrees with (Nr,ar,br) away from a       *)
(* finite set and a continuous realization (f,xi,s) of its raw central       *)
(* normalization at the pins of production_pins_of; these are production     *)
(* pins (LTST_PRODUCTION_PINS_OF), LTST_REALIZATION_CC passes to the         *)
(* centre-cut Siegel set, and the agreement at the prime ideals outside a    *)
(* finite set gives agreement at the ideals (p), p a prime outside the       *)
(* finite set of their norms. LTST_REALIZATION_OF_STAR_MEMBER is the case of *)
(* the property of lt_descent_star, at the real place of rational_field.     *)
(* ------------------------------------------------------------------------- *)

let LTST_REALIZATION_CC_EXISTS = prove
 (`!m d z u gen n f xi (s:(real->bool)->bool) theta.
        production_pins rational_field (general_siegel_domain rational_field)
          (m,d,z,u,gen,n) /\
        smooth_cusp_realization_at rational_field (m,d,z,u,gen,n) theta
          (f,xi,s)
        ==> ?m d z u gen n.
              production_pins rational_field
                (centre_cut_siegel_set rational_field (&1 / &2) (&1)
                   (&1 / &2) (&2))
                (m,d,z,u,gen,n) /\
              smooth_cusp_realization_at rational_field (m,d,z,u,gen,n)
                theta (f,xi,s)`,
  REPLICATE_TAC 9 GEN_TAC THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP LTST_REALIZATION_CC) THEN MESON_TAC[]);;

let LTST_REALIZATION_OF_ARCH_OCCURS = prove
 (`!(Nr:real->bool) (ar:(real->bool)->complex) (br:(real->bool)->complex)
    P.
        arch_occurs_in_class_of (subfield_generated real_ring {})
          (general_siegel_domain (subfield_generated real_ring {}))
          (Nr,ar,br) P
        ==> ?N a b f xi s m d z u gen n.
              production_pins rational_field
                (centre_cut_siegel_set rational_field (&1 / &2) (&1)
                   (&1 / &2) (&2))
                (m,d,z,u,gen,n) /\
              smooth_cusp_realization_at rational_field (m,d,z,u,gen,n)
                (to_raw_central rational_field (N,a,b)) (f,xi,s) /\
              hecke_eigensystem rational_field complex_ring (N,a,b) /\
              continuous_map
                (general_linear_topology (adele_ring rational_field)
                   (adele_topology rational_field),euclidean) f /\
              P f /\
              ?t. FINITE t /\
                  !p. prime p /\ ~(p IN t)
                      ==> a(ideal_generated (ring_of_integers rational_field)
                              {&p}) =
                          ar(lt_rat_prime real_ring p) /\
                          b(ideal_generated (ring_of_integers rational_field)
                              {&p}) =
                          br(lt_rat_prime real_ring p)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[arch_occurs_in_class_of; agrees_away_from_finite;
              GSYM RATIONAL_FIELD_PRIME_SUBFIELD_EQ;
              is_genuine_cusp_realization_at; RIGHT_AND_EXISTS_THM] THEN
  REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
   (X_CHOOSE_THEN `s1:(real->bool)->bool` STRIP_ASSUME_TAC)
   (CONJUNCTS_THEN2 (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) ASSUME_TAC))) THEN
  MP_TAC(ISPECL [`rational_field`; `general_siegel_domain rational_field`]
    LTST_PRODUCTION_PINS_OF) THEN
  REWRITE_TAC[NUMBER_FIELD_RATIONAL_FIELD_COMPAT;
              EXISTS_HAAR_MEASURE_GL2_ADELE_RATIONAL] THEN
  REWRITE_TAC[production_pins_of; IMP_IMP] THEN
  DISCH_THEN(MP_TAC o MATCH_MP LTST_REALIZATION_CC_EXISTS) THEN
  REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  EXISTS_TAC `IMAGE (ideal_norm (ring_of_integers rational_field))
                    (s1:(real->bool)->bool)` THEN
  ASM_SIMP_TAC[FINITE_IMAGE] THEN X_GEN_TAC `p:num` THEN STRIP_TAC THEN
  REWRITE_TAC[lt_rat_prime; GSYM RATIONAL_FIELD_PRIME_SUBFIELD_EQ;
              REAL_RING_OF_NUM] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[LTHC_RAT_PRIME_IDEAL] THEN
  DISCH_TAC THEN
  UNDISCH_TAC
   `~(p IN IMAGE (ideal_norm (ring_of_integers rational_field))
               (s1:(real->bool)->bool))` THEN
  REWRITE_TAC[IN_IMAGE] THEN
  EXISTS_TAC `ideal_generated (ring_of_integers rational_field) {&p:real}` THEN
  ASM_SIMP_TAC[LTHC_RAT_PRIME_IDEAL]);;

let LTST_REALIZATION_OF_STAR_MEMBER = prove
 (`!(Nr:real->bool) (ar:(real->bool)->complex) (br:(real->bool)->complex)
    (wt:int).
        arch_occurs_in_class_of (subfield_generated real_ring {})
          (general_siegel_domain (subfield_generated real_ring {}))
          (Nr,ar,br)
          (\f. !w. w IN real_infinite_places (subfield_generated real_ring {})
                   ==> has_arch_character_at0
                         (subfield_generated real_ring {}) w
                         (arch_weight_char_real wt) f /\
                       arch_smooth_at (subfield_generated real_ring {}) w f /\
                       !g. g IN group_carrier
                                 (general_linear_group
                                   (adele_ring
                                     (subfield_generated real_ring {})))
                           ==> arch_casimir_real
                                 (subfield_generated real_ring {}) w f g =
                               Cx(&1 / &4) * f g)
        ==> ?N a b f xi s m d z u gen n w.
              production_pins rational_field
                (centre_cut_siegel_set rational_field (&1 / &2) (&1)
                   (&1 / &2) (&2))
                (m,d,z,u,gen,n) /\
              smooth_cusp_realization_at rational_field (m,d,z,u,gen,n)
                (to_raw_central rational_field (N,a,b)) (f,xi,s) /\
              hecke_eigensystem rational_field complex_ring (N,a,b) /\
              continuous_map
                (general_linear_topology (adele_ring rational_field)
                   (adele_topology rational_field),euclidean) f /\
              w IN real_infinite_places rational_field /\
              has_arch_character_at0 rational_field w
                (arch_weight_char_real wt) f /\
              arch_smooth_at rational_field w f /\
              (!g. g IN group_carrier
                         (general_linear_group(adele_ring rational_field))
                   ==> arch_casimir_real rational_field w f g =
                       Cx(&1 / &4) * f g) /\
              ?t. FINITE t /\
                  !p. prime p /\ ~(p IN t)
                      ==> a(ideal_generated (ring_of_integers rational_field)
                              {&p}) =
                          ar(lt_rat_prime real_ring p) /\
                          b(ideal_generated (ring_of_integers rational_field)
                              {&p}) =
                          br(lt_rat_prime real_ring p)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP LTST_REALIZATION_OF_ARCH_OCCURS) THEN
  REWRITE_TAC[GSYM RATIONAL_FIELD_PRIME_SUBFIELD_EQ] THEN
  REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "arch") ASSUME_TAC))))) THEN
  EXISTS_TAC `\x:real. norm(RESTRICTION (ring_carrier rational_field) Cx x)`
    THEN
  SUBGOAL_THEN
   `(\x:real. norm(RESTRICTION (ring_carrier rational_field) Cx x)) IN
    real_infinite_places rational_field`
  ASSUME_TAC THENL
   [MP_TAC(MATCH_MP IN_REAL_INFINITE_PLACES_NORM
      RATIONAL_FIELD_CX_COMPLEX_EMBEDDING) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[real_embeddings; IN_ELIM_THM;
                RATIONAL_FIELD_CX_COMPLEX_EMBEDDING] THEN
    SIMP_TAC[RESTRICTION; REAL_CX];
    ALL_TAC] THEN
  REMOVE_THEN "arch" (MP_TAC o SPEC
   `\x:real. norm(RESTRICTION (ring_carrier rational_field) Cx x)`) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* T2. The scalar law and the Dirichlet character of the central character   *)
(* for a continuous realization at production pins of rational_field (any    *)
(* domain d0) of the raw central normalization of (N,a,b), when a power of   *)
(* b (p) is 1 at almost all primes p: the theorems                           *)
(* LTHC_RAT_GENUINE_REALIZATION_SCALAR_LAW and                               *)
(* LTHC_GENUINE_REALIZATION_DIRICHLET_CHARACTER of FLT/ltheckechar.ml, at    *)
(* pins that are only known to be production pins.                           *)
(* ------------------------------------------------------------------------- *)

let LTST_SCALAR_LAW_AND_CHARACTER = prove
 (`!m d z u gen n d0 (N:real->bool) (a:(real->bool)->complex)
    (b:(real->bool)->complex) f xi (s:(real->bool)->bool) (w:real->real).
        production_pins rational_field d0 (m,d,z,u,gen,n) /\
        smooth_cusp_realization_at rational_field (m,d,z,u,gen,n)
          (to_raw_central rational_field (N,a,b)) (f,xi,s) /\
        continuous_map
          (general_linear_topology (adele_ring rational_field)
             (adele_topology rational_field),euclidean) f /\
        w IN real_infinite_places rational_field /\
        (?k t. ~(k = 0) /\ FINITE t /\
               !p. prime p /\ ~(p IN t)
                   ==> b(ideal_generated (ring_of_integers rational_field)
                           {&p}) pow k = Cx(&1))
        ==> (!(t:real) g.
               &0 < t /\
               g IN group_carrier
                     (general_linear_group(adele_ring rational_field))
               ==> f(ring_matrix_mul (adele_ring rational_field) g
                       (arch_gl_incl_at rational_field w
                          (ring_mat2 (Cx t) (Cx(&0)) (Cx(&0)) (Cx t)))) =
                   Cx t * f g) /\
            ?D omega t.
               ~(D = 0) /\ dirichlet_character D omega /\ FINITE t /\
               (!p. prime p /\ ~(p IN t)
                    ==> b(ideal_generated (ring_of_integers rational_field)
                            {&p}) = omega p) /\
               (!x. ring_unit (adele_ring rational_field) x
                    ==> xi x = dirichlet_idele_char D omega x *
                               Cx(idele_norm rational_field x))`,
  let th_scr = REWRITE_RULE[is_genuine_cusp_realization_at]
                 LTHC_RAT_GENUINE_REALIZATION_SCALAR_LAW
  and th_chi = REWRITE_RULE[is_genuine_cusp_realization_at]
                 LTHC_GENUINE_REALIZATION_DIRICHLET_CHARACTER in
  REPEAT GEN_TAC THEN REWRITE_TAC[production_pins] THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC) THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "sm") (CONJUNCTS_THEN2
   (LABEL_TAC "ct") (CONJUNCTS_THEN2 (LABEL_TAC "w") (LABEL_TAC "bp")))) THEN
  CONJ_TAC THENL
   [USE_THEN "w" (fun wth -> USE_THEN "sm" (fun sm -> USE_THEN "ct"
     (fun ct -> USE_THEN "bp" (fun bp ->
        ACCEPT_TAC(MATCH_MP th_scr (CONJ wth (CONJ (CONJ sm ct) bp)))))));
    USE_THEN "sm" (fun sm -> USE_THEN "ct" (fun ct -> USE_THEN "bp"
     (fun bp -> ACCEPT_TAC(MATCH_MP th_chi (CONJ (CONJ sm ct) bp)))))]);;

(* ------------------------------------------------------------------------- *)
(* T1 and T2 joined: a member of lt_descent_star gives one realization with  *)
(* the hypotheses REALW(wt) of the two lines (see FLT/ltlinesproof.ml), in   *)
(* the order in which LT_WEIGHT_ONE_LINE and LT_WEIGHT_ZERO_LINE list them,  *)
(* for the raw eigensystem (N1,a1,b1), whose eigenvalues a1 (p) are          *)
(* c p * a(lt_rat_prime L p) at almost all primes p and whose Dirichlet      *)
(* character omega is b(lt_rat_prime L p) at almost all primes p. The        *)
(* hypothesis of T2 holds with the exponent 6 by LTHC_CENTRAL_VALUE_POW_6    *)
(* (FLT/ltheckechar.ml) and the agreement clauses.                           *)
(* ------------------------------------------------------------------------- *)

let LTST_STAR_MEMBER_REALW = prove
 (`!(L:A ring) (e:(A->A)->int^2^2) (N:A->bool) a b (c:num->complex)
    (Nr:real->bool) (ar:(real->bool)->complex) (br:(real->bool)->complex)
    (s0:num->bool) (wt:int).
     number_field L /\
     galois_extension(subfield_generated L {},L) I /\
     group_homomorphism
       (galois_group(subfield_generated L {},L) I,
        general_linear_group(integer_mod_ring 3)) e /\
     lt_det_dictionary_row L e /\
     agrees_away_from_finite
       (subfield_generated L (fixed_field L (lt_quat_h L e)))
       (formal_base_change
         (subfield_generated L {},
          subfield_generated L (fixed_field L (lt_quat_h L e)))
         I complex_ring (N,a,b))
       (eigensystem_map lt_iota (lt_lift_trace_seed L e (lt_quat_h L e))) /\
     FINITE s0 /\
     (!p. prime p /\ ~(p IN s0)
          ==> ar(lt_rat_prime real_ring p) = c p * a(lt_rat_prime L p) /\
              br(lt_rat_prime real_ring p) = b(lt_rat_prime L p)) /\
     arch_occurs_in_class_of (subfield_generated real_ring {})
       (general_siegel_domain (subfield_generated real_ring {}))
       (Nr,ar,br)
       (\f. !w. w IN real_infinite_places (subfield_generated real_ring {})
                ==> has_arch_character_at0
                      (subfield_generated real_ring {}) w
                      (arch_weight_char_real wt) f /\
                    arch_smooth_at (subfield_generated real_ring {}) w f /\
                    !g. g IN group_carrier
                              (general_linear_group
                                (adele_ring
                                  (subfield_generated real_ring {})))
                        ==> arch_casimir_real
                              (subfield_generated real_ring {}) w f g =
                            Cx(&1 / &4) * f g)
     ==> ?N1 a1 b1 f xi s1 m d z u gen n w D omega.
           (production_pins rational_field
              (centre_cut_siegel_set rational_field (&1 / &2) (&1)
                 (&1 / &2) (&2))
              (m,d,z,u,gen,n) /\
            smooth_cusp_realization_at rational_field (m,d,z,u,gen,n)
              (N1,a1,b1) (f,xi,s1) /\
            ring_ideal (ring_of_integers rational_field) N1 /\
            ~(N1 = {ring_0 rational_field}) /\
            continuous_map
              (general_linear_topology (adele_ring rational_field)
                 (adele_topology rational_field),euclidean) f /\
            w IN real_infinite_places rational_field /\
            has_arch_character_at0 rational_field w
              (arch_weight_char_real wt) f /\
            (!(t:real) g.
               &0 < t /\
               g IN group_carrier
                     (general_linear_group(adele_ring rational_field))
               ==> f(ring_matrix_mul (adele_ring rational_field) g
                       (arch_gl_incl_at rational_field w
                          (ring_mat2 (Cx t) (Cx(&0)) (Cx(&0)) (Cx t)))) =
                   Cx t * f g) /\
            ~(D = 0) /\ dirichlet_character D omega /\
            (!x. ring_unit (adele_ring rational_field) x
                 ==> xi x = dirichlet_idele_char D omega x *
                            Cx(idele_norm rational_field x)) /\
            arch_smooth_at rational_field w f /\
            (!g. g IN group_carrier
                       (general_linear_group(adele_ring rational_field))
                 ==> arch_casimir_real rational_field w f g =
                     Cx(&1 / &4) * f g)) /\
           (?t. FINITE t /\
                !p. prime p /\ ~(p IN t)
                    ==> a1(ideal_generated (ring_of_integers rational_field)
                             {&p}) =
                        c p * a(lt_rat_prime L p)) /\
           (?t. FINITE t /\
                !p. prime p /\ ~(p IN t)
                    ==> omega p = b(lt_rat_prime L p))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 (LABEL_TAC "ag") MP_TAC))))))) THEN
  MP_TAC(ISPECL
   [`L:A ring`; `e:(A->A)->int^2^2`; `N:A->bool`; `a:(A->bool)->complex`;
    `b:(A->bool)->complex`] LTHC_CENTRAL_VALUE_POW_6) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t6:num->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "six"))) THEN
  DISCH_THEN(MP_TAC o MATCH_MP LTST_REALIZATION_OF_STAR_MEMBER) THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `N1:real->bool` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `a1:(real->bool)->complex` THEN
  DISCH_THEN(X_CHOOSE_THEN `b1:(real->bool)->complex` (fun th ->
    EXISTS_TAC
     `\P:real->bool.
          inv(Cx(&(ideal_norm (ring_of_integers rational_field) P))) *
          (b1:(real->bool)->complex) P` THEN
    MP_TAC th)) THEN
  REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "pin") (CONJUNCTS_THEN2
   (LABEL_TAC "sm") (CONJUNCTS_THEN2 (LABEL_TAC "he") (CONJUNCTS_THEN2
     (LABEL_TAC "ct") (CONJUNCTS_THEN2 (LABEL_TAC "w") (CONJUNCTS_THEN2
       (LABEL_TAC "wt") (CONJUNCTS_THEN2 (LABEL_TAC "as") (CONJUNCTS_THEN2
         (LABEL_TAC "ca")
         (X_CHOOSE_THEN `t1:num->bool`
           (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "a1"))))))))))) THEN
  SUBGOAL_THEN
   `?k t. ~(k = 0) /\ FINITE t /\
          !p. prime p /\ ~(p IN t)
              ==> (b1:(real->bool)->complex)
                    (ideal_generated (ring_of_integers rational_field)
                       {&p}) pow k = Cx(&1)`
  (LABEL_TAC "bp") THENL
   [MAP_EVERY EXISTS_TAC [`6`; `t1 UNION s0 UNION t6:num->bool`] THEN
    ASM_REWRITE_TAC[FINITE_UNION; ARITH_EQ; IN_UNION; DE_MORGAN_THM] THEN
    X_GEN_TAC `p:num` THEN STRIP_TAC THEN
    USE_THEN "a1" (MP_TAC o SPEC `p:num`) THEN
    (ANTS_TAC THENL
      [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o CONJUNCT2)]) THEN
    USE_THEN "ag" (MP_TAC o SPEC `p:num`) THEN
    (ANTS_TAC THENL
      [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o CONJUNCT2)]) THEN
    USE_THEN "six" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "pin" (fun pin -> USE_THEN "sm" (fun sm -> USE_THEN "ct"
   (fun ct -> USE_THEN "w" (fun wth -> USE_THEN "bp" (fun bp ->
      MP_TAC(MATCH_MP LTST_SCALAR_LAW_AND_CHARACTER
        (CONJ pin (CONJ sm (CONJ ct (CONJ wth bp)))))))))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "scr")
   (X_CHOOSE_THEN `D:num` (X_CHOOSE_THEN `omega:num->complex`
     (X_CHOOSE_THEN `t3:num->bool`
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
         (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "om")
           (LABEL_TAC "xi"))))))))) THEN
  MAP_EVERY EXISTS_TAC [`D:num`; `omega:num->complex`] THEN
  REMOVE_THEN "he" (STRIP_ASSUME_TAC o REWRITE_RULE[hecke_eigensystem]) THEN
  REMOVE_THEN "sm" (ASSUME_TAC o REWRITE_RULE[to_raw_central]) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [EXISTS_TAC `t1 UNION s0:num->bool` THEN
    ASM_REWRITE_TAC[FINITE_UNION; IN_UNION; DE_MORGAN_THM] THEN
    X_GEN_TAC `p:num` THEN STRIP_TAC THEN
    USE_THEN "a1" (MP_TAC o SPEC `p:num`) THEN
    (ANTS_TAC THENL
      [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o CONJUNCT1)]) THEN
    USE_THEN "ag" (MP_TAC o SPEC `p:num`) THEN
    (ANTS_TAC THENL
      [ASM_REWRITE_TAC[]; DISCH_THEN(ACCEPT_TAC o CONJUNCT1)]);
    EXISTS_TAC `t3 UNION t1 UNION s0:num->bool` THEN
    ASM_REWRITE_TAC[FINITE_UNION; IN_UNION; DE_MORGAN_THM] THEN
    X_GEN_TAC `p:num` THEN STRIP_TAC THEN
    USE_THEN "om" (MP_TAC o SPEC `p:num`) THEN
    (ANTS_TAC THENL
      [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)]) THEN
    USE_THEN "a1" (MP_TAC o SPEC `p:num`) THEN
    (ANTS_TAC THENL
      [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o CONJUNCT2)]) THEN
    USE_THEN "ag" (MP_TAC o SPEC `p:num`) THEN
    (ANTS_TAC THENL
      [ASM_REWRITE_TAC[]; DISCH_THEN(ACCEPT_TAC o CONJUNCT2)])]);;

(* ------------------------------------------------------------------------- *)
(* T4. Parity. For a realization with the hypotheses of                      *)
(* LTDW_AUTOMORPHIC_OF_REALIZATION (FLT/ltdescentweight.ml), which gives     *)
(* complex_zpow (--Cx(&1)) wt = omega(D - 1): if omega is 1 at almost all    *)
(* primes then (-1)^wt = 1, and if omega is chi_-3 at almost all primes then *)
(* (-1)^wt = -1. For wt among 0, 1, -1 the first means wt = 0 and the second *)
(* wt = 1 or wt = -1.                                                        *)
(* ------------------------------------------------------------------------- *)

let LTST_WEIGHT_PARITY = prove
 (`!m d z u gen n (N:real->bool) (a:(real->bool)->complex)
    (b:(real->bool)->complex) f xi (s:(real->bool)->bool) (w:real->real)
    (wt:int) (D:num) (omega:num->complex).
        production_pins rational_field
          (centre_cut_siegel_set rational_field (&1 / &2) (&1) (&1 / &2)
             (&2))
          (m,d,z,u,gen,n) /\
        smooth_cusp_realization_at rational_field (m,d,z,u,gen,n) (N,a,b)
          (f,xi,s) /\
        ring_ideal (ring_of_integers rational_field) N /\
        ~(N = {ring_0 rational_field}) /\
        continuous_map
          (general_linear_topology (adele_ring rational_field)
             (adele_topology rational_field),euclidean) f /\
        w IN real_infinite_places rational_field /\
        has_arch_character_at0 rational_field w (arch_weight_char_real wt)
          f /\
        (!(t:real) g.
           &0 < t /\
           g IN group_carrier
                 (general_linear_group(adele_ring rational_field))
           ==> f(ring_matrix_mul (adele_ring rational_field) g
                   (arch_gl_incl_at rational_field w
                      (ring_mat2 (Cx t) (Cx(&0)) (Cx(&0)) (Cx t)))) =
               Cx t * f g) /\
        ~(D = 0) /\ dirichlet_character D omega /\
        (!x. ring_unit (adele_ring rational_field) x
             ==> xi x = dirichlet_idele_char D omega x *
                        Cx(idele_norm rational_field x))
        ==> ((?t. FINITE t /\
                  !p. prime p /\ ~(p IN t) ==> omega p = Cx(&1))
             ==> complex_zpow (--Cx(&1)) wt = Cx(&1)) /\
            ((?t. FINITE t /\
                  !p. prime p /\ ~(p IN t)
                      ==> omega p = Cx(real_of_int(chi_neg_three p)))
             ==> complex_zpow (--Cx(&1)) wt = --Cx(&1))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(SUBST1_TAC o CONJUNCT1 o CONJUNCT2 o
    MATCH_MP LTDW_AUTOMORPHIC_OF_REALIZATION) THEN
  POP_ASSUM(fun th ->
    let ths = CONJUNCTS th in
    ASSUME_TAC(el 8 ths) THEN ASSUME_TAC(el 9 ths)) THEN
  CONJ_TAC THEN DISCH_THEN(X_CHOOSE_THEN `t:num->bool` STRIP_ASSUME_TAC) THENL
   [MATCH_MP_TAC LTST_DIRICHLET_CHARACTER_TRIVIAL_NEG_1;
    MATCH_MP_TAC LTST_DIRICHLET_CHARACTER_CHI3_NEG_1] THEN
  EXISTS_TAC `t:num->bool` THEN ASM_REWRITE_TAC[]);;

let LTST_WEIGHT_CASES = prove
 (`!wt:int.
        wt = &0 \/ wt = &1 \/ wt = -- &1
        ==> (complex_zpow (--Cx(&1)) wt = Cx(&1) ==> wt = &0) /\
            (complex_zpow (--Cx(&1)) wt = --Cx(&1)
             ==> wt = &1 \/ wt = -- &1)`,
  GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[COMPLEX_ZPOW_0; COMPLEX_ZPOW_1; COMPLEX_ZPOW_MINUS1;
                  COMPLEX_INV_NEG; COMPLEX_INV_1] THEN
  REWRITE_TAC[GSYM CX_NEG; CX_INJ] THEN
  CONV_TAC INT_REDUCE_CONV THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
  REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* T5. A bound for the eigenvalues: under the hypotheses of the pinning      *)
(* theorem on L, e and the K6-agreement, norm(a(lt_rat_prime L p)) <= C at   *)
(* almost all primes p. By LTCC_RELATIONS the Satake power sum of degree d   *)
(* (the relative degree; d is 1, 2 or 3 by LTCC_REL_DEG) of a(p), b(p) is    *)
(* lt_iota of the trace of a lift lt_lift_of(e g), g in the Galois group,    *)
(* which is finite; b(p)^6 = 1 by LTHC_CENTRAL_VALUE_POW_6; and              *)
(* LTST_SATAKE_POW_BOUND gives the bound C0 + 2, C0 the largest absolute     *)
(* value of these traces.                                                    *)
(* ------------------------------------------------------------------------- *)

let LTST_PRIME_EIGENVALUE_BOUND = prove
 (`!(L:A ring) (e:(A->A)->int^2^2) (a:complex) (b:complex) f l C.
     group_homomorphism
       (galois_group(subfield_generated L {},L) I,
        general_linear_group(integer_mod_ring 3)) e /\
     f IN group_carrier(galois_group(subfield_generated L {},L) I) /\
     ring_matrix_det (integer_mod_ring 3) (e f) =
     ring_of_num (integer_mod_ring 3) l /\
     satake_pow complex_ring
       (lt_rel_deg (galois_group(subfield_generated L {},L) I)
                   (lt_quat_h L e) f) a b =
     lt_iota(ring_matrix_trace (zsqrtd_ring(--(&2)))
       (lt_lift_of(e(group_pow
         (galois_group(subfield_generated L {},L) I) f
         (lt_rel_deg (galois_group(subfield_generated L {},L) I)
                     (lt_quat_h L e) f))))) /\
     (l MOD 3 = 1 \/ l MOD 3 = 2) /\
     norm b <= &1 /\
     (!g. g IN group_carrier(galois_group(subfield_generated L {},L) I)
          ==> norm(lt_iota(ring_matrix_trace (zsqrtd_ring(--(&2)))
                     (lt_lift_of(e g)))) <= C)
     ==> norm a <= C + &2`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[INTEGER_MOD_RING_OF_NUM; INT_OF_NUM_REM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "sat")
     (CONJUNCTS_THEN2 (LABEL_TAC "mod") (CONJUNCTS_THEN2 ASSUME_TAC
       (LABEL_TAC "bd"))))))) THEN
  MP_TAC(ISPECL [`L:A ring`; `e:(A->A)->int^2^2`; `f:A->A`]
    LTCC_REL_DEG) THEN
  ASM_REWRITE_TAC[INT_OF_NUM_EQ] THEN
  ABBREV_TAC
   `d = lt_rel_deg (galois_group(subfield_generated (L:A ring) {},L) I)
                   (lt_quat_h L (e:(A->A)->int^2^2)) f` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "d2")
   (CONJUNCTS_THEN2 (LABEL_TAC "d13") (K ALL_TAC)))) THEN
  SUBGOAL_THEN `~(d = 0)` ASSUME_TAC THENL
   [REMOVE_THEN "mod" DISJ_CASES_TAC THENL
     [REMOVE_THEN "d13" MP_TAC; REMOVE_THEN "d2" MP_TAC] THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC LTST_SATAKE_POW_BOUND THEN
  MAP_EVERY EXISTS_TAC [`d:num`; `b:complex`] THEN ASM_REWRITE_TAC[] THEN
  USE_THEN "bd" MATCH_MP_TAC THEN MATCH_MP_TAC GROUP_POW THEN
  ASM_REWRITE_TAC[]);;

let LTST_EIGENVALUE_BOUND = prove
 (`!(L:A ring) (e:(A->A)->int^2^2) (N:A->bool) a b.
     number_field L /\
     galois_extension(subfield_generated L {},L) I /\
     group_isomorphism
       (galois_group(subfield_generated L {},L) I,
        general_linear_group(integer_mod_ring 3)) e /\
     lt_det_dictionary_row L e /\
     agrees_away_from_finite
       (subfield_generated L (fixed_field L (lt_quat_h L e)))
       (formal_base_change
         (subfield_generated L {},
          subfield_generated L (fixed_field L (lt_quat_h L e)))
         I complex_ring (N,a,b))
       (eigensystem_map lt_iota (lt_lift_trace_seed L e (lt_quat_h L e)))
     ==> ?C t. FINITE t /\
               !p. prime p /\ ~(p IN t)
                   ==> norm(a(lt_rat_prime L p)) <= C`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
  MP_TAC(ISPECL
   [`L:A ring`; `e:(A->A)->int^2^2`; `N:A->bool`; `a:(A->bool)->complex`;
    `b:(A->bool)->complex`] LTCC_RELATIONS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t0:num->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "rel"))) THEN
  MP_TAC(ISPECL
   [`L:A ring`; `e:(A->A)->int^2^2`; `N:A->bool`; `a:(A->bool)->complex`;
    `b:(A->bool)->complex`] LTHC_CENTRAL_VALUE_POW_6) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t6:num->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "six"))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[HAS_SIZE] o
    MATCH_MP LTCC_GL2F3_ISOMORPHIC_SIZE) THEN
  MP_TAC(ISPECL
   [`\g:A->A. norm(lt_iota(ring_matrix_trace (zsqrtd_ring(--(&2)))
                     (lt_lift_of((e:(A->A)->int^2^2) g))))`;
    `group_carrier(galois_group(subfield_generated (L:A ring) {},L) I)`]
   UPPER_BOUND_FINITE_SET_REAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `C0:real` (LABEL_TAC "bd")) THEN
  MAP_EVERY EXISTS_TAC
   [`(C0:real) + &2`; `(3:num) INSERT (t0 UNION t6)`] THEN
  ASM_REWRITE_TAC[FINITE_INSERT; FINITE_UNION; IN_INSERT; IN_UNION;
                  DE_MORGAN_THM] THEN
  X_GEN_TAC `p:num` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`L:A ring`; `p:num`] NUMBER_FIELD_PRIME_IDEALS_ABOVE_Q) THEN
  ASM_REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `Q:A->bool` STRIP_ASSUME_TAC o CONJUNCT1 o
    CONJUNCT2) THEN
  USE_THEN "rel" (MP_TAC o SPECL [`p:num`; `Q:A->bool`]) THEN
  (ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC]) THEN
  MATCH_MP_TAC LTST_PRIME_EIGENVALUE_BOUND THEN
  MAP_EVERY EXISTS_TAC
   [`L:A ring`; `e:(A->A)->int^2^2`;
    `(b:(A->bool)->complex)(lt_rat_prime L p)`;
    `frobenius_element(subfield_generated (L:A ring) {},L) I
       (ring_of_integers L) Q`;
    `p:num`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(SPECL [`3`; `p:num`] DIVIDES_PRIME_PRIME) THEN
    ASM_REWRITE_TAC[PRIME_3; DIVIDES_MOD] THEN ARITH_TAC;
    USE_THEN "six" (MP_TAC o SPEC `p:num`) THEN
    (ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC]) THEN
    DISCH_THEN(MP_TAC o AP_TERM `norm:complex->real`) THEN
    REWRITE_TAC[COMPLEX_NORM_POW; COMPLEX_NORM_CX; REAL_ABS_NUM] THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL
     [`norm((b:(A->bool)->complex)(lt_rat_prime L p))`; `6`]
     REAL_POW_EQ_1_IMP) THEN
    ASM_REWRITE_TAC[ARITH_EQ; REAL_ABS_NORM] THEN REAL_ARITH_TAC]);;

the_interface := ltstar_saved_interface;;
