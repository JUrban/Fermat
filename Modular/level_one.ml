(* ========================================================================= *)
(* Modular forms of level one: the structure of the spaces of forms.         *)
(*                                                                           *)
(* Write M_k = modular_forms k (group_carrier modular_group) and             *)
(* S_k = cusp_forms k (group_carrier modular_group) for an integer k,        *)
(* E_k = eisenstein_e k, Delta = modular_discriminant, and a_n(f) =          *)
(* qcoefficient (&1) f n for the coefficients of the q-expansion. Forms are  *)
(* total functions of which only the values on the upper half-plane matter,  *)
(* so equations between forms are stated for z IN upper_halfplane.           *)
(*                                                                           *)
(* Weight 0 and division by the discriminant:                                *)
(*   MODULAR_FORMS_WEIGHT_ZERO, CUSP_FORMS_WEIGHT_ZERO: M_0 is the constants *)
(*     and S_0 = 0 (by MODULAR_INVARIANT_BOUNDED_CONSTANT of                 *)
(*     Modular/modular_forms.ml: a bounded invariant holomorphic function is *)
(*     constant);                                                            *)
(*   MODULAR_FORMS_DIV, MODULAR_FORMS_DIV_DISCRIMINANT_POW: quotients by a   *)
(*     form without zeros, in particular f / Delta^m is in M_(k - 12 m) if   *)
(*     a_n(f) = 0 for n < m (by two lemmas on q-series of                    *)
(*     Multivariate/periodic_holomorphic.ml: division by a power of the      *)
(*     nome, QSERIES_DIV_NOME_POW, and powers of a series without constant   *)
(*     term, QCOEFFICIENT_POW_LOW);                                          *)
(*     MODULAR_FORMS_MUL_DISCRIMINANT_POW is the converse;                   *)
(*   MODULAR_FORMS_NEGATIVE_WEIGHT: M_k = 0 for k < 0.                       *)
(*                                                                           *)
(* Cusp forms and the Sturm bound:                                           *)
(*   CUSP_FORMS_LEVEL_ONE_DISCRIMINANT: S_k = Delta M_(k - 12), so S_k = 0   *)
(*     for k < 12 (CUSP_FORMS_LEVEL_ONE_SMALL_WEIGHT) and S_12 is spanned by *)
(*     Delta (CUSP_FORMS_WEIGHT_TWELVE);                                     *)
(*   MODULAR_FORMS_LEVEL_ONE_STURM, MODULAR_FORMS_LEVEL_ONE_STURM_EQ: a form *)
(*     of weight k is determined by its coefficients a_n with 12 n <= k.     *)
(*                                                                           *)
(* Small weights:                                                            *)
(*   MODULAR_FORMS_LEVEL_ONE_ODD_WEIGHT, MODULAR_FORMS_WEIGHT_TWO: M_k = 0   *)
(*     for odd k and for k = 2;                                              *)
(*   MODULAR_FORMS_LEVEL_ONE_DECOMPOSITION: if e is in M_k and a_0(e) = 1,   *)
(*     then every f in M_k is a_0(f) e + Delta g with g in M_(k - 12);       *)
(*   MODULAR_FORMS_LEVEL_ONE_CONSTANT_TERM,                                  *)
(*   MODULAR_FORMS_LEVEL_ONE_MULTIPLES: for k < 12 and for k = 14 this gives *)
(*     f = a_0(f) e, so that M_k is spanned by e; MODULAR_FORMS_WEIGHT_FOUR, *)
(*     ..., _FOURTEEN are the cases e = E_4, E_6, E_4^2, E_4 E_6, E_4^2 E_6. *)
(*                                                                           *)
(* Identities between Eisenstein series and the discriminant:                *)
(*   EISENSTEIN_E_8_EISENSTEIN_E_4: E_8 = E_4^2;                             *)
(*   EISENSTEIN_E_10_EISENSTEIN_E_4_6: E_10 = E_4 E_6;                       *)
(*   EISENSTEIN_E_14_EISENSTEIN_E_4_6: E_14 = E_4^2 E_6;                     *)
(*   MODULAR_DISCRIMINANT_EISENSTEIN_E: 1728 Delta = E_4^3 - E_6^2;          *)
(*   EISENSTEIN_E_12_EISENSTEIN_E_6: E_12 = E_6^2 + (762048 / 691) Delta;    *)
(*   DIVISOR_SUM_7_CONVOLUTION, DIVISOR_SUM_9_CONVOLUTION: by comparing      *)
(*     coefficients (QCOEFFICIENT_EISENSTEIN_E_MUL), with s_j for            *)
(*     divisor_sum j, the sum of the j-th powers of the divisors, and with   *)
(*     sums over the m from 1 to n - 1, for all n                            *)
(*       s_7(n) = s_3(n) + 120 sum s_3(m) s_3(n - m),                        *)
(*       11 s_9(n) + 10 s_3(n) = 21 s_5(n) + 5040 sum s_3(m) s_5(n - m).     *)
(*                                                                           *)
(* Generators:                                                               *)
(*   MODULAR_FORMS_LEVEL_ONE_EISENSTEIN_SPAN: for a natural number k, f is   *)
(*     in M_k if and only if f is a linear combination of the monomials      *)
(*     E_4^a E_6^b with 4 a + 6 b = k (a sum over the set of these pairs     *)
(*     (a,b), with coefficients c a b);                                      *)
(*   EISENSTEIN_E_4_6_INDEPENDENT: these monomials are linearly independent  *)
(*     (EISENSTEIN_E_4_II_NONZERO: E_4(i) is not 0, while E_6(i) = 0 by      *)
(*     EISENSTEIN_E_6_II of Modular/eisenstein.ml).                          *)
(*                                                                           *)
(* The dimension formula, in terms of coefficients: for a natural number k   *)
(* let d = k DIV 12 if k MOD 12 = 2 and d = k DIV 12 + 1 otherwise. Then     *)
(*   MODULAR_FORMS_LEVEL_ONE_DIMENSION_UNIQUE: a form of weight k is         *)
(*     determined by a_0, ..., a_(d-1);                                      *)
(*   MODULAR_FORMS_LEVEL_ONE_DIMENSION_EXISTS: for even k these coefficients *)
(*     can be prescribed (MODULAR_FORMS_LEVEL_ONE_DIMENSION is both          *)
(*     together, and CUSP_FORMS_LEVEL_ONE_DIMENSION the same for cusp forms  *)
(*     and a_1, ..., a_(d-1)).                                               *)
(*                                                                           *)
(* Method. The discriminant has no zeros in the upper half-plane and its     *)
(* expansion starts with q, so a form whose expansion starts with q^m can be *)
(* divided by Delta^m; forms of negative weight vanish because a suitable    *)
(* product of powers of f and Delta is a cusp form of weight 0. This gives   *)
(* the Sturm bound and S_k = Delta M_(k - 12). A form f of weight 2 with     *)
(* constant term a satisfies f E_4 = a E_6 and f E_6 = a E_8 by the Sturm    *)
(* bound, and the coefficients of q give a = 0, hence f = 0. For the         *)
(* generators, induction on the weight: subtract a_0(f) times a monomial of  *)
(* weight k, divide by Delta and use 1728 Delta = E_4^3 - E_6^2. For the     *)
(* independence, the value of a relation at i, where E_6 vanishes and E_4    *)
(* does not, gives the coefficient of the monomial without E_6; the rest is  *)
(* divisible by E_6, which can be cancelled since the holomorphic functions  *)
(* on a connected open set have no zero divisors                             *)
(* (HOLOMORPHIC_FUNCTION_ENTIRE). For the dimension formula, the forms       *)
(* E_4^a E_6^b Delta^m with 4 a + 6 b = k - 12 m and m < d have expansions   *)
(* starting with q^m, so the coefficients can be adjusted one at a time, and *)
(* a form with a_n = 0 for n < d is Delta^d times a form of negative weight  *)
(* or of weight 2.                                                           *)
(* ========================================================================= *)

needs "Modular/discriminant.ml";;

prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* The forms of weight 0 and level one are the constants, since a            *)
(* holomorphic function on the upper half-plane that is invariant under the  *)
(* modular group and bounded at +i oo is constant                            *)
(* (MODULAR_INVARIANT_BOUNDED_CONSTANT).                                     *)
(* ------------------------------------------------------------------------- *)

let MODULAR_FORMS_WEIGHT_ZERO = prove
 (`!f. f IN modular_forms (&0) (group_carrier modular_group) <=>
       ?c. !z. z IN upper_halfplane ==> f z = c`,
  GEN_TAC THEN EQ_TAC THENL
   [REWRITE_TAC[MODULAR_FORMS_LEVEL_ONE] THEN
    REWRITE_TAC[modular_slash; COMPLEX_ZPOW_0; COMPLEX_DIV_1] THEN
    REWRITE_TAC[MODULAR_INVARIANT_BOUNDED_CONSTANT];
    DISCH_THEN(X_CHOOSE_TAC `c:complex`) THEN
    MATCH_MP_TAC MODULAR_FORMS_EQ THEN
    EXISTS_TAC `\z:complex. (c:complex)` THEN
    ASM_REWRITE_TAC[MODULAR_FORMS_CONST; SUBSET_REFL]]);;

let CUSP_FORMS_WEIGHT_ZERO = prove
 (`!f. f IN cusp_forms (&0) (group_carrier modular_group) <=>
       !z. z IN upper_halfplane ==> f z = Cx(&0)`,
  GEN_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP CUSP_FORMS_IMP_MODULAR_FORMS) THEN
    REWRITE_TAC[MODULAR_FORMS_WEIGHT_ZERO] THEN
    DISCH_THEN(X_CHOOSE_TAC `c:complex`) THEN
    SUBGOAL_THEN `c = Cx(&0)` (fun th -> ASM_MESON_TAC[th]) THEN
    MATCH_MP_TAC(ISPEC `at_im_posinfinity` LIM_UNIQUE) THEN
    EXISTS_TAC `f:complex->complex` THEN
    REWRITE_TAC[TRIVIAL_LIMIT_AT_IM_POSINFINITY] THEN CONJ_TAC THENL
     [MATCH_MP_TAC LIM_EVENTUALLY THEN
      MP_TAC EVENTUALLY_AT_IM_POSINFINITY_UPPER_HALFPLANE THEN
      MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
      ASM_SIMP_TAC[];
      ASM_MESON_TAC[CUSP_FORMS_LIM_NULL]];
    DISCH_TAC THEN MATCH_MP_TAC CUSP_FORMS_EQ THEN
    EXISTS_TAC `\z:complex. Cx(&0)` THEN
    ASM_REWRITE_TAC[CUSP_FORMS_0; SUBSET_REFL]]);;

(* ------------------------------------------------------------------------- *)
(* Quotients of forms of level one: if the denominator h does not vanish on  *)
(* the upper half-plane, and the q-expansion of f starts no earlier than     *)
(* that of h, then f / h is a modular form of the difference of the weights. *)
(* ------------------------------------------------------------------------- *)

let MODULAR_FORMS_DIV = prove
 (`!k l m f h.
        f IN modular_forms k (group_carrier modular_group) /\
        h IN modular_forms l (group_carrier modular_group) /\
        (!z. z IN upper_halfplane ==> ~(h z = Cx(&0))) /\
        (!n. n < m ==> qcoefficient (&1) f n = Cx(&0)) /\
        (!n. n < m ==> qcoefficient (&1) h n = Cx(&0)) /\
        ~(qcoefficient (&1) h m = Cx(&0))
        ==> (\z. f z / h z) IN
            modular_forms (k - l) (group_carrier modular_group) /\
            qcoefficient (&1) (\z. f z / h z) 0 =
            qcoefficient (&1) f m / qcoefficient (&1) h m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `((\z. f z / h z) --> qcoefficient (&1) f m / qcoefficient (&1) h m)
    at_im_posinfinity`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `(\z. (f:complex->complex) z / h z) =
      (\z. (f z / nome (&1) z pow m) / (h z / nome (&1) z pow m))`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `z:complex` THEN
      SUBGOAL_THEN `~(nome (&1) z pow m = Cx(&0))` MP_TAC THENL
       [REWRITE_TAC[COMPLEX_POW_EQ_0; NOME_NZ]; CONV_TAC COMPLEX_FIELD];
      ALL_TAC] THEN
    MATCH_MP_TAC LIM_COMPLEX_DIV THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`&1`; `\z. (f:complex->complex) z / nome (&1) z pow m`;
        `\n. qcoefficient (&1) (f:complex->complex) (n + m)`; `&0`]
       QSERIES_LIMIT);
      MP_TAC(ISPECL
       [`&1`; `\z. (h:complex->complex) z / nome (&1) z pow m`;
        `\n. qcoefficient (&1) (h:complex->complex) (n + m)`; `&0`]
       QSERIES_LIMIT)] THEN
    REWRITE_TAC[REAL_LT_01; ADD_CLAUSES] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC QSERIES_DIV_NOME_POW THEN
    ASM_REWRITE_TAC[GSYM IN_UPPER_HALFPLANE] THEN
    ASM_SMT_TAC[MODULAR_FORMS_QSERIES; MODULAR_GROUP_GENERATORS];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[MODULAR_FORMS_LEVEL_ONE]) THEN
    REWRITE_TAC[MODULAR_FORMS_LEVEL_ONE] THEN
    REPEAT(FIRST_X_ASSUM(CONJUNCTS_THEN STRIP_ASSUME_TAC)) THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC HOLOMORPHIC_ON_DIV THEN ASM_REWRITE_TAC[];
      MAP_EVERY X_GEN_TAC [`g:int^2^2`; `z:complex`] THEN STRIP_TAC THEN
      REPEAT(FIRST_X_ASSUM(MP_TAC o SPECL [`g:int^2^2`; `z:complex`])) THEN
      ASM_REWRITE_TAC[modular_slash] THEN
      SUBGOAL_THEN `~(automorphy_factor g z = Cx(&0))` ASSUME_TAC THENL
       [ASM_SIMP_TAC[AUTOMORPHY_FACTOR_NONZERO_MODULAR]; ALL_TAC] THEN
      ASM_SIMP_TAC[COMPLEX_ZPOW_SUB] THEN
      SUBGOAL_THEN
       `~(complex_zpow (automorphy_factor g z) k = Cx(&0)) /\
        ~(complex_zpow (automorphy_factor g z) l = Cx(&0)) /\
        ~((h:complex->complex) z = Cx(&0))`
      MP_TAC THENL
       [ASM_SIMP_TAC[COMPLEX_ZPOW_EQ_0]; CONV_TAC COMPLEX_FIELD];
      MATCH_MP_TAC LIM_IMP_EVENTUALLY_BOUNDED THEN
      EXISTS_TAC `qcoefficient (&1) f m / qcoefficient (&1) h m` THEN
      ASM_REWRITE_TAC[]];
    DISCH_TAC THEN
    MATCH_MP_TAC(ISPEC `at_im_posinfinity` LIM_UNIQUE) THEN
    EXISTS_TAC `\z. (f:complex->complex) z / h z` THEN
    ASM_REWRITE_TAC[TRIVIAL_LIMIT_AT_IM_POSINFINITY] THEN
    MATCH_MP_TAC MODULAR_FORMS_LIMIT THEN
    MAP_EVERY EXISTS_TAC [`k - l:int`; `group_carrier modular_group`] THEN
    ASM_REWRITE_TAC[MODULAR_GROUP_GENERATORS]]);;

(* ------------------------------------------------------------------------- *)
(* Division by powers of the discriminant, and forms of negative weight.     *)
(* ------------------------------------------------------------------------- *)

let MODULAR_FORMS_DIV_DISCRIMINANT_POW = prove
 (`!k m f.
        f IN modular_forms k (group_carrier modular_group) /\
        (!n. n < m ==> qcoefficient (&1) f n = Cx(&0))
        ==> (\z. f z / modular_discriminant z pow m) IN
            modular_forms (k - &12 * &m) (group_carrier modular_group) /\
            qcoefficient (&1) (\z. f z / modular_discriminant z pow m) 0 =
            qcoefficient (&1) f m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC MODULAR_DISCRIMINANT_MODULAR_FORM THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`&1`; `modular_discriminant`; `qcoefficient (&1) modular_discriminant`;
    `&0`; `m:num`] QCOEFFICIENT_POW_LOW) THEN
  REWRITE_TAC[REAL_LT_01; MODULAR_DISCRIMINANT_QSERIES;
              QCOEFFICIENT_MODULAR_DISCRIMINANT_0;
              QCOEFFICIENT_MODULAR_DISCRIMINANT_1; COMPLEX_POW_ONE] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `&12 * &m:int = &m * &12` SUBST1_TAC THENL
   [INT_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:int`; `&m * &12:int`; `m:num`; `f:complex->complex`;
    `\z. modular_discriminant z pow m`] MODULAR_FORMS_DIV) THEN
  ASM_REWRITE_TAC[COMPLEX_POW_EQ_0; COMPLEX_DIV_1] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  SIMP_TAC[IN_UPPER_HALFPLANE; MODULAR_DISCRIMINANT_NONZERO] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC MODULAR_FORMS_POW THEN ASM_REWRITE_TAC[SUBSET_REFL];
    CONV_TAC COMPLEX_RING]);;

let MODULAR_FORMS_NEGATIVE_WEIGHT = prove
 (`!k f. k < &0 /\ f IN modular_forms k (group_carrier modular_group)
         ==> !z. z IN upper_halfplane ==> f z = Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `D = modular_discriminant` THEN
  SUBGOAL_THEN
   `D IN cusp_forms (&12) (group_carrier modular_group) /\
    (!z. z IN upper_halfplane ==> ~(D z = Cx(&0)))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "D" THEN
    REWRITE_TAC[MODULAR_DISCRIMINANT_CUSP_FORM; IN_UPPER_HALFPLANE;
                MODULAR_DISCRIMINANT_NONZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN `?n. ~(n = 0) /\ k:int = --(&n)` STRIP_ASSUME_TAC THENL
   [EXISTS_TAC `num_of_int(--k)` THEN
    SUBGOAL_THEN `&(num_of_int(--k)):int = --k` ASSUME_TAC THENL
     [MATCH_MP_TAC INT_OF_NUM_OF_INT THEN ASM_INT_ARITH_TAC; ALL_TAC] THEN
    CONJ_TAC THENL
     [DISCH_THEN(fun th -> POP_ASSUM MP_TAC THEN REWRITE_TAC[th]) THEN
      ASM_INT_ARITH_TAC;
      ASM_INT_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(SPEC `\z. (D:complex->complex) z pow n * f z pow 12`
    CUSP_FORMS_WEIGHT_ZERO) THEN
  MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> (p <=> q) ==> r`) THEN CONJ_TAC THENL
   [SUBGOAL_THEN `&0:int = &12 * k + &n * &12` SUBST1_TAC THENL
     [ASM_INT_ARITH_TAC; ALL_TAC] THEN
    ONCE_REWRITE_TAC[COMPLEX_MUL_SYM] THEN
    MATCH_MP_TAC CUSP_FORMS_MUL THEN REWRITE_TAC[SUBSET_REFL] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC MODULAR_FORMS_POW THEN ASM_REWRITE_TAC[SUBSET_REFL];
      ALL_TAC] THEN
    SUBGOAL_THEN `n = SUC(n - 1)` SUBST1_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[complex_pow; GSYM INT_OF_NUM_SUC] THEN
    SUBGOAL_THEN `(&(n - 1) + &1) * &12:int = &(n - 1) * &12 + &12`
    SUBST1_TAC THENL [INT_ARITH_TAC; ALL_TAC] THEN
    ONCE_REWRITE_TAC[COMPLEX_MUL_SYM] THEN
    MATCH_MP_TAC CUSP_FORMS_MUL THEN ASM_REWRITE_TAC[SUBSET_REFL] THEN
    MATCH_MP_TAC MODULAR_FORMS_POW THEN
    ASM_SIMP_TAC[SUBSET_REFL; CUSP_FORMS_IMP_MODULAR_FORMS];
    MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `z:complex` THEN
    ASM_CASES_TAC `z IN upper_halfplane` THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[COMPLEX_ENTIRE; COMPLEX_POW_EQ_0] THEN
    CONV_TAC NUM_REDUCE_CONV]);;

(* ------------------------------------------------------------------------- *)
(* Cusp forms of level one are the products of the discriminant and the      *)
(* forms of weight 12 less.                                                  *)
(* ------------------------------------------------------------------------- *)

let CUSP_FORMS_LEVEL_ONE_DISCRIMINANT = prove
 (`!k f. f IN cusp_forms k (group_carrier modular_group) <=>
         ?g. g IN modular_forms (k - &12) (group_carrier modular_group) /\
             !z. z IN upper_halfplane
                 ==> f z = modular_discriminant z * g z`,
  REPEAT GEN_TAC THEN EQ_TAC THENL
   [REWRITE_TAC[CUSP_FORMS_LEVEL_ONE_QCOEFFICIENT] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`k:int`; `1`; `f:complex->complex`]
      MODULAR_FORMS_DIV_DISCRIMINANT_POW) THEN
    ASM_REWRITE_TAC[ARITH_RULE `n < 1 <=> n = 0`; FORALL_UNWIND_THM2;
                    COMPLEX_POW_1; INT_MUL_RID] THEN
    STRIP_TAC THEN EXISTS_TAC `\z. f z / modular_discriminant z` THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `z:complex` THEN
    REWRITE_TAC[IN_UPPER_HALFPLANE] THEN
    DISCH_THEN(K(MP_TAC(SPEC `z:complex` MODULAR_DISCRIMINANT_NONZERO))) THEN
    CONV_TAC COMPLEX_FIELD;
    DISCH_THEN(X_CHOOSE_THEN `g:complex->complex` STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC CUSP_FORMS_EQ THEN
    EXISTS_TAC `\z. (g:complex->complex) z * modular_discriminant z` THEN
    ASM_SIMP_TAC[SUBSET_REFL; COMPLEX_MUL_SYM] THEN
    MP_TAC(ISPECL
     [`k - &12:int`; `&12:int`; `group_carrier modular_group`;
      `g:complex->complex`; `modular_discriminant`] CUSP_FORMS_MUL) THEN
    ASM_REWRITE_TAC[SUBSET_REFL; MODULAR_DISCRIMINANT_CUSP_FORM;
                    INT_SUB_ADD]]);;

let CUSP_FORMS_LEVEL_ONE_SMALL_WEIGHT = prove
 (`!k f. k < &12 /\ f IN cusp_forms k (group_carrier modular_group)
         ==> !z. z IN upper_halfplane ==> f z = Cx(&0)`,
  REWRITE_TAC[CUSP_FORMS_LEVEL_ONE_DISCRIMINANT] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[COMPLEX_ENTIRE] THEN DISJ2_TAC THEN
  MP_TAC(SPECL [`k - &12:int`; `g:complex->complex`]
    MODULAR_FORMS_NEGATIVE_WEIGHT) THEN
  ASM_SIMP_TAC[INT_ARITH `k - &12:int < &0 <=> k < &12`]);;

let CUSP_FORMS_WEIGHT_TWELVE = prove
 (`!f. f IN cusp_forms (&12) (group_carrier modular_group) <=>
       ?c. !z. z IN upper_halfplane ==> f z = c * modular_discriminant z`,
  GEN_TAC THEN
  REWRITE_TAC[CUSP_FORMS_LEVEL_ONE_DISCRIMINANT; INT_SUB_REFL;
              MODULAR_FORMS_WEIGHT_ZERO] THEN
  EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `g:complex->complex`
     (CONJUNCTS_THEN2 (X_CHOOSE_TAC `c:complex`) ASSUME_TAC)) THEN
    EXISTS_TAC `c:complex` THEN ASM_SIMP_TAC[COMPLEX_MUL_SYM];
    DISCH_THEN(X_CHOOSE_TAC `c:complex`) THEN
    EXISTS_TAC `\z:complex. (c:complex)` THEN
    ASM_SIMP_TAC[COMPLEX_MUL_SYM] THEN MESON_TAC[]]);;

let CUSP_FORMS_WEIGHT_TWELVE_QCOEFFICIENT = prove
 (`!f. f IN cusp_forms (&12) (group_carrier modular_group)
       ==> !z. z IN upper_halfplane
               ==> f z = qcoefficient (&1) f 1 * modular_discriminant z`,
  GEN_TAC THEN REWRITE_TAC[CUSP_FORMS_WEIGHT_TWELVE] THEN
  DISCH_THEN(X_CHOOSE_TAC `c:complex`) THEN
  SUBGOAL_THEN `qcoefficient (&1) f 1 = c` (fun th -> ASM_REWRITE_TAC[th]) THEN
  FIRST_ASSUM(SUBST1_TAC o SPEC `&1` o
    MATCH_MP QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE) THEN
  MP_TAC(ISPECL
   [`&12:int`; `group_carrier modular_group`; `c:complex`;
    `modular_discriminant`; `1`] QCOEFFICIENT_MODULAR_FORMS_CMUL) THEN
  REWRITE_TAC[MODULAR_GROUP_GENERATORS; MODULAR_DISCRIMINANT_MODULAR_FORM;
              QCOEFFICIENT_MODULAR_DISCRIMINANT_1; COMPLEX_MUL_RID]);;

(* ------------------------------------------------------------------------- *)
(* Multiplication by a power of the discriminant shifts the q-expansion.     *)
(* ------------------------------------------------------------------------- *)

let MODULAR_FORMS_MUL_DISCRIMINANT_POW = prove
 (`!k m f.
        f IN modular_forms k (group_carrier modular_group)
        ==> (\z. f z * modular_discriminant z pow m) IN
            modular_forms (k + &12 * &m) (group_carrier modular_group) /\
            (!n. n < m
                 ==> qcoefficient (&1)
                       (\z. f z * modular_discriminant z pow m) n =
                     Cx(&0)) /\
            qcoefficient (&1) (\z. f z * modular_discriminant z pow m) m =
            qcoefficient (&1) f 0`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(\z. modular_discriminant z pow m) IN
    modular_forms (&m * &12) (group_carrier modular_group)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULAR_FORMS_POW THEN
    REWRITE_TAC[SUBSET_REFL; MODULAR_DISCRIMINANT_MODULAR_FORM];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`&1`; `modular_discriminant`; `qcoefficient (&1) modular_discriminant`;
    `&0`; `m:num`] QCOEFFICIENT_POW_LOW) THEN
  REWRITE_TAC[REAL_LT_01; MODULAR_DISCRIMINANT_QSERIES;
              QCOEFFICIENT_MODULAR_DISCRIMINANT_0;
              QCOEFFICIENT_MODULAR_DISCRIMINANT_1; COMPLEX_POW_ONE] THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [SUBGOAL_THEN `&12 * &m:int = &m * &12` SUBST1_TAC THENL
     [INT_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC MODULAR_FORMS_MUL THEN ASM_REWRITE_TAC[SUBSET_REFL];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:int`; `&m * &12:int`; `group_carrier modular_group`;
    `f:complex->complex`; `\z. modular_discriminant z pow m`]
   QCOEFFICIENT_MODULAR_FORMS_MUL) THEN
  ASM_REWRITE_TAC[MODULAR_GROUP_GENERATORS] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN CONJ_TAC THENL
   [X_GEN_TAC `n:num` THEN DISCH_TAC THEN REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN
    MATCH_MP_TAC VSUM_EQ_0 THEN X_GEN_TAC `i:num` THEN
    REWRITE_TAC[IN_NUMSEG; COMPLEX_VEC_0] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `qcoefficient (&1) (\z. modular_discriminant z pow m) (n - i) = Cx(&0)`
     (fun th -> REWRITE_TAC[th; COMPLEX_MUL_RZERO]) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    SIMP_TAC[VSUM_CLAUSES_LEFT; LE_0; SUB_0] THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_RID] THEN
    MATCH_MP_TAC(COMPLEX_RING `b = Cx(&0) ==> a + b = a`) THEN
    REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN
    MATCH_MP_TAC VSUM_EQ_0 THEN X_GEN_TAC `i:num` THEN
    REWRITE_TAC[IN_NUMSEG; COMPLEX_VEC_0] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `qcoefficient (&1) (\z. modular_discriminant z pow m) (m - i) = Cx(&0)`
     (fun th -> REWRITE_TAC[th; COMPLEX_MUL_RZERO]) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The Sturm bound: a form of weight k and level one is determined by its    *)
(* coefficients of index at most k / 12.                                     *)
(* ------------------------------------------------------------------------- *)

let MODULAR_FORMS_LEVEL_ONE_STURM = prove
 (`!k f. f IN modular_forms k (group_carrier modular_group) /\
         (!n. &12 * &n <= k ==> qcoefficient (&1) f n = Cx(&0))
         ==> !z. z IN upper_halfplane ==> f z = Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `k:int < &0` THENL
   [ASM_MESON_TAC[MODULAR_FORMS_NEGATIVE_WEIGHT]; ALL_TAC] THEN
  SUBGOAL_THEN `?m. k:int = &m` (X_CHOOSE_THEN `m:num` SUBST_ALL_TAC) THENL
   [REWRITE_TAC[INT_OF_NUM_EXISTS] THEN ASM_INT_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`&m:int`; `m DIV 12 + 1`; `f:complex->complex`]
    MODULAR_FORMS_DIV_DISCRIMINANT_POW) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `n:num` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC[INT_OF_NUM_MUL; INT_OF_NUM_LE] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP
   (REWRITE_RULE[IMP_CONJ_ALT] MODULAR_FORMS_NEGATIVE_WEIGHT) o CONJUNCT1) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[INT_OF_NUM_MUL; INT_ARITH `a - b:int < &0 <=> a < b`;
                INT_OF_NUM_LT] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `z:complex` THEN
  ASM_CASES_TAC `z IN upper_halfplane` THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[COMPLEX_DIV_EQ_0; COMPLEX_POW_EQ_0] THEN
  MP_TAC(SPEC `z:complex` MODULAR_DISCRIMINANT_NONZERO) THEN
  ASM_SIMP_TAC[GSYM IN_UPPER_HALFPLANE]);;

let MODULAR_FORMS_LEVEL_ONE_STURM_EQ = prove
 (`!k f g. f IN modular_forms k (group_carrier modular_group) /\
           g IN modular_forms k (group_carrier modular_group) /\
           (!n. &12 * &n <= k
                ==> qcoefficient (&1) f n = qcoefficient (&1) g n)
           ==> !z. z IN upper_halfplane ==> f z = g z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:int`; `\z. (f:complex->complex) z - g z`]
    MODULAR_FORMS_LEVEL_ONE_STURM) THEN
  ASM_SIMP_TAC[MODULAR_FORMS_SUB; COMPLEX_SUB_0] THEN
  DISCH_THEN MATCH_MP_TAC THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:int`; `group_carrier modular_group`; `f:complex->complex`;
    `g:complex->complex`; `n:num`] QCOEFFICIENT_MODULAR_FORMS_SUB) THEN
  ASM_SIMP_TAC[MODULAR_GROUP_GENERATORS; COMPLEX_SUB_REFL]);;

(* ------------------------------------------------------------------------- *)
(* Forms of odd weight vanish, since minus the identity is in the group.     *)
(* ------------------------------------------------------------------------- *)

let MODULAR_FORMS_LEVEL_ONE_ODD_WEIGHT = prove
 (`!k f. f IN modular_forms k (group_carrier modular_group) /\
         ~(&2 divides k)
         ==> !z. z IN upper_halfplane ==> f z = Cx(&0)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC MODULAR_FORMS_ODD_WEIGHT THEN
  MAP_EVERY EXISTS_TAC [`k:int`; `group_carrier modular_group`] THEN
  ASM_REWRITE_TAC[IN_MODULAR_GROUP_MAT2] THEN INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* If e is a form of weight k with constant term 1, then every form of       *)
(* weight k is a multiple of e plus the discriminant times a form of weight  *)
(* k - 12.                                                                   *)
(* ------------------------------------------------------------------------- *)

let MODULAR_FORMS_LEVEL_ONE_DECOMPOSITION = prove
 (`!k e f.
        e IN modular_forms k (group_carrier modular_group) /\
        qcoefficient (&1) e 0 = Cx(&1) /\
        f IN modular_forms k (group_carrier modular_group)
        ==> ?g. g IN modular_forms (k - &12) (group_carrier modular_group) /\
                !z. z IN upper_halfplane
                    ==> f z = qcoefficient (&1) f 0 * e z +
                              modular_discriminant z * g z`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\z. f z - qcoefficient (&1) f 0 * e z) IN
    cusp_forms k (group_carrier modular_group)`
  MP_TAC THENL
   [REWRITE_TAC[CUSP_FORMS_LEVEL_ONE_QCOEFFICIENT] THEN
    ASM_SIMP_TAC[MODULAR_FORMS_SUB; MODULAR_FORMS_CMUL] THEN
    MP_TAC(ISPECL
     [`k:int`; `group_carrier modular_group`; `f:complex->complex`;
      `\z. qcoefficient (&1) f 0 * (e:complex->complex) z`; `0`]
     QCOEFFICIENT_MODULAR_FORMS_SUB) THEN
    MP_TAC(ISPECL
     [`k:int`; `group_carrier modular_group`; `qcoefficient (&1) f 0`;
      `e:complex->complex`; `0`] QCOEFFICIENT_MODULAR_FORMS_CMUL) THEN
    ASM_SIMP_TAC[MODULAR_FORMS_CMUL; MODULAR_GROUP_GENERATORS] THEN
    DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
    CONV_TAC COMPLEX_RING;
    REWRITE_TAC[CUSP_FORMS_LEVEL_ONE_DISCRIMINANT] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `g:complex->complex` THEN
    MATCH_MP_TAC MONO_AND THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `z:complex` THEN
    ASM_CASES_TAC `z IN upper_halfplane` THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC COMPLEX_RING]);;

(* ------------------------------------------------------------------------- *)
(* There are no forms of weight 2: for such a form f with constant term a,   *)
(* f E_4 = a E_6 and f E_6 = a E_8 by the Sturm bound, and the coefficients  *)
(* of index 1 give a = 0.                                                    *)
(* ------------------------------------------------------------------------- *)

let MODULAR_FORMS_WEIGHT_TWO = prove
 (`!f. f IN modular_forms (&2) (group_carrier modular_group)
       ==> !z. z IN upper_halfplane ==> f z = Cx(&0)`,
  let lemma = prove
   (`!k l f e e'.
        f IN modular_forms k (group_carrier modular_group) /\
        e IN modular_forms l (group_carrier modular_group) /\
        e' IN modular_forms (k + l) (group_carrier modular_group) /\
        qcoefficient (&1) e 0 = Cx(&1) /\
        qcoefficient (&1) e' 0 = Cx(&1) /\
        k + l < &12
        ==> qcoefficient (&1) f 0 * qcoefficient (&1) e 1 +
            qcoefficient (&1) f 1 =
            qcoefficient (&1) f 0 * qcoefficient (&1) e' 1`,
    REPEAT STRIP_TAC THEN
    MP_TAC(GEN `n:num` (ISPECL
     [`k:int`; `l:int`; `group_carrier modular_group`;
      `f:complex->complex`; `e:complex->complex`; `n:num`]
     QCOEFFICIENT_MODULAR_FORMS_MUL)) THEN
    MP_TAC(GEN `n:num` (ISPECL
     [`k + l:int`; `group_carrier modular_group`; `qcoefficient (&1) f 0`;
      `e':complex->complex`; `n:num`] QCOEFFICIENT_MODULAR_FORMS_CMUL)) THEN
    ASM_REWRITE_TAC[MODULAR_GROUP_GENERATORS] THEN REPEAT DISCH_TAC THEN
    SUBGOAL_THEN
     `!z. z IN upper_halfplane
          ==> f z * e z = qcoefficient (&1) f 0 * e' z`
    MP_TAC THENL
     [MATCH_MP_TAC MODULAR_FORMS_LEVEL_ONE_STURM_EQ THEN
      EXISTS_TAC `k + l:int` THEN
      ASM_SIMP_TAC[MODULAR_FORMS_MUL; MODULAR_FORMS_CMUL; SUBSET_REFL] THEN
      X_GEN_TAC `n:num` THEN DISCH_TAC THEN
      SUBGOAL_THEN `n = 0` SUBST1_TAC THENL
       [SUBGOAL_THEN `&12 * &n:int < &12` MP_TAC THENL
         [ASM_INT_ARITH_TAC;
          REWRITE_TAC[INT_OF_NUM_MUL; INT_OF_NUM_LT] THEN ARITH_TAC];
        ASM_REWRITE_TAC[VSUM_SING_NUMSEG; SUB_REFL; COMPLEX_MUL_RID]];
      DISCH_THEN(MP_TAC o SPEC `&1` o
        MATCH_MP QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE) THEN
      DISCH_THEN(MP_TAC o C AP_THM `1`) THEN ASM_REWRITE_TAC[] THEN
      CONV_TAC(ONCE_DEPTH_CONV EXPAND_VSUM_CONV) THEN
      ASM_REWRITE_TAC[ARITH; COMPLEX_MUL_RID]]) in
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `qcoefficient (&1) f 0 = Cx(&0)` ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`&2:int`; `&4:int`; `f:complex->complex`; `eisenstein_e 4`;
      `eisenstein_e 6`] lemma) THEN
    MP_TAC(ISPECL
     [`&2:int`; `&6:int`; `f:complex->complex`; `eisenstein_e 6`;
      `eisenstein_e 8`] lemma) THEN
    CONV_TAC INT_REDUCE_CONV THEN
    ASM_SIMP_TAC[EISENSTEIN_E_MODULAR_FORM; ARITH; DIVISOR_SUM_1;
                 QCOEFFICIENT_EISENSTEIN_E_4; QCOEFFICIENT_EISENSTEIN_E_6;
                 QCOEFFICIENT_EISENSTEIN_E_8; COMPLEX_MUL_RID] THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`&2 + &2:int`; `\z. (f:complex->complex) z * f z`]
    MODULAR_FORMS_LEVEL_ONE_STURM) THEN
  ASM_SIMP_TAC[MODULAR_FORMS_MUL; SUBSET_REFL; COMPLEX_ENTIRE] THEN
  DISCH_THEN MATCH_MP_TAC THEN X_GEN_TAC `n:num` THEN
  REWRITE_TAC[INT_OF_NUM_ADD; INT_OF_NUM_MUL; INT_OF_NUM_LE] THEN
  DISCH_THEN(SUBST1_TAC o MATCH_MP (ARITH_RULE
   `12 * n <= 2 + 2 ==> n = 0`)) THEN
  MP_TAC(ISPECL
   [`&2:int`; `&2:int`; `group_carrier modular_group`;
    `f:complex->complex`; `f:complex->complex`; `0`]
   QCOEFFICIENT_MODULAR_FORMS_MUL) THEN
  ASM_REWRITE_TAC[MODULAR_GROUP_GENERATORS] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_REWRITE_TAC[VSUM_SING_NUMSEG; COMPLEX_MUL_LZERO]);;

(* ------------------------------------------------------------------------- *)
(* The spaces of weight k < 12 and of weight 14 are at most one-dimensional. *)
(* ------------------------------------------------------------------------- *)

let MODULAR_FORMS_LEVEL_ONE_CONSTANT_TERM = prove
 (`!k e f.
        (k < &12 \/ k = &14) /\
        e IN modular_forms k (group_carrier modular_group) /\
        qcoefficient (&1) e 0 = Cx(&1) /\
        f IN modular_forms k (group_carrier modular_group)
        ==> !z. z IN upper_halfplane ==> f z = qcoefficient (&1) f 0 * e z`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `g:complex->complex` STRIP_ASSUME_TAC o
    MATCH_MP MODULAR_FORMS_LEVEL_ONE_DECOMPOSITION) THEN
  SUBGOAL_THEN `!z. z IN upper_halfplane ==> g z = Cx(&0)`
   (fun th -> ASM_SIMP_TAC[th; COMPLEX_MUL_RZERO; COMPLEX_ADD_RID]) THEN
  FIRST_X_ASSUM DISJ_CASES_TAC THENL
   [MATCH_MP_TAC MODULAR_FORMS_NEGATIVE_WEIGHT THEN
    EXISTS_TAC `k - &12:int` THEN ASM_REWRITE_TAC[] THEN ASM_INT_ARITH_TAC;
    MATCH_MP_TAC MODULAR_FORMS_WEIGHT_TWO THEN
    UNDISCH_TAC
     `g IN modular_forms (k - &12) (group_carrier modular_group)` THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC INT_REDUCE_CONV THEN REWRITE_TAC[]]);;

let MODULAR_FORMS_LEVEL_ONE_MULTIPLES = prove
 (`!k e. (k < &12 \/ k = &14) /\
         e IN modular_forms k (group_carrier modular_group) /\
         qcoefficient (&1) e 0 = Cx(&1)
         ==> !f. f IN modular_forms k (group_carrier modular_group) <=>
                 ?c. !z. z IN upper_halfplane ==> f z = c * e z`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC) THEN
  GEN_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN EXISTS_TAC `qcoefficient (&1) f 0` THEN
    MATCH_MP_TAC MODULAR_FORMS_LEVEL_ONE_CONSTANT_TERM THEN
    EXISTS_TAC `k:int` THEN ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_TAC `c:complex`) THEN
    MATCH_MP_TAC MODULAR_FORMS_EQ THEN
    EXISTS_TAC `\z. c * (e:complex->complex) z` THEN
    ASM_SIMP_TAC[MODULAR_FORMS_CMUL; SUBSET_REFL]]);;

(* ------------------------------------------------------------------------- *)
(* The monomials in E_4 and E_6: forms with constant term 1.                 *)
(* ------------------------------------------------------------------------- *)

let EISENSTEIN_E_4_6_MONOMIAL = prove
 (`!a b. (\z. eisenstein_e 4 z pow a * eisenstein_e 6 z pow b) IN
         modular_forms (&(4 * a + 6 * b)) (group_carrier modular_group) /\
         qcoefficient (&1)
           (\z. eisenstein_e 4 z pow a * eisenstein_e 6 z pow b) 0 = Cx(&1)`,
  REPEAT GEN_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [REWRITE_TAC[GSYM INT_OF_NUM_ADD; GSYM INT_OF_NUM_MUL] THEN
    ONCE_REWRITE_TAC[INT_MUL_SYM] THEN
    MATCH_MP_TAC MODULAR_FORMS_MUL THEN REWRITE_TAC[SUBSET_REFL] THEN
    CONJ_TAC THEN MATCH_MP_TAC MODULAR_FORMS_POW THEN
    SIMP_TAC[SUBSET_REFL; EISENSTEIN_E_MODULAR_FORM; ARITH; ETA_AX];
    DISCH_TAC THEN MATCH_MP_TAC MODULAR_FORMS_QCOEFFICIENT_0 THEN
    MAP_EVERY EXISTS_TAC
     [`&(4 * a + 6 * b):int`; `group_carrier modular_group`] THEN
    ASM_REWRITE_TAC[MODULAR_GROUP_GENERATORS] THEN
    MP_TAC(ISPECL
     [`at_im_posinfinity`; `\z. eisenstein_e 4 z pow a`;
      `\z. eisenstein_e 6 z pow b`; `Cx(&1) pow a`; `Cx(&1) pow b`]
     LIM_COMPLEX_MUL) THEN
    REWRITE_TAC[COMPLEX_POW_ONE; COMPLEX_MUL_LID] THEN
    DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`at_im_posinfinity`; `eisenstein_e 4`; `Cx(&1)`; `a:num`]
       LIM_COMPLEX_POW);
      MP_TAC(ISPECL
       [`at_im_posinfinity`; `eisenstein_e 6`; `Cx(&1)`; `b:num`]
       LIM_COMPLEX_POW)] THEN
    REWRITE_TAC[LIM_EISENSTEIN_E; COMPLEX_POW_ONE]]);;

(* ------------------------------------------------------------------------- *)
(* The forms of weight 4, 6, 8, 10 and 14, and the Eisenstein series of      *)
(* weight 8, 10 and 14 in terms of E_4 and E_6.                              *)
(* ------------------------------------------------------------------------- *)

let MODULAR_FORMS_WEIGHT_FOUR = prove
 (`!f. f IN modular_forms (&4) (group_carrier modular_group) <=>
       ?c. !z. z IN upper_halfplane ==> f z = c * eisenstein_e 4 z`,
  MATCH_MP_TAC MODULAR_FORMS_LEVEL_ONE_MULTIPLES THEN
  SIMP_TAC[EISENSTEIN_E_MODULAR_FORM; QCOEFFICIENT_EISENSTEIN_E; ARITH;
           ETA_AX] THEN
  CONV_TAC INT_REDUCE_CONV);;

let MODULAR_FORMS_WEIGHT_SIX = prove
 (`!f. f IN modular_forms (&6) (group_carrier modular_group) <=>
       ?c. !z. z IN upper_halfplane ==> f z = c * eisenstein_e 6 z`,
  MATCH_MP_TAC MODULAR_FORMS_LEVEL_ONE_MULTIPLES THEN
  SIMP_TAC[EISENSTEIN_E_MODULAR_FORM; QCOEFFICIENT_EISENSTEIN_E; ARITH;
           ETA_AX] THEN
  CONV_TAC INT_REDUCE_CONV);;

let EISENSTEIN_E_8_EISENSTEIN_E_4 = prove
 (`!z. z IN upper_halfplane
       ==> eisenstein_e 8 z = eisenstein_e 4 z pow 2`,
  MP_TAC(SPECL
   [`&8:int`; `\z. eisenstein_e 4 z pow 2 * eisenstein_e 6 z pow 0`;
    `eisenstein_e 8`] MODULAR_FORMS_LEVEL_ONE_CONSTANT_TERM) THEN
  MP_TAC(SPECL [`2`; `0`] EISENSTEIN_E_4_6_MONOMIAL) THEN
  CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC INT_REDUCE_CONV THEN
  SIMP_TAC[EISENSTEIN_E_MODULAR_FORM; QCOEFFICIENT_EISENSTEIN_E; ARITH] THEN
  REWRITE_TAC[complex_pow; COMPLEX_MUL_LID; COMPLEX_MUL_RID]);;

let EISENSTEIN_E_10_EISENSTEIN_E_4_6 = prove
 (`!z. z IN upper_halfplane
       ==> eisenstein_e 10 z = eisenstein_e 4 z * eisenstein_e 6 z`,
  MP_TAC(SPECL
   [`&10:int`; `\z. eisenstein_e 4 z pow 1 * eisenstein_e 6 z pow 1`;
    `eisenstein_e 10`] MODULAR_FORMS_LEVEL_ONE_CONSTANT_TERM) THEN
  MP_TAC(SPECL [`1`; `1`] EISENSTEIN_E_4_6_MONOMIAL) THEN
  CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC INT_REDUCE_CONV THEN
  SIMP_TAC[EISENSTEIN_E_MODULAR_FORM; QCOEFFICIENT_EISENSTEIN_E; ARITH] THEN
  REWRITE_TAC[COMPLEX_POW_1; COMPLEX_MUL_LID]);;

let EISENSTEIN_E_14_EISENSTEIN_E_4_6 = prove
 (`!z. z IN upper_halfplane
       ==> eisenstein_e 14 z = eisenstein_e 4 z pow 2 * eisenstein_e 6 z`,
  MP_TAC(SPECL
   [`&14:int`; `\z. eisenstein_e 4 z pow 2 * eisenstein_e 6 z pow 1`;
    `eisenstein_e 14`] MODULAR_FORMS_LEVEL_ONE_CONSTANT_TERM) THEN
  MP_TAC(SPECL [`2`; `1`] EISENSTEIN_E_4_6_MONOMIAL) THEN
  CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC INT_REDUCE_CONV THEN
  SIMP_TAC[EISENSTEIN_E_MODULAR_FORM; QCOEFFICIENT_EISENSTEIN_E; ARITH] THEN
  REWRITE_TAC[COMPLEX_POW_1; COMPLEX_MUL_LID]);;

let MODULAR_FORMS_WEIGHT_EIGHT = prove
 (`!f. f IN modular_forms (&8) (group_carrier modular_group) <=>
       ?c. !z. z IN upper_halfplane ==> f z = c * eisenstein_e 4 z pow 2`,
  MP_TAC(SPECL [`&8:int`; `eisenstein_e 8`]
    MODULAR_FORMS_LEVEL_ONE_MULTIPLES) THEN
  SIMP_TAC[EISENSTEIN_E_MODULAR_FORM; QCOEFFICIENT_EISENSTEIN_E; ARITH] THEN
  CONV_TAC INT_REDUCE_CONV THEN SIMP_TAC[EISENSTEIN_E_8_EISENSTEIN_E_4]);;

let MODULAR_FORMS_WEIGHT_TEN = prove
 (`!f. f IN modular_forms (&10) (group_carrier modular_group) <=>
       ?c. !z. z IN upper_halfplane
               ==> f z = c * eisenstein_e 4 z * eisenstein_e 6 z`,
  MP_TAC(SPECL [`&10:int`; `eisenstein_e 10`]
    MODULAR_FORMS_LEVEL_ONE_MULTIPLES) THEN
  SIMP_TAC[EISENSTEIN_E_MODULAR_FORM; QCOEFFICIENT_EISENSTEIN_E; ARITH] THEN
  CONV_TAC INT_REDUCE_CONV THEN SIMP_TAC[EISENSTEIN_E_10_EISENSTEIN_E_4_6]);;

let MODULAR_FORMS_WEIGHT_FOURTEEN = prove
 (`!f. f IN modular_forms (&14) (group_carrier modular_group) <=>
       ?c. !z. z IN upper_halfplane
               ==> f z = c * eisenstein_e 4 z pow 2 * eisenstein_e 6 z`,
  MP_TAC(SPECL [`&14:int`; `eisenstein_e 14`]
    MODULAR_FORMS_LEVEL_ONE_MULTIPLES) THEN
  SIMP_TAC[EISENSTEIN_E_MODULAR_FORM; QCOEFFICIENT_EISENSTEIN_E; ARITH] THEN
  CONV_TAC INT_REDUCE_CONV THEN SIMP_TAC[EISENSTEIN_E_14_EISENSTEIN_E_4_6]);;

(* ------------------------------------------------------------------------- *)
(* The discriminant in terms of E_4 and E_6.                                 *)
(* ------------------------------------------------------------------------- *)

let MODULAR_DISCRIMINANT_EISENSTEIN_E = prove
 (`!z. z IN upper_halfplane
       ==> Cx(&1728) * modular_discriminant z =
           eisenstein_e 4 z pow 3 - eisenstein_e 6 z pow 2`,
  SUBGOAL_THEN
   `!z. z IN upper_halfplane
        ==> Cx(&1728) * modular_discriminant z =
            eisenstein_e 4 z * eisenstein_e 8 z -
            eisenstein_e 6 z * eisenstein_e 6 z`
  MP_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `z:complex` THEN
    ASM_CASES_TAC `z IN upper_halfplane` THEN
    ASM_SIMP_TAC[EISENSTEIN_E_8_EISENSTEIN_E_4] THEN
    DISCH_THEN SUBST1_TAC THEN CONV_TAC COMPLEX_RING] THEN
  MP_TAC(SPEC `4` EISENSTEIN_E_MODULAR_FORM) THEN
  MP_TAC(SPEC `6` EISENSTEIN_E_MODULAR_FORM) THEN
  MP_TAC(SPEC `8` EISENSTEIN_E_MODULAR_FORM) THEN
  CONV_TAC NUM_REDUCE_CONV THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `(\z. eisenstein_e 4 z * eisenstein_e 8 z) IN
    modular_forms (&12) (group_carrier modular_group) /\
    (\z. eisenstein_e 6 z * eisenstein_e 6 z) IN
    modular_forms (&12) (group_carrier modular_group)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`&4:int`; `&8:int`; `group_carrier modular_group`;
        `eisenstein_e 4`; `eisenstein_e 8`] MODULAR_FORMS_MUL);
      MP_TAC(ISPECL
       [`&6:int`; `&6:int`; `group_carrier modular_group`;
        `eisenstein_e 6`; `eisenstein_e 6`] MODULAR_FORMS_MUL)] THEN
    ASM_REWRITE_TAC[SUBSET_REFL] THEN CONV_TAC INT_REDUCE_CONV THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC MODULAR_FORMS_LEVEL_ONE_STURM_EQ THEN EXISTS_TAC `&12:int` THEN
  ASM_SIMP_TAC[MODULAR_FORMS_CMUL; MODULAR_FORMS_SUB;
               MODULAR_DISCRIMINANT_MODULAR_FORM] THEN
  X_GEN_TAC `n:num` THEN
  REWRITE_TAC[INT_OF_NUM_MUL; INT_OF_NUM_LE;
              ARITH_RULE `12 * n <= 12 <=> n = 0 \/ n = 1`] THEN
  MP_TAC(ISPECL
   [`&12:int`; `group_carrier modular_group`; `Cx(&1728)`;
    `modular_discriminant`; `n:num`] QCOEFFICIENT_MODULAR_FORMS_CMUL) THEN
  MP_TAC(ISPECL
   [`&12:int`; `group_carrier modular_group`;
    `\z. eisenstein_e 4 z * eisenstein_e 8 z`;
    `\z. eisenstein_e 6 z * eisenstein_e 6 z`; `n:num`]
   QCOEFFICIENT_MODULAR_FORMS_SUB) THEN
  MP_TAC(ISPECL
   [`&4:int`; `&8:int`; `group_carrier modular_group`;
    `eisenstein_e 4`; `eisenstein_e 8`; `n:num`]
   QCOEFFICIENT_MODULAR_FORMS_MUL) THEN
  MP_TAC(ISPECL
   [`&6:int`; `&6:int`; `group_carrier modular_group`;
    `eisenstein_e 6`; `eisenstein_e 6`; `n:num`]
   QCOEFFICIENT_MODULAR_FORMS_MUL) THEN
  ASM_REWRITE_TAC[MODULAR_GROUP_GENERATORS;
                  MODULAR_DISCRIMINANT_MODULAR_FORM] THEN
  REPEAT(DISCH_THEN SUBST1_TAC) THEN
  DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC) THEN
  REWRITE_TAC[QCOEFFICIENT_MODULAR_DISCRIMINANT_0;
              QCOEFFICIENT_MODULAR_DISCRIMINANT_1] THEN
  CONV_TAC(ONCE_DEPTH_CONV EXPAND_VSUM_CONV) THEN
  REWRITE_TAC[QCOEFFICIENT_EISENSTEIN_E_4; QCOEFFICIENT_EISENSTEIN_E_6;
              QCOEFFICIENT_EISENSTEIN_E_8; DIVISOR_SUM_1; ARITH] THEN
  CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* Two arithmetic consequences of E_8 = E_4^2 and E_10 = E_4 E_6, by         *)
(* comparing coefficients (QCOEFFICIENT_EISENSTEIN_E_MUL).                   *)
(* ------------------------------------------------------------------------- *)

let DIVISOR_SUM_7_CONVOLUTION = prove
 (`!n. divisor_sum 7 n =
       divisor_sum 3 n +
       120 * nsum (1..n - 1) (\m. divisor_sum 3 m * divisor_sum 3 (n - m))`,
  GEN_TAC THEN ASM_CASES_TAC `n = 0` THENL
   [ASM_REWRITE_TAC[DIVISOR_SUM_0; ADD_CLAUSES] THEN
    SIMP_TAC[NSUM_TRIV_NUMSEG; ARITH; MULT_CLAUSES];
    ALL_TAC] THEN
  MP_TAC(SPECL [`4`; `4`; `n:num`] QCOEFFICIENT_EISENSTEIN_E_MUL) THEN
  SUBGOAL_THEN
   `qcoefficient (&1) (\z. eisenstein_e 4 z * eisenstein_e 4 z) =
    qcoefficient (&1) (eisenstein_e 8)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN
    SIMP_TAC[EISENSTEIN_E_8_EISENSTEIN_E_4; COMPLEX_POW_2];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[QCOEFFICIENT_EISENSTEIN_E_4; QCOEFFICIENT_EISENSTEIN_E_8;
                  BERNOULLI_CONV `bernoulli 4 (&0)`] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[GSYM CX_NEG; GSYM CX_MUL; GSYM CX_ADD; CX_INJ;
              GSYM REAL_OF_NUM_EQ; GSYM REAL_OF_NUM_ADD;
              GSYM REAL_OF_NUM_MUL] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN REAL_ARITH_TAC);;

let DIVISOR_SUM_9_CONVOLUTION = prove
 (`!n. 11 * divisor_sum 9 n + 10 * divisor_sum 3 n =
       21 * divisor_sum 5 n +
       5040 * nsum (1..n - 1) (\m. divisor_sum 3 m * divisor_sum 5 (n - m))`,
  GEN_TAC THEN ASM_CASES_TAC `n = 0` THENL
   [ASM_REWRITE_TAC[DIVISOR_SUM_0; ADD_CLAUSES] THEN
    SIMP_TAC[NSUM_TRIV_NUMSEG; ARITH; MULT_CLAUSES];
    ALL_TAC] THEN
  MP_TAC(SPECL [`4`; `6`; `n:num`] QCOEFFICIENT_EISENSTEIN_E_MUL) THEN
  SUBGOAL_THEN
   `qcoefficient (&1) (\z. eisenstein_e 4 z * eisenstein_e 6 z) =
    qcoefficient (&1) (eisenstein_e 10)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN
    SIMP_TAC[EISENSTEIN_E_10_EISENSTEIN_E_4_6];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[QCOEFFICIENT_EISENSTEIN_E_4; QCOEFFICIENT_EISENSTEIN_E_6;
                  QCOEFFICIENT_EISENSTEIN_E_10;
                  BERNOULLI_CONV `bernoulli 4 (&0)`;
                  BERNOULLI_CONV `bernoulli 6 (&0)`] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[GSYM CX_NEG; GSYM CX_MUL; GSYM CX_ADD; CX_INJ;
              GSYM REAL_OF_NUM_EQ; GSYM REAL_OF_NUM_ADD;
              GSYM REAL_OF_NUM_MUL] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Sums of monomials x^a y^b with 4 a + 6 b = k (isobaric polynomials of     *)
(* weight k in two variables of weights 4 and 6): the exponents, and the     *)
(* product with a monomial.                                                  *)
(* ------------------------------------------------------------------------- *)

let EVEN_EXISTS_4_6 = prove
 (`!k. EVEN k /\ ~(k = 2) <=> ?a b. 4 * a + 6 * b = k`,
  GEN_TAC THEN EQ_TAC THENL
   [REWRITE_TAC[EVEN_EXISTS] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `m:num`) ASSUME_TAC) THEN
    DISJ_CASES_THEN (X_CHOOSE_TAC `n:num`)
     (REWRITE_RULE[EVEN_EXISTS; ODD_EXISTS] (SPEC `m:num` EVEN_OR_ODD))
    THENL
     [MAP_EVERY EXISTS_TAC [`n:num`; `0`] THEN ASM_ARITH_TAC;
      MAP_EVERY EXISTS_TAC [`n - 1`; `1`] THEN ASM_ARITH_TAC];
    STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[EVEN_ADD; EVEN_MULT; ARITH] THEN
    MP_TAC(ARITH_RULE `a = 0 \/ 1 <= a`) THEN
    MP_TAC(ARITH_RULE `b = 0 \/ 1 <= b`) THEN ARITH_TAC]);;

let FINITE_ISOBARIC_EXPONENTS_4_6 = prove
 (`!k. FINITE {(a,b) | 4 * a + 6 * b = k}`,
  GEN_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `(0..k) CROSS (0..k)` THEN
  SIMP_TAC[FINITE_CROSS; FINITE_NUMSEG; SUBSET; FORALL_PAIR_THM;
           IN_ELIM_PAIR_THM; IN_CROSS; IN_NUMSEG] THEN
  ARITH_TAC);;

let ISOBARIC_POLYNOMIAL_4_6_MUL_MONOMIAL = prove
 (`!c x y i j k.
        x pow i * y pow j *
        vsum {(a,b) | 4 * a + 6 * b = k}
             (\(a,b). c a b * x pow a * y pow b) =
        vsum {(a,b) | 4 * a + 6 * b = k + 4 * i + 6 * j}
             (\(a,b). (if i <= a /\ j <= b then c (a - i) (b - j)
                       else Cx(&0)) *
                      x pow a * y pow b)`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC
   `vsum (IMAGE (\(a,b). a + i,b + j) {(a,b) | 4 * a + 6 * b = k})
         (\(a,b). (if i <= a /\ j <= b then c (a - i) (b - j)
                   else Cx(&0)) *
                  x pow a * y pow b)` THEN
  CONJ_TAC THENL
   [W(MP_TAC o PART_MATCH (lhand o rand) VSUM_IMAGE o rand o snd) THEN
    REWRITE_TAC[FINITE_ISOBARIC_EXPONENTS_4_6; FORALL_PAIR_THM; PAIR_EQ;
                EQ_ADD_RCANCEL] THEN
    SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; FINITE_ISOBARIC_EXPONENTS_4_6] THEN
    MATCH_MP_TAC VSUM_EQ THEN
    REWRITE_TAC[FORALL_PAIR_THM; o_THM; IN_ELIM_PAIR_THM] THEN
    REWRITE_TAC[LE_ADDR; ADD_SUB; COMPLEX_POW_ADD] THEN
    REPEAT STRIP_TAC THEN CONV_TAC COMPLEX_RING;
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC VSUM_SUPERSET THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; FORALL_PAIR_THM; IN_ELIM_PAIR_THM;
                IN_IMAGE; EXISTS_PAIR_THM; PAIR_EQ] THEN
    CONJ_TAC THENL [ARITH_TAC; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`a:num`; `b:num`] THEN
    ASM_CASES_TAC `(i:num) <= a /\ (j:num) <= b` THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_VEC_0] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
    MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN
    MAP_EVERY EXISTS_TAC [`a - i:num`; `b - j:num`] THEN ASM_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The forms of weight k are the isobaric polynomials of weight k in E_4 and *)
(* E_6: by induction on k, subtracting a multiple of a monomial and dividing *)
(* by the discriminant, which is (E_4^3 - E_6^2) / 1728.                     *)
(* ------------------------------------------------------------------------- *)

let MODULAR_FORMS_LEVEL_ONE_EISENSTEIN_SPAN = prove
 (`!k f. f IN modular_forms (&k) (group_carrier modular_group) <=>
         ?c. !z. z IN upper_halfplane
                 ==> f z = vsum {(a,b) | 4 * a + 6 * b = k}
                                (\(a,b). c a b * eisenstein_e 4 z pow a *
                                         eisenstein_e 6 z pow b)`,
  let lemma1 = prove
   (`!k c1 c2 c3 v x y.
        vsum {(a,b) | 4 * a + 6 * b = k}
             (\(a,b). (c1 a b + v * (c2 a b - c3 a b)) *
                      x pow a * y pow b) =
        vsum {(a,b) | 4 * a + 6 * b = k}
             (\(a,b). c1 a b * x pow a * y pow b) +
        v * (vsum {(a,b) | 4 * a + 6 * b = k}
                  (\(a,b). c2 a b * x pow a * y pow b) -
             vsum {(a,b) | 4 * a + 6 * b = k}
                  (\(a,b). c3 a b * x pow a * y pow b))`,
    REPEAT GEN_TAC THEN
    SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; GSYM VSUM_ADD; GSYM VSUM_SUB;
             FINITE_ISOBARIC_EXPONENTS_4_6] THEN
    MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
    REPEAT STRIP_TAC THEN CONV_TAC COMPLEX_RING)
  and lemma2 = prove
   (`!k a0 b0 u x y.
        4 * a0 + 6 * b0 = k
        ==> vsum {(a,b) | 4 * a + 6 * b = k}
                 (\(a,b). (if a0 <= a /\ b0 <= b then u else Cx(&0)) *
                          x pow a * y pow b) =
            u * x pow a0 * y pow b0`,
    REPEAT GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL
     [`\a:num b:num. (u:complex)`; `x:complex`; `y:complex`;
      `a0:num`; `b0:num`; `0`] ISOBARIC_POLYNOMIAL_4_6_MUL_MONOMIAL) THEN
    REWRITE_TAC[ADD_CLAUSES] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN `{(a,b) | 4 * a + 6 * b = 0} = {(0,0)}` SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; IN_ELIM_PAIR_THM; IN_SING;
                  PAIR_EQ] THEN
      ARITH_TAC;
      REWRITE_TAC[VSUM_SING; complex_pow] THEN CONV_TAC COMPLEX_RING]) in
  REPEAT GEN_TAC THEN EQ_TAC THENL
   [SPEC_TAC(`f:complex->complex`,`f:complex->complex`) THEN
    SPEC_TAC(`k:num`,`k:num`) THEN MATCH_MP_TAC num_WF THEN
    X_GEN_TAC `k:num` THEN DISCH_TAC THEN X_GEN_TAC `f:complex->complex` THEN
    DISCH_TAC;
    DISCH_THEN(X_CHOOSE_TAC `c:num->num->complex`) THEN
    MATCH_MP_TAC MODULAR_FORMS_EQ THEN
    EXISTS_TAC
     `\z. vsum {(a,b) | 4 * a + 6 * b = k}
               (\p. (\(a,b) z. c a b * eisenstein_e 4 z pow a *
                               eisenstein_e 6 z pow b) p z)` THEN
    REWRITE_TAC[SUBSET_REFL] THEN CONJ_TAC THENL
     [MATCH_MP_TAC MODULAR_FORMS_VSUM THEN
      REWRITE_TAC[FINITE_ISOBARIC_EXPONENTS_4_6; FORALL_PAIR_THM;
                  IN_ELIM_PAIR_THM] THEN
      MAP_EVERY X_GEN_TAC [`a:num`; `b:num`] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC MODULAR_FORMS_CMUL THEN
      REWRITE_TAC[EISENSTEIN_E_4_6_MONOMIAL];
      X_GEN_TAC `z:complex` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
      MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC[FORALL_PAIR_THM]]] THEN
  ASM_CASES_TAC `EVEN k /\ ~(k = 2)` THENL
   [ALL_TAC;
    SUBGOAL_THEN `!z. z IN upper_halfplane ==> f z = Cx(&0)` ASSUME_TAC THENL
     [FIRST_X_ASSUM(DISJ_CASES_TAC o REWRITE_RULE[DE_MORGAN_THM]) THENL
       [MATCH_MP_TAC MODULAR_FORMS_LEVEL_ONE_ODD_WEIGHT THEN
        EXISTS_TAC `&k:int` THEN
        ASM_REWRITE_TAC[GSYM num_divides; DIVIDES_2];
        MATCH_MP_TAC MODULAR_FORMS_WEIGHT_TWO THEN ASM_SMT_TAC[]];
      EXISTS_TAC `\a:num b:num. Cx(&0)` THEN
      ASM_SIMP_TAC[COMPLEX_MUL_LZERO] THEN REPEAT STRIP_TAC THEN
      CONV_TAC SYM_CONV THEN REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN
      MATCH_MP_TAC VSUM_EQ_0 THEN REWRITE_TAC[FORALL_PAIR_THM]]] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `a0:num` (X_CHOOSE_TAC `b0:num`) o
    GEN_REWRITE_RULE I [EVEN_EXISTS_4_6]) THEN
  MP_TAC(SPECL
   [`&k:int`; `\z. eisenstein_e 4 z pow a0 * eisenstein_e 6 z pow b0`;
    `f:complex->complex`] MODULAR_FORMS_LEVEL_ONE_DECOMPOSITION) THEN
  MP_TAC(SPECL [`a0:num`; `b0:num`] EISENSTEIN_E_4_6_MONOMIAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(X_CHOOSE_THEN `g:complex->complex` STRIP_ASSUME_TAC) THEN
  ASM_CASES_TAC `k < 12` THENL
   [EXISTS_TAC
     `\a b. if a0 <= a:num /\ b0 <= b:num
            then qcoefficient (&1) f 0 else Cx(&0)` THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN ASM_SIMP_TAC[lemma2] THEN
    MP_TAC(SPECL [`&k - &12:int`; `g:complex->complex`]
      MODULAR_FORMS_NEGATIVE_WEIGHT) THEN
    ASM_REWRITE_TAC[INT_ARITH `a - b:int < &0 <=> a < b`; INT_OF_NUM_LT] THEN
    DISCH_THEN(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST1_TAC THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN `&k - &12:int = &(k - 12)` SUBST_ALL_TAC THENL
   [MATCH_MP_TAC INT_OF_NUM_SUB THEN ASM_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `k - 12`) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `g:complex->complex`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `c':num->num->complex`) THEN
  EXISTS_TAC
   `\a b. (if a0 <= a:num /\ b0 <= b:num
           then qcoefficient (&1) f 0 else Cx(&0)) +
          inv(Cx(&1728)) *
          ((if 3 <= a /\ 0 <= b then c' (a - 3) (b - 0) else Cx(&0)) -
           (if 0 <= a /\ 2 <= b then c' (a - 0) (b - 2) else Cx(&0)))` THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN REWRITE_TAC[lemma1] THEN
  ASM_SIMP_TAC[lemma2] THEN
  MP_TAC(ISPECL
   [`c':num->num->complex`; `eisenstein_e 4 z`; `eisenstein_e 6 z`;
    `3`; `0`; `k - 12`] ISOBARIC_POLYNOMIAL_4_6_MUL_MONOMIAL) THEN
  MP_TAC(ISPECL
   [`c':num->num->complex`; `eisenstein_e 4 z`; `eisenstein_e 6 z`;
    `0`; `2`; `k - 12`] ISOBARIC_POLYNOMIAL_4_6_MUL_MONOMIAL) THEN
  ASM_SIMP_TAC[ARITH_RULE
   `~(k < 12) ==> (k - 12) + 4 * 3 + 6 * 0 = k /\
                  (k - 12) + 4 * 0 + 6 * 2 = k`] THEN
  REPEAT(DISCH_THEN(SUBST1_TAC o SYM)) THEN
  AP_TERM_TAC THEN REWRITE_TAC[complex_pow] THEN
  MATCH_MP_TAC(COMPLEX_FIELD
   `Cx(&1728) * d = x - y
    ==> d * t = inv(Cx(&1728)) * (x * Cx(&1) * t - Cx(&1) * y * t)`) THEN
  ASM_SIMP_TAC[MODULAR_DISCRIMINANT_EISENSTEIN_E]);;

(* ------------------------------------------------------------------------- *)
(* E_4 does not vanish at i (where E_6 does: EISENSTEIN_E_6_II).             *)
(* ------------------------------------------------------------------------- *)

let EISENSTEIN_E_4_II_NONZERO = prove
 (`~(eisenstein_e 4 ii = Cx(&0))`,
  MP_TAC(SPEC `ii` MODULAR_DISCRIMINANT_EISENSTEIN_E) THEN
  MP_TAC(SPEC `ii` MODULAR_DISCRIMINANT_NONZERO) THEN
  REWRITE_TAC[II_IN_UPPER_HALFPLANE; IM_II; REAL_LT_01; EISENSTEIN_E_6_II] THEN
  CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* The monomials E_4^a E_6^b of a given weight are linearly independent: in  *)
(* a relation, the value at i gives the coefficient of the monomial without  *)
(* E_6, and the rest of the relation can be divided by E_6.                  *)
(* ------------------------------------------------------------------------- *)

let EISENSTEIN_E_4_6_INDEPENDENT = prove
 (`!k c. (!z. z IN upper_halfplane
              ==> vsum {(a,b) | 4 * a + 6 * b = k}
                       (\(a,b). c a b * eisenstein_e 4 z pow a *
                                eisenstein_e 6 z pow b) = Cx(&0))
         ==> !a b. 4 * a + 6 * b = k ==> c a b = Cx(&0)`,
  let lemma1 = prove
   (`!k c. (!z. z IN upper_halfplane
                ==> vsum {(a,b) | 4 * a + 6 * b = k}
                         (\(a,b). c a b * eisenstein_e 4 z pow a *
                                  eisenstein_e 6 z pow b) = Cx(&0))
           ==> !a. 4 * a = k ==> c a 0 = Cx(&0)`,
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `ii`) THEN
    REWRITE_TAC[II_IN_UPPER_HALFPLANE; EISENSTEIN_E_6_II] THEN
    SUBGOAL_THEN
     `vsum {(a,b) | 4 * a + 6 * b = k}
           (\(a,b). c a b * eisenstein_e 4 ii pow a * Cx(&0) pow b) =
      vsum {(a:num,0)}
           (\(a,b). c a b * eisenstein_e 4 ii pow a * Cx(&0) pow b)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC VSUM_SUPERSET THEN
      REWRITE_TAC[SUBSET; FORALL_PAIR_THM; IN_ELIM_PAIR_THM; IN_SING;
                  PAIR_EQ] THEN
      CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      MAP_EVERY X_GEN_TAC [`a':num`; `b:num`] THEN
      ASM_CASES_TAC `b = 0` THENL
       [ASM_REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES] THEN
        DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
        MATCH_MP_TAC(TAUT `~p ==> p ==> q`) THEN ASM_ARITH_TAC;
        ASM_REWRITE_TAC[COMPLEX_POW_ZERO; COMPLEX_MUL_RZERO;
                        COMPLEX_VEC_0]];
      REWRITE_TAC[VSUM_SING; complex_pow; COMPLEX_MUL_RID; COMPLEX_ENTIRE;
                  COMPLEX_POW_EQ_0; EISENSTEIN_E_4_II_NONZERO]]) in
  let lemma2 = prove
   (`!k c. (!z. z IN upper_halfplane
                ==> vsum {(a,b) | 4 * a + 6 * b = k + 6}
                         (\(a,b). c a b * eisenstein_e 4 z pow a *
                                  eisenstein_e 6 z pow b) = Cx(&0))
           ==> !z. z IN upper_halfplane
                   ==> vsum {(a,b) | 4 * a + 6 * b = k}
                            (\(a,b). c a (b + 1) * eisenstein_e 4 z pow a *
                                     eisenstein_e 6 z pow b) = Cx(&0)`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP lemma1) THEN
    MP_TAC(ISPECL
     [`eisenstein_e 6`;
      `\z. vsum {(a,b) | 4 * a + 6 * b = k}
                (\(a,b). c a (b + 1) * eisenstein_e 4 z pow a *
                         eisenstein_e 6 z pow b)`;
      `upper_halfplane`] HOLOMORPHIC_FUNCTION_ENTIRE) THEN
    REWRITE_TAC[OPEN_UPPER_HALFPLANE; CONNECTED_UPPER_HALFPLANE] THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC HOLOMORPHIC_ON_IMP_CONTINUOUS_ON THEN
        REWRITE_TAC[HOLOMORPHIC_ON_EISENSTEIN_E];
        SUBGOAL_THEN
         `(\z. vsum {(a,b) | 4 * a + 6 * b = k}
                    (\(a,b). c a (b + 1) * eisenstein_e 4 z pow a *
                             eisenstein_e 6 z pow b)) IN
          modular_forms (&k) (group_carrier modular_group)`
        MP_TAC THENL
         [REWRITE_TAC[MODULAR_FORMS_LEVEL_ONE_EISENSTEIN_SPAN] THEN
          EXISTS_TAC `\a b. (c:num->num->complex) a (b + 1)` THEN
          REWRITE_TAC[];
          SIMP_TAC[IN_MODULAR_FORMS]];
        X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
        MP_TAC(ISPECL
         [`\a b. (c:num->num->complex) a (b + 1)`; `eisenstein_e 4 z`;
          `eisenstein_e 6 z`; `0`; `1`; `k:num`]
         ISOBARIC_POLYNOMIAL_4_6_MUL_MONOMIAL) THEN
        REWRITE_TAC[complex_pow; COMPLEX_POW_1; COMPLEX_MUL_LID; LE_0; SUB_0;
                    ARITH_RULE `k + 4 * 0 + 6 * 1 = k + 6`] THEN
        DISCH_THEN SUBST1_TAC THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[] THEN
        DISCH_THEN(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
        MATCH_MP_TAC VSUM_EQ THEN
        REWRITE_TAC[FORALL_PAIR_THM; IN_ELIM_PAIR_THM] THEN
        MAP_EVERY X_GEN_TAC [`a:num`; `b:num`] THEN DISCH_TAC THEN
        ASM_CASES_TAC `b = 0` THENL
         [ASM_REWRITE_TAC[ARITH] THEN
          SUBGOAL_THEN `(c:num->num->complex) a 0 = Cx(&0)`
           (fun th -> REWRITE_TAC[th]) THEN
          FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
          ASM_SIMP_TAC[SUB_ADD; LE_1]]];
      DISCH_THEN(DISJ_CASES_THEN MP_TAC) THENL
       [MP_TAC(ISPECL
         [`&6:int`; `group_carrier modular_group`; `eisenstein_e 6`]
         MODULAR_FORMS_EQ_0) THEN
        SIMP_TAC[MODULAR_GROUP_GENERATORS; EISENSTEIN_E_MODULAR_FORM;
                 ARITH] THEN
        DISCH_THEN(K ALL_TAC) THEN
        DISCH_THEN(MP_TAC o SPEC `0`) THEN
        REWRITE_TAC[QCOEFFICIENT_EISENSTEIN_E; CX_INJ] THEN REAL_ARITH_TAC;
        REWRITE_TAC[]]]) in
  SUBGOAL_THEN
   `!b k c. (!z. z IN upper_halfplane
                 ==> vsum {(a,b) | 4 * a + 6 * b = k}
                          (\(a,b). c a b * eisenstein_e 4 z pow a *
                                   eisenstein_e 6 z pow b) = Cx(&0))
            ==> !a. 4 * a + 6 * b = k ==> c a b = Cx(&0)`
   (fun th -> MESON_TAC[th]) THEN
  INDUCT_TAC THENL
   [REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES; lemma1]; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`k - 6`; `\a b. (c:num->num->complex) a (b + 1)`]) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [MATCH_MP_TAC lemma2 THEN
    SUBGOAL_THEN `k - 6 + 6 = k` (fun th -> ASM_REWRITE_TAC[th]) THEN
    ASM_ARITH_TAC;
    DISCH_THEN(MP_TAC o SPEC `a:num`) THEN REWRITE_TAC[ADD1] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The dimension formula in terms of coefficients: with d = k DIV 12 for     *)
(* k = 2 (mod 12) and d = k DIV 12 + 1 for the other even k, a form of       *)
(* weight k is determined by its first d coefficients, and these can be      *)
(* prescribed.                                                               *)
(* ------------------------------------------------------------------------- *)

let MODULAR_FORMS_LEVEL_ONE_DIMENSION_UNIQUE = prove
 (`!k f g.
        f IN modular_forms (&k) (group_carrier modular_group) /\
        g IN modular_forms (&k) (group_carrier modular_group) /\
        (!n. n < (if k MOD 12 = 2 then k DIV 12 else k DIV 12 + 1)
             ==> qcoefficient (&1) f n = qcoefficient (&1) g n)
        ==> !z. z IN upper_halfplane ==> f z = g z`,
  let lemma = prove
   (`!k m h.
        h IN modular_forms (&k) (group_carrier modular_group) /\
        (k < 12 * m \/ k = 12 * m + 2) /\
        (!n. n < m ==> qcoefficient (&1) h n = Cx(&0))
        ==> !z. z IN upper_halfplane ==> h z = Cx(&0)`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
    MP_TAC(SPECL [`&k:int`; `m:num`; `h:complex->complex`]
      MODULAR_FORMS_DIV_DISCRIMINANT_POW) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    SUBGOAL_THEN
     `!z. z IN upper_halfplane
          ==> (\z. h z / modular_discriminant z pow m) z = Cx(&0)`
    MP_TAC THENL
     [FIRST_X_ASSUM(DISJ_CASES_TAC o check (is_disj o concl)) THENL
       [MATCH_MP_TAC MODULAR_FORMS_NEGATIVE_WEIGHT THEN
        EXISTS_TAC `&k - &12 * &m:int` THEN
        ASM_REWRITE_TAC[INT_OF_NUM_MUL; INT_OF_NUM_LT;
                        INT_ARITH `a - b:int < &0 <=> a < b`];
        MATCH_MP_TAC MODULAR_FORMS_WEIGHT_TWO THEN
        SUBGOAL_THEN `&2:int = &k - &12 * &m` SUBST1_TAC THENL
         [ASM_REWRITE_TAC[GSYM INT_OF_NUM_ADD; GSYM INT_OF_NUM_MUL] THEN
          INT_ARITH_TAC;
          FIRST_ASSUM ACCEPT_TAC]];
      MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `z:complex` THEN
      ASM_CASES_TAC `z IN upper_halfplane` THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[COMPLEX_DIV_EQ_0; COMPLEX_POW_EQ_0] THEN
      MP_TAC(SPEC `z:complex` MODULAR_DISCRIMINANT_NONZERO) THEN
      ASM_SIMP_TAC[GSYM IN_UPPER_HALFPLANE]]) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL
   [`k:num`; `if k MOD 12 = 2 then k DIV 12 else k DIV 12 + 1`;
    `\z. (f:complex->complex) z - g z`] lemma) THEN
  ASM_SIMP_TAC[MODULAR_FORMS_SUB; COMPLEX_SUB_0] THEN
  DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [COND_CASES_TAC THEN ASM_ARITH_TAC;
    X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`&k:int`; `group_carrier modular_group`; `f:complex->complex`;
      `g:complex->complex`; `n:num`] QCOEFFICIENT_MODULAR_FORMS_SUB) THEN
    ASM_SIMP_TAC[MODULAR_GROUP_GENERATORS; COMPLEX_SUB_REFL]]);;

let MODULAR_FORMS_LEVEL_ONE_DIMENSION_EXISTS = prove
 (`!k b. EVEN k
         ==> ?f. f IN modular_forms (&k) (group_carrier modular_group) /\
                 !n. n < (if k MOD 12 = 2 then k DIV 12 else k DIV 12 + 1)
                     ==> qcoefficient (&1) f n = b n`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `d = if k MOD 12 = 2 then k DIV 12 else k DIV 12 + 1` THEN
  SUBGOAL_THEN
   `!m. m <= d
        ==> ?f. f IN modular_forms (&k) (group_carrier modular_group) /\
                !n. n < m ==> qcoefficient (&1) f n = b n`
   (fun th -> MESON_TAC[th; LE_REFL]) THEN
  INDUCT_TAC THENL
   [DISCH_TAC THEN EXISTS_TAC `\z:complex. Cx(&0)` THEN
    REWRITE_TAC[MODULAR_FORMS_0; LT];
    ALL_TAC] THEN
  DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `SUC m <= d` THEN ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:complex->complex` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `12 * m <= k /\ ~(k - 12 * m = 2)` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `SUC m <= d` THEN EXPAND_TAC "d" THEN COND_CASES_TAC THEN
    REWRITE_TAC[ARITH_RULE `SUC m <= n + 1 <=> m < n \/ m = n`] THEN
    POP_ASSUM MP_TAC THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?e. e IN modular_forms (&k) (group_carrier modular_group) /\
        (!n. n < m ==> qcoefficient (&1) e n = Cx(&0)) /\
        qcoefficient (&1) e m = Cx(&1)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPEC `k - 12 * m` EVEN_EXISTS_4_6) THEN
    ASM_REWRITE_TAC[EVEN_SUB; EVEN_MULT; ARITH] THEN
    DISCH_THEN(X_CHOOSE_THEN `a0:num` (X_CHOOSE_TAC `b0:num`)) THEN
    MP_TAC(SPECL [`a0:num`; `b0:num`] EISENSTEIN_E_4_6_MONOMIAL) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(SPECL
     [`&(k - 12 * m):int`; `m:num`;
      `\z. eisenstein_e 4 z pow a0 * eisenstein_e 6 z pow b0`]
     MODULAR_FORMS_MUL_DISCRIMINANT_POW) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `&(k - 12 * m) + &12 * &m:int = &k` SUBST1_TAC THENL
     [REWRITE_TAC[INT_OF_NUM_MUL; INT_OF_NUM_ADD; INT_OF_NUM_EQ] THEN
      UNDISCH_TAC `12 * m <= k` THEN ARITH_TAC;
      DISCH_TAC] THEN
    EXISTS_TAC
     `\z. (eisenstein_e 4 z pow a0 * eisenstein_e 6 z pow b0) *
          modular_discriminant z pow m` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC
   `\z. (f:complex->complex) z + (b m - qcoefficient (&1) f m) * e z` THEN
  ASM_SIMP_TAC[MODULAR_FORMS_ADD; MODULAR_FORMS_CMUL] THEN
  X_GEN_TAC `n:num` THEN REWRITE_TAC[LT] THEN
  MP_TAC(ISPECL
   [`&k:int`; `group_carrier modular_group`; `f:complex->complex`;
    `\z. (b m - qcoefficient (&1) f m) * (e:complex->complex) z`; `n:num`]
   QCOEFFICIENT_MODULAR_FORMS_ADD) THEN
  MP_TAC(ISPECL
   [`&k:int`; `group_carrier modular_group`;
    `(b:num->complex) m - qcoefficient (&1) f m`; `e:complex->complex`;
    `n:num`] QCOEFFICIENT_MODULAR_FORMS_CMUL) THEN
  ASM_SIMP_TAC[MODULAR_FORMS_CMUL; MODULAR_GROUP_GENERATORS] THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
  STRIP_TAC THEN ASM_SIMP_TAC[] THEN CONV_TAC COMPLEX_RING);;

let MODULAR_FORMS_LEVEL_ONE_DIMENSION = prove
 (`!k. EVEN k
       ==> (!b. ?f. f IN modular_forms (&k) (group_carrier modular_group) /\
                    !n. n < (if k MOD 12 = 2 then k DIV 12
                             else k DIV 12 + 1)
                        ==> qcoefficient (&1) f n = b n) /\
           (!f g. f IN modular_forms (&k) (group_carrier modular_group) /\
                  g IN modular_forms (&k) (group_carrier modular_group) /\
                  (!n. n < (if k MOD 12 = 2 then k DIV 12
                            else k DIV 12 + 1)
                       ==> qcoefficient (&1) f n = qcoefficient (&1) g n)
                  ==> !z. z IN upper_halfplane ==> f z = g z)`,
  SIMP_TAC[MODULAR_FORMS_LEVEL_ONE_DIMENSION_EXISTS] THEN
  REWRITE_TAC[MODULAR_FORMS_LEVEL_ONE_DIMENSION_UNIQUE]);;

let CUSP_FORMS_LEVEL_ONE_DIMENSION = prove
 (`!k. EVEN k
       ==> (!b. ?f. f IN cusp_forms (&k) (group_carrier modular_group) /\
                    !n. 1 <= n /\
                        n < (if k MOD 12 = 2 then k DIV 12
                             else k DIV 12 + 1)
                        ==> qcoefficient (&1) f n = b n) /\
           (!f g. f IN cusp_forms (&k) (group_carrier modular_group) /\
                  g IN cusp_forms (&k) (group_carrier modular_group) /\
                  (!n. 1 <= n /\
                       n < (if k MOD 12 = 2 then k DIV 12
                            else k DIV 12 + 1)
                       ==> qcoefficient (&1) f n = qcoefficient (&1) g n)
                  ==> !z. z IN upper_halfplane ==> f z = g z)`,
  GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
   [X_GEN_TAC `b:num->complex` THEN
    ASM_CASES_TAC
     `(if k MOD 12 = 2 then k DIV 12 else k DIV 12 + 1) = 0`
    THENL
     [EXISTS_TAC `\z:complex. Cx(&0)` THEN
      ASM_REWRITE_TAC[CUSP_FORMS_0; LT];
      MP_TAC(SPECL
       [`k:num`; `\n. if n = 0 then Cx(&0) else (b:num->complex) n`]
       MODULAR_FORMS_LEVEL_ONE_DIMENSION_EXISTS) THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
      X_GEN_TAC `f:complex->complex` THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[CUSP_FORMS_LEVEL_ONE_QCOEFFICIENT] THEN CONJ_TAC THENL
       [FIRST_X_ASSUM(MP_TAC o SPEC `0`) THEN ASM_REWRITE_TAC[LT_NZ];
        X_GEN_TAC `n:num` THEN STRIP_TAC THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN ASM_SIMP_TAC[LE_1]]];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC MODULAR_FORMS_LEVEL_ONE_DIMENSION_UNIQUE THEN
    EXISTS_TAC `k:num` THEN ASM_SIMP_TAC[CUSP_FORMS_IMP_MODULAR_FORMS] THEN
    X_GEN_TAC `n:num` THEN DISCH_TAC THEN ASM_CASES_TAC `n = 0` THENL
     [ASM_SMT_TAC[CUSP_FORMS_QCOEFFICIENT_0; MODULAR_GROUP_GENERATORS];
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[LE_1]]]);;

(* ------------------------------------------------------------------------- *)
(* E_12 in terms of E_6 and the discriminant: both sides are forms of weight *)
(* 12 with the same coefficients of q^0 and q^1, so they are equal by the    *)
(* Sturm bound.                                                              *)
(* ------------------------------------------------------------------------- *)

let EISENSTEIN_E_12_EISENSTEIN_E_6 = prove
 (`!z. z IN upper_halfplane
       ==> eisenstein_e 12 z =
           eisenstein_e 6 z pow 2 +
           Cx(&762048 / &691) * modular_discriminant z`,
  SUBGOAL_THEN
   `!z. z IN upper_halfplane
        ==> eisenstein_e 12 z =
            eisenstein_e 6 z * eisenstein_e 6 z +
            Cx(&762048 / &691) * modular_discriminant z`
  MP_TAC THENL [ALL_TAC; SIMP_TAC[COMPLEX_POW_2]] THEN
  MP_TAC(SPEC `6` EISENSTEIN_E_MODULAR_FORM) THEN
  MP_TAC(SPEC `12` EISENSTEIN_E_MODULAR_FORM) THEN
  CONV_TAC NUM_REDUCE_CONV THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `(\z. eisenstein_e 6 z * eisenstein_e 6 z) IN
    modular_forms (&12) (group_carrier modular_group)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`&6:int`; `&6:int`; `group_carrier modular_group`;
      `eisenstein_e 6`; `eisenstein_e 6`] MODULAR_FORMS_MUL) THEN
    ASM_REWRITE_TAC[SUBSET_REFL] THEN CONV_TAC INT_REDUCE_CONV THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\z. Cx(&762048 / &691) * modular_discriminant z) IN
    modular_forms (&12) (group_carrier modular_group)`
  ASSUME_TAC THENL
   [SIMP_TAC[MODULAR_FORMS_CMUL; MODULAR_DISCRIMINANT_MODULAR_FORM];
    ALL_TAC] THEN
  MATCH_MP_TAC MODULAR_FORMS_LEVEL_ONE_STURM_EQ THEN EXISTS_TAC `&12:int` THEN
  ASM_SIMP_TAC[MODULAR_FORMS_ADD; ETA_AX] THEN
  X_GEN_TAC `n:num` THEN
  REWRITE_TAC[INT_OF_NUM_MUL; INT_OF_NUM_LE;
              ARITH_RULE `12 * n <= 12 <=> n = 0 \/ n = 1`] THEN
  MP_TAC(ISPECL
   [`&12:int`; `group_carrier modular_group`;
    `\z. eisenstein_e 6 z * eisenstein_e 6 z`;
    `\z. Cx(&762048 / &691) * modular_discriminant z`; `n:num`]
   QCOEFFICIENT_MODULAR_FORMS_ADD) THEN
  MP_TAC(ISPECL
   [`&12:int`; `group_carrier modular_group`; `Cx(&762048 / &691)`;
    `modular_discriminant`; `n:num`] QCOEFFICIENT_MODULAR_FORMS_CMUL) THEN
  MP_TAC(ISPECL
   [`&6:int`; `&6:int`; `group_carrier modular_group`;
    `eisenstein_e 6`; `eisenstein_e 6`; `n:num`]
   QCOEFFICIENT_MODULAR_FORMS_MUL) THEN
  ASM_REWRITE_TAC[MODULAR_GROUP_GENERATORS;
                  MODULAR_DISCRIMINANT_MODULAR_FORM] THEN
  REPEAT(DISCH_THEN SUBST1_TAC) THEN
  DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC) THEN
  REWRITE_TAC[QCOEFFICIENT_MODULAR_DISCRIMINANT_0;
              QCOEFFICIENT_MODULAR_DISCRIMINANT_1] THEN
  CONV_TAC(ONCE_DEPTH_CONV EXPAND_VSUM_CONV) THEN
  REWRITE_TAC[QCOEFFICIENT_EISENSTEIN_E; DIVISOR_SUM_1; ARITH;
              BERNOULLI_CONV `bernoulli 6 (&0)`;
              BERNOULLI_CONV `bernoulli 12 (&0)`] THEN
  REWRITE_TAC[GSYM CX_NEG; GSYM CX_MUL; GSYM CX_ADD; CX_INJ] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV);;
