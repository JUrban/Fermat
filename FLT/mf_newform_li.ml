(* ========================================================================= *)
(* The absolute value of the coefficient of a newform with character at a    *)
(* prime q that divides the level N = q L exactly (Li): with chi_q the       *)
(* component of the character at q,                                          *)
(*   |a_q|^2 = q^(k-2) if chi_q is principal, q^(k-1) otherwise              *)
(* (NEWFORM_QCOEFF_NORM_LI, the text of FLT). The two cases: if the          *)
(* character is induced from level L, the library's theorem on the           *)
(* coefficients at primes exactly dividing the level                         *)
(* (NEWFORM_QCOEFF_NORM_PRIME); if chi_q is primitive, the character does    *)
(* not factor through L and the theorem of FLT/mf_linormsq.ml on the         *)
(* eigenvalues of U_q applies (NEWFORM_QCOEFF_NORM_PRIMITIVE).               *)
(*                                                                           *)
(* The numeral priorities num, real, complex are pinned after the needs      *)
(* lines and the interface is restored at the end of the file.               *)
(* ========================================================================= *)

needs "FLT/mf_linormsq.ml";;
needs "FLT/mf_newform_level.ml";;

let mf_newform_li_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;

let NEWFORM_QCOEFF_NORM_PRIME = prove
 (`!q L k chi f.
        1 <= k /\ prime q /\ ~(L = 0) /\ coprime(q,L) /\
        dirichlet_character (q * L) chi /\ charlev L (q * L) chi /\
        normnew_char (q * L) k chi f
        ==> &q * norm(qcoefficient (&1) f q) pow 2 = &q pow (k - 1)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  SUBGOAL_THEN `~(q * L = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[MULT_EQ_0]; ALL_TAC] THEN
  MP_TAC(SPECL
   [`(q:num) * L`; `k:num`; `chi:num->complex`; `f:complex->complex`]
   NFT_NORMNEW_CHAR_IMP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`L:num`; `(q:num) * L`; `chi:num->complex`] LIFTCHAR) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [CONV_TAC NUMBER_RULE; STRIP_TAC] THEN
  MP_TAC(ISPECL [`(q:num) * L`; `&k:int`; `chi:num->complex`;
                 `liftchar L ((q:num) * L) chi`; `f:complex->complex`; `q:num`]
    HECKE_NEWFORMS_QCOEFFICIENT_PRIME_EXACT_DIVISOR) THEN
  ASM_SIMP_TAC[DIV_MULT] THEN
  ANTS_TAC THENL [CONV_TAC NUMBER_RULE; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o AP_TERM `\x. norm(Cx(&q) * x)`) THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `Cx(&q) * liftchar L (q * L) chi q * complex_zpow (Cx(&q)) (&k - &2) =
    liftchar L (q * L) chi q * Cx(&q) pow (k - 1)`
  SUBST1_TAC THENL
   [SUBGOAL_THEN
     `Cx(&q) pow (k - 1) = complex_zpow (Cx(&q)) (&1 + (&k - &2))`
    SUBST1_TAC THENL
     [REWRITE_TAC[GSYM COMPLEX_ZPOW_NUM] THEN AP_TERM_TAC THEN
      ASM_SIMP_TAC[GSYM INT_OF_NUM_SUB] THEN INT_ARITH_TAC;
      ASM_SIMP_TAC[COMPLEX_ZPOW_ADD; COMPLEX_ZPOW_1; CX_INJ;
                   REAL_OF_NUM_EQ] THEN
      CONV_TAC COMPLEX_RING];
    ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_POW; COMPLEX_NORM_CX;
              REAL_ABS_NUM] THEN
  DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `norm(liftchar L (q * L) chi q) = &1`
   (fun th -> REWRITE_TAC[th; REAL_MUL_LID]) THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[MATCH_MP DIRICHLET_CHARACTER_NORM th]) THEN
  ASM_MESON_TAC[COPRIME_SYM]);;

let NEWFORM_QCOEFF_NORM_PRIMITIVE = prove
 (`!q L chi k f.
        1 <= k /\ prime q /\ ~(L = 0) /\ coprime(q,L) /\
        dirichlet_character (q * L) chi /\ primchar q (charpart q L chi) /\
        normnew_char (q * L) k chi f
        ==> norm(qcoefficient (&1) f q) pow 2 = &q pow (k - 1)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  SUBGOAL_THEN `~(q * L = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[MULT_EQ_0]; ALL_TAC] THEN
  MP_TAC(SPECL
   [`(q:num) * L`; `k:num`; `chi:num->complex`; `f:complex->complex`]
   NFT_NORMNEW_CHAR_IMP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC
    CUSP_FORM_NORM_SQ_EQ_POW_OF_QCOEFF_MUL_EQ_OF_NOT_FACTORS_THROUGH THEN
  MAP_EVERY EXISTS_TAC
   [`(q:num) * L`; `chi:num->complex`; `f:complex->complex`] THEN
  ASM_SIMP_TAC[DIV_MULT; GAMMA1_HAS_NEBENTYPUS_IFF_CHAR;
               cusp_form_char] THEN
  REPEAT CONJ_TAC THENL
   [CONV_TAC NUMBER_RULE;
    DISCH_THEN(X_CHOOSE_THEN `chi0:num->complex` STRIP_ASSUME_TAC) THEN
    UNDISCH_TAC `primchar q (charpart q L chi)` THEN
    REWRITE_TAC[primchar] THEN
    DISCH_THEN(MP_TAC o SPEC `1` o CONJUNCT2) THEN
    REWRITE_TAC[DIVIDES_1; NOT_IMP] THEN CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[NOT_EXISTS_THM] THEN X_GEN_TAC `a:num` THEN
    ASM_CASES_TAC `coprime(a,q)` THEN ASM_REWRITE_TAC[charpart] THEN
    MP_TAC(SPECL [`q:num`; `L:num`; `a:num`] CHARPART_LIFT) THEN
    ASM_REWRITE_TAC[] THEN
    ABBREV_TAC `m = @m:num. (m == a) (mod q) /\ (m == 1) (mod L)` THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `coprime(m,q * L)` ASSUME_TAC THENL
     [MATCH_MP_TAC(NUMBER_RULE
       `!m a q l:num. coprime(a,q) /\ (m == a) (mod q) /\ (m == 1) (mod l)
                      ==> coprime(m,q * l)`) THEN
      EXISTS_TAC `a:num` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN MATCH_MP_TAC(TAUT `q ==> ~(p /\ ~q)`) THEN
    TRANS_TAC EQ_TRANS `(chi0:num->complex) 1` THEN CONJ_TAC THENL
     [MATCH_MP_TAC DIRICHLET_CHARACTER_CONG THEN EXISTS_TAC `L:num` THEN
      ASM_REWRITE_TAC[];
      ASM_SMT_TAC[DIRICHLET_CHARACTER_EQ_1]];
    ASM_MESON_TAC[HECKE_NEWFORMS_NONZERO];
    MP_TAC(ISPECL [`(q:num) * L`; `&k:int`; `f:complex->complex`; `q:num`]
      HECKE_NEWFORMS_QCOEFFICIENT_PRIME_DIVIDES) THEN
    ASM_REWRITE_TAC[] THEN
    ANTS_TAC THENL [CONV_TAC NUMBER_RULE; SIMP_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* Both cases together (Li, Theorem 3, for q || N).                          *)
(* ------------------------------------------------------------------------- *)

let NEWFORM_QCOEFF_NORM_LI = prove
 (`!q L chi k f.
        1 <= k /\ prime q /\ ~(L = 0) /\ coprime(q,L) /\
        dirichlet_character (q * L) chi /\ normnew_char (q * L) k chi f
        ==> norm(qcoefficient (&1) f q) pow 2 =
            (if charpart q L chi = chi_0 q then inv(&q) else &1) *
            &q pow (k - 1)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(q = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  SUBGOAL_THEN `dirichlet_character q (charpart q L chi)` ASSUME_TAC THENL
   [MATCH_MP_TAC CHARPART THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  COND_CASES_TAC THENL
   [MP_TAC(SPECL [`q:num`; `L:num`; `k:num`; `chi:num->complex`;
                  `f:complex->complex`] NEWFORM_QCOEFF_NORM_PRIME) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CHARPART_PRINCIPAL_CHARLEV THEN
      ASM_SIMP_TAC[chi_0];
      ALL_TAC] THEN
    UNDISCH_TAC `~(q = 0)` THEN REWRITE_TAC[GSYM REAL_OF_NUM_EQ] THEN
    CONV_TAC REAL_FIELD;
    REWRITE_TAC[REAL_MUL_LID] THEN
    MATCH_MP_TAC NEWFORM_QCOEFF_NORM_PRIMITIVE THEN
    MAP_EVERY EXISTS_TAC [`L:num`; `chi:num->complex`] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC PRIMCHAR_PRIME THEN
    ASM_REWRITE_TAC[]]);;

the_interface := mf_newform_li_saved_interface;;
