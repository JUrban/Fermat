(* ========================================================================= *)
(* Modular forms of weight one on Gamma_1(M) with integral q-expansions.     *)
(*                                                                           *)
(* For L = 4 or L an odd prime every odd Dirichlet character modulo L is     *)
(* primitive, and the sum of the Eisenstein series of weight one             *)
(* (eis1chi of FLT/mf_eis1chi.ml) over the odd characters modulo L has,      *)
(* by the orthogonality of the characters, the q-expansion                   *)
(*                                                                           *)
(*   phi(L) (L - 2) / (4 L)  +  phi(L)/2 * sum_(n >= 1) (A(n) - B(n)) q^n,   *)
(*                                                                           *)
(* A(n) and B(n) the numbers of divisors of n that are 1 and -1 modulo L     *)
(* (WEIGHT_ONE_ODD_EISENSTEIN_SUM, with a factor 2 m / phi(L):               *)
(* the constant term is c0 and the others are m (A(n) - B(n)) whenever       *)
(* 2 L c0 = m (L - 2); WEIGHT_ONE_ODD_EISENSTEIN_SUM_INT has the integer     *)
(* coefficients). Three theorems follow:                                     *)
(*                                                                           *)
(*   NONEMPTY_INTEGRAL_WEIGHT_ONE_FORM                                       *)
(*       for a field kf and 3 <= M a form of weight one on Gamma_1(M) with   *)
(*       an integral q-expansion that is not 0 in kf((q)): L = 4 with        *)
(*       (m,c0) = (4,1), or an odd prime L dividing M with (2 L,L - 2),      *)
(*       where L - 2 and 2 L are not both 0 in kf;                           *)
(*   EXISTS_GAMMA1_WEIGHT_ONE_QCOEFF_INT_TWO_DVD                             *)
(*       for odd M >= 3 a form of weight one with integer coefficients, the  *)
(*       constant one odd and the others even (the same form at an odd       *)
(*       prime L dividing M);                                                *)
(*   EXISTS_GAMMA1_WEIGHT_ADD_ONE_MAP_ZMOD_EQ                                *)
(*       for a prime p >= 5 forms of weights 1 and 0 on Gamma_1(p) with      *)
(*       integral q-expansions that are congruent modulo p and not 0 modulo  *)
(*       p (the same form at L = p and the constant p - 2).                  *)
(*                                                                           *)
(* The first section holds general lemmas on Dirichlet characters.           *)
(* ========================================================================= *)

let mg_ig_w1form_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_g6_defs.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/mf_wzeta.ml";;
type_invention_error := false;;
needs "FLT/mf_wzetarows.ml";;
type_invention_error := false;;
needs "FLT/mf_eis1g.ml";;
type_invention_error := false;;
needs "FLT/mf_eis1chi.ml";;
type_invention_error := false;;
needs "FLT/mf_w1cards.ml";;
type_invention_error := false;;
needs "FLT/mf_gammah.ml";;
type_invention_error := false;;
needs "FLT/mf_gammahhecke.ml";;
type_invention_error := false;;
needs "FLT/mf_eisgn.ml";;
type_invention_error := false;;
needs "FLT/mf_gamma1eisint.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/modcurve_gamma0unitsfaith.ml";;

let mg_ig_w1form_saved_interface = !the_interface;;
prioritize_int();; prioritize_real();; prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The value of a Dirichlet character modulo L at L - 1 is 1 or -1 (the      *)
(* character is even or odd), and the sum of c(a) over the odd characters    *)
(* c modulo L is phi(L)/2 for a = 1, -phi(L)/2 for a = -1 and 0 otherwise.   *)
(* ------------------------------------------------------------------------- *)

let DIRICHLET_CHARACTER_MINUS_ONE_CASES = prove
 (`!L c. dirichlet_character L c /\ ~(L = 0)
         ==> c(L - 1) = Cx(&1) \/ c(L - 1) = --Cx(&1)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(COMPLEX_RING
   `x * x = Cx(&1) ==> x = Cx(&1) \/ x = --Cx(&1)`) THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[GSYM(MATCH_MP DIRICHLET_CHARACTER_MUL th)]) THEN
  FIRST_ASSUM(SUBST1_TAC o SYM o MATCH_MP DIRICHLET_CHARACTER_EQ_1) THEN
  MATCH_MP_TAC DIRICHLET_CHARACTER_CONG THEN EXISTS_TAC `L:num` THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `?k. L = k + 1` (CHOOSE_THEN SUBST1_TAC) THENL
   [EXISTS_TAC `L - 1` THEN UNDISCH_TAC `~(L = 0)` THEN ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[ADD_SUB; num_congruent; GSYM INT_OF_NUM_ADD;
              GSYM INT_OF_NUM_MUL] THEN
  CONV_TAC INTEGER_RULE);;

let CONG_MINUS_ONE_MUL = prove
 (`!L a. ~(L = 0)
         ==> (((L - 1) * a == 1) (mod L) <=> (a == L - 1) (mod L))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `?k. L = k + 1` (CHOOSE_THEN SUBST1_TAC) THENL
   [EXISTS_TAC `L - 1` THEN UNDISCH_TAC `~(L = 0)` THEN ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[ADD_SUB; num_congruent; GSYM INT_OF_NUM_ADD;
              GSYM INT_OF_NUM_MUL] THEN
  CONV_TAC INTEGER_RULE);;

let DIRICHLET_CHARACTER_SUM_OVER_ODD_CHARACTERS = prove
 (`!L a. 2 <= L
         ==> vsum {c | dirichlet_character L c /\ c(L - 1) = --Cx(&1)}
                  (\c. c a) =
             Cx(&(phi L)) / Cx(&2) *
             ((if (a == 1) (mod L) then Cx(&1) else Cx(&0)) -
              (if (a == L - 1) (mod L) then Cx(&1) else Cx(&0)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(L = 0) /\ 1 <= L` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `2 <= L` THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `~(Cx(&1) = --Cx(&1))` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM CX_NEG; CX_INJ] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC(COMPLEX_FIELD
   `Cx(&2) * x = p * d ==> x = p / Cx(&2) * d`) THEN
  SUBGOAL_THEN
   `Cx(&2) * vsum {c | dirichlet_character L c /\ c(L - 1) = --Cx(&1)}
                  (\c. c a) =
    vsum {c | dirichlet_character L c} (\c. c a) -
    vsum {c | dirichlet_character L c} (\c. c((L - 1) * a))`
  SUBST1_TAC THENL
   [SIMP_TAC[GSYM VSUM_SUB; FINITE_DIRICHLET_CHARACTERS] THEN
    SUBGOAL_THEN
     `{c | dirichlet_character L c /\ c(L - 1) = --Cx(&1)} =
      {c | c IN {c | dirichlet_character L c} /\ c(L - 1) = --Cx(&1)}`
    SUBST1_TAC THENL [REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
    SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; FINITE_RESTRICT;
             FINITE_DIRICHLET_CHARACTERS] THEN
    REWRITE_TAC[VSUM_RESTRICT_SET] THEN
    MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `c:num->complex` THEN DISCH_TAC THEN
    FIRST_ASSUM(fun th ->
      REWRITE_TAC[MATCH_MP DIRICHLET_CHARACTER_MUL th]) THEN
    MP_TAC(SPECL [`L:num`; `c:num->complex`]
      DIRICHLET_CHARACTER_MINUS_ONE_CASES) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[COMPLEX_VEC_0] THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  ASM_SIMP_TAC[DIRICHLET_CHARACTER_SUM_OVER_CHARACTERS;
               CONG_MINUS_ONE_MUL] THEN
  ASM_CASES_TAC `(a == 1) (mod L)` THEN
  ASM_CASES_TAC `(a == L - 1) (mod L)` THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING);;

(* An odd character modulo L is primitive when every proper divisor of L     *)
(* divides L - 2 (L = 4, L a prime): it is not 1 at L - 1, which is 1 modulo *)
(* every such divisor.                                                       *)

let PRIMCHAR_OF_ODD_CHARACTER = prove
 (`!L c. 3 <= L /\ (!d. d divides L /\ d < L ==> d divides (L - 2)) /\
         dirichlet_character L c /\ c(L - 1) = --Cx(&1)
         ==> primchar L c`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[primchar] THEN
  X_GEN_TAC `d:num` THEN STRIP_TAC THEN EXISTS_TAC `L - 1` THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [SUBGOAL_THEN `L - 1 = (L - 2) + 1` SUBST1_TAC THENL
     [UNDISCH_TAC `3 <= L` THEN ARITH_TAC; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `d:num`) THEN ASM_REWRITE_TAC[] THEN
    SPEC_TAC(`L - 2`,`n:num`) THEN GEN_TAC THEN CONV_TAC NUMBER_RULE;
    SUBGOAL_THEN `?k. L = k + 1` (CHOOSE_THEN SUBST1_TAC) THENL
     [EXISTS_TAC `L - 1` THEN UNDISCH_TAC `3 <= L` THEN ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[ADD_SUB] THEN CONV_TAC NUMBER_RULE;
    REWRITE_TAC[GSYM CX_NEG; CX_INJ] THEN REAL_ARITH_TAC]);;

(* The sum of an indicator function is the number of points where it is 1.   *)

let VSUM_INDICATOR_CARD = prove
 (`!(s:A->bool) P.
        FINITE s
        ==> vsum s (\x. if P x then Cx(&1) else Cx(&0)) =
            Cx(&(CARD {x | x IN s /\ P x}))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM COMPLEX_VEC_0; GSYM VSUM_RESTRICT_SET] THEN
  ASM_SIMP_TAC[VSUM_CONST; FINITE_RESTRICT; COMPLEX_CMUL] THEN
  REWRITE_TAC[COMPLEX_MUL_RID]);;

(* ------------------------------------------------------------------------- *)
(* The sum of the Eisenstein series of weight one over the odd characters    *)
(* modulo L, for L >= 3 all of whose proper divisors divide L - 2.           *)
(* ------------------------------------------------------------------------- *)

let WEIGHT_ONE_ODD_EISENSTEIN_SUM = prove
 (`!L m c0.
        3 <= L /\ (!d. d divides L /\ d < L ==> d divides (L - 2)) /\
        c0 * (2 * L) = m * (L - 2)
        ==> ?f. modular_form 1 (congruence_subgroup_1 L) f /\
                qcoefficient (&1) f 0 = Cx(&c0) /\
                (!n. ~(n = 0)
                     ==> qcoefficient (&1) f n =
                         Cx(&m *
                            (&(CARD {x | x divides n /\ (x == 1) (mod L)}) -
                             &(CARD {x | x divides n /\
                                         (x == L - 1) (mod L)}))))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `J = {c | dirichlet_character L c /\ c(L - 1) = --Cx(&1)}` THEN
  SUBGOAL_THEN `~(L = 0) /\ 2 <= L /\ ~(phi L = 0)` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[PHI_EQ_0] THEN UNDISCH_TAC `3 <= L` THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(J:(num->complex)->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "J" THEN MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `{c | dirichlet_character L c}` THEN
    REWRITE_TAC[FINITE_DIRICHLET_CHARACTERS] THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c. c IN J
        ==> primchar L c /\ c(L - 1) = --Cx(&1) /\
            modular_form 1 (congruence_subgroup_1 L) (eis1chi L c)`
  (LABEL_TAC "inJ") THENL
   [EXPAND_TAC "J" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `c:num->complex` THEN STRIP_TAC THEN
    SUBGOAL_THEN `primchar L c` ASSUME_TAC THENL
     [MATCH_MP_TAC PRIMCHAR_OF_ODD_CHARACTER THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MODULAR_FORM_CHAR_GAMMA1 THEN
    EXISTS_TAC `c:num->complex` THEN
    ASM_SIMP_TAC[EIS1CHI_MODULAR_FORM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. vsum J (\c:num->complex. c a) =
        Cx(&(phi L)) / Cx(&2) *
        ((if (a == 1) (mod L) then Cx(&1) else Cx(&0)) -
         (if (a == L - 1) (mod L) then Cx(&1) else Cx(&0)))`
  (LABEL_TAC "odd") THENL
   [GEN_TAC THEN EXPAND_TAC "J" THEN
    MATCH_MP_TAC DIRICHLET_CHARACTER_SUM_OVER_ODD_CHARACTERS THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `1 < L /\ L - 1 < L /\ ~(1 = L - 1)` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `3 <= L` THEN ARITH_TAC; ALL_TAC] THEN
  EXISTS_TAC
   `\z. vsum J (\c:num->complex.
                   Cx(&2 * &m / &(phi L)) * eis1chi L c z)` THEN
  SUBGOAL_THEN
   `qcoefficient (&1)
      (\z. vsum J (\c:num->complex.
                      Cx(&2 * &m / &(phi L)) * eis1chi L c z)) =
    \n. vsum J (\c. Cx(&2 * &m / &(phi L)) * eis1chicoeff L c n)`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL
     [`eis1chi L`; `\c:num->complex. Cx(&2 * &m / &(phi L))`;
      `J:(num->complex)->bool`] QCOEFF_VSUM_QEXP1) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [X_GEN_TAC `j:num->complex` THEN DISCH_TAC THEN
      MATCH_MP_TAC QEXP1_GAMMA1 THEN
      MAP_EVERY EXISTS_TAC [`1`; `L:num`] THEN
      USE_THEN "inJ" (MP_TAC o SPEC `j:num->complex`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `n:num` THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `c:num->complex` THEN
    DISCH_TAC THEN REWRITE_TAC[] THEN AP_TERM_TAC THEN
    USE_THEN "inJ" (MP_TAC o SPEC `c:num->complex`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    ASM_SIMP_TAC[EIS1CHI_QCOEFF];
    ALL_TAC] THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`1`; `congruence_subgroup_1 L`; `eis1chi L`;
      `\c:num->complex. Cx(&2 * &m / &(phi L))`;
      `J:(num->complex)->bool`] MODULAR_FORM_VSUM) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `j:num->complex` THEN DISCH_TAC THEN
      USE_THEN "inJ" (MP_TAC o SPEC `j:num->complex`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
      REWRITE_TAC[] THEN DISCH_THEN ACCEPT_TAC];
    TRANS_TAC EQ_TRANS
     `(--Cx(&2 * &m / &(phi L)) / Cx(&(2 * L))) *
      vsum {a | a < L} (\a. vsum J (\c:num->complex. Cx(&a) * c a))` THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`\(c:num->complex) (a:num). Cx(&a) * c a`;
        `J:(num->complex)->bool`; `{a:num | a < L}`] VSUM_SWAP) THEN
      ASM_REWRITE_TAC[FINITE_NUMSEG_LT] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      ASM_SIMP_TAC[GSYM VSUM_COMPLEX_LMUL] THEN
      MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `c:num->complex` THEN
      DISCH_TAC THEN REWRITE_TAC[] THEN
      USE_THEN "inJ" (MP_TAC o SPEC `c:num->complex`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
      ASM_SIMP_TAC[EIS1CHICOEFF_0] THEN
      SPEC_TAC(`vsum {a | a < L} (\a. Cx(&a) * (c:num->complex) a)`,
               `s:complex`) THEN
      GEN_TAC THEN REWRITE_TAC[complex_div] THEN CONV_TAC COMPLEX_RING;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `vsum {a | a < L} (\a. vsum J (\c:num->complex. Cx(&a) * c a)) =
      Cx(&(phi L)) / Cx(&2) * (Cx(&1) - Cx(&(L - 1)))`
    SUBST1_TAC THENL
     [TRANS_TAC EQ_TRANS
       `vsum {a | a < L}
             (\a. Cx(&(phi L)) / Cx(&2) *
                  ((if a = 1 then Cx(&1) else vec 0) -
                   (if a = L - 1 then Cx(&(L - 1)) else vec 0)))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `a:num` THEN
        REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
        ASM_SIMP_TAC[VSUM_COMPLEX_LMUL] THEN
        SUBGOAL_THEN `((a == 1) (mod L) <=> a = 1) /\
                      ((a == L - 1) (mod L) <=> a = L - 1)`
         (fun th -> REWRITE_TAC[th; COMPLEX_VEC_0])
        THENL
         [CONJ_TAC THEN EQ_TAC THEN SIMP_TAC[CONG_REFL] THEN DISCH_TAC THEN
          MATCH_MP_TAC CONG_IMP_EQ THEN EXISTS_TAC `L:num` THEN
          ASM_REWRITE_TAC[];
          ALL_TAC] THEN
        ASM_CASES_TAC `a = 1` THENL
         [FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_REWRITE_TAC[] THEN
          CONV_TAC COMPLEX_FIELD;
          ALL_TAC] THEN
        ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
        CONV_TAC COMPLEX_FIELD;
        SIMP_TAC[VSUM_COMPLEX_LMUL; VSUM_SUB; FINITE_NUMSEG_LT] THEN
        ASM_REWRITE_TAC[VSUM_DELTA; IN_ELIM_THM]];
      ALL_TAC] THEN
    SUBGOAL_THEN `&(L - 1) = &L - &1 /\ &(L - 2) = &L - &2`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC(GSYM REAL_OF_NUM_SUB) THEN
      UNDISCH_TAC `3 <= L` THEN ARITH_TAC;
      ALL_TAC] THEN
    UNDISCH_TAC `c0 * (2 * L) = m * (L - 2)` THEN
    UNDISCH_TAC `~(phi L = 0)` THEN UNDISCH_TAC `~(L = 0)` THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_EQ; GSYM REAL_OF_NUM_MUL] THEN
    ASM_REWRITE_TAC[GSYM CX_INJ; CX_MUL; CX_SUB; CX_DIV] THEN
    CONV_TAC COMPLEX_FIELD;
    X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[eis1chicoeff] THEN
    MP_TAC(ISPECL
     [`\(c:num->complex) (d:num). c d`;
      `J:(num->complex)->bool`; `{d:num | d divides n}`] VSUM_SWAP) THEN
    ASM_SIMP_TAC[FINITE_DIVISORS; ETA_AX] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[VSUM_COMPLEX_LMUL; VSUM_SUB; FINITE_DIVISORS;
                 VSUM_INDICATOR_CARD; ETA_AX] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    SPEC_TAC(`CARD {x | x divides n /\ (x == 1) (mod L)}`,`na:num`) THEN
    SPEC_TAC(`CARD {x | x divides n /\ (x == L - 1) (mod L)}`,`nb:num`) THEN
    REPEAT GEN_TAC THEN UNDISCH_TAC `~(phi L = 0)` THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_EQ; GSYM CX_INJ; CX_MUL; CX_SUB; CX_DIV] THEN
    CONV_TAC COMPLEX_FIELD]);;

(* The same with the coefficients as integers b(n): b(0) = c0, b(1) = m, and *)
(* m divides b(n) for n > 0.                                                 *)

let WEIGHT_ONE_ODD_EISENSTEIN_SUM_INT = prove
 (`!L m c0.
        3 <= L /\ (!d. d divides L /\ d < L ==> d divides (L - 2)) /\
        c0 * (2 * L) = m * (L - 2)
        ==> ?f (b:num->int).
                modular_form 1 (congruence_subgroup_1 L) f /\
                (!n. qcoefficient (&1) f n = Cx(real_of_int(b n))) /\
                b 0 = &c0 /\ b 1 = &m /\
                (!n. ~(n = 0) ==> (&m:int) divides b n)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> STRIP_ASSUME_TAC th THEN
    MP_TAC(MATCH_MP WEIGHT_ONE_ODD_EISENSTEIN_SUM th)) THEN
  DISCH_THEN(X_CHOOSE_THEN `f:complex->complex` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `f:complex->complex` THEN
  EXISTS_TAC
   `\n. if n = 0 then (&c0:int)
        else &m * (&(CARD {x | x divides n /\ (x == 1) (mod L)}) -
                   &(CARD {x | x divides n /\ (x == L - 1) (mod L)}))` THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `n:num` THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[int_of_num_th; int_mul_th; int_sub_th];
    REWRITE_TAC[DIVIDES_ONE] THEN
    SUBGOAL_THEN
     `{x | x = 1 /\ (x == 1) (mod L)} = {1} /\
      {x | x = 1 /\ (x == L - 1) (mod L)} = {}`
     (fun th -> REWRITE_TAC[th; CARD_SING; CARD_CLAUSES])
    THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING; NOT_IN_EMPTY] THEN
      CONJ_TAC THEN X_GEN_TAC `x:num` THENL
       [MESON_TAC[CONG_REFL];
        REWRITE_TAC[TAUT `~(a /\ b) <=> a ==> ~b`] THEN
        DISCH_THEN SUBST1_TAC THEN DISCH_TAC THEN
        MP_TAC(SPECL [`1`; `L - 1`; `L:num`] CONG_IMP_EQ) THEN
        ASM_REWRITE_TAC[] THEN UNDISCH_TAC `3 <= L` THEN ARITH_TAC];
      INT_ARITH_TAC];
    X_GEN_TAC `n:num` THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    SPEC_TAC(`&(CARD {x | x divides n /\ (x == 1) (mod L)}) -
              &(CARD {x | x divides n /\ (x == L - 1) (mod L)}):int`,
             `d:int`) THEN
    GEN_TAC THEN CONV_TAC INTEGER_RULE]);;

(* ------------------------------------------------------------------------- *)
(* The levels: M >= 3 is divisible by 4 or by an odd prime, and for L = 4 or *)
(* L a prime every proper divisor of L divides L - 2.                        *)
(* ------------------------------------------------------------------------- *)

let EXISTS_DVD_FOUR_OR_ODD_PRIME = prove
 (`!M. 3 <= M ==> ?L. L divides M /\ (L = 4 \/ prime L /\ ODD L)`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC `M:num` EVEN_ODD_DECOMPOSITION) THEN
  SUBGOAL_THEN `~(M = 0)` (fun th -> REWRITE_TAC[th]) THENL
   [UNDISCH_TAC `3 <= M` THEN ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:num` (X_CHOOSE_THEN `m:num`
    (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC))) THEN
  ASM_CASES_TAC `m = 1` THENL
   [EXISTS_TAC `4` THEN REWRITE_TAC[] THEN
    UNDISCH_TAC `3 <= 2 EXP k * m` THEN ASM_REWRITE_TAC[MULT_CLAUSES] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `2 <= k` MP_TAC THENL
     [MATCH_MP_TAC(ARITH_RULE `~(k = 0) /\ ~(k = 1) ==> 2 <= k`) THEN
      CONJ_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
      FIRST_X_ASSUM(MP_TAC o check (free_in `3` o concl)) THEN
      CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[LE_EXISTS] THEN
    DISCH_THEN(X_CHOOSE_THEN `j:num` SUBST1_TAC) THEN
    REWRITE_TAC[EXP_ADD] THEN CONV_TAC NUM_REDUCE_CONV THEN
    MATCH_MP_TAC DIVIDES_RMUL THEN REWRITE_TAC[DIVIDES_REFL];
    MP_TAC(SPEC `m:num` PRIME_FACTOR) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `p:num` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `p:num` THEN CONJ_TAC THENL
     [MATCH_MP_TAC DIVIDES_LMUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISJ2_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `ODD m` THEN UNDISCH_TAC `p divides m` THEN
    REWRITE_TAC[divides] THEN
    DISCH_THEN(X_CHOOSE_THEN `r:num` SUBST1_TAC) THEN
    SIMP_TAC[ODD_MULT]]);;

let PROPER_DIVISORS_DIVIDE_SUB_TWO = prove
 (`!L. L = 4 \/ prime L
       ==> !d. d divides L /\ d < L ==> d divides (L - 2)`,
  GEN_TAC THEN STRIP_TAC THENL
   [ASM_REWRITE_TAC[TAUT `a /\ b ==> c <=> b ==> a ==> c`] THEN
    CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC EXPAND_CASES_CONV THEN
    CONV_TAC(ONCE_DEPTH_CONV DIVIDES_CONV) THEN REWRITE_TAC[];
    X_GEN_TAC `d:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `d = 1` (fun th -> REWRITE_TAC[th; DIVIDES_1]) THEN
    ASM_MESON_TAC[prime; LT_REFL]]);;

(* A form of level L dividing M with integer coefficients, one of which is   *)
(* not 0 in kf, is an integral form of weight one of level M over kf.        *)

let INTEGRAL_WEIGHT_ONE_FORM_OF_DVD = prove
 (`!(kf:C ring) L M f (b:num->int) n.
        field kf /\ L divides M /\
            modular_form 1 (congruence_subgroup_1 L) f /\
        (!i. qcoefficient (&1) f i = Cx(real_of_int(b i))) /\
        ~(ring_of_int kf (b n) = ring_0 kf)
        ==> ?f pf. integral_weight_one_form kf M (f,pf)`,
  REPEAT STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`f:complex->complex`; `\i:1->num. (b:num->int) (i one)`] THEN
  REWRITE_TAC[integral_weight_one_form] THEN REPEAT CONJ_TAC THENL
   [UNDISCH_TAC `modular_form 1 (congruence_subgroup_1 L) f` THEN
    REWRITE_TAC[MODULAR_FORM_ALT] THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] MODULAR_FORM_MULT_SUBSET) THEN
    MATCH_MP_TAC GAMMA1_LE_OF_DVD THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[IS_INTEGRAL_QEXP];
    ASM_SIMP_TAC[INT_SERIES_C_EQ_0] THEN
    DISCH_THEN(MP_TAC o SPEC `\i:1. (n:num)`) THEN ASM_REWRITE_TAC[]]);;

let NONEMPTY_INTEGRAL_WEIGHT_ONE_FORM = prove
 (`!(kf:C ring) M.
     field kf /\ 3 <= M ==> ?f pf. integral_weight_one_form kf M (f,pf)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `L:num` STRIP_ASSUME_TAC o
    MATCH_MP EXISTS_DVD_FOUR_OR_ODD_PRIME) THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    MP_TAC(SPECL [`4`; `4`; `1`] WEIGHT_ONE_ODD_EISENSTEIN_SUM_INT) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [ARITH_TAC;
        MATCH_MP_TAC PROPER_DIVISORS_DIVIDE_SUB_TWO THEN REWRITE_TAC[];
        ARITH_TAC];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `f:complex->complex`
     (X_CHOOSE_THEN `b:num->int` STRIP_ASSUME_TAC)) THEN
    MATCH_MP_TAC INTEGRAL_WEIGHT_ONE_FORM_OF_DVD THEN
    MAP_EVERY EXISTS_TAC
     [`4`; `f:complex->complex`; `b:num->int`; `0`] THEN
    ASM_REWRITE_TAC[RING_OF_INT_OF_NUM; RING_OF_NUM_1] THEN
    ASM_SIMP_TAC[FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  SUBGOAL_THEN `3 <= L` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN
    ASM_CASES_TAC `L = 2` THENL
     [UNDISCH_TAC `ODD L` THEN ASM_REWRITE_TAC[ARITH];
      POP_ASSUM MP_TAC THEN ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(SPECL [`L:num`; `2 * L`; `L - 2`]
    WEIGHT_ONE_ODD_EISENSTEIN_SUM_INT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC PROPER_DIVISORS_DIVIDE_SUB_TWO THEN ASM_REWRITE_TAC[];
      MATCH_ACCEPT_TAC MULT_SYM];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:complex->complex`
   (X_CHOOSE_THEN `b:num->int` STRIP_ASSUME_TAC)) THEN
  MATCH_MP_TAC INTEGRAL_WEIGHT_ONE_FORM_OF_DVD THEN
  ASM_CASES_TAC `ring_of_num (kf:C ring) (L - 2) = ring_0 kf` THENL
   [MAP_EVERY EXISTS_TAC
     [`L:num`; `f:complex->complex`; `b:num->int`; `1`];
    MAP_EVERY EXISTS_TAC
     [`L:num`; `f:complex->complex`; `b:num->int`; `0`]] THEN
  ASM_REWRITE_TAC[RING_OF_INT_OF_NUM] THEN
  REWRITE_TAC[RING_OF_NUM_EQ_0] THEN DISCH_TAC THEN
  UNDISCH_TAC `ring_of_num (kf:C ring) (L - 2) = ring_0 kf` THEN
  REWRITE_TAC[RING_OF_NUM_EQ_0] THEN DISCH_TAC THEN
  SUBGOAL_THEN `ring_char (kf:C ring) divides 1` MP_TAC THENL
   [SUBGOAL_THEN `coprime(ring_char (kf:C ring),2)` ASSUME_TAC THENL
     [REWRITE_TAC[COPRIME_2] THEN
      SUBGOAL_THEN `ODD(L - 2)` MP_TAC THENL
       [ASM_REWRITE_TAC[ODD_SUB; ARITH] THEN UNDISCH_TAC `3 <= L` THEN
        ARITH_TAC;
        ALL_TAC] THEN
      UNDISCH_TAC `ring_char (kf:C ring) divides L - 2` THEN
      REWRITE_TAC[divides] THEN
      DISCH_THEN(X_CHOOSE_THEN `r:num` SUBST1_TAC) THEN
      SIMP_TAC[ODD_MULT];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_char (kf:C ring) divides 2 * 2` ASSUME_TAC THENL
     [MATCH_MP_TAC(NUMBER_RULE
       `!c n. c divides n /\ c divides (2 * (n + 2))
              ==> c divides 2 * 2`) THEN
      EXISTS_TAC `L - 2` THEN
      SUBGOAL_THEN `L - 2 + 2 = L` SUBST1_TAC THENL
       [UNDISCH_TAC `3 <= L` THEN ARITH_TAC; ALL_TAC] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC(NUMBER_RULE
     `!c a b. coprime(c,a) /\ c divides (a * b) ==> c divides b`) THEN
    EXISTS_TAC `2` THEN ASM_REWRITE_TAC[MULT_CLAUSES] THEN
    MATCH_MP_TAC(NUMBER_RULE
     `!c a b. coprime(c,a) /\ c divides (a * b) ==> c divides b`) THEN
    EXISTS_TAC `2` THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[DIVIDES_ONE; RING_CHAR_EQ_1] THEN
    ASM_MESON_TAC[FIELD_IMP_NONTRIVIAL_RING]]);;

let MODULAR_FORM_GAMMA1_OF_DVD = prove
 (`!k L M f. L divides M /\ modular_form k (congruence_subgroup_1 L) f
             ==> modular_form k (congruence_subgroup_1 M) f`,
  REWRITE_TAC[MODULAR_FORM_ALT] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC MODULAR_FORM_MULT_SUBSET THEN
  EXISTS_TAC `congruence_subgroup_1 L` THEN ASM_SIMP_TAC[GAMMA1_LE_OF_DVD]);;

let EXISTS_GAMMA1_WEIGHT_ONE_QCOEFF_INT_TWO_DVD = prove
 (`!M. ~(M = 0) /\ 3 <= M /\ ~(2 divides M)
    ==> ?f (b:num->int).
          modular_form 1 (congruence_subgroup_1 M) f /\
          (!n. qcoefficient (&1) f n = Cx(real_of_int(b n))) /\
          &2 divides (b 0 - &1) /\
          (!n. 0 < n ==> &2 divides b n)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `M:num` PRIME_FACTOR) THEN
  ANTS_TAC THENL [UNDISCH_TAC `3 <= M` THEN ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `~(p = 2)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN UNDISCH_TAC `~(2 divides M)` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ODD p /\ 3 <= p` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPEC `p:num` PRIME_ODD) THEN MP_TAC(SPEC `p:num` PRIME_GE_2) THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `2 <= p` THEN UNDISCH_TAC `~(p = 2)` THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`p:num`; `2 * p`; `p - 2`]
    WEIGHT_ONE_ODD_EISENSTEIN_SUM_INT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC PROPER_DIVISORS_DIVIDE_SUB_TWO THEN ASM_REWRITE_TAC[];
      MATCH_ACCEPT_TAC MULT_SYM];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:complex->complex`
   (X_CHOOSE_THEN `b:num->int` STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`f:complex->complex`; `b:num->int`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC MODULAR_FORM_GAMMA1_OF_DVD THEN EXISTS_TAC `p:num` THEN
    ASM_REWRITE_TAC[];
    SUBGOAL_THEN `?r. p - 2 = SUC(2 * r)`
     (X_CHOOSE_THEN `r:num` SUBST1_TAC)
    THENL
     [REWRITE_TAC[GSYM ODD_EXISTS; ODD_SUB] THEN ASM_REWRITE_TAC[ARITH] THEN
      UNDISCH_TAC `3 <= p` THEN ARITH_TAC;
      REWRITE_TAC[GSYM INT_OF_NUM_SUC; GSYM INT_OF_NUM_MUL] THEN
      CONV_TAC INTEGER_RULE];
    X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `n:num` o
      check (is_imp o snd o dest_forall o concl)) THEN
    ANTS_TAC THENL [UNDISCH_TAC `0 < n` THEN ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN
    MATCH_ACCEPT_TAC(INTEGER_RULE
     `!a q x:int. a * q divides x ==> a divides x`)]);;

let EXISTS_GAMMA1_WEIGHT_ADD_ONE_MAP_ZMOD_EQ = prove
 (`!p. prime p /\ 5 <= p
    ==> ?wt gf hf (pg:(1->num)->int) (ph:(1->num)->int).
          modular_form (wt + 1) (congruence_subgroup_1 p) gf /\
          modular_form wt (congruence_subgroup_1 p) hf /\
          is_integral_qexp gf pg /\ is_integral_qexp hf ph /\
          (?i. ~(&p divides ph i)) /\
          (!i. (pg i == ph i) (mod &p))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`p:num`; `2 * p`; `p - 2`]
    WEIGHT_ONE_ODD_EISENSTEIN_SUM_INT) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [UNDISCH_TAC `5 <= p` THEN ARITH_TAC;
      MATCH_MP_TAC PROPER_DIVISORS_DIVIDE_SUB_TWO THEN ASM_REWRITE_TAC[];
      MATCH_ACCEPT_TAC MULT_SYM];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:complex->complex`
   (X_CHOOSE_THEN `b:num->int` STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC
   [`0`; `f:complex->complex`; `\z:complex. Cx(&(p - 2))`;
    `\i:1->num. (b:num->int) (i one)`;
    `\i:1->num. if i one = 0 then (&(p - 2):int) else &0`] THEN
  REWRITE_TAC[ADD_CLAUSES; MODULAR_FORM_CONST] THEN
  ASM_REWRITE_TAC[IS_INTEGRAL_QEXP] THEN
  SIMP_TAC[QCOEFF_CONST; REAL_LT_01] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `n:num` THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[int_of_num_th];
    EXISTS_TAC `\i:1. 0` THEN REWRITE_TAC[GSYM num_divides] THEN
    DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN
    UNDISCH_TAC `5 <= p` THEN ARITH_TAC;
    X_GEN_TAC `i:1->num` THEN COND_CASES_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONV_TAC INTEGER_RULE;
      FIRST_X_ASSUM(MP_TAC o SPEC `(i:1->num) one` o
        check (is_imp o snd o dest_forall o concl)) THEN
      ASM_REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN CONV_TAC INTEGER_RULE]]);;

the_interface := mg_ig_w1form_saved_interface;;
type_invention_error := mg_ig_w1form_saved_tie;;
