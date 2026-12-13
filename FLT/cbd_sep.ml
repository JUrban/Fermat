(* ========================================================================= *)
(* The two separation lemmas of Langlands-Tunnell, for sums of families      *)
(* over arbitrary index sets (family_sums, family_sum, family_summable of    *)
(* Multivariate/family_sums.ml).                                             *)
(*                                                                           *)
(*   SEP_EXP     exponential sums: coefficients c j and points lam j with    *)
(*               1/2 < norm(lam j) <= q, each on the circle of radius sqrt q *)
(*               or on the line through the square roots of w, norm w = 1,   *)
(*               such that the sums of c j * lam j pow n over j vanish for   *)
(*               all n >= n0: then the sum of the c j over each point is 0   *)
(*   SEP_TABLES  separation of tables: an unordered sum of coefficients c j  *)
(*               indexed by tables t j with bounded values that are real up  *)
(*               to fixed factors, all of whose monomial moments over        *)
(*               finitely many coordinates vanish, has vanishing sums over   *)
(*               the tables equal to a given one                             *)
(*                                                                           *)
(* Both are instances of general theorems of the library file                *)
(* Multivariate/exponential_sums.ml (EXPONENTIAL_SUMS_CIRCLE_LINE with the   *)
(* radius sqrt q and the line spanned by csqrt w, and                        *)
(* MONOMIAL_MOMENTS_POINT_MASS), which are stated in the same notion. The    *)
(* hypothesis family_summable of each statement is not used: it follows      *)
(* from the vanishing of the sums. SEP_EXP has no hypothesis on q beyond     *)
(* the bounds on the points.                                                 *)
(*                                                                           *)
(* type_invention_error is switched off before each needs line and put back  *)
(* after the last one; the numeral priorities num, real, complex (complex on *)
(* top) are set after the needs lines and the interface is restored at the   *)
(* end.                                                                      *)
(* ========================================================================= *)

let cbd_sep_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "Multivariate/exponential_sums.ml";;
type_invention_error := false;;
needs "FLT/mf_analysis.ml";;
type_invention_error := cbd_sep_saved_tie;;

let cbd_sep_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* Exponential sums.                                                         *)
(* ------------------------------------------------------------------------- *)

let SEP_EXP = prove
 (`!(jj:A->bool) (c:A->complex) (lam:A->complex) q w n0.
     norm w = &1 /\
     (!j. j IN jj
          ==> &1 / &2 < norm(lam j) /\ norm(lam j) <= q /\
              (norm(lam j) pow 2 = q \/
               real(lam j pow 2 / w) /\ &0 <= Re(lam j pow 2 / w))) /\
     family_summable jj (\j. c j * lam j pow n0) /\
     (!n. n0 <= n ==> ((\j. c j * lam j pow n) family_sums (Cx(&0))) jj)
     ==> !z. (c family_sums (Cx(&0))) {j | j IN jj /\ lam j = z}`,
  let lemma0 = prove
   (`!x y. x * y + y * x = &0 /\ &0 <= x * x - y * y ==> y = &0`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `x * y = &0` MP_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[REAL_ENTIRE] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `y * y = &0` MP_TAC THENL
     [MP_TAC(SPEC `y:real` REAL_LE_SQUARE) THEN
      UNDISCH_TAC `&0 <= x * x - y * y` THEN ASM_REWRITE_TAC[] THEN
      REAL_ARITH_TAC;
      REWRITE_TAC[REAL_ENTIRE]]) in
  let lemma1 = prove
   (`!u. real(u pow 2) /\ &0 <= Re(u pow 2) ==> real u`,
    GEN_TAC THEN REWRITE_TAC[real; COMPLEX_POW_2; complex_mul; RE; IM] THEN
    MATCH_ACCEPT_TAC lemma0) in
  REWRITE_TAC[] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "pos")
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "mom")))) THEN
  X_GEN_TAC `z:complex` THEN
  ASM_CASES_TAC `?i:A. i IN jj /\ lam i = (z:complex)` THENL
   [ALL_TAC;
    SUBGOAL_THEN `{j:A | j IN jj /\ lam j = (z:complex)} = {}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY] THEN
      FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN MESON_TAC[];
      REWRITE_TAC[GSYM COMPLEX_VEC_0; FAMILY_SUMS_TRIVIAL]]] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `i:A` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`jj:A->bool`; `c:A->complex`; `lam:A->complex`; `q:real`; `sqrt q`;
    `csqrt w`; `n0:num`] EXPONENTIAL_SUMS_CIRCLE_LINE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [X_GEN_TAC `j:A` THEN DISCH_TAC THEN
      REMOVE_THEN "pos" (MP_TAC o SPEC `j:A`) THEN ASM_REWRITE_TAC[] THEN
      SIMP_TAC[];
      X_GEN_TAC `j:A` THEN DISCH_TAC THEN
      REMOVE_THEN "pos" (MP_TAC o SPEC `j:A`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2) THEN STRIP_TAC THENL
       [DISJ1_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
        SIMP_TAC[POW_2_SQRT; NORM_POS_LE];
        DISJ2_TAC THEN
        SUBGOAL_THEN `~(csqrt w = Cx(&0))` ASSUME_TAC THENL
         [DISCH_TAC THEN UNDISCH_TAC `norm(w:complex) = &1` THEN
          MP_TAC(SPEC `w:complex` CSQRT) THEN
          ASM_REWRITE_TAC[COMPLEX_POW_ZERO; ARITH] THEN
          DISCH_THEN(SUBST1_TAC o SYM) THEN
          REWRITE_TAC[COMPLEX_NORM_0] THEN REAL_ARITH_TAC;
          ALL_TAC] THEN
        MP_TAC(SPEC `(lam:A->complex) j / csqrt w` lemma1) THEN
        REWRITE_TAC[COMPLEX_POW_DIV; CSQRT] THEN ASM_REWRITE_TAC[] THEN
        REWRITE_TAC[REAL_EXISTS] THEN
        DISCH_THEN(X_CHOOSE_TAC `v:real`) THEN
        REWRITE_TAC[SPAN_SING; IN_ELIM_THM; IN_UNIV; COMPLEX_CMUL] THEN
        EXISTS_TAC `v:real` THEN
        FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
        UNDISCH_TAC `~(csqrt w = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD];
      USE_THEN "mom" ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `z:complex`) THEN ANTS_TAC THENL
   [DISJ1_TAC THEN
    REMOVE_THEN "pos" (MP_TAC o SPEC `i:A`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN CONV_TAC NORM_ARITH;
    REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Separation of tables.                                                     *)
(* ------------------------------------------------------------------------- *)

let SEP_TABLES = prove
 (`!(jj:A->bool) (c:A->complex) (qq:B->bool) (t:A->B->complex)
    (bd:B->real) (uu:B->complex).
     family_summable jj c /\
     (!j p. j IN jj /\ p IN qq ==> norm(t j p) <= bd p) /\
     (!j p. j IN jj /\ p IN qq ==> cnj(t j p) = uu p * t j p) /\
     (!q0 (w:B->num).
         FINITE q0 /\ q0 SUBSET qq
         ==> ((\j. c j * cproduct q0 (\p. t j p pow (w p)))
              family_sums (Cx(&0))) jj)
     ==> !j0. j0 IN jj
              ==> (c family_sums (Cx(&0)))
                   {j | j IN jj /\ !p. p IN qq ==> t j p = t j0 p}`,
  REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC
   [`s:A->bool`; `c:A->complex`; `q:B->bool`; `t:A->B->complex`;
    `bd:B->real`; `uu:B->complex`] THEN
  STRIP_TAC THEN X_GEN_TAC `j0:A` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`s:A->bool`; `c:A->complex`; `q:B->bool`; `t:A->B->complex`;
    `bd:B->real`; `uu:B->complex`] MONOMIAL_MOMENTS_POINT_MASS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `(t:A->B->complex) j0`) THEN REWRITE_TAC[]);;

the_interface := cbd_sep_saved_interface;;
