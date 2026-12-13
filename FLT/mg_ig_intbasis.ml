(* ========================================================================= *)
(* Integral forms that are independent over the complex numbers can be       *)
(* replaced by integral forms whose q-expansions are independent over a      *)
(* given field.                                                              *)
(*                                                                           *)
(* Let kf be a field of characteristic c and gf 0, .., gf (d - 1) modular    *)
(* forms of weight wt on Gamma_1(M) with integral q-expansions, linearly     *)
(* independent over C. Then there are d forms of the same kind whose         *)
(* q-expansions, read in kf((q)), are linearly independent over kf           *)
(* (EXISTS_LINEAR_INDEPENDENT_INT_SERIES_OF_LINEAR_INDEPENDENT).             *)
(*                                                                           *)
(* The proof is Gaussian elimination on the q-expansions                     *)
(* (INTEGRAL_QEXP_FAMILY_PIVOTS, for any class of functions with             *)
(* q-expansions that is closed under scalar multiples and differences):      *)
(* when j pivots n_0, .., n_(j-1) have been found, the member j of the       *)
(* family is not zero, since the family is independent; it is divided by     *)
(* the largest power of c that divides all its coefficients                  *)
(* (INT_FAMILY_PRIMITIVE_PART), which leaves a coefficient u at some place   *)
(* n_j that is not zero in kf, and every later member h is replaced by       *)
(* u h - h(n_j) (member j), which vanishes at n_j. Such a change keeps the   *)
(* family independent (FUNCTION_FAMILY_INDEPENDENT_TRIANGULAR_CHANGE), and   *)
(* a family whose members vanish at the pivots of the earlier ones and not   *)
(* at their own is independent over kf: compare the coefficients at n_0,     *)
(* n_1, .. in turn (INT_SERIES_C_INDEPENDENT_OF_PIVOTS).                     *)
(* ========================================================================= *)

let mg_ig_intbasis_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_ig_w1form.ml";;
prioritize_complex();; prioritize_int();;
prioritize_num();; prioritize_real();;
type_invention_error := false;;
needs "FLT/localfield_topology.ml";;
prioritize_complex();; prioritize_int();;
prioritize_num();; prioritize_real();;
type_invention_error := false;;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
type_invention_error := false;;
needs "FLT/padics_state.ml";;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
type_invention_error := false;;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
type_invention_error := false;;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/modcurve_tateslots.ml";;
needs "FLT/modcurve_tateorigin.ml";;
type_invention_error := false;;
needs "FLT/mf_constredgauss.ml";;

let mg_ig_intbasis_saved_interface = !the_interface;;
prioritize_int();; prioritize_real();; prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* A family of integers that is not zero is a nonzero integer times a        *)
(* family with a member that p does not divide (p = 0: the family itself).   *)
(* ------------------------------------------------------------------------- *)

let INT_FAMILY_PRIMITIVE_PART = prove
 (`!p (s:A->int).
        ~(p = 1) /\ (?m. ~(s m = &0))
        ==> ?q s' m1. ~(q = &0) /\ (!m. s m = q * s' m) /\
                      ~(&p divides s' m1)`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `p = 0` THENL
   [ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `m:A` o CONJUNCT2) THEN
    MAP_EVERY EXISTS_TAC [`&1:int`; `s:A->int`; `m:A`] THEN
    ASM_REWRITE_TAC[INT_MUL_LID; INT_OF_NUM_EQ; ARITH_EQ;
                    INTEGER_RULE `!x:int. &0 divides x <=> x = &0`];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `m:A`)) THEN
  SUBGOAL_THEN `2 <= p` ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`~(p = 0)`; `~(p = 1)`] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n (t:A->int) k.
        abs(t k) = &n /\ ~(n = 0)
        ==> ?q s' m1. ~(q = &0) /\ (!m. t m = q * s' m) /\
                      ~(&p divides s' m1)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC num_WF THEN X_GEN_TAC `n:num` THEN
    DISCH_THEN(LABEL_TAC "ih") THEN
    MAP_EVERY X_GEN_TAC [`t:A->int`; `k:A`] THEN STRIP_TAC THEN
    ASM_CASES_TAC `?m1. ~(&p divides (t:A->int) m1)` THENL
     [FIRST_X_ASSUM(X_CHOOSE_TAC `m1:A`) THEN
      MAP_EVERY EXISTS_TAC [`&1:int`; `t:A->int`; `m1:A`] THEN
      ASM_REWRITE_TAC[INT_MUL_LID; INT_OF_NUM_EQ; ARITH_EQ];
      ALL_TAC] THEN
    FIRST_X_ASSUM(X_CHOOSE_TAC `t1:A->int` o
      REWRITE_RULE[NOT_EXISTS_THM; int_divides; SKOLEM_THM]) THEN
    SUBGOAL_THEN `?n1. abs((t1:A->int) k) = &n1` (X_CHOOSE_TAC `n1:num`)
    THENL [REWRITE_TAC[INT_OF_NUM_EXISTS; INT_ABS_POS]; ALL_TAC] THEN
    SUBGOAL_THEN `n = p * n1` ASSUME_TAC THENL
     [REWRITE_TAC[GSYM INT_OF_NUM_EQ; GSYM INT_OF_NUM_MUL] THEN
      UNDISCH_TAC `abs((t:A->int) k) = &n` THEN
      ASM_REWRITE_TAC[INT_ABS_MUL; INT_ABS_NUM] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN REFL_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `~(n1 = 0) /\ n1 < n` STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `~(n = 0)` THEN
      ASM_REWRITE_TAC[MULT_EQ_0; DE_MORGAN_THM] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC LTE_TRANS THEN
      EXISTS_TAC `2 * n1` THEN ASM_REWRITE_TAC[LE_MULT_RCANCEL] THEN
      UNDISCH_TAC `~(n1 = 0)` THEN ARITH_TAC;
      ALL_TAC] THEN
    REMOVE_THEN "ih" (MP_TAC o SPEC `n1:num`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`t1:A->int`; `k:A`]) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `q1:int` (X_CHOOSE_THEN `s':A->int`
     (X_CHOOSE_THEN `m1:A` STRIP_ASSUME_TAC))) THEN
    MAP_EVERY EXISTS_TAC [`&p * q1:int`; `s':A->int`; `m1:A`] THEN
    ASM_REWRITE_TAC[INT_ENTIRE; INT_OF_NUM_EQ; GSYM INT_MUL_ASSOC];
    ALL_TAC] THEN
  MP_TAC(SPEC `(s:A->int) m` INT_ABS_POS) THEN
  REWRITE_TAC[GSYM INT_OF_NUM_EXISTS] THEN
  DISCH_THEN(X_CHOOSE_TAC `n:num`) THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o SPECL [`n:num`; `s:A->int`; `m:A`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST_ALL_TAC THEN
  UNDISCH_TAC `abs((s:A->int) m) = &0` THEN ASM_REWRITE_TAC[INT_ABS_ZERO]);;

(* ------------------------------------------------------------------------- *)
(* A family of functions on the upper half plane stays linearly independent  *)
(* when every member is multiplied by a scalar that is not zero and          *)
(* multiples of the member j are added to the others.                        *)
(* ------------------------------------------------------------------------- *)

let FUNCTION_FAMILY_INDEPENDENT_TRIANGULAR_CHANGE = prove
 (`!d j (hf:num->complex->complex) hf' c e.
     j < d /\ (!l. l < d ==> ~(c l = Cx(&0))) /\ e j = Cx(&0) /\
     (!l z. l < d /\ z IN upper_halfplane
      ==> hf' l z = c l * hf l z + e l * hf j z) /\
     (!a.
      (!z. z IN upper_halfplane
       ==> vsum {i | i < d} (\i. a i * hf i z) = Cx(&0))
          ==> !i. i < d ==> a i = Cx(&0))
     ==> !a.
         (!z. z IN upper_halfplane
          ==> vsum {i | i < d} (\i. a i * hf' i z) = Cx(&0))
             ==> !i. i < d ==> a i = Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `a:num->complex` THEN
  DISCH_TAC THEN
  ABBREV_TAC `esum = vsum {i | i < d} (\i. (a:num->complex) i * e i)` THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
   `\l. (a:num->complex) l * c l + (if l = j then esum else Cx(&0))`) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC
     `vsum {i | i < d}
           (\i. (a:num->complex) i *
                (hf':num->complex->complex) i z)` THEN
    CONJ_TAC THENL [ALL_TAC; ASM_SIMP_TAC[]] THEN
    MATCH_MP_TAC(MESON[]
     `!x y t. x = t /\ y = t ==> x = (y:complex)`) THEN
    EXISTS_TAC
     `vsum {i | i < d} (\i. (a:num->complex) i * c i * hf i (z:complex)) +
      esum * hf (j:num) z` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC
       `vsum {i | i < d} (\i. (a:num->complex) i * c i * hf i (z:complex)) +
        vsum {i | i < d} (\i. if i = j then esum * hf j z else vec 0)` THEN
      CONJ_TAC THENL
       [SIMP_TAC[GSYM VSUM_ADD; FINITE_NUMSEG_LT] THEN
        MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `i:num` THEN
        REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
        ASM_CASES_TAC `i:num = j` THEN ASM_REWRITE_TAC[COMPLEX_VEC_0] THEN
        CONV_TAC COMPLEX_RING;
        REWRITE_TAC[VSUM_DELTA; IN_ELIM_THM] THEN ASM_REWRITE_TAC[]];
      EXPAND_TAC "esum" THEN
      SIMP_TAC[GSYM VSUM_COMPLEX_RMUL; GSYM VSUM_ADD; FINITE_NUMSEG_LT] THEN
      MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `i:num` THEN
      REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
      CONV_TAC COMPLEX_RING];
    DISCH_THEN(LABEL_TAC "fact")] THEN
  SUBGOAL_THEN `!i. i < d /\ ~(i = j) ==> (a:num->complex) i = Cx(&0)`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    REMOVE_THEN "fact" (MP_TAC o SPEC `i:num`) THEN
    UNDISCH_TAC `!l. l < d ==> ~(c l = Cx(&0))` THEN
    DISCH_THEN(MP_TAC o SPEC `i:num`) THEN
    ASM_REWRITE_TAC[COMPLEX_ADD_RID; COMPLEX_ENTIRE] THEN CONV_TAC TAUT;
    ALL_TAC] THEN
  SUBGOAL_THEN `esum = Cx(&0)` SUBST_ALL_TAC THENL
   [EXPAND_TAC "esum" THEN REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN
    MATCH_MP_TAC VSUM_EQ_0 THEN X_GEN_TAC `i:num` THEN
    REWRITE_TAC[IN_ELIM_THM; COMPLEX_VEC_0] THEN DISCH_TAC THEN
    ASM_CASES_TAC `i:num = j` THEN
    ASM_SIMP_TAC[COMPLEX_MUL_RZERO; COMPLEX_MUL_LZERO];
    ALL_TAC] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  ASM_CASES_TAC `i:num = j` THENL [ALL_TAC; ASM_SIMP_TAC[]] THEN
  ASM_REWRITE_TAC[] THEN
  REMOVE_THEN "fact" (MP_TAC o SPEC `j:num`) THEN
  UNDISCH_TAC `!l. l < d ==> ~(c l = Cx(&0))` THEN
  DISCH_THEN(MP_TAC o SPEC `j:num`) THEN
  ASM_REWRITE_TAC[COMPLEX_ADD_RID; COMPLEX_ENTIRE] THEN CONV_TAC TAUT);;

(* ------------------------------------------------------------------------- *)
(* Integer power series in echelon form are linearly independent in          *)
(* kf((q)): the series i does not vanish in kf at its pivot nn i, and the    *)
(* later series vanish there.                                                *)
(* ------------------------------------------------------------------------- *)

let INT_SERIES_C_INDEPENDENT_OF_PIVOTS = prove
 (`!(kf:C ring) d (pg:num->(1->num)->int) nn.
     field kf /\
     (!i. i < d ==> ~(ring_of_int kf (pg i (\x:1. nn i)) = ring_0 kf)) /\
     (!i l. i < l /\ l < d ==> pg l (\x:1. nn i) = &0)
     ==> !a. (!i. i < d ==> a i IN ring_carrier kf) /\
             ring_sum (laurent_field kf) {i | i < d}
               (\i. ring_mul (laurent_field kf) (laurent_const kf (a i))
                             (int_series_c kf (pg i))) =
             ring_0 (laurent_field kf)
             ==> !i. i < d ==> a i = ring_0 kf`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `a:num->C` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(!p:(1->num)->int.
        int_series_c (kf:C ring) p IN ring_carrier(laurent_field kf)) /\
    (!(p:(1->num)->int) n.
        laurent_coeff (kf:C ring) (&n) (int_series_c kf p) =
        ring_of_int kf (p (\x:1. n)))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[INT_SERIES_C] THEN
    SUBGOAL_THEN
     `!p:(1->num)->int.
        (\m:1->num. ring_of_int (kf:C ring) (p m)) IN
        ring_carrier(powser_ring kf (:1))`
    ASSUME_TAC THENL
     [REWRITE_TAC[LRW_POWSER1_CARRIER; COEFF; RING_OF_INT]; ALL_TAC] THEN
    ASM_SIMP_TAC[LRF_EMBED; LAURENT_COEFF_EMBED; INT_POS;
                 NUM_OF_INT_OF_NUM; COEFF];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. ring_sum kf {i | i < d}
          (\i. ring_mul kf ((a:num->C) i)
                 (ring_of_int kf ((pg:num->(1->num)->int) i (\x:1. n)))) =
        ring_0 kf`
   (LABEL_TAC "coef") THENL
   [X_GEN_TAC `n:num` THEN
    MP_TAC(ISPECL
     [`kf:C ring`; `&n:int`;
      `\i. ring_mul (laurent_field kf) (laurent_const kf ((a:num->C) i))
                    (int_series_c kf ((pg:num->(1->num)->int) i))`;
      `{i:num | i < d}`] LAURENT_COEFF_RING_SUM) THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN ANTS_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_MUL THEN
      ASM_SIMP_TAC[LAURENT_CONST];
      ALL_TAC] THEN
    ASM_SIMP_TAC[LRF_COEFF_0] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[LAURENT_COEFF_CONST_MUL];
    ALL_TAC] THEN
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN DISCH_TAC THEN
  USE_THEN "coef" (MP_TAC o SPEC `(nn:num->num) i`) THEN
  SUBGOAL_THEN
   `ring_sum kf {l | l < d}
      (\l. ring_mul kf ((a:num->C) l)
             (ring_of_int kf ((pg:num->(1->num)->int) l (\x:1. nn i)))) =
    ring_sum kf {l | l < d}
      (\l. if l = i
           then ring_mul kf (a i) (ring_of_int kf (pg i (\x:1. nn i)))
           else ring_0 kf)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `l:num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    ASM_CASES_TAC `l:num = i` THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `l < i \/ i < l` STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `~(l:num = i)` THEN ARITH_TAC;
      SUBGOAL_THEN `(a:num->C) l = ring_0 kf` SUBST1_TAC THENL
       [ASM_SMT_TAC[]; SIMP_TAC[RING_MUL_LZERO; RING_OF_INT]];
      SUBGOAL_THEN `(pg:num->(1->num)->int) l (\x:1. nn (i:num)) = &0`
      SUBST1_TAC THENL
       [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[RING_OF_INT_0; RING_MUL_RZERO]]];
    ALL_TAC] THEN
  REWRITE_TAC[RING_SUM_DELTA; IN_ELIM_THM] THEN
  ASM_SIMP_TAC[RING_MUL; RING_OF_INT; INTEGRAL_DOMAIN_MUL_EQ_0;
               FIELD_IMP_INTEGRAL_DOMAIN]);;

(* ------------------------------------------------------------------------- *)
(* Gaussian elimination on the integral q-expansions of an independent       *)
(* family, in a class P of functions with q-expansions that is closed under  *)
(* scalar multiples and differences: a family of the same class whose        *)
(* expansions are in echelon form with pivots that are not zero in kf.       *)
(* ------------------------------------------------------------------------- *)

let INTEGRAL_QEXP_FAMILY_PIVOTS = prove
 (`!(kf:C ring) (P:(complex->complex)->bool) d gf (pg:num->(1->num)->int).
     field kf /\ (!f. P f ==> qexp1 f) /\ (!c f. P f ==> P (\z. c * f z)) /\
     (!f f'. P f /\ P f' ==> P (\z. f z - f' z)) /\
     (!i. i < d ==> P (gf i) /\ is_integral_qexp (gf i) (pg i)) /\
     (!a.
      (!z. z IN upper_halfplane
       ==> vsum {i | i < d} (\i. a i * gf i z) = Cx(&0))
          ==> !i. i < d ==> a i = Cx(&0))
     ==> ?hf (ph:num->(1->num)->int) nn.
           (!i. i < d ==> P (hf i) /\ is_integral_qexp (hf i) (ph i)) /\
           (!i. i < d
                ==> ~(ring_of_int kf (ph i (\x:1. nn i)) = ring_0 kf)) /\
           (!i l. i < l /\ l < d ==> ph l (\x:1. nn i) = &0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!j. j <= d
        ==> ?hf (ph:num->(1->num)->int) nn.
              (!i. i < d ==> P (hf i) /\ is_integral_qexp (hf i) (ph i)) /\
              (!a. (!z. z IN upper_halfplane
                        ==> vsum {i | i < d} (\i. a i * hf i z) = Cx(&0))
                   ==> !i. i < d ==> a i = Cx(&0)) /\
              (!i. i < j
                   ==> ~(ring_of_int (kf:C ring) (ph i (\x:1. nn i)) =
                         ring_0 kf)) /\
              (!i l. i < j /\ i < l /\ l < d ==> ph l (\x:1. nn i) = &0)`
  MP_TAC THENL
   [ALL_TAC;
    DISCH_THEN(MP_TAC o SPEC `d:num`) THEN REWRITE_TAC[LE_REFL] THEN
    REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `l:num` THEN ASM_REWRITE_TAC[]] THEN
  INDUCT_TAC THENL
   [DISCH_TAC THEN
    MAP_EVERY EXISTS_TAC
     [`gf:num->complex->complex`; `pg:num->(1->num)->int`; `\i:num. 0`] THEN
    ASM_REWRITE_TAC[LT];
    ALL_TAC] THEN
  DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ANTS_TAC THENL [UNDISCH_TAC `SUC j <= d` THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `j < d` ASSUME_TAC THENL
   [UNDISCH_TAC `SUC j <= d` THEN ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `hf:num->complex->complex`
   (X_CHOOSE_THEN `ph:num->(1->num)->int` (X_CHOOSE_THEN `nn:num->num`
     (CONJUNCTS_THEN2 (LABEL_TAC "fa") (CONJUNCTS_THEN2 (LABEL_TAC "ind")
       (CONJUNCTS_THEN2 (LABEL_TAC "piv") (LABEL_TAC "van"))))))) THEN
  SUBGOAL_THEN
   `(P:(complex->complex)->bool) (hf (j:num)) /\
    is_integral_qexp (hf j) (ph j)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `qexp1 ((hf:num->complex->complex) j)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  (* The member j is not zero. *)
  SUBGOAL_THEN `?m:1->num. ~((ph:num->(1->num)->int) j m = &0)`
   (X_CHOOSE_TAC `m0:1->num`) THENL
   [REWRITE_TAC[GSYM NOT_FORALL_THM] THEN DISCH_TAC THEN
    SUBGOAL_THEN `!z. z IN upper_halfplane
        ==> (hf:num->complex->complex) j z = Cx(&0)`
    ASSUME_TAC THENL
     [MP_TAC(ISPEC `(hf:num->complex->complex) j` QCOEFF_ZERO_QEXP1) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      UNDISCH_TAC `is_integral_qexp ((hf:num->complex->complex) j) (ph j)` THEN
      REWRITE_TAC[IS_INTEGRAL_QEXP] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      ASM_REWRITE_TAC[int_of_num_th];
      ALL_TAC] THEN
    USE_THEN "ind" (MP_TAC o SPEC
     `\i:num. if i = j then Cx(&1) else Cx(&0)`) THEN
    REWRITE_TAC[NOT_IMP] THEN CONJ_TAC THENL
     [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN MATCH_MP_TAC VSUM_EQ_0 THEN
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN REWRITE_TAC[COMPLEX_VEC_0] THEN
      ASM_CASES_TAC `i:num = j` THEN
      ASM_SIMP_TAC[COMPLEX_MUL_LZERO; COMPLEX_MUL_LID];
      DISCH_THEN(MP_TAC o SPEC `j:num`) THEN
      ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ; ARITH_EQ]];
    ALL_TAC] THEN
  (* Its primitive part s', the pivot m1 and the pivot value u. *)
  MP_TAC(ISPECL [`ring_char (kf:C ring)`; `(ph:num->(1->num)->int) j`]
    INT_FAMILY_PRIMITIVE_PART) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [ASM_SMT_TAC[RING_CHAR_EQ_1; FIELD_IMP_NONTRIVIAL_RING];
      EXISTS_TAC `m0:1->num` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:int` (X_CHOOSE_THEN `s':(1->num)->int`
   (X_CHOOSE_THEN `m1:1->num` STRIP_ASSUME_TAC))) THEN
  ABBREV_TAC `u = (s':(1->num)->int) m1` THEN
  SUBGOAL_THEN `~(ring_of_int (kf:C ring) u = ring_0 kf) /\ ~(u = &0)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_REWRITE_TAC[RING_OF_INT_EQ_0];
      ASM_SMT_TAC[INTEGER_RULE `!x:int. x divides &0`]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(Cx(real_of_int q) = Cx(&0)) /\ ~(Cx(real_of_int u) = Cx(&0))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[CX_INJ; GSYM int_of_num_th; GSYM int_eq] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(\x:1. (m1:1->num) one) = m1` ASSUME_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN MESON_TAC[one]; ALL_TAC] THEN
  SUBGOAL_THEN `!i. i < j ==> (s':(1->num)->int) (\x:1. nn i) = &0`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    REMOVE_THEN "van" (MP_TAC o SPECL [`i:num`; `j:num`]) THEN
    ASM_REWRITE_TAC[INT_ENTIRE];
    ALL_TAC] THEN
  (* The new member j. *)
  SUBGOAL_THEN
   `(P:(complex->complex)->bool)
      (\z. inv(Cx(real_of_int q)) * hf (j:num) z) /\
    is_integral_qexp (\z. inv(Cx(real_of_int q)) * hf j z) s'`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ETA_AX] THEN REWRITE_TAC[IS_INTEGRAL_QEXP] THEN
    ASM_SIMP_TAC[QCOEFF_CMUL_QEXP1; ETA_AX] THEN
    X_GEN_TAC `n:num` THEN
    UNDISCH_TAC `is_integral_qexp ((hf:num->complex->complex) j) (ph j)` THEN
    REWRITE_TAC[IS_INTEGRAL_QEXP] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    ASM_REWRITE_TAC[int_mul_th; CX_MUL] THEN
    UNDISCH_TAC `~(Cx(real_of_int q) = Cx(&0))` THEN
    CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  ABBREV_TAC
   `t = \z. inv(Cx(real_of_int q)) * (hf:num->complex->complex) j z` THEN
  SUBGOAL_THEN `qexp1 (t:complex->complex)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  (* The new family. *)
  ABBREV_TAC
   `hf' = \l:num. if l = j then (t:complex->complex)
                  else if j < l
                  then (\z. Cx(real_of_int u) * hf l z -
                            Cx(real_of_int(ph l (m1:1->num))) * t z)
                  else hf l` THEN
  ABBREV_TAC
   `ph' = \l:num. if l = j then (s':(1->num)->int)
                  else if j < l then (\m. u * ph l m - ph l m1 * s' m)
                  else ph l` THEN
  ABBREV_TAC `nn' = \i:num. if i = j then (m1:1->num) one else nn i` THEN
  SUBGOAL_THEN
   `(hf':num->complex->complex) j = t /\
    (ph':num->(1->num)->int) j = s' /\ (nn':num->num) j = m1 one /\
    (!l. j < l
         ==> hf' l = (\z. Cx(real_of_int u) * hf l z -
                          Cx(real_of_int(ph l m1)) * t z) /\
             ph' l = (\m. u * ph l m - ph l m1 * s' m)) /\
    (!l. l < j ==> hf' l = hf l /\ ph' l = ph l /\ nn' l = nn l)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["hf'"; "ph'"; "nn'"] THEN REWRITE_TAC[] THEN
    CONJ_TAC THEN X_GEN_TAC `l:num` THEN DISCH_TAC THENL
     [SUBGOAL_THEN `~(l:num = j)` (fun th -> ASM_REWRITE_TAC[th]) THEN
      UNDISCH_TAC `j:num < l` THEN ARITH_TAC;
      SUBGOAL_THEN `~(l:num = j) /\ ~(j < l)`
       (fun th -> REWRITE_TAC[th]) THEN
      UNDISCH_TAC `l:num < j` THEN ARITH_TAC];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`hf':num->complex->complex`; `ph':num->(1->num)->int`;
    `nn':num->num`] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `l:num` THEN DISCH_TAC THEN
    ASM_CASES_TAC `l:num = j` THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_CASES_TAC `j:num < l` THENL
     [ALL_TAC;
      SUBGOAL_THEN `l:num < j` ASSUME_TAC THENL
       [MAP_EVERY UNDISCH_TAC [`~(l:num = j)`; `~(j:num < l)`] THEN
        ARITH_TAC;
        ASM_SIMP_TAC[]]] THEN
    SUBGOAL_THEN
     `(P:(complex->complex)->bool) (hf (l:num)) /\
      is_integral_qexp (hf l) (ph l)`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(hf':num->complex->complex) l =
      (\z. Cx(real_of_int u) * hf l z -
           Cx(real_of_int(ph l (m1:1->num))) * t z) /\
      (ph':num->(1->num)->int) l = (\m. u * ph l m - ph l m1 * s' m)`
     (CONJUNCTS_THEN SUBST1_TAC) THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(P:(complex->complex)->bool) (\z. Cx(real_of_int u) * hf (l:num) z) /\
      P (\z. Cx(real_of_int(ph l (m1:1->num))) * t z)`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[ETA_AX]; ALL_TAC] THEN
    CONJ_TAC THENL
     [UNDISCH_TAC
       `!f f'. (P:(complex->complex)->bool) f /\ P f'
               ==> P (\z. f z - f' z)` THEN
      DISCH_THEN(MP_TAC o SPECL
       [`\z. Cx(real_of_int u) * (hf:num->complex->complex) l z`;
        `\z. Cx(real_of_int((ph:num->(1->num)->int) l m1)) *
             (t:complex->complex) z`]) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`\z. Cx(real_of_int u) * (hf:num->complex->complex) l z`;
      `\z. Cx(real_of_int((ph:num->(1->num)->int) l m1)) *
           (t:complex->complex) z`] QEXP1_SUB) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
    SUBGOAL_THEN `qexp1 ((hf:num->complex->complex) l)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[QCOEFF_CMUL_QEXP1; ETA_AX] THEN DISCH_TAC THEN
    REWRITE_TAC[IS_INTEGRAL_QEXP] THEN ASM_REWRITE_TAC[] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[IS_INTEGRAL_QEXP]) THEN
    ASM_REWRITE_TAC[int_sub_th; int_mul_th; CX_SUB; CX_MUL];
    MATCH_MP_TAC FUNCTION_FAMILY_INDEPENDENT_TRIANGULAR_CHANGE THEN
    MAP_EVERY EXISTS_TAC
     [`j:num`; `hf:num->complex->complex`;
      `\l:num. if l = j then inv(Cx(real_of_int q))
               else if j < l then Cx(real_of_int u) else Cx(&1)`;
      `\l:num. if j < l
               then --(Cx(real_of_int((ph:num->(1->num)->int) l m1)) *
                       inv(Cx(real_of_int q)))
               else Cx(&0)`] THEN
    REWRITE_TAC[] THEN ASM_REWRITE_TAC[LT_REFL] THEN CONJ_TAC THENL
     [X_GEN_TAC `l:num` THEN DISCH_TAC THEN
      ASM_CASES_TAC `l:num = j` THENL
       [ASM_REWRITE_TAC[COMPLEX_INV_EQ_0]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN COND_CASES_TAC THENL
       [ASM_REWRITE_TAC[]; REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ; ARITH_EQ]];
      MAP_EVERY X_GEN_TAC [`l:num`; `z:complex`] THEN STRIP_TAC THEN
      ASM_CASES_TAC `l:num = j` THENL
       [ASM_REWRITE_TAC[LT_REFL] THEN
        FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
          is_abs(lhs(concl th)) && rhs(concl th) = `t:complex->complex`)) THEN
        REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING;
        ALL_TAC] THEN
      ASM_CASES_TAC `j:num < l` THENL
       [ASM_SIMP_TAC[] THEN
        FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
          is_abs(lhs(concl th)) && rhs(concl th) = `t:complex->complex`)) THEN
        REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING;
        SUBGOAL_THEN `l:num < j` ASSUME_TAC THENL
         [MAP_EVERY UNDISCH_TAC [`~(l:num = j)`; `~(j:num < l)`] THEN
          ARITH_TAC;
          ASM_SIMP_TAC[] THEN CONV_TAC COMPLEX_RING]]];
    X_GEN_TAC `i:num` THEN REWRITE_TAC[LT] THEN STRIP_TAC THENL
     [ASM_REWRITE_TAC[]; ASM_SIMP_TAC[]];
    MAP_EVERY X_GEN_TAC [`i:num`; `l:num`] THEN REWRITE_TAC[LT] THEN
    STRIP_TAC THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_SIMP_TAC[] THEN
      CONV_TAC INT_RING;
      ALL_TAC] THEN
    ASM_CASES_TAC `l:num = j` THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_CASES_TAC `j:num < l` THENL
     [ASM_SIMP_TAC[] THEN REWRITE_TAC[INT_MUL_RZERO; INT_SUB_REFL];
      SUBGOAL_THEN `l:num < j` ASSUME_TAC THENL
       [MAP_EVERY UNDISCH_TAC [`~(l:num = j)`; `~(j:num < l)`] THEN
        ARITH_TAC;
        ASM_SIMP_TAC[]]]]);;

let EXISTS_LINEAR_INDEPENDENT_INT_SERIES_OF_LINEAR_INDEPENDENT = prove
 (`!(kf:C ring) M wt d (gf:num->complex->complex) (pg:num->(1->num)->int).
     field kf /\
     (!i. i < d
          ==> modular_form wt (congruence_subgroup_1 M) (gf i) /\
              is_integral_qexp (gf i) (pg i)) /\
     (!a.
      (!z. z IN upper_halfplane
       ==> vsum {i | i < d} (\i. a i * gf i z) = Cx(&0))
          ==> !i. i < d ==> a i = Cx(&0))
     ==> ?(gf':num->complex->complex) (pg':num->(1->num)->int).
           (!i. i < d
                ==> modular_form wt (congruence_subgroup_1 M) (gf' i) /\
                    is_integral_qexp (gf' i) (pg' i)) /\
           (!a. (!i. i < d ==> a i IN ring_carrier kf) /\
                ring_sum (laurent_field kf) {i | i < d}
                  (\i. ring_mul (laurent_field kf)
                         (laurent_const kf (a i))
                         (int_series_c kf (pg' i))) =
                ring_0 (laurent_field kf)
                ==> !i. i < d ==> a i = ring_0 kf)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`kf:C ring`; `modular_form wt (congruence_subgroup_1 M)`; `d:num`;
    `gf:num->complex->complex`; `pg:num->(1->num)->int`]
   INTEGRAL_QEXP_FAMILY_PIVOTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MESON_TAC[QEXP1_MODULAR_FORM_TPOW; CONGRUENCE_SUBGROUP_1_TRANSLATION];
      SIMP_TAC[MODULAR_FORM_CMUL];
      SIMP_TAC[MODULAR_FORM_SUB]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `hf:num->complex->complex`
   (X_CHOOSE_THEN `ph:num->(1->num)->int` (X_CHOOSE_THEN `nn:num->num`
     STRIP_ASSUME_TAC))) THEN
  MAP_EVERY EXISTS_TAC
   [`hf:num->complex->complex`; `ph:num->(1->num)->int`] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC INT_SERIES_C_INDEPENDENT_OF_PIVOTS THEN
  EXISTS_TAC `nn:num->num` THEN ASM_REWRITE_TAC[]);;

the_interface := mg_ig_intbasis_saved_interface;;
type_invention_error := mg_ig_intbasis_saved_tie;;
