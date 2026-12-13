(* ========================================================================= *)
(* Bases of modular forms on Gamma_1(M) with integral q-expansions, and the  *)
(* passage from a lower bound for the dimension over the complex numbers to  *)
(* one for independent integral q-expansions over a field.                   *)
(*                                                                           *)
(* The space of modular forms of weight wt on Gamma_1(M) has a basis with    *)
(* rational q-coefficients (FLT/mf_galoisbasis.ml); integer multiples        *)
(* of its members have integral q-expansions (FLT/mf_ratslash.ml). So        *)
(* there is an independent family of forms with integral q-expansions that   *)
(* is at least as large as every independent family of forms                 *)
(* (MODULAR_FORM_GAMMA1_INTEGRAL_BASIS_FAMILY). With the theorem of          *)
(* FLT/mg_ig_intbasis.ml a lower bound bd <= 12 d for the size d of an       *)
(* independent family of forms gives a family of the same size whose         *)
(* integral q-expansions are independent in kf((q)), for every field kf      *)
(* (GAMMA1_DIM_BOUND_INT_SERIES_OF_COMPLEX). FLT/mg_ig_dimform.ml            *)
(* applies this to the bound of the dimension formula: with the lower bound  *)
(*                                                                           *)
(*   (wt - 1) [SL_2(Z) : +-Gamma_1(M)] + 6 #cusps <= 12 d                    *)
(*                                                                           *)
(* for independent forms over C (weights wt >= 3, levels M >= 5) the same    *)
(* bound for forms with integral q-expansions that are independent in        *)
(* characteristic p.                                                         *)
(* ========================================================================= *)

let mg_ig_dimint_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_ig_intbasis.ml";;
type_invention_error := false;;
needs "Library/agm.ml";;
needs "Library/agm.ml";;
needs "Library/agm.ml";;
needs "FLT/mf_fricke.ml";;
needs "FLT/mf_frickeint.ml";;
needs "FLT/mf_heckeintegral.ml";;
needs "FLT/mf_qcoeffwidth.ml";;
needs "FLT/mf_sigmatransport.ml";;
needs "FLT/mf_cyclorational.ml";;
needs "FLT/modcurve_levelfraction.ml";;
needs "FLT/mf_frickeorbit.ml";;
needs "FLT/uhp_monicrel.ml";;
needs "FLT/mf_levelfracstable.ml";;
needs "FLT/algclosedautomorphism.ml";;
needs "Library/agm.ml";;
needs "FLT/mf_twistflat.ml";;
needs "FLT/mf_g0ptrace.ml";;
needs "FLT/level_n_conjugate.ml";;
type_invention_error := false;;
needs "FLT/mf_ratslash.ml";;

let mg_ig_dimint_saved_interface = !the_interface;;
prioritize_int();; prioritize_real();; prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* An enumeration of a finite independent set of functions is an             *)
(* independent family.                                                       *)
(* ------------------------------------------------------------------------- *)

let FINDEP_INDEXED_FAMILY_INDEPENDENT = prove
 (`!bs n (e:num->complex->complex).
     findep bs /\ (!m. m < n ==> e m IN bs) /\
     (!x. x IN bs ==> ?!m. m < n /\ e m = x)
     ==> !a.
         (!z. z IN upper_halfplane
          ==> vsum {i | i < n} (\i. a i * e i z) = Cx(&0))
             ==> !i. i < n ==> a i = Cx(&0)`,
  REWRITE_TAC[findep; EXISTS_UNIQUE_THM] THEN REPEAT GEN_TAC THEN
  STRIP_TAC THEN X_GEN_TAC `a:num->complex` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!i i'. i < n /\ i' < n /\ (e:num->complex->complex) i = e i' ==> i = i'`
  ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i < n ==> (@m. m < n /\ (e:num->complex->complex) m = e i) = i`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC SELECT_UNIQUE THEN
    REWRITE_TAC[] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `bs = IMAGE (e:num->complex->complex) {i | i < n}`
  SUBST_ALL_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
   `\b:complex->complex. (a:num->complex) (@m. m < n /\ e m = b)`) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`e:num->complex->complex`;
      `\b:complex->complex.
          (a:num->complex) (@m. m < n /\ e m = b) * b (z:complex)`;
      `{i:num | i < n}`] VSUM_IMAGE) THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[o_DEF] THEN
    MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC
     `vsum {i | i < n}
           (\i. (a:num->complex) i * (e:num->complex->complex) i z)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
      ASM_SIMP_TAC[];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  DISCH_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `(e:num->complex->complex) i`) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN EXISTS_TAC `i:num` THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* An independent family of forms on Gamma_1(M) with integral                *)
(* q-expansions that is at least as large as every independent family        *)
(* of forms of the same weight and level.                                    *)
(* ------------------------------------------------------------------------- *)

let MODULAR_FORM_GAMMA1_INTEGRAL_BASIS_FAMILY = prove
 (`!M wt.
     ~(M = 0)
     ==> ?n (gf:num->complex->complex) (pg:num->(1->num)->int).
           (!i. i < n
                ==> modular_form wt (congruence_subgroup_1 M) (gf i) /\
                    is_integral_qexp (gf i) (pg i)) /\
           (!a. (!z. z IN upper_halfplane
                     ==> vsum {i | i < n} (\i. a i * gf i z) = Cx(&0))
                ==> !i. i < n ==> a i = Cx(&0)) /\
           (!d (f:num->complex->complex).
                (!i. i < d ==> modular_form wt (congruence_subgroup_1 M) (f i))
                    /\
                (!a. (!z. z IN upper_halfplane
                          ==> vsum {i | i < d} (\i. a i * f i z) = Cx(&0))
                     ==> !i. i < d ==> a i = Cx(&0))
                ==> d <= n)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`M:num`; `wt:num`] MF_GAMMA1_BASIS_QCOEFF_RATIONAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `bs:(complex->complex)->bool`
   (CONJUNCTS_THEN2
     (fun th -> ASSUME_TAC th THEN
                STRIP_ASSUME_TAC(REWRITE_RULE[fbasis; SUBSET; IN_ELIM_THM] th))
     ASSUME_TAC)) THEN
  SUBGOAL_THEN `FINITE (bs:(complex->complex)->bool)` ASSUME_TAC THENL
   [ASM_SMT_TAC[findep]; ALL_TAC] THEN
  SUBGOAL_THEN `fspace {f | modular_form wt (congruence_subgroup_1 M) f}`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FSPACE_MODULAR_FORM THEN REWRITE_TAC[GAMMA1_SUBSET_SL2Z];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `fdimle (CARD(bs:(complex->complex)->bool))
           {f | modular_form wt (congruence_subgroup_1 M) f}`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FBASIS_FDIMLE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `n = CARD(bs:(complex->complex)->bool)` THEN
  MP_TAC(ISPECL [`bs:(complex->complex)->bool`; `n:num`] HAS_SIZE_INDEX) THEN
  ASM_REWRITE_TAC[HAS_SIZE] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:num->complex->complex` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!i. i < n
       ==> modular_form wt (congruence_subgroup_1 M)
           ((e:num->complex->complex) i)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `?(dn:num->int) (p:num->(1->num)->int).
        !i. i < n
            ==> ~(dn i = &0) /\
                is_integral_qexp
                 (\z. Cx(real_of_int(dn i)) * (e:num->complex->complex) i z)
                 (p i)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; GSYM RIGHT_IMP_EXISTS_THM] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`M:num`; `wt:num`; `(e:num->complex->complex) i`]
      GAMMA1_INTEGRAL_QEXP_CMUL_OF_RATIONAL_QCOEFF) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`n:num`;
    `\i z. Cx(real_of_int((dn:num->int) i)) *
           (e:num->complex->complex) i z`;
    `p:num->(1->num)->int`] THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL
     [`wt:num`; `congruence_subgroup_1 M`; `Cx(real_of_int((dn:num->int) i))`;
      `(e:num->complex->complex) i`] MODULAR_FORM_CMUL) THEN
    ASM_SIMP_TAC[];
    X_GEN_TAC `a:num->complex` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`bs:(complex->complex)->bool`; `n:num`; `e:num->complex->complex`]
     FINDEP_INDEXED_FAMILY_INDEPENDENT) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC
     `\i. (a:num->complex) i * Cx(real_of_int((dn:num->int) i))`) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [REWRITE_TAC[GSYM COMPLEX_MUL_ASSOC] THEN FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `i:num` THEN
      ASM_CASES_TAC `i:num < n` THEN ASM_REWRITE_TAC[COMPLEX_ENTIRE] THEN
      SUBGOAL_THEN `~(Cx(real_of_int((dn:num->int) i)) = Cx(&0))`
       (fun th -> REWRITE_TAC[th]) THEN
      REWRITE_TAC[CX_INJ; GSYM int_of_num_th; GSYM int_eq] THEN
      ASM_SIMP_TAC[]];
    MAP_EVERY X_GEN_TAC [`d:num`; `f:num->complex->complex`] THEN
    STRIP_TAC THEN REWRITE_TAC[GSYM NOT_LT] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`n:num`; `{f | modular_form wt (congruence_subgroup_1 M) f}`;
      `f:num->complex->complex`; `{i:num | i < d}`] FDIMLE_LIN_DEP) THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG_LT; CARD_NUMSEG_LT; IN_ELIM_THM] THEN
    REWRITE_TAC[NOT_EXISTS_THM] THEN X_GEN_TAC `c:num->complex` THEN
    REWRITE_TAC[TAUT `~(p /\ q) <=> q ==> ~p`] THEN DISCH_TAC THEN
    UNDISCH_TAC
     `!a. (!z. z IN upper_halfplane
               ==> vsum {i | i < d}
                     (\i. a i * (f:num->complex->complex) i z) = Cx(&0))
          ==> (!i. i < d ==> a i = Cx(&0))` THEN
    DISCH_THEN(MP_TAC o SPEC `c:num->complex`) THEN ASM_REWRITE_TAC[] THEN
    MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* From a bound for independent forms to the same bound for forms with       *)
(* integral q-expansions: independent over C, and with q-expansions that     *)
(* are independent over a field kf.                                          *)
(* ------------------------------------------------------------------------- *)

let GAMMA1_DIM_BOUND_INTEGRAL_OF_COMPLEX = prove
 (`!M wt bd.
     ~(M = 0) /\
     (?d (f:num->complex->complex).
          (!i. i < d ==> modular_form wt (congruence_subgroup_1 M) (f i)) /\
          (!a. (!z. z IN upper_halfplane
                    ==> vsum {i | i < d} (\i. a i * f i z) = Cx(&0))
               ==> !i. i < d ==> a i = Cx(&0)) /\
          bd <= 12 * d)
     ==> ?d (gf:num->complex->complex) (pg:num->(1->num)->int).
           (!i. i < d
                ==> modular_form wt (congruence_subgroup_1 M) (gf i) /\
                    is_integral_qexp (gf i) (pg i)) /\
           (!a. (!z. z IN upper_halfplane
                     ==> vsum {i | i < d} (\i. a i * gf i z) = Cx(&0))
                ==> !i. i < d ==> a i = Cx(&0)) /\
           bd <= 12 * d`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `d0:num`
   (X_CHOOSE_THEN `f:num->complex->complex` STRIP_ASSUME_TAC))) THEN
  MP_TAC(SPECL [`M:num`; `wt:num`]
    MODULAR_FORM_GAMMA1_INTEGRAL_BASIS_FAMILY) THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (MP_TAC o SPECL [`d0:num`; `f:num->complex->complex`]))) THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `bd <= 12 * d0` THEN ARITH_TAC);;

let GAMMA1_DIM_BOUND_INT_SERIES_OF_COMPLEX = prove
 (`!(kf:C ring) M wt bd.
     field kf /\ ~(M = 0) /\
     (?d (f:num->complex->complex).
          (!i. i < d ==> modular_form wt (congruence_subgroup_1 M) (f i)) /\
          (!a. (!z. z IN upper_halfplane
                    ==> vsum {i | i < d} (\i. a i * f i z) = Cx(&0))
               ==> !i. i < d ==> a i = Cx(&0)) /\
          bd <= 12 * d)
     ==> ?d (gf:num->complex->complex) (pg:num->(1->num)->int).
           (!i. i < d
                ==> modular_form wt (congruence_subgroup_1 M) (gf i) /\
                    is_integral_qexp (gf i) (pg i)) /\
           (!a. (!i. i < d ==> a i IN ring_carrier kf) /\
                ring_sum (laurent_field kf) {i | i < d}
                  (\i. ring_mul (laurent_field kf)
                         (laurent_const kf (a i))
                         (int_series_c kf (pg i))) =
                ring_0 (laurent_field kf)
                ==> !i. i < d ==> a i = ring_0 kf) /\
           bd <= 12 * d`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(MP_TAC o MATCH_MP GAMMA1_DIM_BOUND_INTEGRAL_OF_COMPLEX) THEN
  DISCH_THEN(X_CHOOSE_THEN `d:num` (X_CHOOSE_THEN `gf:num->complex->complex`
   (X_CHOOSE_THEN `pg:num->(1->num)->int` STRIP_ASSUME_TAC))) THEN
  MP_TAC(ISPECL
   [`kf:C ring`; `M:num`; `wt:num`; `d:num`; `gf:num->complex->complex`;
    `pg:num->(1->num)->int`]
   EXISTS_LINEAR_INDEPENDENT_INT_SERIES_OF_LINEAR_INDEPENDENT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `gf':num->complex->complex`
   (X_CHOOSE_THEN `pg':num->(1->num)->int` STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC
   [`d:num`; `gf':num->complex->complex`; `pg':num->(1->num)->int`] THEN
  ASM_REWRITE_TAC[]);;

the_interface := mg_ig_dimint_saved_interface;;
type_invention_error := mg_ig_dimint_saved_tie;;
