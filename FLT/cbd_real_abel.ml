(* ========================================================================= *)
(* Matching at the place C over R for GL2: the Abel calculus on GL2(R)       *)
(* (Langlands-Tunnell).                                                      *)
(*                                                                           *)
(* A smooth compactly supported function f on GL2(R) of SO(2)-bi-weight m    *)
(* (m = 0, 1) that vanishes on det <= 0 is determined by its split           *)
(* transform on the positive quadrant, and every smooth symmetric function   *)
(* with compact support in the open positive quadrant is such a split        *)
(* transform. With this the maps b0 and b1 of FLT/cbd_real_defs.ml           *)
(* (cbd_real_bc m ph: the function of bi-weight m on det > 0 whose split     *)
(* transform is half the twisted split transform of ph) are well defined,    *)
(* linear, and intertwine the Casimir operators:                             *)
(*   CR_SPLIT_TRANSFORM_INJECTIVE  (U): split_transform f = 0 on the         *)
(*       positive quadrant implies f = 0;                                    *)
(*   CR_RESTRICT_DET_POS    cutting a function down to det > 0 keeps the     *)
(*       class;                                                              *)
(*   CR_CONSTANT_TERMS      (H6): the split transforms of a pair f0 + f1 of  *)
(*       weights 0 and 1 whose sum has the split transform of ph are forced  *)
(*       on all four quadrants;                                              *)
(*   CR_BC_CLASS, CR_BC_UNIQUE, CR_BC_LINEAR, CR_BC_SPLIT_SUM, CR_BC_FORCED  *)
(*       the characterization of cbd_real_bc m ph;                           *)
(*   CR_BC_CASIMIR          (C): cbd_real_bc m (local_casimir_hol ph) =      *)
(*       local_casimir_real (cbd_real_bc m ph).                              *)
(* No new definitions.                                                       *)
(*                                                                           *)
(* Proofs. (U): by SPLIT_TRANSFORM_SO2_CONJ_INVARIANT (archcasimir.ml) the   *)
(* split transform at (a1,a2) is the integral over u of f at the matrix      *)
(* [[a1,u],[0,a2]]; by PAIR_WEIGHT_DIAGONAL_FORMULA (archpairing.ml) that    *)
(* value is a unit to the power m times the profile of f at D = a1 a2 and    *)
(* t = (a1 - a2)^2 + u^2 (CR_ABEL_WEIGHT_PROFILE, CR_ABEL_SPLIT_PROFILE).    *)
(* So the split transform is an Abel transform INT g(c + u^2) du of the      *)
(* profile (divided by sqrt(D + t / 4) for m = 1), and the Abel transform    *)
(* is injective on continuous functions with bounded support                 *)
(* (CR_ABEL_INJECTIVE: the transform applied twice is pi times the integral  *)
(* over the half line, by polar coordinates, then the fundamental theorem    *)
(* of calculus). (H6): parity under g -> -g (CR_ABEL_SPLIT_NEG) and the      *)
(* vanishing of the twisted transform off the positive quadrant. Existence   *)
(* of cbd_real_bc m ph: the right inverses iop_0, iop_1 of the split         *)
(* transform (archrealise.ml) applied to the even and the odd extension of   *)
(* the given function times a bump in the parameter (CR_ABEL_SPLIT_RANGE),   *)
(* cut down to det > 0; the input is regular by CR_TWISTED_SPLIT_REGULAR.    *)
(* (C): the split half of the Casimir matching of archcasimirmatch.ml        *)
(* (RT2_K5_V_SPLIT_HALF) for the pair b0 ph, b1 ph, and CR_BC_FORCED.        *)
(*                                                                           *)
(* The first section has the general lemmas on the Abel transform; its first *)
(* lemmas and the first five of the last section are local lemmas of         *)
(* archabel.ml and archcasimirmatch.ml, restated here with their proofs      *)
(* because they are not bound at top level there. From cbd_real_twisted.ml:  *)
(* CR_TWISTED_SPLIT_REGULAR, CR_TWISTED_SPLIT_LINEAR.                        *)
(* Loading: cbd_real_defs.ml loads the common block of the family (about     *)
(* 50 minutes).                                                              *)
(* ========================================================================= *)
(* Pruned for this repository: 50 of the 52 theorems of this file are kept.  *)

let cbd_real_abel_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/cbd_real_defs.ml";;
type_invention_error := false;;
needs "FLT/cbd_real_twisted.ml";;
type_invention_error := cbd_real_abel_saved_tie;;

let cbd_real_abel_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* The Abel transform on the half line                                       *)
(* ------------------------------------------------------------------------- *)

(* A continuous function that vanishes on the right is absolutely            *)
(* integrable on a half line (local lemma AB_HALFLINE_AI of archabel.ml,     *)
(* restated with its proof, as the next four).                               *)

let CR_ABEL_HALFLINE_AI = prove
 (`!G:real^1->real^N c R.
      G continuous_on (:real^1) /\ (!x. R <= drop x ==> G x = vec 0)
      ==> G absolutely_integrable_on {x | c <= drop x}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\x. if x IN interval[lift c,lift(max c R)]
                     then (G:real^1->real^N) x
                     else vec 0) absolutely_integrable_on (:real^1)`
  ASSUME_TAC THENL
   [REWRITE_TAC[ABSOLUTELY_INTEGRABLE_RESTRICT_UNIV] THEN
    MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_CONTINUOUS THEN
    ASM_MESON_TAC[CONTINUOUS_ON_SUBSET; SUBSET_UNIV];
    ALL_TAC] THEN
  MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_EQ THEN
  EXISTS_TAC `\x. if x IN interval[lift c,lift(max c R)] then
    (G:real^1->real^N) x
                  else vec 0` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM; IN_INTERVAL_1; LIFT_DROP] THEN
    X_GEN_TAC `x:real^1` THEN DISCH_TAC THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_ON_LEBESGUE_MEASURABLE_SUBSET THEN
    EXISTS_TAC `(:real^1)` THEN ASM_REWRITE_TAC[SUBSET_UNIV] THEN
    MATCH_MP_TAC LEBESGUE_MEASURABLE_CLOSED THEN
    REWRITE_TAC[drop; GSYM real_ge; CLOSED_HALFSPACE_COMPONENT_GE]]);;

(* Radial functions on the plane: continuity and integrability, and the      *)
(* integral in polar coordinates (AB_RADIAL_AI, AB_POLAR_STRIP, AB_RADIAL    *)
(* of archabel.ml).                                                          *)

let CR_ABEL_RADIAL_AI = prove
 (`!q:real^1->real^N R.
      q continuous_on (:real^1) /\ (!t. R <= drop t ==> q t = vec 0)
      ==> (\z:complex. q(lift(norm z pow 2))) continuous_on (:complex) /\
          (\z:complex. q(lift(norm z pow 2))) absolutely_integrable_on
          (:complex)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(\z:complex. (q:real^1->real^N)(lift(norm z pow 2)))
                continuous_on (:complex)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`\z:complex. lift(norm z pow 2)`; `q:real^1->real^N`;
                   `(:complex)`] CONTINUOUS_ON_COMPOSE) THEN
    REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_ON_LIFT_POW THEN
      MATCH_MP_TAC CONTINUOUS_ON_LIFT_NORM_COMPOSE THEN
      REWRITE_TAC[CONTINUOUS_ON_ID];
      ASM_MESON_TAC[CONTINUOUS_ON_SUBSET; SUBSET_UNIV]];
    ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN `(\z. if z IN cball(vec 0:complex,sqrt(abs R))
                     then (q:real^1->real^N)(lift(norm z pow 2))
                     else vec 0) absolutely_integrable_on (:complex)`
  MP_TAC THENL
   [REWRITE_TAC[ABSOLUTELY_INTEGRABLE_RESTRICT_UNIV] THEN
    MP_TAC(ISPEC `cball(vec 0:complex,sqrt(abs R))`
                 BOUNDED_SUBSET_CLOSED_INTERVAL_SYMMETRIC) THEN
    REWRITE_TAC[BOUNDED_CBALL] THEN DISCH_THEN(X_CHOOSE_TAC `a:complex`) THEN
    MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_ON_LEBESGUE_MEASURABLE_SUBSET THEN
    EXISTS_TAC `interval[--a:complex,a]` THEN
    ASM_SIMP_TAC[LEBESGUE_MEASURABLE_CLOSED; CLOSED_CBALL] THEN
    MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_CONTINUOUS THEN
    MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `(:complex)` THEN
    ASM_REWRITE_TAC[SUBSET_UNIV];
    ALL_TAC] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] ABSOLUTELY_INTEGRABLE_EQ) THEN
  X_GEN_TAC `z:complex` THEN DISCH_THEN(K ALL_TAC) THEN
  REWRITE_TAC[IN_CBALL_0] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  REWRITE_TAC[LIFT_DROP] THEN
  MATCH_MP_TAC(REAL_ARITH `abs(R:real) <= x ==> R <= x`) THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `sqrt(abs R) pow 2` THEN
  CONJ_TAC THENL [SIMP_TAC[SQRT_POW_2; REAL_ABS_POS; REAL_LE_REFL]; ALL_TAC]
    THEN
  MATCH_MP_TAC REAL_POW_LE2 THEN SIMP_TAC[SQRT_POS_LE; REAL_ABS_POS] THEN
  ASM_REAL_ARITH_TAC);;

let CR_ABEL_POLAR_STRIP = prove
 (`!g:real^1->real^N.
      (\z. if z IN {z | &0 <= Re z /\ &0 <= Im z /\ Im z <= &2 * pi}
           then Re z % g(lift(Re z)) else vec 0)
      absolutely_integrable_on (:complex)
      ==> integral {z | &0 <= Re z /\ &0 <= Im z /\ Im z <= &2 * pi}
                   (\z. Re z % g(lift(Re z))) =
          (&2 * pi) % integral {x | &0 <= drop x} (\x. drop x % g x)`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP COMPLEX_FUBINI) THEN
  REWRITE_TAC[INTEGRAL_RESTRICT_UNIV; IN_ELIM_THM; RE; IM; LIFT_DROP] THEN
  DISCH_THEN(SUBST1_TAC o SYM o last o CONJUNCTS) THEN
  SUBGOAL_THEN
   `!y:real^1. integral (:real^1)
       (\x. if &0 <= drop x /\ &0 <= drop y /\ drop y <= &2 * pi
            then drop x % (g:real^1->real^N) x else vec 0) =
       (if &0 <= drop y /\ drop y <= &2 * pi
        then integral {x | &0 <= drop x} (\x. drop x % g x) else vec 0)`
  (fun th -> REWRITE_TAC[th]) THENL
   [X_GEN_TAC `y:real^1` THEN
    ASM_CASES_TAC `&0 <= drop(y:real^1) /\ drop y <= &2 * pi` THEN
    ASM_REWRITE_TAC[INTEGRAL_0] THEN
    ONCE_REWRITE_TAC[GSYM INTEGRAL_RESTRICT_UNIV] THEN
    REWRITE_TAC[IN_UNIV; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\y:real^1. if &0 <= drop y /\ drop y <= &2 * pi
                then integral {x | &0 <= drop x} (\x. drop x %
                  (g:real^1->real^N) x)
                else vec 0) =
    (\y. if y IN interval[vec 0,lift(&2 * pi)]
         then (\y. integral {x | &0 <= drop x} (\x. drop x % g x)) y
         else vec 0)` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; IN_INTERVAL_1; DROP_VEC; LIFT_DROP]; ALL_TAC] THEN
  REWRITE_TAC[INTEGRAL_RESTRICT_UNIV; INTEGRAL_CONST] THEN
  SIMP_TAC[CONTENT_1; LIFT_DROP; DROP_VEC; PI_POS; REAL_LT_IMP_LE;
           REAL_ARITH `&0 < pi ==> &0 <= &2 * pi`; REAL_SUB_RZERO]);;

let CR_ABEL_RADIAL = prove
 (`!q:real^1->real^N R.
      q continuous_on (:real^1) /\ (!t. R <= drop t ==> q t = vec 0)
      ==> integral (:complex) (\z. q(lift(norm z pow 2))) =
          pi % integral {t | &0 <= drop t} q`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`q:real^1->real^N`; `R:real`] CR_ABEL_RADIAL_AI) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`\z:complex. (q:real^1->real^N)(lift(norm z pow 2))`;
                 `integral (:complex) (\z:complex. (q:real^1->real^N)
                    (lift(norm z pow 2)))`]
                HAS_ABSOLUTE_INTEGRAL_CHANGE_OF_VARIABLES_POLAR) THEN
  ASM_REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX; NORM_CEXP_II;
                  REAL_MUL_RID; REAL_POW2_ABS] THEN
  STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPEC `\x:real^1. (q:real^1->real^N)(lift(drop x pow 2))`
               CR_ABEL_POLAR_STRIP) THEN
  REWRITE_TAC[LIFT_DROP] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[ABSOLUTELY_INTEGRABLE_RESTRICT_UNIV];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`q:real^1->real^N`; `&0:real`; `R:real`]
    CR_ABEL_HALFLINE_AI) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`q:real^1->real^N`; `&0:real`;
                 `integral {t | &0 <= drop t} (q:real^1->real^N)`]
                ARL_SQ_CHANGE) THEN
  ASM_REWRITE_TAC[REAL_ADD_LID] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  SUBGOAL_THEN `(\u:real^1. drop u % (q:real^1->real^N)(lift(drop u pow 2)))
                integrable_on {u | &0 <= drop u}` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `(\u:real^1. drop u % (q:real^1->real^N)(lift(drop u pow 2))) =
      (\u. (&1 / &2) % (\u. (&2 * drop u) % q(lift(drop u pow 2))) u)`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; VECTOR_MUL_ASSOC] THEN GEN_TAC THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN REAL_ARITH_TAC;
      MATCH_MP_TAC INTEGRABLE_CMUL THEN
      ASM_SIMP_TAC[ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE]];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM VECTOR_MUL_ASSOC] THEN ASM_SIMP_TAC[INTEGRAL_CMUL] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[VECTOR_MUL_ASSOC] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REAL_ARITH_TAC);;

(* The Abel transform in its regular form is (A g)(c) = INT g(c + u^2) du.   *)
(* Applied twice it is pi times the integral over the half line (AB_KEY of   *)
(* archabel.ml): (A (A g))(c) = pi * INT_{t >= 0} g(c + t) dt.               *)

let CR_ABEL_KEY = prove
 (`!g:real^1->real^N c R.
      g continuous_on (:real^1) /\ (!t. R <= drop t ==> g t = vec 0)
      ==> integral (:real^1)
            (\v. integral (:real^1)
                   (\u. g(lift(c + drop u pow 2 + drop v pow 2)))) =
          pi % integral {t | &0 <= drop t} (\t. g(lift(c + drop t)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\t:real^1. (g:real^1->real^N)(lift(c + drop t))) continuous_on (:real^1)
     /\
    (!t. R - c <= drop t
         ==> (\t:real^1. (g:real^1->real^N)(lift(c + drop t))) t = vec 0)`
  ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`\t:real^1. lift c + t`; `g:real^1->real^N`;
                     `(:real^1)`] CONTINUOUS_ON_COMPOSE) THEN
      REWRITE_TAC[o_DEF; LIFT_ADD; LIFT_DROP] THEN
      DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
       [SIMP_TAC[CONTINUOUS_ON_ADD; CONTINUOUS_ON_CONST; CONTINUOUS_ON_ID];
        ASM_MESON_TAC[CONTINUOUS_ON_SUBSET; SUBSET_UNIV]];
      REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      REWRITE_TAC[LIFT_DROP] THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP CR_ABEL_RADIAL) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP CR_ABEL_RADIAL_AI) THEN
  REWRITE_TAC[LIFT_DROP] THEN STRIP_TAC THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP COMPLEX_FUBINI) THEN
  REWRITE_TAC[COMPLEX_SQNORM; RE; IM] THEN
  DISCH_THEN(SUBST1_TAC o SYM o last o CONJUNCTS) THEN REWRITE_TAC[]);;

(* Injectivity of the Abel transform (new): if A g vanishes on c >= 0 then   *)
(* the integrals of g over the half lines t >= c vanish, hence g vanishes    *)
(* on t >= 0 (fundamental theorem of calculus); for g continuous on the      *)
(* line and for g continuous on the half line.                               *)

let CR_ABEL_TAIL_ZERO = prove
 (`!(g:real^1->real^N) (R:real).
      g continuous_on (:real^1) /\ (!t. R <= drop t ==> g t = vec 0) /\
      (!c. &0 <= c
           ==> integral (:real^1) (\u. g(lift(c + drop u pow 2))) = vec 0)
      ==> !c. &0 <= c ==> integral {t:real^1 | c <= drop t} g = vec 0`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "hyp"))) THEN
  X_GEN_TAC `c:real` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`g:real^1->real^N`; `c:real`; `R:real`] CR_ABEL_KEY) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!v:real^1. integral (:real^1)
        (\u:real^1. (g:real^1->real^N)
                      (lift(c + drop u pow 2 + drop v pow 2))) = vec 0`
   (fun th -> REWRITE_TAC[th])
  THENL
   [X_GEN_TAC `v:real^1` THEN
    REWRITE_TAC[REAL_ARITH `(c:real) + u + v = (c + v) + u`] THEN
    USE_THEN "hyp" MATCH_MP_TAC THEN MATCH_MP_TAC REAL_LE_ADD THEN
    ASM_REWRITE_TAC[REAL_LE_POW_2];
    ALL_TAC] THEN
  REWRITE_TAC[INTEGRAL_0] THEN
  DISCH_THEN(MP_TAC o SYM) THEN REWRITE_TAC[VECTOR_MUL_EQ_0; PI_NZ] THEN
  REWRITE_TAC[LIFT_ADD; LIFT_DROP] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `{t:real^1 | c <= drop t} = IMAGE (\x. lift c + x) {t | &0 <= drop t}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `t:real^1` THEN EQ_TAC THENL
     [DISCH_TAC THEN EXISTS_TAC `t - lift c` THEN
      REWRITE_TAC[DROP_SUB; LIFT_DROP] THEN
      CONJ_TAC THENL [VECTOR_ARITH_TAC; ASM_REAL_ARITH_TAC];
      STRIP_TAC THEN ASM_REWRITE_TAC[DROP_ADD; LIFT_DROP] THEN
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[GSYM INTEGRAL_TRANSLATION]);;

let CR_ABEL_INJECTIVE_UNIV = prove
 (`!(g:real^1->real^N) (R:real).
      g continuous_on (:real^1) /\ (!t. R <= drop t ==> g t = vec 0) /\
      (!c. &0 <= c
           ==> integral (:real^1) (\u. g(lift(c + drop u pow 2))) = vec 0)
      ==> !t. &0 <= drop t ==> g t = vec 0`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(LABEL_TAC "tail" o MATCH_MP CR_ABEL_TAIL_ZERO) THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
    (LABEL_TAC "van") (K ALL_TAC))) THEN
  X_GEN_TAC `x:real^1` THEN DISCH_TAC THEN
  ABBREV_TAC `b:real^1 = lift(max R (drop x) + &1)` THEN
  SUBGOAL_THEN `R <= drop(b:real^1) /\ drop x < drop b /\ &0 < drop b`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "b" THEN REWRITE_TAC[LIFT_DROP] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c. &0 <= c /\ c <= drop b
        ==> integral (interval[lift c,b]) (g:real^1->real^N) = vec 0`
  (LABEL_TAC "int") THENL
   [X_GEN_TAC `c:real` THEN STRIP_TAC THEN
    USE_THEN "tail" (MP_TAC o SPEC `c:real`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    ONCE_REWRITE_TAC[GSYM INTEGRAL_RESTRICT_UNIV] THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM; IN_ELIM_THM; IN_INTERVAL_1; LIFT_DROP] THEN
    X_GEN_TAC `t:real^1` THEN
    ASM_CASES_TAC `drop(t:real^1) <= drop b` THEN ASM_REWRITE_TAC[] THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
    USE_THEN "van" MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(g:real^1->real^N) continuous_on interval[vec 0,b]`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `(:real^1)` THEN
    ASM_REWRITE_TAC[SUBSET_UNIV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u:real^1. &0 <= drop u /\ drop u <= drop b
               ==> integral (interval[vec 0,u]) (g:real^1->real^N) = vec 0`
  (LABEL_TAC "prim") THENL
   [X_GEN_TAC `u:real^1` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`g:real^1->real^N`; `vec 0:real^1`; `b:real^1`;
                   `u:real^1`] INTEGRAL_COMBINE) THEN
    ASM_SIMP_TAC[DROP_VEC; INTEGRABLE_CONTINUOUS] THEN
    USE_THEN "int" (MP_TAC o SPEC `drop(u:real^1)`) THEN
    USE_THEN "int" (MP_TAC o SPEC `&0`) THEN
    REWRITE_TAC[LIFT_DROP; LIFT_NUM; REAL_LE_REFL] THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[VECTOR_ADD_RID];
    ALL_TAC] THEN
  MATCH_MP_TAC VECTOR_DERIVATIVE_UNIQUE_WITHIN_CLOSED_INTERVAL THEN
  MAP_EVERY EXISTS_TAC
   [`\u:real^1. (vec 0:real^N)`; `vec 0:real^1`; `b:real^1`; `x:real^1`] THEN
  ASM_REWRITE_TAC[DROP_VEC; IN_INTERVAL_1; HAS_VECTOR_DERIVATIVE_CONST] THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
  MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_TRANSFORM_WITHIN THEN
  MAP_EVERY EXISTS_TAC
   [`\u:real^1. integral (interval[vec 0,u]) (g:real^1->real^N)`; `&1`] THEN
  ASM_SIMP_TAC[REAL_LT_01; IN_INTERVAL_1; DROP_VEC; REAL_LT_IMP_LE] THEN
  MP_TAC(ISPECL [`g:real^1->real^N`; `vec 0:real^1`; `b:real^1`]
    INTEGRAL_HAS_VECTOR_DERIVATIVE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[IN_INTERVAL_1; DROP_VEC; REAL_LT_IMP_LE]);;

let CR_ABEL_INJECTIVE = prove
 (`!(g:real^1->real^N) (R:real).
      g continuous_on {t:real^1 | &0 <= drop t} /\
      (!t. R <= drop t ==> g t = vec 0) /\
      (!c. &0 <= c
           ==> integral (:real^1) (\u. g(lift(c + drop u pow 2))) = vec 0)
      ==> !t. &0 <= drop t ==> g t = vec 0`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cont") (CONJUNCTS_THEN2
    (LABEL_TAC "van") (LABEL_TAC "hyp"))) THEN
  MP_TAC(ISPECL [`\t:real^1. (g:real^1->real^N)(lift(norm t))`; `abs R`]
    CR_ABEL_INJECTIVE_UNIV) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`\t:real^1. lift(norm t)`; `g:real^1->real^N`;
                     `(:real^1)`] CONTINUOUS_ON_COMPOSE) THEN
      REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
       [MATCH_MP_TAC CONTINUOUS_ON_LIFT_NORM_COMPOSE THEN
        REWRITE_TAC[CONTINUOUS_ON_ID];
        MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
        EXISTS_TAC `{t:real^1 | &0 <= drop t}` THEN
        ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_UNIV; IN_ELIM_THM;
                        LIFT_DROP; NORM_POS_LE]];
      X_GEN_TAC `t:real^1` THEN REWRITE_TAC[NORM_1] THEN DISCH_TAC THEN
      USE_THEN "van" MATCH_MP_TAC THEN REWRITE_TAC[LIFT_DROP] THEN
      ASM_REAL_ARITH_TAC;
      X_GEN_TAC `c:real` THEN DISCH_TAC THEN
      REWRITE_TAC[NORM_1; LIFT_DROP] THEN
      SUBGOAL_THEN `!u:real^1. abs(c + drop u pow 2) = c + drop u pow 2`
       (fun th -> REWRITE_TAC[th]) THENL
       [GEN_TAC THEN MATCH_MP_TAC(REAL_ARITH `&0 <= x ==> abs x = x`) THEN
        MATCH_MP_TAC REAL_LE_ADD THEN ASM_REWRITE_TAC[REAL_LE_POW_2];
        USE_THEN "hyp" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]];
    DISCH_THEN(fun th -> X_GEN_TAC `t:real^1` THEN DISCH_TAC THEN
                         MP_TAC(SPEC `t:real^1` th)) THEN
    ASM_SIMP_TAC[NORM_1; REAL_ARITH `&0 <= x ==> abs x = x`; LIFT_DROP]]);;

(* ------------------------------------------------------------------------- *)
(* The profile of a function of bi-weight m and the split transform          *)
(* ------------------------------------------------------------------------- *)

(* Continuity in the four entries and integrability of the slices            *)
(* u -> f [[a1,u],[0,a2]] of a smooth compactly supported function.          *)

let CR_ABEL_GL2R_CONTINUOUS = prove
 (`!(f:real^2^2->complex).
     smooth_compact_gl2r f
     ==> (\z:real^4. f(ring_mat2 (z$1) (z$2) (z$3) (z$4)))
         continuous_on (:real^4)`,
  GEN_TAC THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o MATCH_MP SMOOTH_COMPACT_GL2R_UNIV) THEN
  REWRITE_TAC[PAIR_SMOOTH_ON_IMP_CONTINUOUS_ON]);;

let CR_ABEL_SLICE_INTEGRABLE = prove
 (`!(f:real^2^2->complex) (a1:real) (a2:real).
     smooth_compact_gl2r f
     ==> (\u:real^1. f(ring_mat2 a1 (drop u) (&0) a2))
         integrable_on (:real^1)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(REWRITE_RULE[VECTOR_4] (BETA_RULE (ISPECL
   [`\z:real^4. (f:real^2^2->complex) (ring_mat2 (z$1) (z$2) (z$3) (z$4))`;
    `a1:real`; `a2:real`] SLICE_INTEGRABLE_SMOOTH_COMPACT_4))) THEN
  ASM_SIMP_TAC[SMOOTH_COMPACT_GL2R_UNIV]);;

(* PAIR_WEIGHT_DIAGONAL_FORMULA on det > 0 with the norms written out: with  *)
(* D = a d - b c > 0 and s = ((a - d)^2 + (b + c)^2) / 4 the value at        *)
(* [[a,b],[c,d]] is a unit to the power m times the value at the diagonal    *)
(* matrix with the entries sqrt(D + s) + sqrt s and sqrt(D + s) - sqrt s.    *)

let CR_ABEL_WEIGHT_PROFILE = prove
 (`!(m:num) (f:real^2^2->complex) (a:real) (b:real) (c:real) (d:real).
     so2_bi_weight m f /\ &0 < a * d - b * c
     ==> f(ring_mat2 a b c d) =
         (complex((a + d) / &2,(b - c) / &2) /
          Cx(sqrt(a * d - b * c + ((a - d) pow 2 + (b + c) pow 2) / &4)))
         pow m *
         f(ring_mat2
            (sqrt(a * d - b * c + ((a - d) pow 2 + (b + c) pow 2) / &4) +
             sqrt(((a - d) pow 2 + (b + c) pow 2) / &4))
            (&0) (&0)
            (sqrt(a * d - b * c + ((a - d) pow 2 + (b + c) pow 2) / &4) -
             sqrt(((a - d) pow 2 + (b + c) pow 2) / &4)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`m:num`; `f:real^2^2->complex`; `a:real`; `b:real`;
                `c:real`; `d:real`] PAIR_WEIGHT_DIAGONAL_FORMULA) THEN
  SUBGOAL_THEN
   `norm(complex((a + d) / &2,(b - c) / &2)) =
    sqrt(a * d - b * c + ((a - d) pow 2 + (b + c) pow 2) / &4) /\
    norm(complex((a - d) / &2,--((b + c) / &2))) =
    sqrt(((a - d) pow 2 + (b + c) pow 2) / &4)`
   (CONJUNCTS_THEN SUBST1_TAC)
  THENL
   [REWRITE_TAC[complex_norm; RE; IM] THEN CONJ_TAC THEN AP_TERM_TAC THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
  ASM_REWRITE_TAC[COMPLEX_EQ; RE; IM; RE_CX; IM_CX] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  SUBGOAL_THEN
   `((a + d) / &2) pow 2 + ((b - c) / &2) pow 2 =
    a * d - b * c + ((a - d) pow 2 + (b + c) pow 2) / &4`
  MP_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC `a - d:real` REAL_LE_POW_2) THEN
  MP_TAC(SPEC `b + c:real` REAL_LE_POW_2) THEN
  ASM_REAL_ARITH_TAC);;

(* The split transform at (a1,a2), a1, a2 > 0, in the profile: an integral   *)
(* over u of the profile at D = a1 a2, s = ((a1 - a2)^2 + u^2) / 4, divided  *)
(* by sqrt(D + s) and multiplied by (a1 + a2) / 2 for m = 1 (the part of     *)
(* the integrand that is odd in u drops out).                                *)

let CR_ABEL_SPLIT_PROFILE = prove
 (`!(m:num) (f:real^2^2->complex) (a1:real) (a2:real).
     (m = 0 \/ m = 1) /\ smooth_compact_gl2r f /\ so2_bi_weight m f /\
     &0 < a1 /\ &0 < a2
     ==> (\u:real^1.
            Cx(inv(sqrt(a1 * a2 + ((a1 - a2) pow 2 + drop u pow 2) / &4)))
            pow m *
            f(ring_mat2
               (sqrt(a1 * a2 + ((a1 - a2) pow 2 + drop u pow 2) / &4) +
                sqrt(((a1 - a2) pow 2 + drop u pow 2) / &4))
               (&0) (&0)
               (sqrt(a1 * a2 + ((a1 - a2) pow 2 + drop u pow 2) / &4) -
                sqrt(((a1 - a2) pow 2 + drop u pow 2) / &4))))
         integrable_on (:real^1) /\
         split_transform f a1 a2 =
         Cx(((a1 + a2) / &2) pow m) *
         integral (:real^1)
          (\u:real^1.
            Cx(inv(sqrt(a1 * a2 + ((a1 - a2) pow 2 + drop u pow 2) / &4)))
            pow m *
            f(ring_mat2
               (sqrt(a1 * a2 + ((a1 - a2) pow 2 + drop u pow 2) / &4) +
                sqrt(((a1 - a2) pow 2 + drop u pow 2) / &4))
               (&0) (&0)
               (sqrt(a1 * a2 + ((a1 - a2) pow 2 + drop u pow 2) / &4) -
                sqrt(((a1 - a2) pow 2 + drop u pow 2) / &4))))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC) THEN
  ABBREV_TAC
   `psi = \u:real^1.
            Cx(inv(sqrt(a1 * a2 + ((a1 - a2) pow 2 + drop u pow 2) / &4)))
            pow m *
            (f:real^2^2->complex)(ring_mat2
               (sqrt(a1 * a2 + ((a1 - a2) pow 2 + drop u pow 2) / &4) +
                sqrt(((a1 - a2) pow 2 + drop u pow 2) / &4))
               (&0) (&0)
               (sqrt(a1 * a2 + ((a1 - a2) pow 2 + drop u pow 2) / &4) -
                sqrt(((a1 - a2) pow 2 + drop u pow 2) / &4)))` THEN
  SUBGOAL_THEN `&0 < a1 * a2` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN `so2_conj_invariant (f:real^2^2->complex)` ASSUME_TAC THENL
   [MATCH_MP_TAC SO2_BI_WEIGHT_CONJ_INVARIANT THEN EXISTS_TAC `m:num` THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`f:real^2^2->complex`; `a1:real`; `a2:real`]
    SPLIT_TRANSFORM_SO2_CONJ_INVARIANT) THEN
  ASM_SIMP_TAC[REAL_LT_IMP_NZ] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPECL [`f:real^2^2->complex`; `a1:real`; `a2:real`]
    CR_ABEL_SLICE_INTEGRABLE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`\u:real^1. (f:real^2^2->complex)
                     (ring_mat2 a1 (drop u) (&0) a2)`; `(:real^1)`]
    INTEGRAL_REFLECT_GEN) THEN
  MP_TAC(ISPECL [`\u:real^1. (f:real^2^2->complex)
                     (ring_mat2 a1 (drop u) (&0) a2)`; `(:real^1)`]
    INTEGRABLE_REFLECT_GEN) THEN
  ASM_REWRITE_TAC[REFLECT_UNIV; DROP_NEG] THEN
  DISCH_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!u:real^1.
      (f:real^2^2->complex)(ring_mat2 a1 (drop u) (&0) a2) +
      f(ring_mat2 a1 (--drop u) (&0) a2) =
      Cx(&2 * ((a1 + a2) / &2) pow m) * psi u`
  ASSUME_TAC THENL
   [X_GEN_TAC `u:real^1` THEN EXPAND_TAC "psi" THEN REWRITE_TAC[] THEN
    MP_TAC(SPECL [`m:num`; `f:real^2^2->complex`; `a1:real`;
                  `--drop(u:real^1)`; `&0`; `a2:real`]
      CR_ABEL_WEIGHT_PROFILE) THEN
    MP_TAC(SPECL [`m:num`; `f:real^2^2->complex`; `a1:real`;
                  `drop(u:real^1)`; `&0`; `a2:real`]
      CR_ABEL_WEIGHT_PROFILE) THEN
    ASM_REWRITE_TAC[REAL_MUL_RZERO; REAL_SUB_RZERO; REAL_ADD_RID;
                    REAL_ARITH `(--x) pow 2 = x pow 2`] THEN
    DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
    FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC) THEN
    REWRITE_TAC[complex_pow; real_pow; COMPLEX_POW_1; REAL_POW_1;
                COMPLEX_TRAD; complex_div; CX_INV; CX_MUL; CX_NEG; CX_DIV;
                REAL_MUL_RID] THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(Cx(&2 * ((a1 + a2) / &2) pow m) = Cx(&0))` ASSUME_TAC
  THENL
   [REWRITE_TAC[CX_INJ; REAL_ENTIRE; REAL_POW_EQ_0] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\u:real^1. (f:real^2^2->complex)(ring_mat2 a1 (drop u) (&0) a2)`;
    `\u:real^1. (f:real^2^2->complex)(ring_mat2 a1 (--drop u) (&0) a2)`;
    `(:real^1)`] INTEGRAL_ADD) THEN
  MP_TAC(ISPECL
   [`\u:real^1. (f:real^2^2->complex)(ring_mat2 a1 (drop u) (&0) a2)`;
    `\u:real^1. (f:real^2^2->complex)(ring_mat2 a1 (--drop u) (&0) a2)`;
    `(:real^1)`] INTEGRABLE_ADD) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[INTEGRABLE_COMPLEX_LMUL_EQ] THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN ASM_SIMP_TAC[INTEGRAL_COMPLEX_LMUL] THEN
  REWRITE_TAC[CX_MUL] THEN CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* Injectivity of the split transform (U)                                    *)
(* ------------------------------------------------------------------------- *)

(* Continuity and bounded support of the profile t -> f(diag(sqrt(D + t / 4) *)
(* + sqrt(t / 4), sqrt(D + t / 4) - sqrt(t / 4))).                           *)

let CR_ABEL_LIFT_AFFINE_CONTINUOUS = prove
 (`!(s:real^1->bool) (a:real) (b:real).
     (\t:real^1. lift(a + drop t / b)) continuous_on s`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `(\t:real^1. lift(a + drop t / b)) = (\t. lift a + inv b % t)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; GSYM DROP_EQ; DROP_ADD; DROP_CMUL; LIFT_DROP;
                real_div] THEN
    REAL_ARITH_TAC;
    SIMP_TAC[CONTINUOUS_ON_ADD; CONTINUOUS_ON_CONST; CONTINUOUS_ON_CMUL;
             CONTINUOUS_ON_ID]]);;

let CR_ABEL_LIFT_SQRT_CONTINUOUS = prove
 (`(!(s:real^1->bool) (a:real) (b:real).
      (\t:real^1. lift(sqrt(a + drop t / b))) continuous_on s) /\
   (!(s:real^1->bool) (b:real).
      (\t:real^1. lift(sqrt(drop t / b))) continuous_on s)`,
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN
    MP_TAC(ISPECL [`\t:real^1. a + drop t / b`; `s:real^1->bool`]
      CONTINUOUS_ON_LIFT_SQRT_COMPOSE) THEN
    REWRITE_TAC[o_DEF; CR_ABEL_LIFT_AFFINE_CONTINUOUS];
    DISCH_TAC THEN REPEAT GEN_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`s:real^1->bool`; `&0`; `b:real`]) THEN
    REWRITE_TAC[REAL_ADD_LID]]);;

let CR_ABEL_PROFILE_CONTINUOUS = prove
 (`!(f:real^2^2->complex) (D:real) (s:real^1->bool).
     smooth_compact_gl2r f
     ==> (\t:real^1.
            f(ring_mat2 (sqrt(D + drop t / &4) + sqrt(drop t / &4))
                        (&0) (&0)
                        (sqrt(D + drop t / &4) - sqrt(drop t / &4))))
         continuous_on s`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\t:real^1. (vector[sqrt(D + drop t / &4) + sqrt(drop t / &4); &0;
                        &0;
                        sqrt(D + drop t / &4) - sqrt(drop t / &4)]
                 :real^4)`;
    `\z:real^4. (f:real^2^2->complex)(ring_mat2 (z$1) (z$2) (z$3) (z$4))`;
    `s:real^1->bool`] CONTINUOUS_ON_COMPOSE) THEN
  REWRITE_TAC[o_DEF; VECTOR_4] THEN DISCH_THEN MATCH_MP_TAC THEN
  CONJ_TAC THENL
   [ONCE_REWRITE_TAC[CONTINUOUS_ON_COMPONENTWISE_LIFT] THEN
    REWRITE_TAC[DIMINDEX_4; FORALL_4; VECTOR_4; LIFT_ADD; LIFT_SUB;
                LIFT_NUM; CONTINUOUS_ON_CONST] THEN
    SIMP_TAC[CONTINUOUS_ON_ADD; CONTINUOUS_ON_SUB;
             CR_ABEL_LIFT_SQRT_CONTINUOUS];
    MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `(:real^4)` THEN
    ASM_SIMP_TAC[CR_ABEL_GL2R_CONTINUOUS; SUBSET_UNIV]]);;

let CR_ABEL_PROFILE_SUPPORT = prove
 (`!(f:real^2^2->complex).
     smooth_compact_gl2r f
     ==> ?R. !(D:real) (t:real).
               &0 <= D /\ R <= t
               ==> f(ring_mat2 (sqrt(D + t / &4) + sqrt(t / &4))
                               (&0) (&0)
                               (sqrt(D + t / &4) - sqrt(t / &4))) =
                   Cx(&0)`,
  GEN_TAC THEN REWRITE_TAC[smooth_compact_gl2r] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:real^4->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
      (LABEL_TAC "van"))) o CONJUNCT2) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP COMPACT_IMP_BOUNDED) THEN
  REWRITE_TAC[bounded] THEN
  DISCH_THEN(X_CHOOSE_THEN `B:real` (LABEL_TAC "bd")) THEN
  EXISTS_TAC `&4 * (abs B + &1) pow 2` THEN
  MAP_EVERY X_GEN_TAC [`D:real`; `t:real`] THEN STRIP_TAC THEN
  REMOVE_THEN "van" (MP_TAC o SPEC
   `vector[sqrt(D + t / &4) + sqrt(t / &4); &0; &0;
           sqrt(D + t / &4) - sqrt(t / &4)]:real^4`) THEN
  REWRITE_TAC[VECTOR_4] THEN DISCH_THEN MATCH_MP_TAC THEN DISCH_TAC THEN
  REMOVE_THEN "bd" (MP_TAC o SPEC
   `vector[sqrt(D + t / &4) + sqrt(t / &4); &0; &0;
           sqrt(D + t / &4) - sqrt(t / &4)]:real^4`) THEN
  ASM_REWRITE_TAC[REAL_NOT_LE] THEN
  MATCH_MP_TAC(REAL_ARITH
   `!x. abs B + &1 <= x /\ abs x <= n ==> B < n`) THEN
  EXISTS_TAC `sqrt(D + t / &4) + sqrt(t / &4)` THEN CONJ_TAC THENL
   [SUBGOAL_THEN `(abs B + &1) pow 2 <= t / &4` ASSUME_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH
     `&0 <= x /\ b <= y ==> b <= x + y`) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SQRT_POS_LE THEN
      MP_TAC(SPEC `abs B + &1` REAL_LE_POW_2) THEN ASM_REAL_ARITH_TAC;
      SUBGOAL_THEN `abs B + &1 = sqrt((abs B + &1) pow 2)` SUBST1_TAC THENL
       [CONV_TAC SYM_CONV THEN MATCH_MP_TAC POW_2_SQRT THEN REAL_ARITH_TAC;
        MATCH_MP_TAC SQRT_MONO_LE THEN ASM_REWRITE_TAC[]]];
    MP_TAC(ISPECL
     [`vector[sqrt(D + t / &4) + sqrt(t / &4); &0; &0;
              sqrt(D + t / &4) - sqrt(t / &4)]:real^4`; `1`]
     COMPONENT_LE_NORM) THEN
    REWRITE_TAC[VECTOR_4]]);;

(* Every D > 0 and c >= 0 are a1 a2 and (a1 - a2)^2 for some a1, a2 > 0.     *)

let CR_ABEL_QUADRANT_PARAM = prove
 (`!(D:real) (c:real).
     &0 < D /\ &0 <= c
     ==> ?a1 a2. &0 < a1 /\ &0 < a2 /\ a1 * a2 = D /\ (a1 - a2) pow 2 = c`,
  REPEAT STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`(sqrt(c + &4 * D) + sqrt c) / &2`;
    `(sqrt(c + &4 * D) - sqrt c) / &2`] THEN
  SUBGOAL_THEN `&0 <= sqrt c /\ sqrt c < sqrt(c + &4 * D)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[SQRT_POS_LE] THEN MATCH_MP_TAC SQRT_MONO_LT THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `sqrt c pow 2 = c /\ sqrt(c + &4 * D) pow 2 = c + &4 * D`
   (fun th -> REPEAT CONJ_TAC THEN MP_TAC th)
  THENL
   [CONJ_TAC THEN MATCH_MP_TAC SQRT_POW_2 THEN ASM_REAL_ARITH_TAC;
    ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC;
    CONV_TAC REAL_RING; CONV_TAC REAL_RING]);;

(* If the split transform vanishes on the positive quadrant, the profile     *)
(* vanishes (CR_ABEL_SPLIT_PROFILE and CR_ABEL_INJECTIVE), so the function   *)
(* vanishes on det > 0 (CR_ABEL_WEIGHT_PROFILE).                             *)

let CR_ABEL_PROFILE_ZERO = prove
 (`!(m:num) (f:real^2^2->complex).
     (m = 0 \/ m = 1) /\ smooth_compact_gl2r f /\ so2_bi_weight m f /\
     (!a1 a2:real. &0 < a1 /\ &0 < a2 ==> split_transform f a1 a2 = Cx(&0))
     ==> !(D:real) (t:real).
           &0 < D /\ &0 <= t
           ==> f(ring_mat2 (sqrt(D + t / &4) + sqrt(t / &4))
                           (&0) (&0)
                           (sqrt(D + t / &4) - sqrt(t / &4))) = Cx(&0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "zero")))) THEN
  X_GEN_TAC `D:real` THEN
  ASM_CASES_TAC `&0 < D` THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(X_CHOOSE_THEN `R:real` (LABEL_TAC "supp") o
    MATCH_MP CR_ABEL_PROFILE_SUPPORT) THEN
  MP_TAC(ISPECL
   [`\t:real^1.
        Cx(inv(sqrt(D + drop t / &4))) pow m *
        (f:real^2^2->complex)
          (ring_mat2 (sqrt(D + drop t / &4) + sqrt(drop t / &4))
                     (&0) (&0)
                     (sqrt(D + drop t / &4) - sqrt(drop t / &4)))`;
    `R:real`] CR_ABEL_INJECTIVE) THEN
  REWRITE_TAC[LIFT_DROP; COMPLEX_VEC_0] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_MUL THEN
      ASM_SIMP_TAC[CR_ABEL_PROFILE_CONTINUOUS] THEN
      MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_POW THEN
      REWRITE_TAC[CONTINUOUS_ON_CX_LIFT] THEN
      MP_TAC(ISPECL [`\t:real^1. sqrt(D + drop t / &4)`;
                     `{t:real^1 | &0 <= drop t}`] CONTINUOUS_ON_INV) THEN
      REWRITE_TAC[o_DEF; CR_ABEL_LIFT_SQRT_CONTINUOUS] THEN
      DISCH_THEN MATCH_MP_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC `t:real^1` THEN DISCH_TAC THEN
      MATCH_MP_TAC REAL_LT_IMP_NZ THEN MATCH_MP_TAC SQRT_POS_LT THEN
      ASM_REAL_ARITH_TAC;
      X_GEN_TAC `t:real^1` THEN DISCH_TAC THEN
      USE_THEN "supp" (MP_TAC o SPECL [`D:real`; `drop(t:real^1)`]) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[REAL_LT_IMP_LE];
        DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[COMPLEX_MUL_RZERO]];
      ALL_TAC];
    DISCH_THEN(fun th -> X_GEN_TAC `t:real` THEN DISCH_TAC THEN
                         MP_TAC(SPEC `lift t` th)) THEN
    ASM_REWRITE_TAC[LIFT_DROP; COMPLEX_ENTIRE; COMPLEX_POW_EQ_0; CX_INJ;
                    REAL_INV_EQ_0] THEN
    MATCH_MP_TAC(TAUT `~p ==> (p /\ q) \/ r ==> r`) THEN
    MATCH_MP_TAC REAL_LT_IMP_NZ THEN MATCH_MP_TAC SQRT_POS_LT THEN
    ASM_REAL_ARITH_TAC] THEN
  X_GEN_TAC `c:real` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`D:real`; `c:real`] CR_ABEL_QUADRANT_PARAM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a1:real` (X_CHOOSE_THEN `a2:real`
    STRIP_ASSUME_TAC)) THEN
  MP_TAC(SPECL [`m:num`; `f:real^2^2->complex`; `a1:real`; `a2:real`]
    CR_ABEL_SPLIT_PROFILE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  USE_THEN "zero" (MP_TAC o SPECL [`a1:real`; `a2:real`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SYM o CONJUNCT2) THEN
  REWRITE_TAC[COMPLEX_ENTIRE; CX_INJ; REAL_POW_EQ_0] THEN
  MATCH_MP_TAC(TAUT `~p ==> (p /\ q) \/ r ==> r`) THEN
  ASM_REAL_ARITH_TAC);;

let CR_ABEL_SPLIT_INJECTIVE_DET_POS = prove
 (`!(m:num) (f:real^2^2->complex).
     (m = 0 \/ m = 1) /\ smooth_compact_gl2r f /\ so2_bi_weight m f /\
     (!a1 a2:real. &0 < a1 /\ &0 < a2 ==> split_transform f a1 a2 = Cx(&0))
     ==> !x:real^2^2. &0 < det x ==> f x = Cx(&0)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(LABEL_TAC "pz" o MATCH_MP CR_ABEL_PROFILE_ZERO) THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC) THEN
  X_GEN_TAC `x:real^2^2` THEN REWRITE_TAC[DET_2] THEN DISCH_TAC THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [RING_MAT2_EXPAND] THEN
  MP_TAC(SPECL [`m:num`; `f:real^2^2->complex`; `(x:real^2^2)$1$1`;
                `(x:real^2^2)$1$2`; `(x:real^2^2)$2$1`; `(x:real^2^2)$2$2`]
    CR_ABEL_WEIGHT_PROFILE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[COMPLEX_ENTIRE] THEN DISJ2_TAC THEN
  USE_THEN "pz" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC REAL_LE_ADD THEN REWRITE_TAC[REAL_LE_POW_2]);;

let CR_SPLIT_TRANSFORM_INJECTIVE = prove
 (`!(m:num) (f:real^2^2->complex).
     (m = 0 \/ m = 1) /\ smooth_compact_gl2r f /\ so2_bi_weight m f /\
     (!x:real^2^2. det x <= &0 ==> f x = Cx(&0)) /\
     (!a1 a2:real. &0 < a1 /\ &0 < a2 ==> split_transform f a1 a2 = Cx(&0))
     ==> !x:real^2^2. f x = Cx(&0)`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `det(x:real^2^2) <= &0` THEN ASM_SIMP_TAC[] THEN
  MP_TAC(SPECL [`m:num`; `f:real^2^2->complex`]
    CR_ABEL_SPLIT_INJECTIVE_DET_POS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[GSYM REAL_NOT_LE]);;

(* ------------------------------------------------------------------------- *)
(* Restriction to det > 0, linearity, parity, the constant terms (H6)        *)
(* ------------------------------------------------------------------------- *)

(* Cutting a function down to det > 0 keeps smooth_compact_gl2r and the      *)
(* bi-weight, and does not change the split transform where a1 a2 > 0.       *)

let CR_ABEL_OPEN_DET_POS = prove
 (`open {x:real^4 | &0 < x$1 * x$4 - x$2 * x$3}`,
  MP_TAC(ISPECL [`\x:real^4. lift(x$1 * x$4 - x$2 * x$3)`;
                 `{t:real^1 | &0 < drop t}`]
    CONTINUOUS_OPEN_PREIMAGE_UNIV) THEN
  REWRITE_TAC[IN_ELIM_THM; LIFT_DROP] THEN DISCH_THEN MATCH_MP_TAC THEN
  CONJ_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[LIFT_SUB; LIFT_CMUL] THEN
    MATCH_MP_TAC CONTINUOUS_SUB THEN CONJ_TAC THEN
    MATCH_MP_TAC CONTINUOUS_MUL THEN
    SIMP_TAC[o_DEF; CONTINUOUS_AT_LIFT_COMPONENT; DIMINDEX_4; ARITH];
    REWRITE_TAC[drop; GSYM real_gt; OPEN_HALFSPACE_COMPONENT_GT]]);;

let CR_ABEL_CLOSED_DET_NONNEG = prove
 (`closed {x:real^4 | &0 <= x$1 * x$4 - x$2 * x$3}`,
  MP_TAC(ISPECL [`\x:real^4. lift(x$1 * x$4 - x$2 * x$3)`;
                 `{t:real^1 | &0 <= drop t}`]
    CONTINUOUS_CLOSED_PREIMAGE_UNIV) THEN
  REWRITE_TAC[IN_ELIM_THM; LIFT_DROP] THEN DISCH_THEN MATCH_MP_TAC THEN
  CONJ_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[LIFT_SUB; LIFT_CMUL] THEN
    MATCH_MP_TAC CONTINUOUS_SUB THEN CONJ_TAC THEN
    MATCH_MP_TAC CONTINUOUS_MUL THEN
    SIMP_TAC[o_DEF; CONTINUOUS_AT_LIFT_COMPONENT; DIMINDEX_4; ARITH];
    REWRITE_TAC[drop; GSYM real_ge; CLOSED_HALFSPACE_COMPONENT_GE]]);;

let CR_ABEL_RESTRICT_SMOOTH_COMPACT = prove
 (`!(f:real^2^2->complex).
     smooth_compact_gl2r f
     ==> smooth_compact_gl2r (\x. if &0 < det x then f x else Cx(&0))`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SMOOTH_COMPACT_GL2R_UNIV) THEN
  FIRST_X_ASSUM(MP_TAC o CONJUNCT2 o REWRITE_RULE[smooth_compact_gl2r]) THEN
  REWRITE_TAC[DET_2; RING_MAT2_COMPONENT] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:real^4->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "nz")
      (LABEL_TAC "van")))) THEN
  REWRITE_TAC[smooth_compact_gl2r; DET_2; RING_MAT2_COMPONENT] THEN
  ABBREV_TAC
   `k' = k INTER {x:real^4 | &0 <= x$1 * x$4 - x$2 * x$3}` THEN
  SUBGOAL_THEN `compact(k':real^4->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "k'" THEN
    ASM_SIMP_TAC[COMPACT_INTER_CLOSED; CR_ABEL_CLOSED_DET_NONNEG];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:real^4. x IN k' ==> &0 < x$1 * x$4 - x$2 * x$3`
  (LABEL_TAC "pos") THENL
   [EXPAND_TAC "k'" THEN REWRITE_TAC[IN_INTER; IN_ELIM_THM] THEN
    X_GEN_TAC `x:real^4` THEN STRIP_TAC THEN
    USE_THEN "nz" (MP_TAC o SPEC `x:real^4`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:real^4. ~(x IN k')
               ==> (if &0 < x$1 * x$4 - x$2 * x$3
                    then (f:real^2^2->complex)
                           (ring_mat2 (x$1) (x$2) (x$3) (x$4))
                    else Cx(&0)) = Cx(&0)`
  (LABEL_TAC "van'") THENL
   [EXPAND_TAC "k'" THEN REWRITE_TAC[IN_INTER; IN_ELIM_THM] THEN
    X_GEN_TAC `x:real^4` THEN
    ASM_CASES_TAC `(x:real^4) IN k` THEN ASM_SIMP_TAC[COND_ID] THEN
    REWRITE_TAC[REAL_NOT_LE] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[REAL_ARITH `x < &0 ==> ~(&0 < x)`];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SMOOTH_ON_SUBSET THEN EXISTS_TAC `(:real^4)` THEN
    REWRITE_TAC[SUBSET_UNIV] THEN
    MATCH_MP_TAC SMOOTH_ON_UNIV_OF_COMPACT_SUPPORT_OPEN THEN
    MAP_EVERY EXISTS_TAC
     [`{x:real^4 | &0 < x$1 * x$4 - x$2 * x$3}`; `k':real^4->bool`] THEN
    ASM_REWRITE_TAC[CR_ABEL_OPEN_DET_POS; COMPLEX_VEC_0] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SMOOTH_ON_TRANSFORM THEN
      EXISTS_TAC `\x:real^4. (f:real^2^2->complex)
                               (ring_mat2 (x$1) (x$2) (x$3) (x$4))` THEN
      REWRITE_TAC[CR_ABEL_OPEN_DET_POS; IN_ELIM_THM] THEN
      CONJ_TAC THENL [SIMP_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC SMOOTH_ON_SUBSET THEN EXISTS_TAC `(:real^4)` THEN
      ASM_REWRITE_TAC[SUBSET_UNIV];
      ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM]];
    EXISTS_TAC `k':real^4->bool` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `x:real^4` THEN DISCH_TAC THEN
    USE_THEN "pos" (MP_TAC o SPEC `x:real^4`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; REAL_ARITH_TAC]]);;

let CR_ABEL_RESTRICT_WEIGHT = prove
 (`!(m:num) (f:real^2^2->complex).
     so2_bi_weight m f
     ==> so2_bi_weight m (\x. if &0 < det x then f x else Cx(&0))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[so2_bi_weight] THEN DISCH_TAC THEN
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `det(ring_mat2 (cos s) (sin s) (--(sin s)) (cos s) ** (g:real^2^2) **
        ring_mat2 (cos t) (sin t) (--(sin t)) (cos t)) = det g`
  SUBST1_TAC THENL
   [REWRITE_TAC[DET_MUL; DET_2; RING_MAT2_COMPONENT] THEN
    MP_TAC(SPEC `s:real` SIN_CIRCLE) THEN MP_TAC(SPEC `t:real` SIN_CIRCLE) THEN
    CONV_TAC REAL_RING;
    ALL_TAC] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[COMPLEX_MUL_RZERO]);;

let CR_ABEL_RESTRICT_SPLIT = prove
 (`!(f:real^2^2->complex) (a1:real) (a2:real).
     &0 < a1 * a2
     ==> split_transform (\x. if &0 < det x then f x else Cx(&0)) a1 a2 =
         split_transform f a1 a2`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[split_transform] THEN
  SUBGOAL_THEN
   `!(th:real) (u:real).
      det(ring_mat2 (cos th) (sin th) (--(sin th)) (cos th) **
          ring_mat2 a1 u (&0) a2 **
          ring_mat2 (cos th) (--(sin th)) (sin th) (cos th)) = a1 * a2`
   (fun th -> ASM_REWRITE_TAC[th]) THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[DET_MUL; DET_2; RING_MAT2_COMPONENT] THEN
  MP_TAC(SPEC `th:real` SIN_CIRCLE) THEN CONV_TAC REAL_RING);;

(* Linearity of the split transform on smooth compactly supported            *)
(* conjugation invariant functions (CR_ABEL_SPLIT_ADD is the local lemma     *)
(* MATCH_SPLIT_ADD of archcasimirmatch.ml, restated), and the class of the   *)
(* functions of bi-weight m that vanish on det <= 0 is a linear space.       *)

let CR_ABEL_SPLIT_ADD = prove
 (`!(f0:real^2^2->complex) (f1:real^2^2->complex) (a1:real) (a2:real).
     smooth_compact_gl2r f0 /\ smooth_compact_gl2r f1 /\
     so2_conj_invariant f0 /\ so2_conj_invariant f1 /\ ~(a1 * a2 = &0)
     ==> split_transform (\g. f0 g + f1 g) a1 a2 =
         split_transform f0 a1 a2 + split_transform f1 a1 a2`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `so2_conj_invariant (\g:real^2^2. f0 g + f1 g:complex)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `so2_conj_invariant (f0:real^2^2->complex)` THEN
    UNDISCH_TAC `so2_conj_invariant (f1:real^2^2->complex)` THEN
    REWRITE_TAC[so2_conj_invariant] THEN SIMP_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[SPLIT_TRANSFORM_SO2_CONJ_INVARIANT] THEN
  MATCH_MP_TAC INTEGRAL_ADD THEN ASM_SIMP_TAC[CR_ABEL_SLICE_INTEGRABLE]);;

let CR_ABEL_SPLIT_CMUL = prove
 (`!(f:real^2^2->complex) (c:complex) (a1:real) (a2:real).
     smooth_compact_gl2r f /\ so2_conj_invariant f
     ==> split_transform (\x. c * f x) a1 a2 = c * split_transform f a1 a2`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `a1 * a2 = &0` THENL
   [ASM_REWRITE_TAC[split_transform; COMPLEX_MUL_RZERO]; ALL_TAC] THEN
  SUBGOAL_THEN `so2_conj_invariant (\x:real^2^2. c * f x:complex)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `so2_conj_invariant (f:real^2^2->complex)` THEN
    REWRITE_TAC[so2_conj_invariant] THEN SIMP_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[SPLIT_TRANSFORM_SO2_CONJ_INVARIANT] THEN
  MATCH_MP_TAC INTEGRAL_COMPLEX_LMUL THEN
  ASM_SIMP_TAC[CR_ABEL_SLICE_INTEGRABLE]);;

let CR_ABEL_SMOOTH_COMPACT_CMUL = prove
 (`!(f:real^2^2->complex) (c:complex).
     smooth_compact_gl2r f ==> smooth_compact_gl2r (\x. c * f x)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SMOOTH_COMPACT_GL2R_UNIV) THEN
  FIRST_X_ASSUM(MP_TAC o CONJUNCT2 o REWRITE_RULE[smooth_compact_gl2r]) THEN
  DISCH_THEN(X_CHOOSE_THEN `k:real^4->bool` STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[smooth_compact_gl2r] THEN CONJ_TAC THENL
   [MATCH_MP_TAC SMOOTH_ON_SUBSET THEN EXISTS_TAC `(:real^4)` THEN
    REWRITE_TAC[SUBSET_UNIV] THEN
    MATCH_MP_TAC(REWRITE_RULE[] (ISPECL
     [`\x:real^4. (f:real^2^2->complex)(ring_mat2 (x$1) (x$2) (x$3) (x$4))`;
      `c:complex`] SMOOTH_ON_COMPLEX_LMUL_UNIV)) THEN
    ASM_REWRITE_TAC[];
    EXISTS_TAC `k:real^4->bool` THEN ASM_SIMP_TAC[COMPLEX_MUL_RZERO]]);;

let CR_ABEL_CLASS_LINEAR = prove
 (`!(m:num) (f:real^2^2->complex) (g:real^2^2->complex) (a:complex)
    (b:complex).
     smooth_compact_gl2r f /\ so2_bi_weight m f /\
     (!x:real^2^2. det x <= &0 ==> f x = Cx(&0)) /\
     smooth_compact_gl2r g /\ so2_bi_weight m g /\
     (!x:real^2^2. det x <= &0 ==> g x = Cx(&0))
     ==> smooth_compact_gl2r (\x. a * f x + b * g x) /\
         so2_bi_weight m (\x. a * f x + b * g x) /\
         (!x:real^2^2. det x <= &0 ==> a * f x + b * g x = Cx(&0)) /\
         (!a1 a2:real.
            ~(a1 * a2 = &0)
            ==> split_transform (\x. a * f x + b * g x) a1 a2 =
                a * split_transform f a1 a2 + b * split_transform g a1 a2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `smooth_compact_gl2r (\x:real^2^2. a * f x:complex) /\
    smooth_compact_gl2r (\x:real^2^2. b * g x:complex)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[CR_ABEL_SMOOTH_COMPACT_CMUL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `so2_conj_invariant (f:real^2^2->complex) /\
    so2_conj_invariant (g:real^2^2->complex)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC SO2_BI_WEIGHT_CONJ_INVARIANT THEN
    EXISTS_TAC `m:num` THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `so2_conj_invariant (\x:real^2^2. a * f x:complex) /\
    so2_conj_invariant (\x:real^2^2. b * g x:complex)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `so2_conj_invariant (f:real^2^2->complex)` THEN
    UNDISCH_TAC `so2_conj_invariant (g:real^2^2->complex)` THEN
    REWRITE_TAC[so2_conj_invariant] THEN SIMP_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`\x:real^2^2. a * f x:complex`;
                   `\x:real^2^2. b * g x:complex`]
      SMOOTH_COMPACT_GL2R_ADD) THEN
    ASM_REWRITE_TAC[];
    UNDISCH_TAC `so2_bi_weight m (f:real^2^2->complex)` THEN
    UNDISCH_TAC `so2_bi_weight m (g:real^2^2->complex)` THEN
    REWRITE_TAC[so2_bi_weight] THEN REPEAT DISCH_TAC THEN
    ASM_REWRITE_TAC[] THEN REPEAT GEN_TAC THEN CONV_TAC COMPLEX_RING;
    ASM_SIMP_TAC[COMPLEX_MUL_RZERO; COMPLEX_ADD_LID];
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`\x:real^2^2. a * f x:complex`;
                   `\x:real^2^2. b * g x:complex`; `a1:real`; `a2:real`]
      CR_ABEL_SPLIT_ADD) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[CR_ABEL_SPLIT_CMUL]]);;

(* Parity: f(-g) = (-1)^m f(g), so the split transform at (-a1,-a2) is       *)
(* (-1)^m times the one at (a1,a2), on all four quadrants.                   *)

let CR_ABEL_SPLIT_NEG = prove
 (`!(m:num) (f:real^2^2->complex) (a1:real) (a2:real).
     smooth_compact_gl2r f /\ so2_bi_weight m f /\ ~(a1 * a2 = &0)
     ==> split_transform f (--a1) (--a2) =
         Cx(-- &1 pow m) * split_transform f a1 a2`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `so2_conj_invariant (f:real^2^2->complex)` ASSUME_TAC THENL
   [MATCH_MP_TAC SO2_BI_WEIGHT_CONJ_INVARIANT THEN EXISTS_TAC `m:num` THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(--a1 * --a2 = &0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_NEG_MUL2]; ALL_TAC] THEN
  ASM_SIMP_TAC[SPLIT_TRANSFORM_SO2_CONJ_INVARIANT] THEN
  SUBGOAL_THEN
   `!u:real. (f:real^2^2->complex)(ring_mat2 (--a1) u (&0) (--a2)) =
             Cx(-- &1 pow m) * f(ring_mat2 a1 (--u) (&0) a2)`
   (fun th -> REWRITE_TAC[th])
  THENL
   [X_GEN_TAC `u:real` THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`pi`; `&0`; `ring_mat2 a1 (--u) (&0) a2:real^2^2`] o
     GEN_REWRITE_RULE I [so2_bi_weight]) THEN
    REWRITE_TAC[SIN_PI; COS_PI; SIN_0; COS_0; REAL_NEG_0; REAL_ADD_RID] THEN
    SUBGOAL_THEN
     `ring_mat2 (-- &1) (&0) (&0) (-- &1) ** ring_mat2 a1 (--u) (&0) a2 **
      ring_mat2 (&1) (&0) (&0) (&1):real^2^2 =
      ring_mat2 (--a1) u (&0) (--a2)`
    SUBST1_TAC THENL
     [SIMP_TAC[CART_EQ; matrix_mul; LAMBDA_BETA; DIMINDEX_2; FORALL_2; SUM_2;
               RING_MAT2_COMPONENT] THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[CX_MUL; COMPLEX_RING `ii * m * p = m * ii * p`] THEN
    REWRITE_TAC[CEXP_N; CEXP_EULER; GSYM CX_SIN; GSYM CX_COS; SIN_PI; COS_PI;
                CX_POW; COMPLEX_MUL_RZERO; COMPLEX_ADD_RID];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\u:real^1. (f:real^2^2->complex)
                     (ring_mat2 a1 (drop u) (&0) a2)`; `(:real^1)`]
    INTEGRAL_REFLECT_GEN) THEN
  MP_TAC(ISPECL [`\u:real^1. (f:real^2^2->complex)
                     (ring_mat2 a1 (drop u) (&0) a2)`; `(:real^1)`]
    INTEGRABLE_REFLECT_GEN) THEN
  ASM_SIMP_TAC[REFLECT_UNIV; DROP_NEG; CR_ABEL_SLICE_INTEGRABLE] THEN
  DISCH_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC INTEGRAL_COMPLEX_LMUL THEN ASM_REWRITE_TAC[]);;

(* H6: the constant terms of a pair of weights 0 and 1 are forced.           *)

let CR_CONSTANT_TERMS = prove
 (`!(ph:complex^2^2->complex) (f0:real^2^2->complex) (f1:real^2^2->complex).
     smooth_compact_gl2r f0 /\ smooth_compact_gl2r f1 /\
     so2_bi_weight 0 f0 /\ so2_bi_weight 1 f1 /\
     (!a1 a2:real. ~(a1 * a2 = &0)
          ==> split_transform (\x. f0 x + f1 x) a1 a2 =
              twisted_split_transform ph a1 a2)
     ==> (!a1 a2:real. &0 < a1 /\ &0 < a2
            ==> split_transform f0 a1 a2 =
                twisted_split_transform ph a1 a2 / Cx(&2) /\
                split_transform f1 a1 a2 =
                twisted_split_transform ph a1 a2 / Cx(&2) /\
                split_transform f0 (--a1) (--a2) =
                twisted_split_transform ph a1 a2 / Cx(&2) /\
                split_transform f1 (--a1) (--a2) =
                --(twisted_split_transform ph a1 a2 / Cx(&2))) /\
         (!a1 a2:real. a1 * a2 < &0
            ==> split_transform f0 a1 a2 = Cx(&0) /\
                split_transform f1 a1 a2 = Cx(&0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `so2_conj_invariant (f0:real^2^2->complex) /\
    so2_conj_invariant (f1:real^2^2->complex)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC SO2_BI_WEIGHT_CONJ_INVARIANT THENL
     [EXISTS_TAC `0`; EXISTS_TAC `1`] THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a1 a2:real.
      ~(a1 * a2 = &0)
      ==> split_transform f0 a1 a2 + split_transform f1 a1 a2 =
          twisted_split_transform ph a1 a2 /\
          split_transform f0 a1 a2 - split_transform f1 a1 a2 =
          twisted_split_transform ph (--a1) (--a2) /\
          split_transform f0 (--a1) (--a2) = split_transform f0 a1 a2 /\
          split_transform f1 (--a1) (--a2) = --(split_transform f1 a1 a2)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `~(--a1 * --a2 = &0)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[REAL_NEG_MUL2]; ALL_TAC] THEN
    FIRST_X_ASSUM(fun th ->
      MP_TAC(SPECL [`--a1:real`; `--a2:real`] th) THEN
      MP_TAC(SPECL [`a1:real`; `a2:real`] th)) THEN
    ASM_SIMP_TAC[CR_ABEL_SPLIT_ADD] THEN
    MP_TAC(SPECL [`0`; `f0:real^2^2->complex`; `a1:real`; `a2:real`]
      CR_ABEL_SPLIT_NEG) THEN
    MP_TAC(SPECL [`1`; `f1:real^2^2->complex`; `a1:real`; `a2:real`]
      CR_ABEL_SPLIT_NEG) THEN
    ASM_REWRITE_TAC[real_pow; REAL_POW_1; CX_NEG; COMPLEX_MUL_LID;
                    COMPLEX_MUL_LNEG] THEN
    DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  CONJ_TAC THEN MAP_EVERY X_GEN_TAC [`a1:real`; `a2:real`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`a1:real`; `a2:real`]) THENL
   [ASM_SIMP_TAC[REAL_LT_IMP_NZ; REAL_LT_MUL] THEN
    SUBGOAL_THEN `twisted_split_transform ph (--a1) (--a2) = Cx(&0)`
    SUBST1_TAC THENL
     [REWRITE_TAC[twisted_split_transform] THEN
      ASM_SIMP_TAC[REAL_ARITH `&0 < a ==> ~(&0 < --a)`];
      ALL_TAC] THEN
    CONV_TAC COMPLEX_FIELD;
    ASM_SIMP_TAC[REAL_LT_IMP_NE] THEN
    SUBGOAL_THEN
     `twisted_split_transform ph a1 a2 = Cx(&0) /\
      twisted_split_transform ph (--a1) (--a2) = Cx(&0)`
     (CONJUNCTS_THEN SUBST1_TAC)
    THENL
     [REWRITE_TAC[twisted_split_transform] THEN CONJ_TAC THEN
      COND_CASES_TAC THEN REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o MATCH_MP REAL_LT_MUL) THEN
      MATCH_MP_TAC(TAUT `~p ==> p ==> q`) THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    CONV_TAC COMPLEX_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* The range of the split transform                                          *)
(* ------------------------------------------------------------------------- *)

(* The input of iop_0 (e = 1) and iop_1 (e = -1) of archrealise.ml for a     *)
(* smooth function hh with compact support in the open positive quadrant:    *)
(* the even or odd extension of hh times a bump in a parameter p in          *)
(* real^1 (these theorems need compact support in the parameter too).        *)

let CR_ABEL_RANGE_DATA = prove
 (`!(hh:real->real->complex) (e:complex).
     smooth_on (:real^2) (\x:real^2. hh (x$1) (x$2)) /\
     (?k:real^2->bool.
         compact k /\ (!x. x IN k ==> &0 < x$1 /\ &0 < x$2) /\
         (!x. ~(x IN k) ==> hh (x$1) (x$2) = Cx(&0))) /\
     e * e = Cx(&1)
     ==> ?H:real^(2,1)finite_sum->complex.
           smooth_on (:real^(2,1)finite_sum) H /\
           (?k. compact k /\
                (!z. z IN k ==> ~(fstcart z$1 * fstcart z$2 = &0)) /\
                (!z. ~(z IN k) ==> H z = Cx(&0))) /\
           ((!a1 a2:real. hh a2 a1 = hh a1 a2)
            ==> (!a1 a2 p. H(pastecart (vector[a2;a1]) p) =
                           H(pastecart (vector[a1;a2]) p))) /\
           (!a1 a2 p. H(pastecart (vector[--a1;--a2]) p) =
                      e * H(pastecart (vector[a1;a2]) p)) /\
           (!a1 a2. &0 < a1 /\ &0 < a2
                    ==> H(pastecart (vector[a1;a2]) (vec 0)) = hh a1 a2)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
   (X_CHOOSE_THEN `k:real^2->bool` (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "kpos") (LABEL_TAC "kvan"))))
   ASSUME_TAC)) THEN
  X_CHOOSE_THEN `g0:real^1->complex`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
     (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
       (CONJUNCTS_THEN2 (LABEL_TAC "g1") (LABEL_TAC "g2"))))))
   (INST_TYPE [`:1`,`:N`]
      EXISTS_HAS_COMPACT_SUPPORT_RE_NONNEG_APPLY_EQ_ONE_OF_NORM_LE_ONE) THEN
  ABBREV_TAC
   `E = \x:real^2. (hh:real->real->complex) (x$1) (x$2) +
                   e * hh ((--x)$1) ((--x)$2)` THEN
  EXISTS_TAC
   `\z:real^(2,1)finite_sum.
       Re((g0:real^1->complex)(sndcart z)) % (E:real^2->complex)(fstcart z)`
  THEN REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART] THEN
  SUBGOAL_THEN `smooth_on (:real^2) (E:real^2->complex)` ASSUME_TAC THENL
   [EXPAND_TAC "E" THEN MATCH_MP_TAC SMOOTH_ON_ADD THEN
    ASM_REWRITE_TAC[OPEN_UNIV] THEN
    MATCH_MP_TAC(REWRITE_RULE[] (ISPECL
     [`\x:real^2. (hh:real->real->complex) ((--x)$1) ((--x)$2)`;
      `e:complex`] SMOOTH_ON_COMPLEX_LMUL_UNIV)) THEN
    MP_TAC(ISPECL
     [`\x:real^2. (hh:real->real->complex) (x$1) (x$2)`;
      `(--):real^2->real^2`; `vec 0:real^2`]
     SMOOTH_ON_COMPOSE_AFFINE_UNIV) THEN
    ASM_REWRITE_TAC[VECTOR_ADD_LID; LINEAR_NEGATION];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:real^2. ~(x IN k) /\ ~(--x IN k) ==> (E:real^2->complex) x = Cx(&0)`
  (LABEL_TAC "Evan") THENL
   [EXPAND_TAC "E" THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[COMPLEX_MUL_RZERO; COMPLEX_ADD_LID];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC(REWRITE_RULE[LIFT_DROP] (ISPECL
     [`\z:real^(2,1)finite_sum. lift(Re((g0:real^1->complex)(sndcart z)))`;
      `\z:real^(2,1)finite_sum. (E:real^2->complex)(fstcart z)`]
     SMOOTH_ON_DROP_MUL_UNIV)) THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`\z:real^(2,1)finite_sum. (g0:real^1->complex)(sndcart z)`;
        `\w:complex. lift(Re w)`] SMOOTH_ON_LINEAR_COMPOSE_LEFT_UNIV) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
       [MP_TAC(ISPECL
         [`g0:real^1->complex`;
          `sndcart:real^(2,1)finite_sum->real^1`;
          `vec 0:real^1`] SMOOTH_ON_COMPOSE_AFFINE_UNIV) THEN
        ASM_REWRITE_TAC[VECTOR_ADD_LID; LINEAR_SNDCART];
        REWRITE_TAC[linear; RE_ADD; RE_CMUL; LIFT_ADD; LIFT_CMUL]];
      MP_TAC(ISPECL
       [`E:real^2->complex`; `fstcart:real^(2,1)finite_sum->real^2`;
        `vec 0:real^2`] SMOOTH_ON_COMPOSE_AFFINE_UNIV) THEN
      ASM_REWRITE_TAC[VECTOR_ADD_LID; LINEAR_FSTCART]];
    EXISTS_TAC
     `((k:real^2->bool) UNION IMAGE (--) k) PCROSS
      cball(vec 0:real^1,&2)` THEN
    ASM_SIMP_TAC[COMPACT_PCROSS; COMPACT_UNION; COMPACT_NEGATIONS;
                 COMPACT_CBALL] THEN
    REWRITE_TAC[FORALL_PASTECART; PASTECART_IN_PCROSS; FSTCART_PASTECART;
                SNDCART_PASTECART; IN_UNION; IN_IMAGE; IN_CBALL_0] THEN
    CONJ_TAC THEN MAP_EVERY X_GEN_TAC [`a:real^2`; `p:real^1`] THENL
     [DISCH_THEN(CONJUNCTS_THEN2
       (DISJ_CASES_THEN2 ASSUME_TAC
         (X_CHOOSE_THEN `b:real^2` STRIP_ASSUME_TAC)) (K ALL_TAC)) THENL
       [USE_THEN "kpos" (MP_TAC o SPEC `a:real^2`);
        ASM_REWRITE_TAC[VECTOR_NEG_COMPONENT; REAL_NEG_MUL2] THEN
        USE_THEN "kpos" (MP_TAC o SPEC `b:real^2`)] THEN
      (ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
      DISCH_THEN(MP_TAC o MATCH_MP REAL_LT_MUL) THEN REAL_ARITH_TAC;
      REWRITE_TAC[DE_MORGAN_THM; REAL_NOT_LE] THEN STRIP_TAC THENL
       [SUBGOAL_THEN `(E:real^2->complex) a = Cx(&0)`
         (fun th -> REWRITE_TAC[th; COMPLEX_CMUL; COMPLEX_MUL_RZERO]) THEN
        USE_THEN "Evan" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `--a:real^2` o
          GEN_REWRITE_RULE I [NOT_EXISTS_THM]) THEN
        REWRITE_TAC[VECTOR_NEG_NEG];
        SUBGOAL_THEN `(g0:real^1->complex) p = Cx(&0)`
         (fun th -> REWRITE_TAC[th; RE_CX; VECTOR_MUL_LZERO;
                                COMPLEX_VEC_0]) THEN
        USE_THEN "g2" MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC]];
    DISCH_THEN(LABEL_TAC "sym") THEN
    REPEAT GEN_TAC THEN AP_TERM_TAC THEN EXPAND_TAC "E" THEN
    REWRITE_TAC[VECTOR_NEG_COMPONENT; VECTOR_2] THEN
    BINOP_TAC THENL
     [USE_THEN "sym" MATCH_ACCEPT_TAC;
      AP_TERM_TAC THEN USE_THEN "sym" MATCH_ACCEPT_TAC];
    REPEAT GEN_TAC THEN EXPAND_TAC "E" THEN
    REWRITE_TAC[VECTOR_NEG_COMPONENT; VECTOR_2; REAL_NEG_NEG;
                COMPLEX_CMUL] THEN
    UNDISCH_TAC `e * e = Cx(&1)` THEN CONV_TAC COMPLEX_RING;
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(g0:real^1->complex)(vec 0) = Cx(&1)` SUBST1_TAC THENL
     [USE_THEN "g1" MATCH_MP_TAC THEN REWRITE_TAC[NORM_0; REAL_POS];
      ALL_TAC] THEN
    REWRITE_TAC[RE_CX; VECTOR_MUL_LID] THEN EXPAND_TAC "E" THEN
    REWRITE_TAC[VECTOR_NEG_COMPONENT; VECTOR_2] THEN
    SUBGOAL_THEN `(hh:real->real->complex) (--a1) (--a2) = Cx(&0)`
     (fun th -> REWRITE_TAC[th; COMPLEX_MUL_RZERO; COMPLEX_ADD_RID]) THEN
    USE_THEN "kvan" (MP_TAC o SPEC `vector[--a1; --a2]:real^2`) THEN
    REWRITE_TAC[VECTOR_2] THEN DISCH_THEN MATCH_MP_TAC THEN DISCH_TAC THEN
    USE_THEN "kpos" (MP_TAC o SPEC `vector[--a1; --a2]:real^2`) THEN
    ANTS_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[VECTOR_2] THEN ASM_REAL_ARITH_TAC]]);;

(* From the conclusions of iop_0, iop_1 at one H to a function on GL2(R):    *)
(* the slice at p = 0.                                                       *)

let CR_ABEL_RANGE_SLICE = prove
 (`!(m:num) (iop:(real^2->complex)->real^2^2->complex)
    (H:real^(2,1)finite_sum->complex).
     smooth_on (:real^(4,1)finite_sum)
        (\q. iop (\a. H(pastecart a (sndcart q)))
                 (ring_mat2 (fstcart q$1) (fstcart q$2) (fstcart q$3)
                            (fstcart q$4))) /\
     (?k:real^(4,1)finite_sum->bool.
         compact k /\
         (!q. q IN k ==> ~(fstcart q$1 * fstcart q$4 -
                           fstcart q$2 * fstcart q$3 = &0)) /\
         (!q. ~(q IN k)
              ==> iop (\a. H(pastecart a (sndcart q)))
                      (ring_mat2 (fstcart q$1) (fstcart q$2) (fstcart q$3)
                                 (fstcart q$4)) = Cx(&0))) /\
     (!p. so2_bi_weight m (\M. iop (\a. H(pastecart a p)) M)) /\
     (!p a1 a2. ~(a1 * a2 = &0)
                ==> split_transform (\M. iop (\a. H(pastecart a p)) M) a1 a2 =
                    H(pastecart (vector[a1;a2]) p))
     ==> ?f:real^2^2->complex.
           smooth_compact_gl2r f /\ so2_bi_weight m f /\
           (!a1 a2. ~(a1 * a2 = &0)
                    ==> split_transform f a1 a2 =
                        H(pastecart (vector[a1;a2]) (vec 0)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "sm") (CONJUNCTS_THEN2
   (X_CHOOSE_THEN `k:real^(4,1)finite_sum->bool` (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "knz") (LABEL_TAC "kvan"))))
   (CONJUNCTS_THEN2 (MP_TAC o SPEC `vec 0:real^1`)
                    (MP_TAC o SPEC `vec 0:real^1`)))) THEN
  REWRITE_TAC[ETA_AX] THEN REPEAT DISCH_TAC THEN
  EXISTS_TAC
   `(iop:(real^2->complex)->real^2^2->complex)
      (\a. (H:real^(2,1)finite_sum->complex)(pastecart a (vec 0)))` THEN
  ASM_REWRITE_TAC[smooth_compact_gl2r; DET_2; RING_MAT2_COMPONENT] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SMOOTH_ON_SUBSET THEN EXISTS_TAC `(:real^4)` THEN
    REWRITE_TAC[SUBSET_UNIV] THEN
    USE_THEN "sm" (MP_TAC o ISPECL
     [`\x:real^4. pastecart x (vec 0:real^1)`;
      `vec 0:real^(4,1)finite_sum`] o
     MATCH_MP (REWRITE_RULE[IMP_CONJ] SMOOTH_ON_COMPOSE_AFFINE_UNIV)) THEN
    REWRITE_TAC[VECTOR_ADD_LID; FSTCART_PASTECART; SNDCART_PASTECART] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC LINEAR_PASTECART THEN
    REWRITE_TAC[LINEAR_ID; LINEAR_ZERO];
    EXISTS_TAC `IMAGE (fstcart:real^(4,1)finite_sum->real^4) k` THEN
    ASM_SIMP_TAC[COMPACT_LINEAR_IMAGE; LINEAR_FSTCART] THEN
    ASM_SIMP_TAC[FORALL_IN_IMAGE] THEN
    X_GEN_TAC `x:real^4` THEN REWRITE_TAC[IN_IMAGE] THEN DISCH_TAC THEN
    USE_THEN "kvan" (MP_TAC o SPEC `pastecart (x:real^4) (vec 0:real^1)`)
    THEN REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART] THEN
    DISCH_THEN MATCH_MP_TAC THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN REWRITE_TAC[] THEN
    EXISTS_TAC `pastecart (x:real^4) (vec 0:real^1)` THEN
    ASM_REWRITE_TAC[FSTCART_PASTECART]]);;

(* Every smooth symmetric function with compact support in the open          *)
(* positive quadrant is the split transform there of a smooth compactly      *)
(* supported function of bi-weight m (m = 0, 1) that vanishes on det <= 0.   *)

let CR_ABEL_SPLIT_RANGE = prove
 (`!(m:num) (hh:real->real->complex).
     (m = 0 \/ m = 1) /\
     smooth_on (:real^2) (\x:real^2. hh (x$1) (x$2)) /\
     (?k:real^2->bool.
         compact k /\ (!x. x IN k ==> &0 < x$1 /\ &0 < x$2) /\
         (!x. ~(x IN k) ==> hh (x$1) (x$2) = Cx(&0))) /\
     (!a1 a2:real. hh a2 a1 = hh a1 a2)
     ==> ?f:real^2^2->complex.
           smooth_compact_gl2r f /\ so2_bi_weight m f /\
           (!x:real^2^2. det x <= &0 ==> f x = Cx(&0)) /\
           (!a1 a2:real. &0 < a1 /\ &0 < a2
                         ==> split_transform f a1 a2 = hh a1 a2)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "m") (CONJUNCTS_THEN2
   (LABEL_TAC "hsm") (CONJUNCTS_THEN2 (LABEL_TAC "hk") (LABEL_TAC "hsym"))))
  THEN
  SUBGOAL_THEN
   `?f:real^2^2->complex.
           smooth_compact_gl2r f /\ so2_bi_weight m f /\
           (!a1 a2:real. &0 < a1 /\ &0 < a2
                         ==> split_transform f a1 a2 = hh a1 a2)`
  STRIP_ASSUME_TAC THENL
   [REMOVE_THEN "m" (DISJ_CASES_THEN SUBST1_TAC) THENL
     [MP_TAC(SPECL [`hh:real->real->complex`; `Cx(&1)`]
        CR_ABEL_RANGE_DATA) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[COMPLEX_MUL_LID] THEN
        CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        REWRITE_TAC[COMPLEX_MUL_LID]] THEN
      DISCH_THEN(X_CHOOSE_THEN `H:real^(2,1)finite_sum->complex`
       (CONJUNCTS_THEN2 (LABEL_TAC "Hsm") (CONJUNCTS_THEN2 (LABEL_TAC "Hk")
         (CONJUNCTS_THEN2 (LABEL_TAC "Hsym") (CONJUNCTS_THEN2
           (LABEL_TAC "Hpar") (LABEL_TAC "Hval")))))) THEN
      X_CHOOSE_THEN `iop:(real^2->complex)->real^2^2->complex`
       (MP_TAC o SPEC `H:real^(2,1)finite_sum->complex` o CONJUNCT2)
       (INST_TYPE [`:1`,`:N`]
          EXISTS_LINEAR_ENTRYSLICE_ARCHWEIGHTCHAR_ZERO_SPLITTRANSFORM_EQ);
      MP_TAC(SPECL [`hh:real->real->complex`; `--Cx(&1)`]
        CR_ABEL_RANGE_DATA) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THENL
         [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
          CONV_TAC COMPLEX_RING];
        REWRITE_TAC[COMPLEX_MUL_LNEG; COMPLEX_MUL_LID]] THEN
      DISCH_THEN(X_CHOOSE_THEN `H:real^(2,1)finite_sum->complex`
       (CONJUNCTS_THEN2 (LABEL_TAC "Hsm") (CONJUNCTS_THEN2 (LABEL_TAC "Hk")
         (CONJUNCTS_THEN2 (LABEL_TAC "Hsym") (CONJUNCTS_THEN2
           (LABEL_TAC "Hpar") (LABEL_TAC "Hval")))))) THEN
      X_CHOOSE_THEN `iop:(real^2->complex)->real^2^2->complex`
       (MP_TAC o SPEC `H:real^(2,1)finite_sum->complex` o CONJUNCT2)
       (INST_TYPE [`:1`,`:N`]
          EXISTS_LINEAR_ENTRYSLICE_ARCHWEIGHTCHAR_ONE_SPLITTRANSFORM_EQ)] THEN
    (ANTS_TAC THENL
      [REPEAT CONJ_TAC THENL
        [USE_THEN "Hsm" ACCEPT_TAC;
         USE_THEN "Hk" ACCEPT_TAC;
         USE_THEN "Hsym" MATCH_MP_TAC THEN USE_THEN "hsym" ACCEPT_TAC;
         USE_THEN "Hpar" ACCEPT_TAC];
       ALL_TAC] THEN
     DISCH_THEN(MP_TAC o MATCH_MP CR_ABEL_RANGE_SLICE) THEN
     MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `f:real^2^2->complex` THEN
     DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (LABEL_TAC "fsp"))) THEN
     REPEAT CONJ_TAC THENL
      [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
     MAP_EVERY X_GEN_TAC [`a1:real`; `a2:real`] THEN STRIP_TAC THEN
     USE_THEN "fsp" (MP_TAC o SPECL [`a1:real`; `a2:real`]) THEN
     ANTS_TAC THENL
      [MATCH_MP_TAC REAL_LT_IMP_NZ THEN MATCH_MP_TAC REAL_LT_MUL THEN
       CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
       DISCH_THEN SUBST1_TAC] THEN
     USE_THEN "Hval" MATCH_MP_TAC THEN
     CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);
    ALL_TAC] THEN
  EXISTS_TAC `\x:real^2^2. if &0 < det x then (f:real^2^2->complex) x
                           else Cx(&0)` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC CR_ABEL_RESTRICT_SMOOTH_COMPACT THEN
    FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC CR_ABEL_RESTRICT_WEIGHT THEN FIRST_ASSUM ACCEPT_TAC;
    SIMP_TAC[GSYM REAL_NOT_LT];
    MAP_EVERY X_GEN_TAC [`a1:real`; `a2:real`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[CR_ABEL_RESTRICT_SPLIT; REAL_LT_MUL]]);;

(* ------------------------------------------------------------------------- *)
(* The maps b0 and b1                                                        *)
(* ------------------------------------------------------------------------- *)

(* Existence (with CR_TWISTED_SPLIT_REGULAR), then the properties of         *)
(* the chosen function cbd_real_bc m ph.                                     *)

let CR_ABEL_BC_EXISTS = prove
 (`!(m:num) (ph:complex^2^2->complex).
     (m = 0 \/ m = 1) /\ smooth_compact_gl2c ph /\ su2_bi_invariant ph
     ==> ?f:real^2^2->complex.
           smooth_compact_gl2r f /\ so2_bi_weight m f /\
           (!x:real^2^2. det x <= &0 ==> f x = Cx(&0)) /\
           (!a1 a2:real.
              &0 < a1 /\ &0 < a2
              ==> split_transform f a1 a2 =
                  twisted_split_transform ph a1 a2 / Cx(&2))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC) THEN
  MP_TAC(SPEC `ph:complex^2^2->complex` CR_TWISTED_SPLIT_REGULAR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "tsm") (CONJUNCTS_THEN2
   (X_CHOOSE_THEN `k:real^2->bool` (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "kpos") (LABEL_TAC "kvan"))))
   (LABEL_TAC "tsym"))) THEN
  MP_TAC(SPECL
   [`m:num`;
    `\(a1:real) (a2:real). twisted_split_transform ph a1 a2 / Cx(&2)`]
   CR_ABEL_SPLIT_RANGE) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[complex_div] THEN ONCE_REWRITE_TAC[COMPLEX_MUL_SYM] THEN
    MATCH_MP_TAC(REWRITE_RULE[] (ISPECL
     [`\x:real^2. twisted_split_transform ph (x$1) (x$2)`;
      `inv(Cx(&2))`] SMOOTH_ON_COMPLEX_LMUL_UNIV)) THEN
    USE_THEN "tsm" ACCEPT_TAC;
    EXISTS_TAC `k:real^2->bool` THEN REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "kpos" ACCEPT_TAC;
      X_GEN_TAC `x:real^2` THEN
      DISCH_THEN(fun th -> USE_THEN "kvan" (fun kv ->
        REWRITE_TAC[MATCH_MP kv th])) THEN
      REWRITE_TAC[complex_div; COMPLEX_MUL_LZERO]];
    REPEAT GEN_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    USE_THEN "tsym" MATCH_ACCEPT_TAC]);;

let CR_BC_CLASS = prove
 (`!(m:num) (ph:complex^2^2->complex).
     (m = 0 \/ m = 1) /\ smooth_compact_gl2c ph /\ su2_bi_invariant ph
     ==> smooth_compact_gl2r (cbd_real_bc m ph) /\
         so2_bi_weight m (cbd_real_bc m ph) /\
         (!x:real^2^2. det x <= &0 ==> cbd_real_bc m ph x = Cx(&0)) /\
         (!a1 a2:real. &0 < a1 /\ &0 < a2
            ==> split_transform (cbd_real_bc m ph) a1 a2 =
                twisted_split_transform ph a1 a2 / Cx(&2))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o SELECT_RULE o MATCH_MP CR_ABEL_BC_EXISTS) THEN
  REWRITE_TAC[cbd_real_bc]);;

(* Uniqueness in the class, by (U) for the difference.                       *)

let CR_ABEL_SPLIT_UNIQUE = prove
 (`!(m:num) (f:real^2^2->complex) (g:real^2^2->complex).
     (m = 0 \/ m = 1) /\
     smooth_compact_gl2r f /\ so2_bi_weight m f /\
     (!x:real^2^2. det x <= &0 ==> f x = Cx(&0)) /\
     smooth_compact_gl2r g /\ so2_bi_weight m g /\
     (!x:real^2^2. det x <= &0 ==> g x = Cx(&0)) /\
     (!a1 a2:real. &0 < a1 /\ &0 < a2
                   ==> split_transform f a1 a2 = split_transform g a1 a2)
     ==> f = g`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`m:num`; `f:real^2^2->complex`; `g:real^2^2->complex`;
                `Cx(&1)`; `--Cx(&1)`] CR_ABEL_CLASS_LINEAR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`m:num`;
                `\x:real^2^2. Cx(&1) * (f:real^2^2->complex) x +
                              --Cx(&1) * (g:real^2^2->complex) x`]
    CR_SPLIT_TRANSFORM_INJECTIVE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[REAL_LT_IMP_NZ; REAL_LT_MUL] THEN
    CONV_TAC COMPLEX_RING;
    REWRITE_TAC[FUN_EQ_THM] THEN MATCH_MP_TAC MONO_FORALL THEN
    GEN_TAC THEN CONV_TAC COMPLEX_RING]);;

let CR_BC_UNIQUE = prove
 (`!(m:num) (ph:complex^2^2->complex) (f:real^2^2->complex).
     (m = 0 \/ m = 1) /\ smooth_compact_gl2r f /\ so2_bi_weight m f /\
     (!x:real^2^2. det x <= &0 ==> f x = Cx(&0)) /\
     (!a1 a2:real. &0 < a1 /\ &0 < a2
        ==> split_transform f a1 a2 =
            twisted_split_transform ph a1 a2 / Cx(&2))
     ==> cbd_real_bc m ph = f`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPEC
   `\f:real^2^2->complex.
       smooth_compact_gl2r f /\ so2_bi_weight m f /\
       (!x:real^2^2. det x <= &0 ==> f x = Cx(&0)) /\
       (!a1 a2:real.
          &0 < a1 /\ &0 < a2
          ==> split_transform f a1 a2 =
              twisted_split_transform ph a1 a2 / Cx(&2))` SELECT_AX) THEN
  DISCH_THEN(MP_TAC o SPEC `f:real^2^2->complex`) THEN
  ASM_REWRITE_TAC[GSYM cbd_real_bc] THEN STRIP_TAC THEN
  MATCH_MP_TAC CR_ABEL_SPLIT_UNIQUE THEN EXISTS_TAC `m:num` THEN
  ASM_SIMP_TAC[]);;

(* Linearity (with CR_TWISTED_SPLIT_LINEAR).                                 *)

let CR_BC_LINEAR = prove
 (`!(m:num) (ph:complex^2^2->complex) (ps:complex^2^2->complex) (a:complex)
    (b:complex).
     (m = 0 \/ m = 1) /\ smooth_compact_gl2c ph /\ su2_bi_invariant ph /\
     smooth_compact_gl2c ps /\ su2_bi_invariant ps
     ==> cbd_real_bc m (\x. a * ph x + b * ps x) =
         (\x. a * cbd_real_bc m ph x + b * cbd_real_bc m ps x)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`m:num`; `ph:complex^2^2->complex`] CR_BC_CLASS) THEN
  MP_TAC(SPECL [`m:num`; `ps:complex^2^2->complex`] CR_BC_CLASS) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC CR_BC_UNIQUE THEN
  MP_TAC(SPECL [`m:num`; `cbd_real_bc m ph`; `cbd_real_bc m ps`;
                `a:complex`; `b:complex`] CR_ABEL_CLASS_LINEAR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[REAL_LT_IMP_NZ; REAL_LT_MUL] THEN
  MP_TAC(SPECL [`ph:complex^2^2->complex`; `ps:complex^2^2->complex`;
                `a:complex`; `b:complex`; `a1:real`; `a2:real`]
    CR_TWISTED_SPLIT_LINEAR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  CONV_TAC COMPLEX_FIELD);;

(* The split transform of b0 ph + b1 ph on all four quadrants: it            *)
(* vanishes where a1 a2 < 0 (the functions vanish on det < 0) and where      *)
(* a1, a2 < 0 (the two weights cancel by parity).                            *)

let CR_ABEL_SPLIT_ZERO_DET_NEG = prove
 (`!(f:real^2^2->complex) (a1:real) (a2:real).
     so2_conj_invariant f /\ (!x:real^2^2. det x <= &0 ==> f x = Cx(&0)) /\
     a1 * a2 < &0
     ==> split_transform f a1 a2 = Cx(&0)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[SPLIT_TRANSFORM_SO2_CONJ_INVARIANT; REAL_LT_IMP_NE] THEN
  SUBGOAL_THEN
   `!u:real^1. (f:real^2^2->complex)(ring_mat2 a1 (drop u) (&0) a2) =
               Cx(&0)`
   (fun th -> REWRITE_TAC[th] THEN
              REWRITE_TAC[GSYM COMPLEX_VEC_0; INTEGRAL_0]) THEN
  GEN_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  REWRITE_TAC[DET_2; RING_MAT2_COMPONENT] THEN ASM_REAL_ARITH_TAC);;

let CR_BC_SPLIT_SUM = prove
 (`!(ph:complex^2^2->complex).
     smooth_compact_gl2c ph /\ su2_bi_invariant ph
     ==> !a1 a2:real. ~(a1 * a2 = &0)
           ==> split_transform
                 (\x. cbd_real_bc 0 ph x + cbd_real_bc 1 ph x) a1 a2 =
               twisted_split_transform ph a1 a2`,
  GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`0`; `ph:complex^2^2->complex`] CR_BC_CLASS) THEN
  MP_TAC(SPECL [`1`; `ph:complex^2^2->complex`] CR_BC_CLASS) THEN
  ASM_REWRITE_TAC[ARITH] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "s1")))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "s0")))) THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `so2_conj_invariant (cbd_real_bc 0 ph) /\
    so2_conj_invariant (cbd_real_bc 1 ph)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC SO2_BI_WEIGHT_CONJ_INVARIANT THENL
     [EXISTS_TAC `0`; EXISTS_TAC `1`] THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`cbd_real_bc 0 ph`; `cbd_real_bc 1 ph`; `a1:real`; `a2:real`]
    CR_ABEL_SPLIT_ADD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `a1 * a2 < &0 \/ &0 < a1 /\ &0 < a2 \/ a1 < &0 /\ a2 < &0`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM REAL_MUL_POS_LT] THEN ASM_REAL_ARITH_TAC;
    ASM_SIMP_TAC[CR_ABEL_SPLIT_ZERO_DET_NEG; COMPLEX_ADD_LID] THEN
    REWRITE_TAC[twisted_split_transform] THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o MATCH_MP REAL_LT_MUL) THEN
    MATCH_MP_TAC(TAUT `~p ==> p ==> q`) THEN ASM_REAL_ARITH_TAC;
    ASM_SIMP_TAC[] THEN CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN `twisted_split_transform ph a1 a2 = Cx(&0)` SUBST1_TAC THENL
   [REWRITE_TAC[twisted_split_transform] THEN
    ASM_SIMP_TAC[REAL_ARITH `a < &0 ==> ~(&0 < a)`];
    ALL_TAC] THEN
  MP_TAC(SPECL [`0`; `cbd_real_bc 0 ph`; `--a1:real`; `--a2:real`]
    CR_ABEL_SPLIT_NEG) THEN
  MP_TAC(SPECL [`1`; `cbd_real_bc 1 ph`; `--a1:real`; `--a2:real`]
    CR_ABEL_SPLIT_NEG) THEN
  ASM_REWRITE_TAC[REAL_NEG_NEG; REAL_NEG_MUL2; real_pow; REAL_POW_1; CX_NEG;
                  COMPLEX_MUL_LID; COMPLEX_MUL_LNEG] THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
  USE_THEN "s0" (MP_TAC o SPECL [`--a1:real`; `--a2:real`]) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "s1" (MP_TAC o SPECL [`--a1:real`; `--a2:real`]) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  CONV_TAC COMPLEX_FIELD);;

(* A pair of weights 0 and 1 whose sum has the split transform of ph is      *)
(* (b0 ph, b1 ph) on det > 0 (H6, the restriction to det > 0, uniqueness).   *)

let CR_BC_FORCED = prove
 (`!(ph:complex^2^2->complex) (f0:real^2^2->complex) (f1:real^2^2->complex).
     smooth_compact_gl2r f0 /\ smooth_compact_gl2r f1 /\
     so2_bi_weight 0 f0 /\ so2_bi_weight 1 f1 /\
     (!a1 a2:real. ~(a1 * a2 = &0)
          ==> split_transform (\x. f0 x + f1 x) a1 a2 =
              twisted_split_transform ph a1 a2)
     ==> !x:real^2^2. &0 < det x
           ==> f0 x = cbd_real_bc 0 ph x /\ f1 x = cbd_real_bc 1 ph x`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP CR_CONSTANT_TERMS) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (is_conj o concl)) THEN
  SUBGOAL_THEN
   `cbd_real_bc 0 ph = (\x:real^2^2. if &0 < det x then f0 x else Cx(&0)) /\
    cbd_real_bc 1 ph = (\x:real^2^2. if &0 < det x then f1 x else Cx(&0))`
   (CONJUNCTS_THEN SUBST1_TAC)
  THENL [ALL_TAC; SIMP_TAC[]] THEN
  CONJ_TAC THEN MATCH_MP_TAC CR_BC_UNIQUE THEN
  ASM_SIMP_TAC[CR_ABEL_RESTRICT_SMOOTH_COMPACT; CR_ABEL_RESTRICT_WEIGHT;
               CR_ABEL_RESTRICT_SPLIT; REAL_LT_MUL; ARITH] THEN
  SIMP_TAC[GSYM REAL_NOT_LT]);;

(* ------------------------------------------------------------------------- *)
(* The Casimir operators (C)                                                 *)
(* ------------------------------------------------------------------------- *)

(* The local lemmas MATCH_DDC, MATCH_CASR_CMUL, MATCH_CASR_LEFT,             *)
(* MATCH_CASR_BI_WEIGHT, MATCH_CASR_ADD of archcasimirmatch.ml (inside       *)
(* RT2_K5_V_ELLIPTIC_HALF), restated: local_casimir_real is homogeneous,     *)
(* commutes with left translations, keeps the bi-weight and is additive on   *)
(* smooth compactly supported functions.                                     *)

let CR_ABEL_CASR_DDC = prove
 (`!(c:complex) (p:real^1->complex) (a:real^1).
     (if (\t. c * p t) differentiable at a
      then vector_derivative (\t. c * p t) (at a) else Cx(&0)) =
     c * (if p differentiable at a then vector_derivative p (at a)
          else Cx(&0))`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `c = Cx(&0)` THENL
   [ASM_REWRITE_TAC[COMPLEX_MUL_LZERO; DIFFERENTIABLE_CONST;
                    VECTOR_DERIVATIVE_CONST_AT; COMPLEX_VEC_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(d:complex) (q:real^1->complex). q differentiable at a
      ==> (\t. d * q t) differentiable at a /\
          vector_derivative (\t. d * q t) (at a) =
          d * vector_derivative q (at a)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[VECTOR_DERIVATIVE_WORKS] THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`( * ):complex->complex->complex`; `\t:real^1.
        (d:complex)`;
                   `q:real^1->complex`; `vec 0:complex`;
                   `vector_derivative (q:real^1->complex) (at a)`; `a:real^1`]
           HAS_VECTOR_DERIVATIVE_BILINEAR_AT) THEN
    ASM_REWRITE_TAC[HAS_VECTOR_DERIVATIVE_CONST; BILINEAR_COMPLEX_MUL] THEN
    REWRITE_TAC[COMPLEX_VEC_0; COMPLEX_MUL_LZERO; COMPLEX_ADD_RID] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `vector_derivative (\t. d * (q:real^1->complex) t) (at a) =
                  d * vector_derivative q (at a)` ASSUME_TAC THENL
     [MATCH_MP_TAC VECTOR_DERIVATIVE_AT THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_CASES_TAC `(p:real^1->complex) differentiable at a` THEN
  ASM_SIMP_TAC[COMPLEX_MUL_RZERO] THEN
  SUBGOAL_THEN `~((\t. c * (p:real^1->complex) t) differentiable at a)`
    (fun th -> REWRITE_TAC[th]) THEN
  DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`inv(c:complex)`; `\t. c * (p:real^1->complex)
      t`])
  THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[COMPLEX_MUL_ASSOC; COMPLEX_MUL_LINV; COMPLEX_MUL_LID; ETA_AX]);;

let CR_ABEL_CASR_CMUL = prove
 (`!(c:complex) (q:real^2^2->complex) (g:real^2^2).
     local_casimir_real (\x. c * q x) g = c * local_casimir_real q g`,
  REPEAT GEN_TAC THEN REWRITE_TAC[local_casimir_real] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN BETA_TAC THEN
  REWRITE_TAC[CR_ABEL_CASR_DDC] THEN CONV_TAC COMPLEX_RING);;

let CR_ABEL_CASR_LEFT = prove
 (`!(q:real^2^2->complex) (A:real^2^2) (g:real^2^2).
     local_casimir_real (\x. q(A ** x)) g = local_casimir_real q (A ** g)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[local_casimir_real] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN BETA_TAC THEN
  REWRITE_TAC[MATRIX_MUL_ASSOC]);;

let CR_ABEL_CASR_BI_WEIGHT =
  let R1 = prove
   (`!x:real^2^2. x ** ring_mat2 (&1) (&0) (&0) (&1) = x`,
    SIMP_TAC[CART_EQ; matrix_mul; LAMBDA_BETA; DIMINDEX_2; FORALL_2; SUM_2;
             RING_MAT2_COMPONENT] THEN REAL_ARITH_TAC) in
  let RM = prove
   (`!(s:real) (t:real) (y:real^2^2).
       ring_mat2 (cos s) (sin s) (--(sin s)) (cos s) ** y **
       ring_mat2 (cos t) (sin t) (--(sin t)) (cos t) =
       ring_mat2 (cos(s + t)) (sin(s + t)) (--(sin(s + t))) (cos(s + t)) **
       (ring_mat2 (cos(--t)) (sin(--t)) (--(sin(--t))) (cos(--t)) ** y **
        ring_mat2 (cos(--t)) (--(sin(--t))) (sin(--t)) (cos(--t)))`,
    REPEAT GEN_TAC THEN
    SIMP_TAC[CART_EQ; matrix_mul; LAMBDA_BETA; DIMINDEX_2; FORALL_2; SUM_2;
             RING_MAT2_COMPONENT; SIN_NEG; COS_NEG; SIN_ADD; COS_ADD] THEN
    MP_TAC(SPEC `t:real` SIN_CIRCLE) THEN
    REPEAT CONJ_TAC THEN CONV_TAC REAL_RING) in
  prove
   (`!(m:num) (h:real^2^2->complex) (lam:complex).
       smooth_compact_gl2r h /\ so2_bi_weight m h
       ==> so2_bi_weight m (\g. local_casimir_real h g - lam * h g)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!(s:real) (z:real^2^2).
        local_casimir_real h
          (ring_mat2 (cos s) (sin s) (--(sin s)) (cos s) ** z) =
        cexp(ii * Cx(&m * s)) * local_casimir_real h z`
    ASSUME_TAC THENL
     [REPEAT GEN_TAC THEN ONCE_REWRITE_TAC[GSYM CR_ABEL_CASR_LEFT] THEN
      SUBGOAL_THEN
       `(\x. (h:real^2^2->complex)
               (ring_mat2 (cos s) (sin s) (--(sin s)) (cos s) ** x)) =
        (\x. cexp(ii * Cx(&m * s)) * h x)` SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:real^2^2` THEN
        FIRST_ASSUM(MP_TAC o SPECL [`s:real`; `&0:real`; `x:real^2^2`] o
          REWRITE_RULE[so2_bi_weight]) THEN
        REWRITE_TAC[SIN_0; COS_0; REAL_NEG_0; REAL_ADD_RID; R1];
        REWRITE_TAC[CR_ABEL_CASR_CMUL]];
      ALL_TAC] THEN
    POP_ASSUM(LABEL_TAC "L") THEN
    SUBGOAL_THEN `so2_conj_invariant (local_casimir_real h)` (LABEL_TAC "C")
    THENL
     [MATCH_MP_TAC SO2_CONJ_INVARIANT_LOCAL_CASIMIR_REAL THEN
      EXISTS_TAC `\z:real^4. (h:real^2^2->complex)
                     (ring_mat2 (z$1) (z$2) (z$3) (z$4))` THEN
      BETA_TAC THEN ASM_SIMP_TAC[SMOOTH_COMPACT_GL2R_UNIV] THEN
      ASM_MESON_TAC[SO2_BI_WEIGHT_CONJ_INVARIANT];
      ALL_TAC] THEN
    REWRITE_TAC[so2_bi_weight] THEN
    MAP_EVERY X_GEN_TAC [`s:real`; `t:real`; `y:real^2^2`] THEN BETA_TAC THEN
    UNDISCH_THEN `so2_bi_weight m (h:real^2^2->complex)`
      (fun th -> REWRITE_TAC[REWRITE_RULE[so2_bi_weight] th]) THEN
    ONCE_REWRITE_TAC[RM] THEN
    REMOVE_THEN "L" (fun th -> ONCE_REWRITE_TAC[th]) THEN
    USE_THEN "C" (fun th -> REWRITE_TAC[REWRITE_RULE[so2_conj_invariant] th])
    THEN CONV_TAC COMPLEX_RING);;

let CR_ABEL_CASR_ADD =
  let FD_ADD = prove
   (`!(A:real^4->complex) (B:real^4->complex) (y:real^4) (v:real^4).
       A differentiable (at y) /\ B differentiable (at y)
       ==> frechet_derivative (\z. A z + B z) (at y) v =
           frechet_derivative A (at y) v + frechet_derivative B (at y) v`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`A:real^4->complex`;
                   `frechet_derivative (A:real^4->complex) (at y)`;
                   `B:real^4->complex`;
                   `frechet_derivative (B:real^4->complex) (at y)`;
                   `at (y:real^4)`] HAS_DERIVATIVE_ADD) THEN
    ASM_REWRITE_TAC[GSYM FRECHET_DERIVATIVE_WORKS] THEN
    DISCH_THEN(MP_TAC o MATCH_MP FRECHET_DERIVATIVE_AT) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[GSYM th])) in
  let CASR_SMOOTH_DIFFERENTIABLE = prove
   (`!(A:real^4->complex) (y:real^4).
       smooth_on (:real^4) A ==> A differentiable (at y)`,
    MESON_TAC[SMOOTH_ON_IMP_DIFFERENTIABLE_AT; OPEN_UNIV; IN_UNIV]) in
  prove
   (`!(f0:real^2^2->complex) (f1:real^2^2->complex) (g:real^2^2).
       smooth_compact_gl2r f0 /\ smooth_compact_gl2r f1
       ==> local_casimir_real (\x. f0 x + f1 x) g =
           local_casimir_real f0 g + local_casimir_real f1 g`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `?y:real^4. g = ring_mat2 (y$1) (y$2) (y$3) (y$4)`
      (X_CHOOSE_THEN `y:real^4` SUBST1_TAC) THENL
     [EXISTS_TAC `vector[(g:real^2^2)$1$1; g$1$2; g$2$1; g$2$2]:real^4` THEN
      SIMP_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_4; RING_MAT2_COMPONENT];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`f0:real^2^2->complex`; `f1:real^2^2->complex`]
      SMOOTH_COMPACT_GL2R_ADD) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    REPEAT(FIRST_X_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
        SMOOTH_COMPACT_GL2R_UNIV))
    THEN RULE_ASSUM_TAC BETA_RULE THEN
    MP_TAC(ISPECL [`\x. (f0:real^2^2->complex) x + (f1:real^2^2->complex) x`;
      `\z:real^4. (f0:real^2^2->complex) (ring_mat2 (z$1) (z$2) (z$3) (z$4)) +
          (f1:real^2^2->complex) (ring_mat2 (z$1) (z$2) (z$3) (z$4))`;
      `\z:real^4. frechet_derivative (\z:real^4. (f0:real^2^2->complex)
          (ring_mat2 (z$1) (z$2) (z$3) (z$4)) +
          (f1:real^2^2->complex) (ring_mat2 (z$1) (z$2) (z$3) (z$4))) (at z)
         (vector [z$1; --(z$2); z$3; --(z$4)])`;
      `\z:real^4. frechet_derivative (\z:real^4. frechet_derivative
          (\z:real^4. (f0:real^2^2->complex) (ring_mat2 (z$1) (z$2) (z$3)
              (z$4)) +
          (f1:real^2^2->complex) (ring_mat2 (z$1) (z$2) (z$3) (z$4))) (at z)
         (vector [z$1; --(z$2); z$3; --(z$4)])) (at z)
         (vector [z$1; --(z$2); z$3; --(z$4)])`;
      `\z:real^4. frechet_derivative (\z:real^4. (f0:real^2^2->complex)
          (ring_mat2 (z$1) (z$2) (z$3) (z$4)) +
          (f1:real^2^2->complex) (ring_mat2 (z$1) (z$2) (z$3) (z$4))) (at z)
         (vector [z$2; &0; z$4; &0])`;
      `\z:real^4. frechet_derivative (\z:real^4. frechet_derivative
          (\z:real^4. (f0:real^2^2->complex) (ring_mat2 (z$1) (z$2) (z$3)
              (z$4)) +
          (f1:real^2^2->complex) (ring_mat2 (z$1) (z$2) (z$3) (z$4))) (at z)
         (vector [z$2; &0; z$4; &0])) (at z)
         (vector [&0; z$1; &0; z$3])`;
      `y:real^4`] LOCAL_CASIMIR_REAL_RING_MAT2) THEN
    BETA_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`f0:real^2^2->complex`;
      `\z:real^4. (f0:real^2^2->complex) (ring_mat2 (z$1) (z$2) (z$3) (z$4))`;
      `\z:real^4. frechet_derivative (\z:real^4. (f0:real^2^2->complex)
          (ring_mat2 (z$1) (z$2) (z$3) (z$4))) (at z)
         (vector [z$1; --(z$2); z$3; --(z$4)])`;
      `\z:real^4. frechet_derivative (\z:real^4. frechet_derivative
          (\z:real^4. (f0:real^2^2->complex) (ring_mat2 (z$1) (z$2) (z$3)
              (z$4))) (at z)
         (vector [z$1; --(z$2); z$3; --(z$4)])) (at z)
         (vector [z$1; --(z$2); z$3; --(z$4)])`;
      `\z:real^4. frechet_derivative (\z:real^4. (f0:real^2^2->complex)
          (ring_mat2 (z$1) (z$2) (z$3) (z$4))) (at z)
         (vector [z$2; &0; z$4; &0])`;
      `\z:real^4. frechet_derivative (\z:real^4. frechet_derivative
          (\z:real^4. (f0:real^2^2->complex) (ring_mat2 (z$1) (z$2) (z$3)
              (z$4))) (at z)
         (vector [z$2; &0; z$4; &0])) (at z)
         (vector [&0; z$1; &0; z$3])`;
      `y:real^4`] LOCAL_CASIMIR_REAL_RING_MAT2) THEN
    BETA_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`f1:real^2^2->complex`;
      `\z:real^4. (f1:real^2^2->complex) (ring_mat2 (z$1) (z$2) (z$3) (z$4))`;
      `\z:real^4. frechet_derivative (\z:real^4. (f1:real^2^2->complex)
          (ring_mat2 (z$1) (z$2) (z$3) (z$4))) (at z)
         (vector [z$1; --(z$2); z$3; --(z$4)])`;
      `\z:real^4. frechet_derivative (\z:real^4. frechet_derivative
          (\z:real^4. (f1:real^2^2->complex) (ring_mat2 (z$1) (z$2) (z$3)
              (z$4))) (at z)
         (vector [z$1; --(z$2); z$3; --(z$4)])) (at z)
         (vector [z$1; --(z$2); z$3; --(z$4)])`;
      `\z:real^4. frechet_derivative (\z:real^4. (f1:real^2^2->complex)
          (ring_mat2 (z$1) (z$2) (z$3) (z$4))) (at z)
         (vector [z$2; &0; z$4; &0])`;
      `\z:real^4. frechet_derivative (\z:real^4. frechet_derivative
          (\z:real^4. (f1:real^2^2->complex) (ring_mat2 (z$1) (z$2) (z$3)
              (z$4))) (at z)
         (vector [z$2; &0; z$4; &0])) (at z)
         (vector [&0; z$1; &0; z$3])`;
      `y:real^4`] LOCAL_CASIMIR_REAL_RING_MAT2) THEN
    BETA_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`\z:real^4. (f0:real^2^2->complex) (ring_mat2 (z$1) (z$2)
        (z$3) (z$4))`; `&1:real`; `-- &1:real`; `&1:real`; `-- &1:real`; `1`;
            `2`; `3`; `4`]
      SMOOTH_COMPACT_LINEAR_FIELD_4) THEN
    MP_TAC(ISPECL [`\z:real^4. (f1:real^2^2->complex) (ring_mat2 (z$1) (z$2)
        (z$3) (z$4))`; `&1:real`; `-- &1:real`; `&1:real`; `-- &1:real`; `1`;
            `2`; `3`; `4`]
      SMOOTH_COMPACT_LINEAR_FIELD_4) THEN
    MP_TAC(ISPECL [`\z:real^4. (f0:real^2^2->complex) (ring_mat2 (z$1) (z$2)
        (z$3) (z$4))`; `&1:real`; `&0:real`; `&1:real`; `&0:real`; `2`; `1`;
            `4`; `1`]
      SMOOTH_COMPACT_LINEAR_FIELD_4) THEN
    MP_TAC(ISPECL [`\z:real^4. (f1:real^2^2->complex) (ring_mat2 (z$1) (z$2)
        (z$3) (z$4))`; `&1:real`; `&0:real`; `&1:real`; `&0:real`; `2`; `1`;
            `4`; `1`]
      SMOOTH_COMPACT_LINEAR_FIELD_4) THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[REAL_MUL_LID; REAL_MUL_LNEG; REAL_MUL_LZERO] THEN
    REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[FD_ADD; CASR_SMOOTH_DIFFERENTIABLE] THEN CONV_TAC
        COMPLEX_RING);;

(* local_casimir_real f vanishes on det <= 0 if f does: the three curves     *)
(* of the definition have determinant 1.                                     *)

let CR_ABEL_CASR_DET_NONPOS = prove
 (`!(f:real^2^2->complex).
     (!x:real^2^2. det x <= &0 ==> f x = Cx(&0))
     ==> !x:real^2^2. det x <= &0 ==> local_casimir_real f x = Cx(&0)`,
  GEN_TAC THEN DISCH_THEN(LABEL_TAC "van") THEN
  SUBGOAL_THEN
   `(!s:real. det(ring_mat2 (exp s) (&0) (&0) (exp(--s)):real^2^2) = &1) /\
    (!s:real. det(ring_mat2 (&1) s (&0) (&1):real^2^2) = &1) /\
    (!s:real. det(ring_mat2 (&1) (&0) s (&1):real^2^2) = &1)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[DET_2; RING_MAT2_COMPONENT; GSYM REAL_EXP_ADD;
                REAL_ADD_RINV; REAL_EXP_0] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!(y:real^2^2) (s:real).
       det y <= &0
       ==> (\t:real^1. (f:real^2^2->complex)
               ((y ** ring_mat2 (exp s) (&0) (&0) (exp(--s))) **
                ring_mat2 (exp(drop t)) (&0) (&0) (exp(--drop t)))) =
           (\t. Cx(&0))) /\
    (!(y:real^2^2) (s:real).
       det y <= &0
       ==> (\t:real^1. (f:real^2^2->complex)
               ((y ** ring_mat2 (&1) s (&0) (&1)) **
                ring_mat2 (&1) (&0) (drop t) (&1))) =
           (\t. Cx(&0))) /\
    (!(y:real^2^2).
       det y <= &0
       ==> (\t:real^1. (f:real^2^2->complex)
               (y ** ring_mat2 (exp(drop t)) (&0) (&0) (exp(--drop t)))) =
           (\t. Cx(&0)))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `t:real^1` THEN
    USE_THEN "van" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[DET_MUL; REAL_MUL_RID];
    ALL_TAC] THEN
  X_GEN_TAC `x:real^2^2` THEN DISCH_TAC THEN
  REWRITE_TAC[local_casimir_real] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN BETA_TAC THEN
  ASM_SIMP_TAC[VECTOR_DERIVATIVE_CONST_AT; COMPLEX_VEC_0; COND_ID] THEN
  REWRITE_TAC[VECTOR_DERIVATIVE_CONST_AT; COMPLEX_VEC_0; COND_ID;
              COMPLEX_MUL_RZERO; COMPLEX_SUB_REFL; COMPLEX_ADD_LID;
              COMPLEX_NEG_0]);;

(* (C): by the split half of the Casimir matching of archcasimirmatch.ml     *)
(* (RT2_K5_V_SPLIT_HALF at lam = 0) the pair of the Casimir images of b0 ph  *)
(* and b1 ph has the split transform of local_casimir_hol ph; then           *)
(* CR_BC_FORCED on det > 0, and both sides vanish on det <= 0.               *)

let CR_ABEL_BC_CASIMIR_BOTH = prove
 (`!(ph:complex^2^2->complex).
     smooth_compact_gl2c ph /\ su2_bi_invariant ph
     ==> cbd_real_bc 0 (local_casimir_hol ph) =
         local_casimir_real (cbd_real_bc 0 ph) /\
         cbd_real_bc 1 (local_casimir_hol ph) =
         local_casimir_real (cbd_real_bc 1 ph)`,
  GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`0`; `ph:complex^2^2->complex`] CR_BC_CLASS) THEN
  MP_TAC(SPECL [`1`; `ph:complex^2^2->complex`] CR_BC_CLASS) THEN
  ASM_REWRITE_TAC[ARITH] THEN
  DISCH_THEN STRIP_ASSUME_TAC THEN DISCH_THEN STRIP_ASSUME_TAC THEN
  MP_TAC(SPECL [`ph:complex^2^2->complex`; `Cx(&0)`] MATCH_CASHOL_REGULAR) THEN
  ASM_REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_SUB_RZERO; ETA_AX] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`0`; `local_casimir_hol (ph:complex^2^2->complex)`]
    CR_BC_CLASS) THEN
  MP_TAC(SPECL [`1`; `local_casimir_hol (ph:complex^2^2->complex)`]
    CR_BC_CLASS) THEN
  ASM_REWRITE_TAC[ARITH] THEN
  DISCH_THEN STRIP_ASSUME_TAC THEN DISCH_THEN STRIP_ASSUME_TAC THEN
  MP_TAC(SPECL [`ph:complex^2^2->complex`; `cbd_real_bc 0 ph`;
                `cbd_real_bc 1 ph`; `Cx(&0)`] RT2_K5_V_SPLIT_HALF) THEN
  ASM_SIMP_TAC[CR_BC_SPLIT_SUM] THEN
  REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_SUB_RZERO; ETA_AX] THEN
  SUBGOAL_THEN
   `local_casimir_real (\x. cbd_real_bc 0 ph x + cbd_real_bc 1 ph x) =
    (\x. local_casimir_real (cbd_real_bc 0 ph) x +
         local_casimir_real (cbd_real_bc 1 ph) x)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN
    MATCH_MP_TAC CR_ABEL_CASR_ADD THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_TAC THEN
  MP_TAC(SPECL [`local_casimir_hol (ph:complex^2^2->complex)`;
                `local_casimir_real (cbd_real_bc 0 ph)`;
                `local_casimir_real (cbd_real_bc 1 ph)`] CR_BC_FORCED) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`cbd_real_bc 0 ph`; `Cx(&0)`] MATCH_CASR_SMOOTH_COMPACT) THEN
    MP_TAC(SPECL [`cbd_real_bc 1 ph`; `Cx(&0)`] MATCH_CASR_SMOOTH_COMPACT) THEN
    MP_TAC(SPECL [`0`; `cbd_real_bc 0 ph`; `Cx(&0)`]
      CR_ABEL_CASR_BI_WEIGHT) THEN
    MP_TAC(SPECL [`1`; `cbd_real_bc 1 ph`; `Cx(&0)`]
      CR_ABEL_CASR_BI_WEIGHT) THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_SUB_RZERO; ETA_AX] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
  REWRITE_TAC[AND_FORALL_THM] THEN X_GEN_TAC `x:real^2^2` THEN
  ASM_CASES_TAC `&0 < det(x:real^2^2)` THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[REAL_NOT_LT]) THEN
  ASM_SIMP_TAC[CR_ABEL_CASR_DET_NONPOS]);;

let CR_BC_CASIMIR = prove
 (`!(m:num) (ph:complex^2^2->complex).
     (m = 0 \/ m = 1) /\ smooth_compact_gl2c ph /\ su2_bi_invariant ph
     ==> cbd_real_bc m (local_casimir_hol ph) =
         local_casimir_real (cbd_real_bc m ph)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(MP_TAC o MATCH_MP CR_ABEL_BC_CASIMIR_BOTH) THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC) THEN SIMP_TAC[]);;

the_interface := cbd_real_abel_saved_interface;;
