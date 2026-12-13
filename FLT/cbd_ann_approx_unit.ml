(* ========================================================================= *)
(* Langlands-Tunnell, the annihilator: an approximate unit of the            *)
(* archimedean algebra over a number field without real places (a leaf of    *)
(* the proof of ANN_SELBERG of FLT/cbd_ann_selberg.ml).                      *)
(*                                                                           *)
(* ARCH_ALGEBRA_APPROXIMATE_UNIT: for a number field k without real places   *)
(* there are elements en n of cbd_arch_algebra k (cbd_ktypes k) and complex  *)
(* numbers cn n, not 0, such that for every continuous function hf on GL2 of *)
(* the adeles that is right invariant under the inclusions of the row        *)
(* isometries of determinant 1 at all infinite places, every h in GL2 of the *)
(* adeles and every continuous q on GL2 of the infinite adeles that vanishes *)
(* off a compact set:                                                        *)
(*   cbd_arch_conv k (en n) hf h / cn n --> hf h,                            *)
(*   cbd_arch_conv k q (cbd_arch_conv k (en n) hf) h / cn n                  *)
(*     --> cbd_arch_conv k q hf h.                                           *)
(*                                                                           *)
(* The proof. The distance function rr c = |det c - 1|^2 + (inv_frob_sq c -  *)
(* 2)^2 on the complex 2 x 2 matrices vanishes exactly on SU(2) (COMPLEX_    *)
(* ROW_ISOMETRY_DET_1_INV_FROB_SQ) and is invariant under SU(2) on both      *)
(* sides. The bump of radius d is c |-> E(d - rr c), E t = exp(--inv t) for  *)
(* t > 0 and 0 otherwise: smooth of compact support on GL2(C) for d <= 1/2   *)
(* (SMOOTH_ON_REAL_COMPOSE_CLASS, CBDAPX_BUMP_EXISTS). en n is the pure      *)
(* tensor of the bumps of radius inv(&n + &2) at all places; it is in the    *)
(* algebra by the statement LS_ARCH_TENSOR_SU2 of FLT/cbd_split_tensors.ml;  *)
(* cn n is its integral, positive                                            *)
(* (HAAR_MEASURE_REAL_INTEGRAL_POS_LT_COMPACT; CBDAPX_UNIT_DATA).            *)
(* An element of GL2 of the infinite adeles whose components at all places   *)
(* are in SU(2) is a product of inclusions of such matrices (ARCH_INF_GL_    *)
(* INCL_AT_ASSEMBLE of FLT/convantiinvol.ml), so hf is invariant under       *)
(* it                                                                        *)
(* (CBDAPX_SU2_COMPONENTS_INVARIANT). By the finite intersection property on *)
(* the product of a compact set ch of GL2 of the adeles and the common       *)
(* compact support of the en n (COMPACT_IN_DECREASING_CLOSED_SUBSET_OPEN),   *)
(* hf(h * y) - hf h is uniformly small for h in ch and y in the support of   *)
(* en n, n large (CBDAPX_UNIFORM); the quotient minus hf h is the average of *)
(* these differences against en n (CBDAPX_UNIT_ESTIMATE). The second limit   *)
(* is the first one, uniform on the compact image of the support of q, under *)
(* the integral (CBDAPX_CONV_DIFFERENCE); it uses that cbd_arch_conv k (en   *)
(* n) hf is continuous: the statement ARCH_CONV_CONTINUOUS of                *)
(* FLT/cbd_ann_smear.ml.                                                     *)
(*                                                                           *)
(* The file uses LS_ARCH_TENSOR_SU2 (FLT/cbd_split_tensors.ml);              *)
(* ARCH_CONV_CONTINUOUS (FLT/cbd_ann_smear.ml). Needs lines:                 *)
(* FLT/cbd_defs.ml and FLT/cbd_real_casimir.ml (general lemmas on            *)
(* cbd_arch_conv; its needs lines bring FLT/convantiinvol.ml and             *)
(* FLT/spectralcuspintegral.ml). The numeral priorities are pinned for       *)
(* the text and the interface is restored at the end; two type abbreviations *)
(* (cbdapx_ag, cbdapx_ig: the types of the 2 x 2 matrices over the adeles    *)
(* and over the infinite adeles of a ring on the type A) are used for the    *)
(* text and removed at the end.                                              *)
(* ========================================================================= *)

let cbd_ann_approx_unit_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/cbd_defs.ml";;
type_invention_error := false;;
needs "FLT/cbd_real_casimir.ml";;
(* ARCH_CONV_CONTINUOUS.                                                     *)
type_invention_error := false;;
needs "FLT/cbd_ann_smear.ml";;
(* LS_ARCH_TENSOR_SU2.                                                       *)
type_invention_error := false;;
needs "FLT/cbd_split_tensors.ml";;
type_invention_error := true;;

let cbd_ann_approx_unit_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

new_type_abbrev("cbdapx_ag",
 `:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`);;
new_type_abbrev("cbdapx_ig",`:((A->complex)->complex)^2^2`);;

(* ========================================================================= *)
(* PART 1. General lemmas.                                                   *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Smoothness by an inductive class with composition (the pattern of         *)
(* SMOOTH_ON_DOT_SELF_CLASS of FLT/cinfinity.ml, where the inner             *)
(* function is a + b * (x dot x)): if e k has the real derivative e (k + 2)  *)
(* - &k * e (k + 1) everywhere, then every member of the smallest class P of *)
(* functions real^N -> complex that contains the coordinates Cx(x$i) and the *)
(* constants and is closed under +, -, *, under f |-> Cx(Re f) and under     *)
(* f |-> Cx(e k (Re f)) is smooth (by rule induction the class is closed     *)
(* under the partials in the basis directions).                              *)
(* ------------------------------------------------------------------------- *)

let SMOOTH_ON_REAL_COMPOSE_CLASS = prove
 (`!e (P:(real^N->complex)->bool).
      (!k t. (e k has_real_derivative (e (k + 2) t - &k * e (k + 1) t))
             (atreal t)) /\
      (!f. P f <=>
           !Q. (!i. Q (\x. Cx(x$i))) /\
               (!c. Q (\x. c)) /\
               (!f u. Q f /\ Q u ==> Q (\x. f x + u x)) /\
               (!f u. Q f /\ Q u ==> Q (\x. f x - u x)) /\
               (!f u. Q f /\ Q u ==> Q (\x. f x * u x)) /\
               (!f. Q f ==> Q (\x. Cx(Re(f x)))) /\
               (!k f. Q f ==> Q (\x. Cx(e k (Re(f x)))))
               ==> Q f)
      ==> !f. P f ==> smooth_on (:real^N) f`,
  let BIN_TAC =
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "hf") (LABEL_TAC "hg")) THEN
    X_GEN_TAC `Q:(real^N->complex)->bool` THEN DISCH_TAC THEN
    REMOVE_THEN "hf" (MP_TAC o SPEC `Q:(real^N->complex)->bool`) THEN
    REMOVE_THEN "hg" (MP_TAC o SPEC `Q:(real^N->complex)->bool`) THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN ASM_SIMP_TAC[]
  and UN_TAC =
    REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "hf") THEN
    X_GEN_TAC `Q:(real^N->complex)->bool` THEN DISCH_TAC THEN
    REMOVE_THEN "hf" (MP_TAC o SPEC `Q:(real^N->complex)->bool`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_SIMP_TAC[]
  and CLOSE_TAC =
    REPEAT((FIRST_ASSUM MATCH_ACCEPT_TAC ORELSE FIRST_ASSUM MATCH_MP_TAC)
           THEN REPEAT CONJ_TAC) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "P")) THEN
  SUBGOAL_THEN
   `(!i. P (\x:real^N. Cx(x$i))) /\
    (!c. P (\x:real^N. c)) /\
    (!f u. P f /\ P u ==> P (\x:real^N. f x + u x)) /\
    (!f u. P f /\ P u ==> P (\x:real^N. f x - u x)) /\
    (!f u. P f /\ P u ==> P (\x:real^N. f x * u x)) /\
    (!f. P f ==> P (\x:real^N. Cx(Re(f x)))) /\
    (!k f. P f ==> P (\x:real^N. Cx((e:num->real->real) k (Re(f x)))))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN USE_THEN "P" (fun th -> REWRITE_TAC[th]) THENL
     [MESON_TAC[]; MESON_TAC[]; BIN_TAC; BIN_TAC; BIN_TAC; UN_TAC; UN_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f:real^N->complex. P f ==>
      P f /\
      ?f'. (!x. (f has_derivative f' x) (at x)) /\
           (!i. 1 <= i /\ i <= dimindex(:N) ==> P (\x. f' x (basis i)))`
  ASSUME_TAC THENL
   [REMOVE_THEN "P" (fun th ->
      GEN_REWRITE_TAC (BINDER_CONV o LAND_CONV) [th]) THEN
    GEN_TAC THEN
    DISCH_THEN(MP_TAC o SPEC
     `\f:real^N->complex. P f /\
      ?f'. (!x. (f has_derivative f' x) (at x)) /\
           (!i. 1 <= i /\ i <= dimindex(:N) ==> P (\x. f' x (basis i)))`) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
     [X_GEN_TAC `i:num` THEN ASM_REWRITE_TAC[] THEN
      EXISTS_TAC `\x:real^N h:real^N. Cx(h$i)` THEN ASM_REWRITE_TAC[] THEN
      GEN_TAC THEN MATCH_MP_TAC HAS_DERIVATIVE_LINEAR THEN
      REWRITE_TAC[linear; VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT; CX_ADD;
                  CX_MUL; COMPLEX_CMUL];
      X_GEN_TAC `c:complex` THEN ASM_REWRITE_TAC[] THEN
      EXISTS_TAC `\x:real^N h:real^N. vec 0:complex` THEN
      ASM_REWRITE_TAC[HAS_DERIVATIVE_CONST];
      MAP_EVERY X_GEN_TAC [`f:real^N->complex`; `u:real^N->complex`] THEN
      DISCH_THEN(CONJUNCTS_THEN2
       (CONJUNCTS_THEN2 ASSUME_TAC
         (X_CHOOSE_THEN `f':real^N->real^N->complex` STRIP_ASSUME_TAC))
       (CONJUNCTS_THEN2 ASSUME_TAC
         (X_CHOOSE_THEN `u':real^N->real^N->complex` STRIP_ASSUME_TAC))) THEN
      CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      EXISTS_TAC `\x:real^N h:real^N.
                 (f':real^N->real^N->complex) x h + u' x h` THEN
      REWRITE_TAC[] THEN CONJ_TAC THENL
       [GEN_TAC THEN MATCH_MP_TAC HAS_DERIVATIVE_ADD THEN
        ASM_REWRITE_TAC[ETA_AX];
        REPEAT STRIP_TAC THEN CLOSE_TAC];
      MAP_EVERY X_GEN_TAC [`f:real^N->complex`; `u:real^N->complex`] THEN
      DISCH_THEN(CONJUNCTS_THEN2
       (CONJUNCTS_THEN2 ASSUME_TAC
         (X_CHOOSE_THEN `f':real^N->real^N->complex` STRIP_ASSUME_TAC))
       (CONJUNCTS_THEN2 ASSUME_TAC
         (X_CHOOSE_THEN `u':real^N->real^N->complex` STRIP_ASSUME_TAC))) THEN
      CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      EXISTS_TAC `\x:real^N h:real^N.
                 (f':real^N->real^N->complex) x h - u' x h` THEN
      REWRITE_TAC[] THEN CONJ_TAC THENL
       [GEN_TAC THEN MATCH_MP_TAC HAS_DERIVATIVE_SUB THEN
        ASM_REWRITE_TAC[ETA_AX];
        REPEAT STRIP_TAC THEN CLOSE_TAC];
      MAP_EVERY X_GEN_TAC [`f:real^N->complex`; `u:real^N->complex`] THEN
      DISCH_THEN(CONJUNCTS_THEN2
       (CONJUNCTS_THEN2 ASSUME_TAC
         (X_CHOOSE_THEN `f':real^N->real^N->complex` STRIP_ASSUME_TAC))
       (CONJUNCTS_THEN2 ASSUME_TAC
         (X_CHOOSE_THEN `u':real^N->real^N->complex` STRIP_ASSUME_TAC))) THEN
      CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      EXISTS_TAC `\x:real^N h:real^N.
                 (f:real^N->complex) x * u' x h + f' x h * u x` THEN
      REWRITE_TAC[] THEN CONJ_TAC THENL
       [X_GEN_TAC `x:real^N` THEN
        MP_TAC(ISPECL [`( * ):complex->complex->complex`; `f:real^N->complex`;
                       `u:real^N->complex`; `(f':real^N->real^N->complex) x`;
                       `(u':real^N->real^N->complex) x`; `x:real^N`]
                      HAS_DERIVATIVE_BILINEAR_AT) THEN
        ASM_REWRITE_TAC[BILINEAR_COMPLEX_MUL];
        REPEAT STRIP_TAC THEN CLOSE_TAC];
      ALL_TAC;
      ALL_TAC] THENL
     [X_GEN_TAC `f:real^N->complex` THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `f':real^N->real^N->complex` STRIP_ASSUME_TAC)) THEN
      CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      EXISTS_TAC `\x:real^N h:real^N.
                    Cx(Re((f':real^N->real^N->complex) x h))` THEN
      REWRITE_TAC[] THEN CONJ_TAC THENL
       [X_GEN_TAC `x:real^N` THEN
        SUBGOAL_THEN
         `(\x:real^N. Cx(Re((f:real^N->complex) x))) = (\z. Cx(Re z)) o f`
        SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
        SUBGOAL_THEN
         `(\h:real^N. Cx(Re((f':real^N->real^N->complex) x h))) =
          (\z. Cx(Re z)) o f' x`
        SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
        MATCH_MP_TAC DIFF_CHAIN_AT THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC HAS_DERIVATIVE_LINEAR THEN
        REWRITE_TAC[linear; COMPLEX_CMUL; RE_ADD; RE_MUL_CX; CX_ADD; CX_MUL];
        REPEAT STRIP_TAC THEN CLOSE_TAC];
      MAP_EVERY X_GEN_TAC [`k:num`; `f:real^N->complex`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `f':real^N->real^N->complex` STRIP_ASSUME_TAC)) THEN
      CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      EXISTS_TAC
       `\x:real^N h:real^N.
          Cx(((e:num->real->real) (k + 2) (Re((f:real^N->complex) x)) -
              &k * e (k + 1) (Re(f x))) *
             Re((f':real^N->real^N->complex) x h))` THEN
      REWRITE_TAC[] THEN CONJ_TAC THENL
       [X_GEN_TAC `x:real^N` THEN
        MP_TAC(ISPECL
         [`(e:num->real->real) k`;
          `(e:num->real->real) (k + 2) (Re((f:real^N->complex) x)) -
           &k * e (k + 1) (Re(f x))`;
          `\x:real^N. Re((f:real^N->complex) x)`;
          `\h:real^N. Re((f':real^N->real^N->complex) x h)`;
          `x:real^N`] HAS_DERIVATIVE_CX_REAL_COMPOSE) THEN
        REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[] THEN
        SUBGOAL_THEN
         `(\x:real^N. lift(Re((f:real^N->complex) x))) =
          (\z. lift(Re z)) o f`
        SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
        SUBGOAL_THEN
         `(\h:real^N. lift(Re((f':real^N->real^N->complex) x h))) =
          (\z. lift(Re z)) o f' x`
        SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
        MATCH_MP_TAC DIFF_CHAIN_AT THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC HAS_DERIVATIVE_LINEAR THEN
        REWRITE_TAC[linear; COMPLEX_CMUL; RE_ADD; RE_MUL_CX; LIFT_ADD;
                    LIFT_CMUL];
        REPEAT STRIP_TAC THEN REWRITE_TAC[CX_MUL; CX_SUB] THEN CLOSE_TAC]];
    ALL_TAC] THEN
  X_GEN_TAC `f:real^N->complex` THEN DISCH_TAC THEN
  MATCH_MP_TAC SMOOTH_ON_INVARIANT_FAMILY THEN
  EXISTS_TAC `P:(real^N->complex)->bool` THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `u:real^N->complex` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `u:real^N->complex`) THEN
    ASM_REWRITE_TAC[differentiable] THEN SMT_TAC[];
    MAP_EVERY X_GEN_TAC [`u:real^N->complex`; `i:num`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `u:real^N->complex`) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `u':real^N->real^N->complex`
      STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `!x:real^N. frechet_derivative (u:real^N->complex) (at x) = u' x`
     (fun th -> REWRITE_TAC[th])
    THENL
     [GEN_TAC THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC FRECHET_DERIVATIVE_AT THEN ASM_REWRITE_TAC[];
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* Integrals: a nonnegative integrable function that is at least c > 0 on a  *)
(* set of finite measure that is not null has a positive integral (the       *)
(* lemma that FLT/haarquotient.ml, fundomain.ml and adelicinversion.ml       *)
(* prove locally); the norm of an integral is at most the integral of a      *)
(* majorant of the norm.                                                     *)
(* ------------------------------------------------------------------------- *)

let MEASURE_REAL_INTEGRAL_POS_LT_SUBSET = prove
 (`!(m:A measure_space) (f:A->real) u c.
     measure_real_integrable m f /\
     (!x. x IN measure_carrier m ==> &0 <= f x) /\
     u IN measure_finite m /\ u SUBSET measure_carrier m /\
     ~measure_null m u /\ &0 < c /\ (!x. x IN u ==> c <= f x)
     ==> &0 < measure_real_integral m f`,
  REPEAT STRIP_TAC THEN
  MP_TAC(BETA_RULE(ISPECL [`m:A measure_space`; `\x:A. x IN u`; `c:real`]
    MEASURE_REAL_INTEGRAL_CMUL_INDICATOR)) THEN
  SUBGOAL_THEN `{x:A | x IN measure_carrier m /\ x IN u} = u`
  SUBST1_TAC THENL [ASM SET_TAC[]; ASM_REWRITE_TAC[]] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `&0 < measure_value (m:A measure_space) u` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`m:A measure_space`; `u:A->bool`] MEASURE_VALUE_POS) THEN
    UNDISCH_TAC `~measure_null (m:A measure_space) u` THEN
    ASM_REWRITE_TAC[measure_null] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  TRANS_TAC REAL_LTE_TRANS `c * measure_value (m:A measure_space) u` THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[REAL_LT_MUL]; ALL_TAC] THEN
  FIRST_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN
  MATCH_MP_TAC MEASURE_REAL_INTEGRAL_LE_AE THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MEASURE_AE_TRIVIAL THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  BETA_TAC THEN COND_CASES_TAC THEN
  ASM_SIMP_TAC[REAL_MUL_RID; REAL_MUL_RZERO]);;

let MEASURE_INTEGRAL_NORM_LE_MAJORANT = prove
 (`!(m:A measure_space) (h:A->complex) (f:A->real).
     measure_integrable m h /\ measure_real_integrable m f /\
     (!x. x IN measure_carrier m ==> norm(h x) <= f x)
     ==> norm(measure_integral m h) <= measure_real_integral m f`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC REAL_LE_TRANS
   `measure_real_integral m (\x:A. norm((h:A->complex) x))` THEN
  ASM_SIMP_TAC[NORM_MEASURE_INTEGRAL_LE_INTEGRAL_NORM] THEN
  MATCH_MP_TAC MEASURE_REAL_INTEGRAL_LE_AE THEN
  ASM_SIMP_TAC[MEASURE_REAL_INTEGRABLE_NORM_OF_INTEGRABLE] THEN
  MATCH_MP_TAC MEASURE_AE_TRIVIAL THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The Haar integral of a nonnegative continuous function that vanishes off  *)
(* a compact set and is positive at some point is positive.                  *)
(* ------------------------------------------------------------------------- *)

let HAAR_MEASURE_REAL_INTEGRAL_POS_LT_COMPACT = prove
 (`!G top (m:A measure_space) (f:A->real) k z.
     haar_measure G top m /\
     continuous_map (top,euclideanreal) f /\
     (!x. x IN topspace top ==> &0 <= f x) /\
     compact_in top k /\
     (!x. x IN topspace top /\ ~(x IN k) ==> f x = &0) /\
     z IN topspace top /\ &0 < f z
     ==> &0 < measure_real_integral m f`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
  ABBREV_TAC `u = {x:A | x IN topspace top /\ f z / &2 < f x}` THEN
  SUBGOAL_THEN `open_in top (u:A->bool)` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPEC `(f:A->real) z / &2` o CONJUNCT1 o
      GEN_REWRITE_RULE I [CONTINUOUS_MAP_UPPER_LOWER_SEMICONTINUOUS_LT]) THEN
    EXPAND_TAC "u" THEN REWRITE_TAC[real_gt];
    ALL_TAC] THEN
  SUBGOAL_THEN `(z:A) IN u` ASSUME_TAC THENL
   [EXPAND_TAC "u" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `(u:A->bool) SUBSET k` ASSUME_TAC THENL
   [EXPAND_TAC "u" THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    X_GEN_TAC `x:A` THEN STRIP_TAC THEN
    ASM_CASES_TAC `(x:A) IN k` THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(f:A->real) z / &2 < f x` THEN
    ASM_SIMP_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(u:A->bool) IN measure_sets m` ASSUME_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT1 o CONJUNCT2 o
      GEN_REWRITE_RULE I [radon_measure]) THEN
    MATCH_MP_TAC OPEN_IMP_BOREL_IN THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(k:A->bool) IN measure_finite m` ASSUME_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o
      CONJUNCT2 o GEN_REWRITE_RULE I [radon_measure]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(u:A->bool) IN measure_finite m` ASSUME_TAC THENL
   [MATCH_MP_TAC MEASURE_FINITE_SUBSET THEN EXISTS_TAC `k:A->bool` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~measure_null m (u:A->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC HAAR_MEASURE_OPEN_POS THEN
    MAP_EVERY EXISTS_TAC [`G:A group`; `top:A topology`] THEN
    ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `measure_carrier (m:A measure_space) = topspace top`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MATCH_ACCEPT_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [radon_measure]);
    ALL_TAC] THEN
  SUBGOAL_THEN `measure_real_integrable m (f:A->real)` ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`G:A group`; `top:A topology`; `m:A measure_space`;
      `\x:A. Cx((f:A->real) x)`; `k:A->bool`]
     HAAR_MEASURE_INTEGRABLE_CONTINUOUS_COMPACT_SUPPORT) THEN
    ASM_SIMP_TAC[CONTINUOUS_MAP_CX; CX_INJ] THEN
    REWRITE_TAC[measure_integrable; DIMINDEX_2; FORALL_2] THEN
    REWRITE_TAC[GSYM RE_DEF; GSYM IM_DEF; RE_CX; IM_CX; ETA_AX] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC MEASURE_REAL_INTEGRAL_POS_LT_SUBSET THEN
  MAP_EVERY EXISTS_TAC [`u:A->bool`; `(f:A->real) z / &2`] THEN
  ASM_SIMP_TAC[REAL_HALF] THEN
  EXPAND_TAC "u" THEN SIMP_TAC[SUBSET; IN_ELIM_THM; REAL_LT_IMP_LE]);;

(* ------------------------------------------------------------------------- *)
(* Topology: a decreasing sequence of closed sets whose intersection meets   *)
(* a compact set c only inside an open set u meets c only inside u from some *)
(* index on (the finite intersection property).                              *)
(* ------------------------------------------------------------------------- *)

let COMPACT_IN_DECREASING_CLOSED_SUBSET_OPEN = prove
 (`!top (c:A->bool) u (t:num->A->bool).
     compact_in top c /\ open_in top u /\
     (!n. closed_in top (t n)) /\
     (!m n. m <= n ==> t n SUBSET t m) /\
     (!x. x IN c /\ (!n. x IN t n) ==> x IN u)
     ==> ?N. !x. x IN c /\ x IN t N ==> x IN u`,
  REPEAT STRIP_TAC THEN
  REFUTE_THEN(LABEL_TAC "neg" o
    REWRITE_RULE[NOT_EXISTS_THM; NOT_FORALL_THM; NOT_IMP]) THEN
  FIRST_ASSUM(MP_TAC o
    SPEC `IMAGE (\n. (t:num->A->bool) n DIFF u) (:num)` o CONJUNCT2 o
    GEN_REWRITE_RULE I [COMPACT_IN_FIP]) THEN
  MATCH_MP_TAC(TAUT `p /\ ~q ==> (p ==> q) ==> F`) THEN CONJ_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[FORALL_IN_IMAGE; IN_UNIV] THEN GEN_TAC THEN
      MATCH_MP_TAC CLOSED_IN_DIFF THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[FORALL_FINITE_SUBSET_IMAGE; SUBSET_UNIV] THEN
    X_GEN_TAC `s:num->bool` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `\n:num. n` o
      MATCH_MP UPPER_BOUND_FINITE_SET) THEN
    REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN
    REMOVE_THEN "neg" (MP_TAC o SPEC `N:num`) THEN
    DISCH_THEN(X_CHOOSE_THEN `x:A` STRIP_ASSUME_TAC) THEN
    REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN EXISTS_TAC `x:A` THEN
    ASM_REWRITE_TAC[IN_INTER; IN_INTERS; FORALL_IN_IMAGE; IN_DIFF] THEN
    X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(t:num->A->bool) N SUBSET t n` MP_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ASM SET_TAC[]];
    REWRITE_TAC[EXTENSION; IN_INTER; IN_INTERS; FORALL_IN_IMAGE; IN_UNIV;
                IN_DIFF; NOT_IN_EMPTY] THEN
    ASM_MESON_TAC[]]);;

(* The set where a family of continuous real functions is at most a is       *)
(* closed.                                                                   *)

let CLOSED_IN_FORALL_REAL_LE = prove
 (`!top (f:K->A->real) a s.
     (!w. w IN s ==> continuous_map (top,euclideanreal) (f w))
     ==> closed_in top {x | x IN topspace top /\ !w. w IN s ==> f w x <= a}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `{x:A | x IN topspace top /\ !w:K. w IN s ==> f w x <= a} =
    INTERS (topspace top INSERT
            IMAGE (\w. {x | x IN topspace top /\ f w x <= a}) s)`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_INTERS; FORALL_IN_INSERT; FORALL_IN_IMAGE;
                IN_ELIM_THM] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC CLOSED_IN_INTERS THEN
  REWRITE_TAC[NOT_INSERT_EMPTY; FORALL_IN_INSERT; FORALL_IN_IMAGE;
              CLOSED_IN_TOPSPACE] THEN
  X_GEN_TAC `w:K` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `w:K`) THEN ASM_REWRITE_TAC[] THEN
  SIMP_TAC[CONTINUOUS_MAP_UPPER_LOWER_SEMICONTINUOUS_LE]);;

(* ------------------------------------------------------------------------- *)
(* A complex 2 x 2 matrix [p q; r s] of determinant 1 whose entries have     *)
(* squares of norms adding up to 2 is a row isometry (so it is in SU(2)):    *)
(* |s - cnj p|^2 + |r + cnj q|^2 = 2 - 2 Re(p s - q r) = 0.                  *)
(* ------------------------------------------------------------------------- *)

let COMPLEX_ROW_ISOMETRY_DET_1_INV_FROB_SQ = prove
 (`!c:complex^2^2.
     ring_matrix_det complex_ring c = Cx(&1) /\ inv_frob_sq c = &2
     ==> complex_row_isometry c`,
  let lemma = prove
   (`!a b c d:real.
       a pow 2 + b pow 2 + c pow 2 + d pow 2 = &0
       ==> a = &0 /\ b = &0 /\ c = &0 /\ d = &0`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(a:real) pow 2 = &0 /\ (b:real) pow 2 = &0 /\ (c:real) pow 2 = &0 /\
      (d:real) pow 2 = &0`
    MP_TAC THENL
     [MAP_EVERY (fun t -> MP_TAC(SPEC t REAL_LE_POW_2))
       [`a:real`; `b:real`; `c:real`; `d:real`] THEN
      ASM_REAL_ARITH_TAC;
      REWRITE_TAC[REAL_POW_EQ_0; ARITH_EQ]]) in
  REWRITE_TAC[FORALL_RING_MAT2; COMPLEX_RING_MATRIX_DET_MAT2; inv_frob_sq;
              RING_MAT2_COMPONENT] THEN
  MAP_EVERY X_GEN_TAC [`p:complex`; `q:complex`; `r:complex`; `s:complex`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `s = cnj p /\ r = --cnj q` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL
     [`Re s - Re p`; `Im s + Im p`; `Re r + Re q`; `Im r - Im q`] lemma) THEN
    ANTS_TAC THENL
     [REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
      REWRITE_TAC[COMPLEX_EQ; COMPLEX_SQNORM; complex_mul; complex_add;
                  complex_sub; complex_neg; CX_DEF; RE; IM] THEN
      CONV_TAC REAL_RING;
      REWRITE_TAC[COMPLEX_EQ; cnj; complex_neg; RE; IM] THEN
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  MATCH_MP_TAC COMPLEX_ROW_ISOMETRY_OF_ROWS THEN
  UNDISCH_TAC `p * s - q * r = Cx(&1)` THEN
  ASM_REWRITE_TAC[CNJ_NEG; CNJ_CNJ] THEN CONV_TAC COMPLEX_RING);;

(* ========================================================================= *)
(* PART 2. Bumps near SU(2) on GL2(C). The distance function is              *)
(*   rr c = |det c - 1|^2 + (inv_frob_sq c - 2)^2,                           *)
(* which is 0 exactly on SU(2) and invariant under SU(2) on both sides; the  *)
(* bump of radius d is c |-> E(d - rr c) with E t = exp(--inv t) for t > 0   *)
(* and E t = 0 otherwise. In the coordinates x:real^8 of smooth_compact_gl2c *)
(* the function rr is a polynomial.                                          *)
(* ========================================================================= *)

(* The composition of a function of the class of FLT/cinfinity.ml with       *)
(* a + b * rr is smooth in the coordinates.                                  *)

let CBDAPX_BUMP_SMOOTH = prove
 (`!e. (!k t. (e k has_real_derivative (e (k + 2) t - &k * e (k + 1) t))
              (atreal t))
       ==> !a b.
             smooth_on (:real^8)
              (\x:real^8.
                 Cx(e 0
                     (a + b *
                      (norm(complex(x$1,x$2) * complex(x$7,x$8) -
                            complex(x$3,x$4) * complex(x$5,x$6) -
                            Cx(&1)) pow 2 +
                       ((norm(complex(x$1,x$2)) pow 2 +
                         norm(complex(x$3,x$4)) pow 2 +
                         norm(complex(x$5,x$6)) pow 2 +
                         norm(complex(x$7,x$8)) pow 2) - &2) pow 2))))`,
  GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `!x:real^8.
      a + b *
      (norm(complex(x$1,x$2) * complex(x$7,x$8) -
            complex(x$3,x$4) * complex(x$5,x$6) -
            Cx(&1)) pow 2 +
       ((norm(complex(x$1,x$2)) pow 2 +
         norm(complex(x$3,x$4)) pow 2 +
         norm(complex(x$5,x$6)) pow 2 +
         norm(complex(x$7,x$8)) pow 2) - &2) pow 2) =
      Re(Cx a + Cx b *
         ((Cx(x$1) * Cx(x$7) - Cx(x$2) * Cx(x$8) - Cx(x$3) * Cx(x$5) +
          Cx(x$4) * Cx(x$6) - Cx(&1)) *
          (Cx(x$1) * Cx(x$7) - Cx(x$2) * Cx(x$8) - Cx(x$3) * Cx(x$5) +
           Cx(x$4) * Cx(x$6) - Cx(&1)) +
          (Cx(x$1) * Cx(x$8) + Cx(x$2) * Cx(x$7) - Cx(x$3) * Cx(x$6) -
           Cx(x$4) * Cx(x$5)) *
          (Cx(x$1) * Cx(x$8) + Cx(x$2) * Cx(x$7) - Cx(x$3) * Cx(x$6) -
           Cx(x$4) * Cx(x$5)) +
          (Cx(x$1) * Cx(x$1) + Cx(x$2) * Cx(x$2) + Cx(x$3) * Cx(x$3) +
           Cx(x$4) * Cx(x$4) + Cx(x$5) * Cx(x$5) + Cx(x$6) * Cx(x$6) +
           Cx(x$7) * Cx(x$7) + Cx(x$8) * Cx(x$8) - Cx(&2)) *
          (Cx(x$1) * Cx(x$1) + Cx(x$2) * Cx(x$2) + Cx(x$3) * Cx(x$3) +
           Cx(x$4) * Cx(x$4) + Cx(x$5) * Cx(x$5) + Cx(x$6) * Cx(x$6) +
           Cx(x$7) * Cx(x$7) + Cx(x$8) * Cx(x$8) - Cx(&2))))`
  (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN
    REWRITE_TAC[GSYM CX_MUL; GSYM CX_ADD; GSYM CX_SUB; RE_CX] THEN
    REWRITE_TAC[COMPLEX_SQNORM; complex_mul; complex_add; complex_sub;
                complex_neg; CX_DEF; RE; IM] THEN
    CONV_TAC REAL_RING;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`e:num->real->real`;
    `\f:real^8->complex.
       !Q. (!i. Q (\x. Cx(x$i))) /\
           (!c. Q (\x. c)) /\
           (!f u. Q f /\ Q u ==> Q (\x. f x + u x)) /\
           (!f u. Q f /\ Q u ==> Q (\x. f x - u x)) /\
           (!f u. Q f /\ Q u ==> Q (\x. f x * u x)) /\
           (!f. Q f ==> Q (\x. Cx(Re(f x)))) /\
           (!k f. Q f ==> Q (\x. Cx((e:num->real->real) k (Re(f x)))))
           ==> Q f`] SMOOTH_ON_REAL_COMPOSE_CLASS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  X_GEN_TAC `Q:(real^8->complex)->bool` THEN STRIP_TAC THEN
  REPEAT((FIRST_ASSUM MATCH_ACCEPT_TAC ORELSE FIRST_ASSUM MATCH_MP_TAC) THEN
         REPEAT CONJ_TAC));;

(* The same for E t = exp(--inv t) for t > 0, E t = 0 otherwise.             *)

let CBDAPX_BUMP_SMOOTH_EXP = prove
 (`!a b.
     smooth_on (:real^8)
      (\x:real^8.
         Cx(if &0 <
               a + b *
               (norm(complex(x$1,x$2) * complex(x$7,x$8) -
                     complex(x$3,x$4) * complex(x$5,x$6) -
                     Cx(&1)) pow 2 +
                ((norm(complex(x$1,x$2)) pow 2 +
                  norm(complex(x$3,x$4)) pow 2 +
                  norm(complex(x$5,x$6)) pow 2 +
                  norm(complex(x$7,x$8)) pow 2) - &2) pow 2)
            then exp(--inv
                  (a + b *
                   (norm(complex(x$1,x$2) * complex(x$7,x$8) -
                         complex(x$3,x$4) * complex(x$5,x$6) -
                         Cx(&1)) pow 2 +
                    ((norm(complex(x$1,x$2)) pow 2 +
                      norm(complex(x$3,x$4)) pow 2 +
                      norm(complex(x$5,x$6)) pow 2 +
                      norm(complex(x$7,x$8)) pow 2) - &2) pow 2)))
            else &0))`,
  MP_TAC(ISPEC `\k t. if &0 < t then inv t pow k * exp(--inv t) else &0`
    CBDAPX_BUMP_SMOOTH) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT GEN_TAC THEN
    MP_TAC(SPECL [`k:num`; `t:real`]
      HAS_REAL_DERIVATIVE_POW_INV_MUL_EXP_NEG_INV_STEP) THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    COND_CASES_TAC THEN REAL_ARITH_TAC;
    REWRITE_TAC[real_pow; REAL_MUL_LID]]);;

(* The bump of radius d <= 1/2 vanishes off a compact set of coordinates on  *)
(* which the determinant is not 0: the set where rr <= d (bounded since      *)
(* inv_frob_sq is norm x pow 2; closed as the zero set of the smooth         *)
(* function E(rr - d)).                                                      *)

let CBDAPX_BUMP_SUPPORT = prove
 (`!d. &0 < d /\ d <= &1 / &2
       ==> ?s:real^8->bool.
             compact s /\
             (!x. x IN s
                  ==> ~(complex(x$1,x$2) * complex(x$7,x$8) -
                        complex(x$3,x$4) * complex(x$5,x$6) = Cx(&0))) /\
             (!x. ~(x IN s)
                  ==> ~(&0 <
                        d + -- &1 *
                        (norm(complex(x$1,x$2) * complex(x$7,x$8) -
                              complex(x$3,x$4) * complex(x$5,x$6) -
                              Cx(&1)) pow 2 +
                         ((norm(complex(x$1,x$2)) pow 2 +
                           norm(complex(x$3,x$4)) pow 2 +
                           norm(complex(x$5,x$6)) pow 2 +
                           norm(complex(x$7,x$8)) pow 2) - &2) pow 2)))`,
  let frob8 = REWRITE_RULE[inv_frob_sq; RING_MAT2_COMPONENT]
                CR_INV_FROB_SQ_COORDS in
  REPEAT STRIP_TAC THEN
  EXISTS_TAC
   `{x:real^8 |
     norm(complex(x$1,x$2) * complex(x$7,x$8) -
          complex(x$3,x$4) * complex(x$5,x$6) -
          Cx(&1)) pow 2 +
     ((norm(complex(x$1,x$2)) pow 2 +
       norm(complex(x$3,x$4)) pow 2 +
       norm(complex(x$5,x$6)) pow 2 +
       norm(complex(x$7,x$8)) pow 2) - &2) pow 2 <= d}` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[COMPACT_EQ_BOUNDED_CLOSED] THEN CONJ_TAC THENL
     [MATCH_MP_TAC BOUNDED_SUBSET THEN
      EXISTS_TAC `cball(vec 0:real^8,&2)` THEN
      REWRITE_TAC[BOUNDED_CBALL; SUBSET; IN_ELIM_THM; IN_CBALL_0] THEN
      X_GEN_TAC `x:real^8` THEN REWRITE_TAC[frob8] THEN DISCH_TAC THEN
      SUBGOAL_THEN `norm(x:real^8) pow 2 - &2 < &1` ASSUME_TAC THENL
       [REWRITE_TAC[GSYM REAL_NOT_LE] THEN DISCH_TAC THEN
        MP_TAC(SPECL [`2`; `&1`; `norm(x:real^8) pow 2 - &2`]
          REAL_POW_LE2) THEN
        MP_TAC(SPEC
         `norm(complex((x:real^8)$1,x$2) * complex(x$7,x$8) -
               complex(x$3,x$4) * complex(x$5,x$6) - Cx(&1))`
         REAL_LE_POW_2) THEN
        ASM_REWRITE_TAC[REAL_POS; REAL_POW_ONE] THEN ASM_REAL_ARITH_TAC;
        ALL_TAC] THEN
      REWRITE_TAC[GSYM REAL_NOT_LT] THEN DISCH_TAC THEN
      MP_TAC(SPECL [`2`; `&2`; `norm(x:real^8)`] REAL_POW_LT2) THEN
      ASM_REWRITE_TAC[ARITH_EQ; REAL_POS] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `{x:real^8 |
       norm(complex(x$1,x$2) * complex(x$7,x$8) -
            complex(x$3,x$4) * complex(x$5,x$6) -
            Cx(&1)) pow 2 +
       ((norm(complex(x$1,x$2)) pow 2 +
         norm(complex(x$3,x$4)) pow 2 +
         norm(complex(x$5,x$6)) pow 2 +
         norm(complex(x$7,x$8)) pow 2) - &2) pow 2 <= d} =
      {x | x IN (:real^8) /\
           Cx(if &0 <
                 --d + &1 *
                 (norm(complex(x$1,x$2) * complex(x$7,x$8) -
                       complex(x$3,x$4) * complex(x$5,x$6) -
                       Cx(&1)) pow 2 +
                  ((norm(complex(x$1,x$2)) pow 2 +
                    norm(complex(x$3,x$4)) pow 2 +
                    norm(complex(x$5,x$6)) pow 2 +
                    norm(complex(x$7,x$8)) pow 2) - &2) pow 2)
              then exp(--inv
                    (--d + &1 *
                     (norm(complex(x$1,x$2) * complex(x$7,x$8) -
                           complex(x$3,x$4) * complex(x$5,x$6) -
                           Cx(&1)) pow 2 +
                      ((norm(complex(x$1,x$2)) pow 2 +
                        norm(complex(x$3,x$4)) pow 2 +
                        norm(complex(x$5,x$6)) pow 2 +
                        norm(complex(x$7,x$8)) pow 2) - &2) pow 2)))
              else &0) = Cx(&0)}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_UNIV; CX_INJ] THEN
      X_GEN_TAC `x:real^8` THEN COND_CASES_TAC THEN
      ASM_REWRITE_TAC[REAL_EXP_NZ] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_CLOSED_PREIMAGE_CONSTANT THEN
    REWRITE_TAC[CLOSED_UNIV] THEN
    MP_TAC(SPECL [`--d:real`; `&1`] CBDAPX_BUMP_SMOOTH_EXP) THEN
    DISCH_THEN(MP_TAC o SPEC `[]:num list` o REWRITE_RULE[smooth_on]) THEN
    REWRITE_TAC[ALL; higher_partial] THEN SIMP_TAC[];
    X_GEN_TAC `x:real^8` THEN DISCH_TAC THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (is_binary "real_le" o concl)) THEN
    ASM_REWRITE_TAC[COMPLEX_SUB_LZERO; NORM_NEG; COMPLEX_NORM_CX;
                    REAL_ABS_NUM] THEN
    MATCH_MP_TAC(REAL_ARITH
     `&0 <= y /\ d <= &1 / &2 /\ &1 <= x ==> ~(x + y <= d)`) THEN
    ASM_REWRITE_TAC[REAL_LE_POW_2; REAL_POW_ONE; REAL_LE_REFL];
    REAL_ARITH_TAC]);;

(* The distance function is invariant under SU(2) on both sides (the         *)
(* matrices of the definition of su2_bi_invariant), it is 0 at the identity, *)
(* and its zeros are row isometries of determinant 1.                        *)

let CBDAPX_RR_SU2_INVARIANT = prove
 (`!(a:complex) (b:complex) (c:complex) (d:complex) (m:complex^2^2).
     norm a pow 2 + norm b pow 2 = &1 /\ norm c pow 2 + norm d pow 2 = &1
     ==> norm(ring_matrix_det complex_ring
               (ring_matrix_mul complex_ring
                 (ring_matrix_mul complex_ring
                    (ring_mat2 a b (--(cnj b)) (cnj a)) m)
                 (ring_mat2 c d (--(cnj d)) (cnj c))) - Cx(&1)) pow 2 +
         (inv_frob_sq
           (ring_matrix_mul complex_ring
             (ring_matrix_mul complex_ring
                (ring_mat2 a b (--(cnj b)) (cnj a)) m)
             (ring_mat2 c d (--(cnj d)) (cnj c))) - &2) pow 2 =
         norm(ring_matrix_det complex_ring m - Cx(&1)) pow 2 +
         (inv_frob_sq m - &2) pow 2`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `a * cnj a - b * --cnj b = Cx(&1) /\ c * cnj c - d * --cnj d = Cx(&1)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[COMPLEX_RING `(x:complex) * y - z * --w = x * y + z * w`;
                COMPLEX_MUL_CNJ; GSYM CX_POW; GSYM CX_ADD] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[COMPLEX_RING_MATRIX_DET_MUL_2; COMPLEX_RING_MATRIX_DET_MAT2;
                  FIBRE_FROB_LEFT; FIBRE_FROB_RIGHT; REAL_MUL_LID;
                  COMPLEX_MUL_LID; COMPLEX_MUL_RID]);;

let CBDAPX_RR_ONE = prove
 (`norm(ring_matrix_det complex_ring
         (ring_matrix_1 complex_ring:complex^2^2) - Cx(&1)) pow 2 +
   (inv_frob_sq (ring_matrix_1 complex_ring:complex^2^2) - &2) pow 2 = &0`,
  REWRITE_TAC[RING_MATRIX_1_MAT2; COMPLEX_RING_CLAUSES;
              COMPLEX_RING_MATRIX_DET_MAT2; inv_frob_sq;
              RING_MAT2_COMPONENT] THEN
  REWRITE_TAC[COMPLEX_MUL_LID; COMPLEX_MUL_LZERO; COMPLEX_SUB_RZERO;
              COMPLEX_SUB_REFL; COMPLEX_NORM_CX] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV);;

let CBDAPX_RR_ZERO = prove
 (`!c:complex^2^2.
     norm(ring_matrix_det complex_ring c - Cx(&1)) pow 2 +
     (inv_frob_sq c - &2) pow 2 = &0
     ==> complex_row_isometry c /\ ring_matrix_det complex_ring c = Cx(&1)`,
  GEN_TAC THEN
  REWRITE_TAC[REAL_SOS_EQ_0; COMPLEX_NORM_ZERO; COMPLEX_SUB_0;
              REAL_SUB_0] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC COMPLEX_ROW_ISOMETRY_DET_1_INV_FROB_SQ THEN
  ASM_REWRITE_TAC[]);;

(* The radii inv(&n + &2): positive, at most 1/2, decreasing to 0.           *)

let CBDAPX_RADIUS = prove
 (`(!n. &0 < inv(&n + &2)) /\
   (!n. inv(&n + &2) <= &1 / &2) /\
   (!m n. m <= n ==> inv(&n + &2) <= inv(&m + &2)) /\
   (!e. &0 < e ==> ?N. inv(&N + &2) < e)`,
  REPEAT CONJ_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[REAL_LT_INV_EQ] THEN
    MP_TAC(SPEC `n:num` REAL_POS) THEN REAL_ARITH_TAC;
    GEN_TAC THEN REWRITE_TAC[real_div; REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_LE_INV2 THEN
    MP_TAC(SPEC `n:num` REAL_POS) THEN REAL_ARITH_TAC;
    REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_INV2 THEN
    ASM_REWRITE_TAC[REAL_LE_RADD; REAL_OF_NUM_LE] THEN
    MP_TAC(SPEC `m:num` REAL_POS) THEN REAL_ARITH_TAC;
    X_GEN_TAC `e:real` THEN
    GEN_REWRITE_TAC LAND_CONV [REAL_ARCH_INV] THEN
    DISCH_THEN(X_CHOOSE_THEN `N:num` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `N:num` THEN
    TRANS_TAC REAL_LET_TRANS `inv(&N)` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_INV2 THEN
    ASM_REWRITE_TAC[REAL_OF_NUM_LT; LT_NZ] THEN REAL_ARITH_TAC]);;

(* The bumps: a sequence of real functions beta n on the complex 2 x 2       *)
(* matrices, nonnegative, with Cx o beta n smooth of compact support on      *)
(* GL2(C) and invariant under SU(2) on both sides, positive exactly where    *)
(* the distance function is below inv(&n + &2).                              *)

let CBDAPX_BUMP_EXISTS = prove
 (`?beta:num->complex^2^2->real.
      (!n. smooth_compact_gl2c (\c. Cx(beta n c)) /\
           su2_bi_invariant (\c. Cx(beta n c))) /\
      (!n c. &0 <= beta n c) /\
      (!n c. &0 < beta n c <=>
             norm(ring_matrix_det complex_ring c - Cx(&1)) pow 2 +
             (inv_frob_sq c - &2) pow 2 < inv(&n + &2))`,
  EXISTS_TAC
   `\(n:num) (c:complex^2^2).
       if &0 < inv(&n + &2) + -- &1 *
                (norm(ring_matrix_det complex_ring c - Cx(&1)) pow 2 +
                 (inv_frob_sq c - &2) pow 2)
       then exp(--inv(inv(&n + &2) + -- &1 *
                      (norm(ring_matrix_det complex_ring c - Cx(&1)) pow 2 +
                       (inv_frob_sq c - &2) pow 2)))
       else &0` THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `n:num` THEN CONJ_TAC THENL
     [REWRITE_TAC[smooth_compact_gl2c] THEN
      CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
      CONV_TAC(TOP_DEPTH_CONV BETA_CONV) THEN
      REWRITE_TAC[COMPLEX_RING_MATRIX_DET_MAT2; inv_frob_sq;
                  RING_MAT2_COMPONENT] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC SMOOTH_ON_SUBSET THEN EXISTS_TAC `(:real^8)` THEN
        REWRITE_TAC[SUBSET_UNIV; CBDAPX_BUMP_SMOOTH_EXP];
        MP_TAC(SPEC `inv(&n + &2)` CBDAPX_BUMP_SUPPORT) THEN
        REWRITE_TAC[CBDAPX_RADIUS] THEN
        MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN STRIP_TAC THEN
        ASM_SIMP_TAC[]];
      REWRITE_TAC[su2_bi_invariant] THEN REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[CBDAPX_RR_SU2_INVARIANT]];
    REPEAT GEN_TAC THEN COND_CASES_TAC THEN
    REWRITE_TAC[REAL_EXP_POS_LE; REAL_LE_REFL];
    REPEAT GEN_TAC THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[REAL_EXP_POS_LT; REAL_LT_REFL] THEN
    ASM_REAL_ARITH_TAC]);;

(* ========================================================================= *)
(* PART 3. GL2 of the infinite adeles: the embedding into GL2 of the adeles  *)
(* is continuous; the distance function of the component at an embedding is  *)
(* continuous; an element whose components at all places are in SU(2) is a   *)
(* product of inclusions of such matrices (ARCH_INF_GL_INCL_AT_ASSEMBLE of   *)
(* FLT/convantiinvol.ml), so a function that is right invariant under        *)
(* the inclusions is invariant under it.                                     *)
(* ========================================================================= *)

let CBDAPX_EMBED_CONTINUOUS = prove
 (`!(k:A ring).
     number_field k
     ==> continuous_map
          (general_linear_topology (infinite_adele_ring k)
             (infinite_adele_topology k):
           (((A->complex)->complex)^2^2)topology,
           general_linear_topology (adele_ring k) (adele_topology k))
          (arch_gl_embedding k)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`infinite_adele_ring (k:A ring)`;
    `finite_adele_ring(ring_of_integers (k:A ring))`;
    `infinite_adele_topology (k:A ring)`;
    `finite_adele_topology(ring_of_integers (k:A ring))`;
    `general_linear_topology (infinite_adele_ring (k:A ring))
       (infinite_adele_topology k):
     (((A->complex)->complex)^2^2)topology`;
    `\y:((A->complex)->complex)^2^2. y`;
    `\y:((A->complex)->complex)^2^2.
        ring_matrix_1 (finite_adele_ring(ring_of_integers (k:A ring))):
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2`]
   (INST_TYPE [`:2`,`:N`] CONTINUOUS_MAP_GENERAL_LINEAR_PROD_RING_PAIR)) THEN
  REWRITE_TAC[GSYM adele_ring; GSYM adele_topology] THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[TOPSPACE_INFINITE_ADELE_TOPOLOGY;
                 TOPSPACE_FINITE_ADELE_TOPOLOGY; DEDEKIND_RING_OF_INTEGERS;
                 CONTINUOUS_MAP_ID; CONTINUOUS_MAP_CONST;
                 TOPSPACE_GENERAL_LINEAR_TOPOLOGY; IN_GENERAL_LINEAR_GROUP_1];
    MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM; CRK_ARCH_EMBED_EQ]]);;

let CBDAPX_RR_CONTINUOUS = prove
 (`!(k:A ring) s.
     s IN complex_embeddings k
     ==> continuous_map
          (general_linear_topology (infinite_adele_ring k)
             (infinite_adele_topology k),euclideanreal)
          (\y:((A->complex)->complex)^2^2.
             norm(ring_matrix_det complex_ring
                   (ring_matrix_map (\z. z s) y) - Cx(&1)) pow 2 +
             (inv_frob_sq (ring_matrix_map (\z. z s) y) - &2) pow 2)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[RING_MATRIX_MAP_MAT2_EXPAND; COMPLEX_RING_MATRIX_DET_MAT2;
              inv_frob_sq; RING_MAT2_COMPONENT] THEN
  SUBGOAL_THEN
   `!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
          ==> continuous_map
               (general_linear_topology (infinite_adele_ring (k:A ring))
                  (infinite_adele_topology k),euclidean)
               (\y:((A->complex)->complex)^2^2. (y$i$j) (s:A->complex))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`general_linear_topology (infinite_adele_ring (k:A ring))
         (infinite_adele_topology k):
       (((A->complex)->complex)^2^2)topology`;
      `infinite_adele_topology (k:A ring)`;
      `euclidean:complex topology`;
      `\y:((A->complex)->complex)^2^2. y$i$j`;
      `\z:(A->complex)->complex. z (s:A->complex)`]
     CONTINUOUS_MAP_COMPOSE) THEN
    REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[CONTINUOUS_MAP_INFINITE_ADELE_EVAL] THEN
    MP_TAC(ISPECL
     [`infinite_adele_ring (k:A ring)`; `infinite_adele_topology (k:A ring)`;
      `i:num`; `j:num`]
     (INST_TYPE [`:2`,`:N`] CONTINUOUS_MAP_GENERAL_LINEAR_ENTRY)) THEN
    ASM_REWRITE_TAC[TOPSPACE_INFINITE_ADELE_TOPOLOGY; DIMINDEX_2] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  REPEAT((MATCH_MP_TAC CONTINUOUS_MAP_REAL_ADD ORELSE
          MATCH_MP_TAC CONTINUOUS_MAP_REAL_SUB ORELSE
          MATCH_MP_TAC CONTINUOUS_MAP_REAL_POW ORELSE
          MATCH_MP_TAC CONTINUOUS_MAP_NORM ORELSE
          MATCH_MP_TAC CONTINUOUS_MAP_VECTOR_SUB ORELSE
          MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL) THEN
         REPEAT CONJ_TAC) THEN
  REWRITE_TAC[CONTINUOUS_MAP_REAL_CONST; CONTINUOUS_MAP_VECTOR_CONST] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN CONV_TAC NUM_REDUCE_CONV);;

(* A matrix yk with the components that ARCH_INF_GL_INCL_AT_ASSEMBLE gives   *)
(* for the components of y at the chosen embeddings of the places is y (two  *)
(* matrices over the infinite adeles with the same components at all         *)
(* embeddings are equal: INFINITE_ADELE_MATRIX_EQ).                          *)

let CBDAPX_ASSEMBLE_EQ = prove
 (`!(k:A ring) (y:((A->complex)->complex)^2^2) yk.
     ring_matrix (infinite_adele_ring k) y /\
     ring_matrix (infinite_adele_ring k) yk /\
     (!s. s IN complex_embeddings k
          ==> ring_matrix_map (\z. z s) yk =
              (if s = infinite_place_embedding k (\a. norm(s a))
               then ring_matrix_map
                     (\z. z(infinite_place_embedding k (\a. norm(s a)))) y
               else ((lambda i j.
                        cnj(ring_matrix_map
                             (\z. z(infinite_place_embedding k
                                      (\a. norm(s a)))) y$i$j)):
                     complex^2^2)))
     ==> y = yk`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC INFINITE_ADELE_MATRIX_EQ THEN
  EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `s:A->complex` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `s:A->complex`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `s:A->complex`]
    INFINITE_PLACE_EMBEDDING_CASES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC) THENL
   [REWRITE_TAC[]; ALL_TAC] THEN
  COND_CASES_TAC THENL
   [AP_THM_TAC THEN AP_TERM_TAC THEN ABS_TAC THEN AP_TERM_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SIMP_TAC[CART_EQ; LAMBDA_BETA; DIMINDEX_2; RING_MATRIX_MAP_COMPONENT] THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN X_GEN_TAC `j:num` THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `(y:((A->complex)->complex)^2^2)$i$j`; `s:A->complex`]
   INFINITE_ADELE_CNJ) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `ring_matrix (infinite_adele_ring (k:A ring))
        (y:((A->complex)->complex)^2^2)` THEN
    REWRITE_TAC[ring_matrix; DIMINDEX_2] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[CNJ_CNJ]]);;

(* A function on GL2 of the adeles that is right invariant under the         *)
(* inclusions of the row isometries of determinant 1 at the infinite places  *)
(* is right invariant under the embedding of the subgroup that they          *)
(* generate.                                                                 *)

let CBDAPX_GENERATED_INVARIANT =
  let glmul = el 3 (CONJUNCTS GENERAL_LINEAR_GROUP) in
  prove
 (`!(k:A ring)
    (hf:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex).
     number_field k /\
     (!w m x. w IN infinite_places k /\ complex_row_isometry m /\
              ring_matrix_det complex_ring m = Cx(&1) /\
              x IN group_carrier(general_linear_group(adele_ring k))
              ==> hf(ring_matrix_mul (adele_ring k) x
                       (arch_gl_incl_at k w m)) = hf x)
     ==> !y. y IN group_carrier
                  (subgroup_generated
                    (general_linear_group(infinite_adele_ring k))
                    (UNIONS (IMAGE (\w. IMAGE (arch_inf_gl_incl_at k w)
                                              (arch_row_isometry0 k w))
                                   (infinite_places k))))
             ==> !h. h IN group_carrier(general_linear_group(adele_ring k))
                     ==> hf(ring_matrix_mul (adele_ring k) h
                              (arch_gl_embedding k y)) = hf h`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "inv")) THEN
  MP_TAC(ISPEC `k:A ring` CRK_ARCH_EMBED_HOM) THEN
  REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  STRIP_TAC THEN
  MATCH_MP_TAC SUBGROUP_GENERATED_INDUCT_STRONG THEN BETA_TAC THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[IN_UNIONS; EXISTS_IN_IMAGE; IN_IMAGE] THEN
    X_GEN_TAC `x:((A->complex)->complex)^2^2` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `w:A->real` (CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `m:complex^2^2`
         (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC))))) THEN
    X_GEN_TAC
     `h:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` THEN
    DISCH_TAC THEN REWRITE_TAC[GSYM CRK_ARCH_GL_INCL_EMBED] THEN
    USE_THEN "inv" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(m:complex^2^2) IN arch_row_isometry0 (k:A ring) w` THEN
    SIMP_TAC[arch_row_isometry0; IN_ELIM_THM];
    X_GEN_TAC
     `h:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` THEN
    DISCH_TAC THEN ASM_REWRITE_TAC[] THEN REWRITE_TAC[GSYM glmul] THEN
    ASM_SIMP_TAC[GROUP_MUL_RID];
    X_GEN_TAC `x:((A->complex)->complex)^2^2` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "px")) THEN
    X_GEN_TAC
     `h:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` THEN
    DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN
     `arch_gl_embedding (k:A ring) (x:((A->complex)->complex)^2^2) IN
      group_carrier(general_linear_group(adele_ring k))`
    ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    USE_THEN "px" (MP_TAC o SPEC
     `ring_matrix_mul (adele_ring (k:A ring)) (h:cbdapx_ag)
        (group_inv (general_linear_group(adele_ring k))
           (arch_gl_embedding k (x:((A->complex)->complex)^2^2)))`) THEN
    REWRITE_TAC[GSYM glmul] THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GSYM GROUP_MUL_ASSOC;
                 GROUP_MUL_LINV; GROUP_MUL_RID] THEN
    DISCH_THEN(ACCEPT_TAC o SYM);
    MAP_EVERY X_GEN_TAC
     [`x:((A->complex)->complex)^2^2`; `y:((A->complex)->complex)^2^2`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "px") (LABEL_TAC "py")))) THEN
    X_GEN_TAC
     `h:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` THEN
    DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN
     `arch_gl_embedding (k:A ring) (x:((A->complex)->complex)^2^2) IN
      group_carrier(general_linear_group(adele_ring k)) /\
      arch_gl_embedding k (y:((A->complex)->complex)^2^2) IN
      group_carrier(general_linear_group(adele_ring k))`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[GSYM glmul] THEN ASM_SIMP_TAC[GROUP_MUL_ASSOC] THEN
    REWRITE_TAC[glmul] THEN
    USE_THEN "py" (MP_TAC o SPEC
     `ring_matrix_mul (adele_ring (k:A ring)) (h:cbdapx_ag)
        (arch_gl_embedding k (x:((A->complex)->complex)^2^2))`) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[GSYM glmul] THEN ASM_SIMP_TAC[GROUP_MUL];
      DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "px" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* Over a field without real places: if the distance function vanishes at    *)
(* the components of y at all places (they are in SU(2)), then a function    *)
(* with the right invariance of the statement is invariant under y.          *)

let CBDAPX_SU2_COMPONENTS_INVARIANT = prove
 (`!(k:A ring)
    (hf:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex)
    h y.
     number_field k /\ real_infinite_places k = {} /\
     (!w m x. w IN infinite_places k /\ complex_row_isometry m /\
              ring_matrix_det complex_ring m = Cx(&1) /\
              x IN group_carrier(general_linear_group(adele_ring k))
              ==> hf(ring_matrix_mul (adele_ring k) x
                       (arch_gl_incl_at k w m)) = hf x) /\
     h IN group_carrier(general_linear_group(adele_ring k)) /\
     y IN group_carrier(general_linear_group(infinite_adele_ring k)) /\
     (!w. w IN infinite_places k
          ==> norm(ring_matrix_det complex_ring
                    (ring_matrix_map
                      (\z. z(infinite_place_embedding k w)) y) -
                   Cx(&1)) pow 2 +
              (inv_frob_sq
                (ring_matrix_map
                  (\z. z(infinite_place_embedding k w)) y) - &2) pow 2 =
              &0)
     ==> hf(ring_matrix_mul (adele_ring k) h (arch_gl_embedding k y)) =
         hf h`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "inv") (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "rr")))))) THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `\w:A->real.
       (ring_matrix_map
         (\z:(A->complex)->complex. z(infinite_place_embedding (k:A ring) w))
         (y:((A->complex)->complex)^2^2):complex^2^2)`]
   ARCH_INF_GL_INCL_AT_ASSEMBLE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `w:A->real` THEN DISCH_TAC THEN
    REWRITE_TAC[arch_row_isometry0; IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[NOT_IN_EMPTY] THEN
    MATCH_MP_TAC CBDAPX_RR_ZERO THEN
    USE_THEN "rr" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `yk:((A->complex)->complex)^2^2`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "comp"))) THEN
  SUBGOAL_THEN
   `(yk:((A->complex)->complex)^2^2) IN
    group_carrier(general_linear_group(infinite_adele_ring (k:A ring)))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(ACCEPT_TAC o MATCH_MP (REWRITE_RULE[SUBSET]
      GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET));
    ALL_TAC] THEN
  SUBGOAL_THEN `y:((A->complex)->complex)^2^2 = yk` SUBST1_TAC THENL
   [MATCH_MP_TAC CBDAPX_ASSEMBLE_EQ THEN EXISTS_TAC `k:A ring` THEN
    USE_THEN "comp" (fun th -> REWRITE_TAC[th]) THEN
    UNDISCH_TAC
     `(yk:((A->complex)->complex)^2^2) IN
      group_carrier(general_linear_group(infinite_adele_ring (k:A ring)))`
    THEN
    UNDISCH_TAC
     `(y:((A->complex)->complex)^2^2) IN
      group_carrier(general_linear_group(infinite_adele_ring (k:A ring)))`
    THEN
    SIMP_TAC[IN_GENERAL_LINEAR_GROUP];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `hf:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`]
   CBDAPX_GENERATED_INVARIANT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN USE_THEN "inv" ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `yk:((A->complex)->complex)^2^2`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* PART 4. The pure tensor of a real bump, the elements of the archimedean   *)
(* algebra, and the data of the approximate unit.                            *)
(* ========================================================================= *)

(* The pure tensor of the family that is c |-> Cx(b c) at every place is     *)
(* Cx of a real function: the product over the places of b at the            *)
(* components, 0 off GL2.                                                    *)

let CBDAPX_TENSOR_VALUE = prove
 (`!(k:A ring) (b:complex^2^2->real) y.
     cbd_arch_pure_tensor k (\w c. Cx(b c)) y =
     Cx(if y IN group_carrier(general_linear_group(infinite_adele_ring k))
        then product (infinite_places k)
              (\w. b(ring_matrix_map
                       (\z. z(infinite_place_embedding k w)) y))
        else &0)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[cbd_arch_pure_tensor; INFINITE_ADELE_MATRIX_LAMBDA_EVAL] THEN
  COND_CASES_TAC THEN REWRITE_TAC[CX_PRODUCT_GEN]);;

(* For b >= 0 it is not 0 exactly at the elements of GL2 whose components at *)
(* all places have b > 0.                                                    *)

let CBDAPX_TENSOR_NONZERO = prove
 (`!(k:A ring) (b:complex^2^2->real) y.
     number_field k /\ (!c. &0 <= b c)
     ==> (~(cbd_arch_pure_tensor k (\w c. Cx(b c)) y = Cx(&0)) <=>
          y IN group_carrier(general_linear_group(infinite_adele_ring k)) /\
          !w. w IN infinite_places k
              ==> &0 < b(ring_matrix_map
                          (\z. z(infinite_place_embedding k w)) y))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[CBDAPX_TENSOR_VALUE; CX_INJ] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[PRODUCT_EQ_0; FINITE_INFINITE_PLACES] THEN
  ASM_MESON_TAC[REAL_LT_LE]);;

(* An element of the archimedean algebra (a finite sum of archimedean test   *)
(* factors) is continuous on GL2 of the infinite adeles and vanishes off a   *)
(* compact set.                                                              *)

let CBDAPX_ARCH_ALGEBRA_CONTINUOUS_COMPACT = prove
 (`!(k:A ring) chis fa.
     fa IN cbd_arch_algebra k chis
     ==> continuous_map
          (general_linear_topology (infinite_adele_ring k)
             (infinite_adele_topology k),euclidean) fa /\
         ?c. compact_in
              (general_linear_topology (infinite_adele_ring k)
                 (infinite_adele_topology k)) c /\
             !y. y IN group_carrier
                       (general_linear_group(infinite_adele_ring k)) /\
                 ~(y IN c)
                 ==> fa y = Cx(&0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cbd_arch_algebra; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` (X_CHOOSE_THEN
   `faj:num->((A->complex)->complex)^2^2->complex`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))) THEN
  SUBGOAL_THEN
   `!j. j < m
        ==> continuous_map
             (general_linear_topology (infinite_adele_ring (k:A ring))
                (infinite_adele_topology k),euclidean)
             ((faj:num->((A->complex)->complex)^2^2->complex) j) /\
            ?c. compact_in
                 (general_linear_topology (infinite_adele_ring k)
                    (infinite_adele_topology k)) c /\
                !y. y IN group_carrier
                          (general_linear_group(infinite_adele_ring k)) /\
                    ~(y IN c)
                    ==> faj j y = Cx(&0)`
  (MP_TAC o REWRITE_RULE
    [TAUT `(p ==> q /\ r) <=> (p ==> q) /\ (p ==> r)`; FORALL_AND_THM;
     RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC IS_ARCH_TEST_FACTOR_CONTINUOUS_COMPACT_SUPPORT THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN
   `cj:num->((A->complex)->complex)^2^2->bool` STRIP_ASSUME_TAC)) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_MAP_VSUM THEN
    ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; ETA_AX];
    ALL_TAC] THEN
  EXISTS_TAC
   `UNIONS (IMAGE (cj:num->((A->complex)->complex)^2^2->bool)
                  {j | j < m})` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC COMPACT_IN_UNIONS THEN
    SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG_LT; FORALL_IN_IMAGE;
             IN_ELIM_THM] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `y:((A->complex)->complex)^2^2` THEN
  REWRITE_TAC[IN_UNIONS; EXISTS_IN_IMAGE; IN_ELIM_THM; NOT_EXISTS_THM;
              TAUT `~(a /\ b) <=> a ==> ~b`] THEN
  STRIP_TAC THEN REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN
  MATCH_MP_TAC VSUM_EQ_0 THEN
  REWRITE_TAC[IN_ELIM_THM; COMPLEX_VEC_0] THEN ASM_MESON_TAC[]);;

(* THE DATA OF THE APPROXIMATE UNIT. Over a field without real places: the   *)
(* pure tensors en n of the bumps of radius inv(&n + &2) at every place are  *)
(* in the algebra (LS_ARCH_TENSOR_SU2), they are Cx of real functions gn n   *)
(* that are nonnegative, they are continuous and vanish off one compact set  *)
(* c0, their integrals are positive, and where en n is not 0 the components  *)
(* at all places are at distance below inv(&n + &2) from SU(2).              *)

let CBDAPX_UNIT_DATA = prove
 (`!(k:A ring).
     number_field k /\ real_infinite_places k = {}
     ==> ?(en:num->((A->complex)->complex)^2^2->complex) gn c0.
           (!n. en n IN cbd_arch_algebra k (cbd_ktypes k)) /\
           (!n y. en n y = Cx(gn n y)) /\
           (!n y. &0 <= gn n y) /\
           (!n. continuous_map
                 (general_linear_topology (infinite_adele_ring k)
                    (infinite_adele_topology k),euclidean) (en n)) /\
           compact_in
            (general_linear_topology (infinite_adele_ring k)
               (infinite_adele_topology k)) c0 /\
           (!n y. ~(en n y = Cx(&0)) ==> y IN c0) /\
           (!n. &0 < measure_real_integral (arch_haar_gl2 k) (gn n)) /\
           (!n y. ~(en n y = Cx(&0))
                  ==> y IN group_carrier
                            (general_linear_group(infinite_adele_ring k)) /\
                      !w. w IN infinite_places k
                          ==> norm(ring_matrix_det complex_ring
                                    (ring_matrix_map
                                      (\z. z(infinite_place_embedding k w))
                                      y) - Cx(&1)) pow 2 +
                              (inv_frob_sq
                                (ring_matrix_map
                                  (\z. z(infinite_place_embedding k w)) y) -
                               &2) pow 2 < inv(&n + &2))`,
  REPEAT STRIP_TAC THEN
  X_CHOOSE_THEN `beta:num->complex^2^2->real`
   (CONJUNCTS_THEN2 (LABEL_TAC "sm")
     (CONJUNCTS_THEN2 (LABEL_TAC "pos") (LABEL_TAC "iff")))
   CBDAPX_BUMP_EXISTS THEN
  SUBGOAL_THEN
   `!n:num. cbd_arch_pure_tensor (k:A ring) (\w c. Cx(beta n c)) IN
            cbd_arch_algebra k (cbd_ktypes k)`
  (LABEL_TAC "alg") THENL
   [GEN_TAC THEN MATCH_MP_TAC LS_ARCH_TENSOR_SU2 THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n:num.
      continuous_map
       (general_linear_topology (infinite_adele_ring (k:A ring))
          (infinite_adele_topology k),euclidean)
       (cbd_arch_pure_tensor k (\w c. Cx(beta n c))) /\
      ?c. compact_in
           (general_linear_topology (infinite_adele_ring k)
              (infinite_adele_topology k)) c /\
          !y. y IN group_carrier
                    (general_linear_group(infinite_adele_ring k)) /\
              ~(y IN c)
              ==> cbd_arch_pure_tensor k (\w c. Cx(beta n c)) y = Cx(&0)`
  (fun th ->
     LABEL_TAC "cont" (GEN `n:num` (CONJUNCT1(SPEC `n:num` th))) THEN
     X_CHOOSE_THEN `c0:((A->complex)->complex)^2^2->bool`
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "c0"))
      (CONJUNCT2(SPEC `0` th))) THENL
   [GEN_TAC THEN MATCH_MP_TAC CBDAPX_ARCH_ALGEBRA_CONTINUOUS_COMPACT THEN
    EXISTS_TAC `cbd_ktypes (k:A ring)` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n y. ~(cbd_arch_pure_tensor (k:A ring) (\w c. Cx(beta n c)) y =
            Cx(&0)) <=>
          y IN group_carrier(general_linear_group(infinite_adele_ring k)) /\
          !w. w IN infinite_places k
              ==> norm(ring_matrix_det complex_ring
                        (ring_matrix_map
                          (\z. z(infinite_place_embedding k w)) y) -
                       Cx(&1)) pow 2 +
                  (inv_frob_sq
                    (ring_matrix_map
                      (\z. z(infinite_place_embedding k w)) y) -
                   &2) pow 2 < inv(&n + &2)`
  (LABEL_TAC "nz") THENL
   [REPEAT GEN_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `(beta:num->complex^2^2->real) n`;
      `y:((A->complex)->complex)^2^2`] CBDAPX_TENSOR_NONZERO) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(n:num) y.
       ~(cbd_arch_pure_tensor (k:A ring) (\w c. Cx(beta n c)) y = Cx(&0))
       ==> y IN (c0:((A->complex)->complex)^2^2->bool)`
  (LABEL_TAC "sup") THENL
   [REPEAT GEN_TAC THEN
    USE_THEN "nz" (fun th -> GEN_REWRITE_TAC LAND_CONV [th]) THEN
    STRIP_TAC THEN
    MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    USE_THEN "nz" (MP_TAC o SPECL
     [`0`; `y:((A->complex)->complex)^2^2`]) THEN
    MATCH_MP_TAC(TAUT `a /\ b ==> (~a <=> b) ==> F`) THEN CONJ_TAC THENL
     [USE_THEN "c0" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[] THEN X_GEN_TAC `w:A->real` THEN DISCH_TAC THEN
      TRANS_TAC REAL_LTE_TRANS `inv(&n + &2)` THEN
      ASM_SIMP_TAC[CBDAPX_RADIUS; LE_0]];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`\n:num. cbd_arch_pure_tensor (k:A ring) (\w c. Cx(beta n c))`;
    `\(n:num) (y:((A->complex)->complex)^2^2).
        if y IN group_carrier(general_linear_group(infinite_adele_ring k))
        then product (infinite_places (k:A ring))
              (\w. (beta:num->complex^2^2->real) n
                     (ring_matrix_map
                       (\z. z(infinite_place_embedding k w)) y))
        else &0`;
    `c0:((A->complex)->complex)^2^2->bool`] THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    REWRITE_TAC[CBDAPX_TENSOR_VALUE];
    REPEAT GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[REAL_LE_REFL] THEN
    MATCH_MP_TAC PRODUCT_POS_LE THEN ASM_SIMP_TAC[FINITE_INFINITE_PLACES];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    USE_THEN "sup" ACCEPT_TAC;
    ALL_TAC;
    REPEAT GEN_TAC THEN USE_THEN "nz" (fun th -> REWRITE_TAC[th])] THEN
  X_GEN_TAC `n:num` THEN
  MATCH_MP_TAC HAAR_MEASURE_REAL_INTEGRAL_POS_LT_COMPACT THEN
  MAP_EVERY EXISTS_TAC
   [`general_linear_group(infinite_adele_ring (k:A ring)):
     (((A->complex)->complex)^2^2)group`;
    `general_linear_topology (infinite_adele_ring (k:A ring))
       (infinite_adele_topology k):(((A->complex)->complex)^2^2)topology`;
    `c0:((A->complex)->complex)^2^2->bool`;
    `ring_matrix_1 (infinite_adele_ring (k:A ring)):
     ((A->complex)->complex)^2^2`] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC CR_ARCH_HAAR_GL2 THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL
     [`general_linear_topology (infinite_adele_ring (k:A ring))
         (infinite_adele_topology k):(((A->complex)->complex)^2^2)topology`;
      `cbd_arch_pure_tensor (k:A ring) (\w c. Cx(beta (n:num) c))`; `1`]
     CONTINUOUS_MAP_EUCLIDEAN_COMPONENT) THEN
    ASM_REWRITE_TAC[CBDAPX_TENSOR_VALUE; GSYM RE_DEF; RE_CX];
    X_GEN_TAC `y:((A->complex)->complex)^2^2` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN COND_CASES_TAC THEN REWRITE_TAC[REAL_LE_REFL] THEN
    MATCH_MP_TAC PRODUCT_POS_LE THEN ASM_SIMP_TAC[FINITE_INFINITE_PLACES];
    ASM_REWRITE_TAC[];
    X_GEN_TAC `y:((A->complex)->complex)^2^2` THEN STRIP_TAC THEN
    REWRITE_TAC[] THEN
    USE_THEN "sup" (MP_TAC o SPECL
     [`n:num`; `y:((A->complex)->complex)^2^2`]) THEN
    REWRITE_TAC[CBDAPX_TENSOR_VALUE; CX_INJ] THEN
    FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN CONV_TAC TAUT;
    REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY; IN_GENERAL_LINEAR_GROUP_1];
    REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_1] THEN
    MATCH_MP_TAC PRODUCT_POS_LT THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[FINITE_INFINITE_PLACES]; ALL_TAC] THEN
    X_GEN_TAC `w:A->real` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `ring_matrix_map
        (\z:(A->complex)->complex. z(infinite_place_embedding (k:A ring) w))
        (ring_matrix_1 (infinite_adele_ring k):
         ((A->complex)->complex)^2^2) =
      ring_matrix_1 complex_ring`
    SUBST1_TAC THENL
     [MATCH_MP_TAC RING_MATRIX_MAP_1 THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_INFINITE_ADELE_EVAL THEN
      ASM_SIMP_TAC[INFINITE_PLACE_EMBEDDING];
      USE_THEN "iff" (fun th -> REWRITE_TAC[th]) THEN
      REWRITE_TAC[CBDAPX_RR_ONE; CBDAPX_RADIUS]]]);;

(* ========================================================================= *)
(* PART 5. The uniform estimate: for hf continuous and right invariant under *)
(* the inclusions of SU(2), a compact set hs of GL2 of the adeles and e > 0, *)
(* the difference hf(h * y) - hf h has norm below e for all h in hs and all  *)
(* y in the support of en n, from some n on (the supports are in one compact *)
(* set and shrink to the elements with all components in SU(2)).             *)
(* ========================================================================= *)

let CBDAPX_UNIFORM =
  let glmul = el 3 (CONJUNCTS GENERAL_LINEAR_GROUP) in
  prove
 (`!(k:A ring) (hf:cbdapx_ag->complex) (en:num->cbdapx_ig->complex) c0 hs e.
     number_field k /\ real_infinite_places k = {} /\
     continuous_map
      (general_linear_topology (adele_ring k) (adele_topology k),
       euclidean) hf /\
     (!w m x. w IN infinite_places k /\ complex_row_isometry m /\
              ring_matrix_det complex_ring m = Cx(&1) /\
              x IN group_carrier(general_linear_group(adele_ring k))
              ==> hf(ring_matrix_mul (adele_ring k) x
                       (arch_gl_incl_at k w m)) = hf x) /\
     compact_in (general_linear_topology (infinite_adele_ring k)
                   (infinite_adele_topology k)) c0 /\
     (!n y. ~(en n y = Cx(&0)) ==> y IN c0) /\
     (!n y. ~(en n y = Cx(&0))
            ==> y IN group_carrier
                      (general_linear_group(infinite_adele_ring k)) /\
                !w. w IN infinite_places k
                    ==> norm(ring_matrix_det complex_ring
                              (ring_matrix_map
                                (\z. z(infinite_place_embedding k w)) y) -
                             Cx(&1)) pow 2 +
                        (inv_frob_sq
                          (ring_matrix_map
                            (\z. z(infinite_place_embedding k w)) y) -
                         &2) pow 2 < inv(&n + &2)) /\
     compact_in (general_linear_topology (adele_ring k) (adele_topology k))
                hs /\
     &0 < e
     ==> ?N. !n h y. N <= n /\ h IN hs /\ ~(en n y = Cx(&0))
                     ==> norm(hf(ring_matrix_mul (adele_ring k) h
                                   (arch_gl_embedding k y)) - hf h) < e`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "inv")
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "sup")
       (CONJUNCTS_THEN2 (LABEL_TAC "rr")
         (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)))))))) THEN
  ABBREV_TAC
   `top = prod_topology
           (general_linear_topology (adele_ring (k:A ring))
              (adele_topology k):(cbdapx_ag)topology)
           (general_linear_topology (infinite_adele_ring k)
              (infinite_adele_topology k):(cbdapx_ig)topology)` THEN
  SUBGOAL_THEN
   `topspace(top:(cbdapx_ag#cbdapx_ig)topology) =
    group_carrier(general_linear_group(adele_ring (k:A ring))) CROSS
    group_carrier(general_linear_group(infinite_adele_ring k))`
  ASSUME_TAC THENL
   [EXPAND_TAC "top" THEN
    REWRITE_TAC[TOPSPACE_PROD_TOPOLOGY; TOPSPACE_GENERAL_LINEAR_TOPOLOGY];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `continuous_map
     (top:(cbdapx_ag#cbdapx_ig)topology,
      general_linear_topology (adele_ring (k:A ring)) (adele_topology k))
     FST /\
    continuous_map
     (top,general_linear_topology (infinite_adele_ring k)
            (infinite_adele_topology k)) SND`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "top" THEN
    REWRITE_TAC[CONTINUOUS_MAP_FST; CONTINUOUS_MAP_SND];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `continuous_map
     (top:(cbdapx_ag#cbdapx_ig)topology,
      general_linear_topology (adele_ring (k:A ring)) (adele_topology k))
     (\p. ring_matrix_mul (adele_ring k) (FST p)
            (arch_gl_embedding k (SND p)))`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM glmul] THEN MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
    ASM_SIMP_TAC[TOPOLOGICAL_GROUP_GL2_ADELE_RING; ETA_AX] THEN
    MP_TAC(ISPECL
     [`top:(cbdapx_ag#cbdapx_ig)topology`;
      `general_linear_topology (infinite_adele_ring (k:A ring))
         (infinite_adele_topology k):(cbdapx_ig)topology`;
      `general_linear_topology (adele_ring (k:A ring))
         (adele_topology k):(cbdapx_ag)topology`;
      `SND:cbdapx_ag#cbdapx_ig->cbdapx_ig`;
      `arch_gl_embedding (k:A ring):cbdapx_ig->cbdapx_ag`]
     CONTINUOUS_MAP_COMPOSE) THEN
    REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[CBDAPX_EMBED_CONTINUOUS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `continuous_map
     (top:(cbdapx_ag#cbdapx_ig)topology,euclideanreal)
     (\p. norm((hf:cbdapx_ag->complex)
                 (ring_matrix_mul (adele_ring (k:A ring)) (FST p)
                    (arch_gl_embedding k (SND p))) - hf(FST p)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_MAP_NORM THEN
    MATCH_MP_TAC CONTINUOUS_MAP_VECTOR_SUB THEN CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`top:(cbdapx_ag#cbdapx_ig)topology`;
        `general_linear_topology (adele_ring (k:A ring))
           (adele_topology k):(cbdapx_ag)topology`;
        `euclidean:complex topology`;
        `\p:cbdapx_ag#cbdapx_ig.
            ring_matrix_mul (adele_ring (k:A ring)) (FST p)
              (arch_gl_embedding k (SND p))`;
        `hf:cbdapx_ag->complex`] CONTINUOUS_MAP_COMPOSE) THEN
      REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      MP_TAC(ISPECL
       [`top:(cbdapx_ag#cbdapx_ig)topology`;
        `general_linear_topology (adele_ring (k:A ring))
           (adele_topology k):(cbdapx_ag)topology`;
        `euclidean:complex topology`;
        `FST:cbdapx_ag#cbdapx_ig->cbdapx_ag`;
        `hf:cbdapx_ag->complex`] CONTINUOUS_MAP_COMPOSE) THEN
      REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(hs:cbdapx_ag->bool) SUBSET
    group_carrier(general_linear_group(adele_ring (k:A ring)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`general_linear_topology (adele_ring (k:A ring))
         (adele_topology k):(cbdapx_ag)topology`;
      `hs:cbdapx_ag->bool`] COMPACT_IN_SUBSET_TOPSPACE) THEN
    ASM_REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(c0:cbdapx_ig->bool) SUBSET
    group_carrier(general_linear_group(infinite_adele_ring (k:A ring)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`general_linear_topology (infinite_adele_ring (k:A ring))
         (infinite_adele_topology k):(cbdapx_ig)topology`;
      `c0:cbdapx_ig->bool`] COMPACT_IN_SUBSET_TOPSPACE) THEN
    ASM_REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`top:(cbdapx_ag#cbdapx_ig)topology`;
    `(hs:cbdapx_ag->bool) CROSS (c0:cbdapx_ig->bool)`;
    `{p:cbdapx_ag#cbdapx_ig |
      p IN topspace top /\
      norm((hf:cbdapx_ag->complex)
             (ring_matrix_mul (adele_ring (k:A ring)) (FST p)
                (arch_gl_embedding k (SND p))) - hf(FST p)) < e}`;
    `\n:num.
       {p:cbdapx_ag#cbdapx_ig |
        p IN topspace top /\
        !w. w IN infinite_places (k:A ring)
            ==> norm(ring_matrix_det complex_ring
                      (ring_matrix_map
                        (\z. z(infinite_place_embedding k w)) (SND p)) -
                     Cx(&1)) pow 2 +
                (inv_frob_sq
                  (ring_matrix_map
                    (\z. z(infinite_place_embedding k w)) (SND p)) -
                 &2) pow 2 <= inv(&n + &2)}`]
   COMPACT_IN_DECREASING_CLOSED_SUBSET_OPEN) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [EXPAND_TAC "top" THEN REWRITE_TAC[COMPACT_IN_CROSS] THEN
      ASM_REWRITE_TAC[];
      FIRST_ASSUM(MP_TAC o SPEC `e:real` o CONJUNCT2 o
        GEN_REWRITE_RULE I [CONTINUOUS_MAP_UPPER_LOWER_SEMICONTINUOUS_LT])
      THEN REWRITE_TAC[];
      GEN_TAC THEN MATCH_MP_TAC CLOSED_IN_FORALL_REAL_LE THEN
      REWRITE_TAC[] THEN X_GEN_TAC `w:A->real` THEN DISCH_TAC THEN
      MP_TAC(ISPECL
       [`top:(cbdapx_ag#cbdapx_ig)topology`;
        `general_linear_topology (infinite_adele_ring (k:A ring))
           (infinite_adele_topology k):(cbdapx_ig)topology`;
        `euclideanreal`;
        `SND:cbdapx_ag#cbdapx_ig->cbdapx_ig`;
        `\y:cbdapx_ig.
           norm(ring_matrix_det complex_ring
                 (ring_matrix_map
                   (\z. z(infinite_place_embedding (k:A ring) w)) y) -
                Cx(&1)) pow 2 +
           (inv_frob_sq
             (ring_matrix_map
               (\z. z(infinite_place_embedding k w)) y) - &2) pow 2`]
       CONTINUOUS_MAP_COMPOSE) THEN
      REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CBDAPX_RR_CONTINUOUS THEN
      ASM_SIMP_TAC[INFINITE_PLACE_EMBEDDING];
      REPEAT STRIP_TAC THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
      GEN_TAC THEN STRIP_TAC THEN
      CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      X_GEN_TAC `w:A->real` THEN DISCH_TAC THEN
      TRANS_TAC REAL_LE_TRANS `inv(&n + &2)` THEN
      ASM_SIMP_TAC[CBDAPX_RADIUS];
      ALL_TAC];
    ALL_TAC] THENL
   [REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; IN_ELIM_THM] THEN
    MAP_EVERY X_GEN_TAC [`h:cbdapx_ag`; `y:cbdapx_ig`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC (LABEL_TAC "all")) THEN
    SUBGOAL_THEN
     `(h:cbdapx_ag) IN
      group_carrier(general_linear_group(adele_ring (k:A ring))) /\
      (y:cbdapx_ig) IN
      group_carrier(general_linear_group(infinite_adele_ring k))`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN
      FIRST_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    CONJ_TAC THENL [ASM_REWRITE_TAC[IN_CROSS]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!w. w IN infinite_places (k:A ring)
          ==> norm(ring_matrix_det complex_ring
                    (ring_matrix_map
                      (\z. z(infinite_place_embedding k w))
                      (y:cbdapx_ig)) - Cx(&1)) pow 2 +
              (inv_frob_sq
                (ring_matrix_map
                  (\z. z(infinite_place_embedding k w)) y) - &2) pow 2 =
              &0`
    ASSUME_TAC THENL
     [X_GEN_TAC `w:A->real` THEN DISCH_TAC THEN
      MATCH_MP_TAC(REAL_ARITH `&0 <= x /\ ~(&0 < x) ==> x = &0`) THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_ADD THEN REWRITE_TAC[REAL_LE_POW_2];
        DISCH_TAC] THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP (el 3 (CONJUNCTS CBDAPX_RADIUS))) THEN
      DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN
      USE_THEN "all" (MP_TAC o SPEC `w:A->real` o CONJUNCT2 o
        SPEC `N:num`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `hf:cbdapx_ag->complex`; `h:cbdapx_ag`; `y:cbdapx_ig`]
     CBDAPX_SU2_COMPONENTS_INVARIANT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN TRY(USE_THEN "inv" MATCH_ACCEPT_TAC);
      DISCH_THEN SUBST1_TAC THEN
      ASM_REWRITE_TAC[VECTOR_SUB_REFL; NORM_0]];
    ALL_TAC] THEN
  REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; IN_ELIM_THM] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `N:num` THEN
  DISCH_THEN(LABEL_TAC "N") THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `h:cbdapx_ag`; `y:cbdapx_ig`] THEN
  STRIP_TAC THEN
  USE_THEN "rr" (MP_TAC o SPECL [`n:num`; `y:cbdapx_ig`]) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  USE_THEN "N" (MP_TAC o SPECL [`h:cbdapx_ag`; `y:cbdapx_ig`]) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "sup" MATCH_MP_TAC THEN EXISTS_TAC `n:num` THEN
      FIRST_ASSUM ACCEPT_TAC;
      ASM_REWRITE_TAC[IN_CROSS] THEN
      FIRST_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
      FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `w:A->real` THEN DISCH_TAC THEN
      MATCH_MP_TAC REAL_LT_IMP_LE THEN
      TRANS_TAC REAL_LTE_TRANS `inv(&n + &2)` THEN
      ASM_SIMP_TAC[CBDAPX_RADIUS]];
    SIMP_TAC[]]);;

(* ========================================================================= *)
(* PART 6. The estimates and the theorem.                                    *)
(* ========================================================================= *)

(* The quotient of the convolution with Cx o gn by the integral of gn minus  *)
(* the value: it is the average of the differences hf(h * y) - hf h against  *)
(* gn, so it is at most e if these are at most e where gn is not 0.          *)

let CBDAPX_UNIT_ESTIMATE = prove
 (`!(k:A ring) (hf:cbdapx_ag->complex) (gn:cbdapx_ig->real) c0 h e.
     number_field k /\
     continuous_map
      (general_linear_topology (adele_ring k) (adele_topology k),
       euclidean) hf /\
     continuous_map
      (general_linear_topology (infinite_adele_ring k)
         (infinite_adele_topology k),euclidean) (\y. Cx(gn y)) /\
     (!y. &0 <= gn y) /\
     compact_in (general_linear_topology (infinite_adele_ring k)
                   (infinite_adele_topology k)) c0 /\
     (!y. ~(gn y = &0) ==> y IN c0) /\
     &0 < measure_real_integral (arch_haar_gl2 k) gn /\
     h IN group_carrier(general_linear_group(adele_ring k)) /\
     (!y. ~(gn y = &0)
          ==> norm(hf(ring_matrix_mul (adele_ring k) h
                        (arch_gl_embedding k y)) - hf h) <= e)
     ==> norm(cbd_arch_conv k (\y. Cx(gn y)) hf h /
              Cx(measure_real_integral (arch_haar_gl2 k) gn) - hf h) <= e`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "pos")
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "sup")
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
         (LABEL_TAC "bd"))))))))) THEN
  ABBREV_TAC
   `r = measure_real_integral (arch_haar_gl2 (k:A ring))
          (gn:cbdapx_ig->real)` THEN
  SUBGOAL_THEN
   `!y:cbdapx_ig.
      y IN group_carrier(general_linear_group(infinite_adele_ring
        (k:A ring))) /\ ~(y IN c0)
      ==> Cx(gn y) = Cx(&0)`
  (LABEL_TAC "van") THENL
   [X_GEN_TAC `y:cbdapx_ig` THEN STRIP_TAC THEN REWRITE_TAC[CX_INJ] THEN
    USE_THEN "sup" (MP_TAC o SPEC `y:cbdapx_ig`) THEN
    FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN CONV_TAC TAUT;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `haar_measure (general_linear_group(infinite_adele_ring (k:A ring)))
      (general_linear_topology (infinite_adele_ring k)
         (infinite_adele_topology k)) (arch_haar_gl2 k) /\
    measure_carrier(arch_haar_gl2 k) =
    group_carrier(general_linear_group(infinite_adele_ring k))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[CR_ARCH_HAAR_GL2; CR_ARCH_HAAR_GL2_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_integrable (arch_haar_gl2 (k:A ring))
      (\y:cbdapx_ig. Cx(gn y))`
  (LABEL_TAC "ie") THENL
   [MATCH_MP_TAC HAAR_MEASURE_INTEGRABLE_CONTINUOUS_COMPACT_SUPPORT THEN
    MAP_EVERY EXISTS_TAC
     [`general_linear_group(infinite_adele_ring (k:A ring)):
       (cbdapx_ig)group`;
      `general_linear_topology (infinite_adele_ring (k:A ring))
         (infinite_adele_topology k):(cbdapx_ig)topology`;
      `c0:cbdapx_ig->bool`] THEN
    ASM_REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_real_integrable (arch_haar_gl2 (k:A ring))
      (gn:cbdapx_ig->real)`
  (LABEL_TAC "ig") THENL
   [USE_THEN "ie" MP_TAC THEN
    REWRITE_TAC[measure_integrable; DIMINDEX_2; FORALL_2] THEN
    REWRITE_TAC[GSYM RE_DEF; GSYM IM_DEF; RE_CX; IM_CX; ETA_AX] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_integrable (arch_haar_gl2 (k:A ring))
      (\y:cbdapx_ig.
         (hf:cbdapx_ag->complex)
           (ring_matrix_mul (adele_ring k) h (arch_gl_embedding k y)) *
         Cx(gn y))`
  (LABEL_TAC "ia") THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `hf:cbdapx_ag->complex`; `c0:cbdapx_ig->bool`;
      `h:cbdapx_ag`; `\y:cbdapx_ig. Cx(gn y)`] CRK_ARCH_CONV_INTEGRABLE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_integrable (arch_haar_gl2 (k:A ring))
      (\y:cbdapx_ig.
         ((hf:cbdapx_ag->complex)
            (ring_matrix_mul (adele_ring k) h (arch_gl_embedding k y)) -
          hf h) * Cx(gn y)) /\
    measure_integral (arch_haar_gl2 k)
      (\y:cbdapx_ig.
         (hf(ring_matrix_mul (adele_ring k) h (arch_gl_embedding k y)) -
          hf h) * Cx(gn y)) =
    measure_integral (arch_haar_gl2 k)
      (\y:cbdapx_ig.
         hf(ring_matrix_mul (adele_ring k) h (arch_gl_embedding k y)) *
         Cx(gn y)) - hf h * Cx r`
  (CONJUNCTS_THEN2 (LABEL_TAC "dint") (LABEL_TAC "eq")) THENL
   [MP_TAC(ISPECL
     [`arch_haar_gl2 (k:A ring)`; `\y:cbdapx_ig. Cx(gn y)`;
      `(hf:cbdapx_ag->complex) h`] MEASURE_INTEGRAL_COMPLEX_LMUL) THEN
    ASM_REWRITE_TAC[MEASURE_INTEGRAL_CX] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`arch_haar_gl2 (k:A ring)`;
      `\y:cbdapx_ig.
         (hf:cbdapx_ag->complex)
           (ring_matrix_mul (adele_ring (k:A ring)) h
              (arch_gl_embedding k y)) * Cx(gn y)`;
      `\y:cbdapx_ig. (hf:cbdapx_ag->complex) h * Cx(gn y)`]
     MEASURE_INTEGRAL_SUB) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[GSYM COMPLEX_SUB_RDISTRIB];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `cbd_arch_conv (k:A ring) (\y. Cx(gn y)) (hf:cbdapx_ag->complex) h =
    measure_integral (arch_haar_gl2 k)
      (\y:cbdapx_ig.
         hf(ring_matrix_mul (adele_ring k) h (arch_gl_embedding k y)) *
         Cx(gn y))`
  SUBST1_TAC THENL [ASM_REWRITE_TAC[cbd_arch_conv]; ALL_TAC] THEN
  SUBGOAL_THEN `~(Cx r = Cx(&0))` ASSUME_TAC THENL
   [REWRITE_TAC[CX_INJ] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_integral (arch_haar_gl2 (k:A ring))
      (\y:cbdapx_ig.
         (hf:cbdapx_ag->complex)
           (ring_matrix_mul (adele_ring k) h (arch_gl_embedding k y)) *
         Cx(gn y)) / Cx r - hf h =
    measure_integral (arch_haar_gl2 k)
      (\y:cbdapx_ig.
         (hf(ring_matrix_mul (adele_ring k) h (arch_gl_embedding k y)) -
          hf h) * Cx(gn y)) / Cx r`
  SUBST1_TAC THENL
   [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `~(Cx r = Cx(&0))` THEN
    CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  REMOVE_THEN "eq" (K ALL_TAC) THEN
  REWRITE_TAC[COMPLEX_NORM_DIV; COMPLEX_NORM_CX] THEN
  ASM_SIMP_TAC[REAL_ARITH `&0 < r ==> abs r = r`; REAL_LE_LDIV_EQ] THEN
  MP_TAC(ISPECL
   [`arch_haar_gl2 (k:A ring)`; `gn:cbdapx_ig->real`; `e:real`]
   MEASURE_REAL_INTEGRAL_LMUL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN
  MATCH_MP_TAC MEASURE_INTEGRAL_NORM_LE_MAJORANT THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `y:cbdapx_ig` THEN DISCH_TAC THEN
  REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX] THEN
  SUBGOAL_THEN `abs((gn:cbdapx_ig->real) y) = gn y` SUBST1_TAC THENL
   [USE_THEN "pos" (MP_TAC o SPEC `y:cbdapx_ig`) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `(gn:cbdapx_ig->real) y = &0` THENL
   [ASM_REWRITE_TAC[REAL_MUL_RZERO; REAL_LE_REFL]; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL
   [USE_THEN "bd" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    USE_THEN "pos" MATCH_ACCEPT_TAC]);;

(* The difference of two convolutions with the same factor q of compact      *)
(* support: if fc / c - hf has norm at most e at the points h * z, z in the  *)
(* support of q, then cbd_arch_conv k q fc h / c - cbd_arch_conv k q hf h    *)
(* has norm at most e times the integral of norm o q.                        *)

let CBDAPX_CONV_DIFFERENCE = prove
 (`!(k:A ring) (fc:cbdapx_ag->complex) (hf:cbdapx_ag->complex)
    (q:cbdapx_ig->complex) cs h c e.
     number_field k /\
     continuous_map
      (general_linear_topology (adele_ring k) (adele_topology k),
       euclidean) fc /\
     continuous_map
      (general_linear_topology (adele_ring k) (adele_topology k),
       euclidean) hf /\
     continuous_map
      (general_linear_topology (infinite_adele_ring k)
         (infinite_adele_topology k),euclidean) q /\
     compact_in (general_linear_topology (infinite_adele_ring k)
                   (infinite_adele_topology k)) cs /\
     (!y. y IN group_carrier(general_linear_group(infinite_adele_ring k)) /\
          ~(y IN cs) ==> q y = Cx(&0)) /\
     h IN group_carrier(general_linear_group(adele_ring k)) /\
     (!z. z IN group_carrier(general_linear_group(infinite_adele_ring k)) /\
          z IN cs
          ==> norm(fc(ring_matrix_mul (adele_ring k) h
                        (arch_gl_embedding k z)) / c -
                   hf(ring_matrix_mul (adele_ring k) h
                        (arch_gl_embedding k z))) <= e)
     ==> norm(cbd_arch_conv k q fc h / c - cbd_arch_conv k q hf h) <=
         e * measure_real_integral (arch_haar_gl2 k) (\z. norm(q z))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "van")
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "bd")))))))) THEN
  ASM_REWRITE_TAC[cbd_arch_conv] THEN
  SUBGOAL_THEN
   `haar_measure (general_linear_group(infinite_adele_ring (k:A ring)))
      (general_linear_topology (infinite_adele_ring k)
         (infinite_adele_topology k)) (arch_haar_gl2 k) /\
    measure_carrier(arch_haar_gl2 k) =
    group_carrier(general_linear_group(infinite_adele_ring k))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[CR_ARCH_HAAR_GL2; CR_ARCH_HAAR_GL2_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_integrable (arch_haar_gl2 (k:A ring))
      (\y:cbdapx_ig.
         (fc:cbdapx_ag->complex)
           (ring_matrix_mul (adele_ring k) h (arch_gl_embedding k y)) *
         q y) /\
    measure_integrable (arch_haar_gl2 k)
      (\y:cbdapx_ig.
         (hf:cbdapx_ag->complex)
           (ring_matrix_mul (adele_ring k) h (arch_gl_embedding k y)) *
         q y)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC CRK_ARCH_CONV_INTEGRABLE THEN
    EXISTS_TAC `cs:cbdapx_ig->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_integrable (arch_haar_gl2 (k:A ring))
      (\y:cbdapx_ig.
         ((fc:cbdapx_ag->complex)
            (ring_matrix_mul (adele_ring k) h (arch_gl_embedding k y)) / c -
          (hf:cbdapx_ag->complex)
            (ring_matrix_mul (adele_ring k) h (arch_gl_embedding k y))) *
         q y) /\
    measure_integral (arch_haar_gl2 k)
      (\y:cbdapx_ig.
         (fc(ring_matrix_mul (adele_ring k) h (arch_gl_embedding k y)) / c -
          hf(ring_matrix_mul (adele_ring k) h (arch_gl_embedding k y))) *
         q y) =
    inv c *
    measure_integral (arch_haar_gl2 k)
      (\y:cbdapx_ig.
         fc(ring_matrix_mul (adele_ring k) h (arch_gl_embedding k y)) *
         q y) -
    measure_integral (arch_haar_gl2 k)
      (\y:cbdapx_ig.
         hf(ring_matrix_mul (adele_ring k) h (arch_gl_embedding k y)) *
         q y)`
  (CONJUNCTS_THEN2 (LABEL_TAC "dint") (LABEL_TAC "eq")) THENL
   [SUBGOAL_THEN
     `(\y:cbdapx_ig.
         ((fc:cbdapx_ag->complex)
            (ring_matrix_mul (adele_ring (k:A ring)) h
               (arch_gl_embedding k y)) / c -
          (hf:cbdapx_ag->complex)
            (ring_matrix_mul (adele_ring k) h (arch_gl_embedding k y))) *
         q y) =
      (\y. inv c *
           (fc(ring_matrix_mul (adele_ring k) h (arch_gl_embedding k y)) *
            q y) -
           hf(ring_matrix_mul (adele_ring k) h (arch_gl_embedding k y)) *
           q y)`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; complex_div] THEN GEN_TAC THEN
      CONV_TAC COMPLEX_RING;
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`arch_haar_gl2 (k:A ring)`;
      `\y:cbdapx_ig.
         (fc:cbdapx_ag->complex)
           (ring_matrix_mul (adele_ring (k:A ring)) h
              (arch_gl_embedding k y)) * q y`;
      `inv(c:complex)`] MEASURE_INTEGRAL_COMPLEX_LMUL) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`arch_haar_gl2 (k:A ring)`;
      `\y:cbdapx_ig.
         inv c *
         ((fc:cbdapx_ag->complex)
            (ring_matrix_mul (adele_ring (k:A ring)) h
               (arch_gl_embedding k y)) * q y)`;
      `\y:cbdapx_ig.
         (hf:cbdapx_ag->complex)
           (ring_matrix_mul (adele_ring (k:A ring)) h
              (arch_gl_embedding k y)) * q y`]
     MEASURE_INTEGRAL_SUB) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_integral (arch_haar_gl2 (k:A ring))
      (\y:cbdapx_ig.
         (fc:cbdapx_ag->complex)
           (ring_matrix_mul (adele_ring k) h (arch_gl_embedding k y)) *
         q y) / c -
    measure_integral (arch_haar_gl2 k)
      (\y:cbdapx_ig.
         (hf:cbdapx_ag->complex)
           (ring_matrix_mul (adele_ring k) h (arch_gl_embedding k y)) *
         q y) =
    measure_integral (arch_haar_gl2 k)
      (\y:cbdapx_ig.
         (fc(ring_matrix_mul (adele_ring k) h (arch_gl_embedding k y)) / c -
          hf(ring_matrix_mul (adele_ring k) h (arch_gl_embedding k y))) *
         q y)`
  SUBST1_TAC THENL
   [ASM_REWRITE_TAC[] THEN REWRITE_TAC[complex_div] THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  REMOVE_THEN "eq" (K ALL_TAC) THEN
  SUBGOAL_THEN
   `measure_integrable (arch_haar_gl2 (k:A ring)) (q:cbdapx_ig->complex)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC HAAR_MEASURE_INTEGRABLE_CONTINUOUS_COMPACT_SUPPORT THEN
    MAP_EVERY EXISTS_TAC
     [`general_linear_group(infinite_adele_ring (k:A ring)):
       (cbdapx_ig)group`;
      `general_linear_topology (infinite_adele_ring (k:A ring))
         (infinite_adele_topology k):(cbdapx_ig)topology`;
      `cs:cbdapx_ig->bool`] THEN
    ASM_REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`arch_haar_gl2 (k:A ring)`;
    `\z:cbdapx_ig. norm((q:cbdapx_ig->complex) z)`; `e:real`]
   MEASURE_REAL_INTEGRAL_LMUL) THEN
  ASM_SIMP_TAC[MEASURE_REAL_INTEGRABLE_NORM_OF_INTEGRABLE] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN
  MATCH_MP_TAC MEASURE_INTEGRAL_NORM_LE_MAJORANT THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `z:cbdapx_ig` THEN DISCH_TAC THEN
  REWRITE_TAC[COMPLEX_NORM_MUL] THEN
  ASM_CASES_TAC `(z:cbdapx_ig) IN cs` THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[NORM_POS_LE] THEN
    USE_THEN "bd" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    USE_THEN "van" (MP_TAC o SPEC `z:cbdapx_ig`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[COMPLEX_NORM_0; REAL_MUL_RZERO; REAL_LE_REFL]]);;

(* The estimate of the unit, uniform on a compact set hs of GL2 of the       *)
(* adeles: the quotient of cbd_arch_conv k (en n) hf by the integral of en n *)
(* is within e of hf on hs from some n on.                                   *)

let CBDAPX_UNIT_UNIFORM = prove
 (`!(k:A ring) (hf:cbdapx_ag->complex) (en:num->cbdapx_ig->complex)
    gn c0 hs e.
     number_field k /\ real_infinite_places k = {} /\
     continuous_map
      (general_linear_topology (adele_ring k) (adele_topology k),
       euclidean) hf /\
     (!w m x. w IN infinite_places k /\ complex_row_isometry m /\
              ring_matrix_det complex_ring m = Cx(&1) /\
              x IN group_carrier(general_linear_group(adele_ring k))
              ==> hf(ring_matrix_mul (adele_ring k) x
                       (arch_gl_incl_at k w m)) = hf x) /\
     (!n y. en n y = Cx(gn n y)) /\
     (!n y. &0 <= gn n y) /\
     (!n. continuous_map
           (general_linear_topology (infinite_adele_ring k)
              (infinite_adele_topology k),euclidean) (en n)) /\
     compact_in (general_linear_topology (infinite_adele_ring k)
                   (infinite_adele_topology k)) c0 /\
     (!n y. ~(en n y = Cx(&0)) ==> y IN c0) /\
     (!n. &0 < measure_real_integral (arch_haar_gl2 k) (gn n)) /\
     (!n y. ~(en n y = Cx(&0))
            ==> y IN group_carrier
                      (general_linear_group(infinite_adele_ring k)) /\
                !w. w IN infinite_places k
                    ==> norm(ring_matrix_det complex_ring
                              (ring_matrix_map
                                (\z. z(infinite_place_embedding k w)) y) -
                             Cx(&1)) pow 2 +
                        (inv_frob_sq
                          (ring_matrix_map
                            (\z. z(infinite_place_embedding k w)) y) -
                         &2) pow 2 < inv(&n + &2)) /\
     compact_in (general_linear_topology (adele_ring k) (adele_topology k))
                hs /\
     &0 < e
     ==> ?N. !n h. N <= n /\ h IN hs
                   ==> norm(cbd_arch_conv k (en n) hf h /
                            Cx(measure_real_integral (arch_haar_gl2 k)
                                 (gn n)) - hf h) < e`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "inv")
     (CONJUNCTS_THEN2 (LABEL_TAC "val") (CONJUNCTS_THEN2 (LABEL_TAC "pos")
       (CONJUNCTS_THEN2 (LABEL_TAC "cont") (CONJUNCTS_THEN2 ASSUME_TAC
         (CONJUNCTS_THEN2 (LABEL_TAC "sup") (CONJUNCTS_THEN2
           (LABEL_TAC "int") (CONJUNCTS_THEN2 (LABEL_TAC "rr")
             (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)))))))))))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `hf:cbdapx_ag->complex`; `en:num->cbdapx_ig->complex`;
    `c0:cbdapx_ig->bool`; `hs:cbdapx_ag->bool`; `e / &2`]
   CBDAPX_UNIFORM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[REAL_HALF] THEN
    TRY(REPEAT CONJ_TAC THEN FIRST_ASSUM MATCH_ACCEPT_TAC);
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `N:num` THEN
  DISCH_THEN(LABEL_TAC "N") THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `h:cbdapx_ag`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(en:num->cbdapx_ig->complex) n = (\y. Cx(gn n y))`
  (LABEL_TAC "enn") THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN
    USE_THEN "val" (fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `hf:cbdapx_ag->complex`; `(gn:num->cbdapx_ig->real) n`;
    `c0:cbdapx_ig->bool`; `h:cbdapx_ag`; `e / &2`]
   CBDAPX_UNIT_ESTIMATE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "cont" (MP_TAC o SPEC `n:num`) THEN
      USE_THEN "enn" (fun th -> REWRITE_TAC[th]);
      USE_THEN "pos" (fun th -> REWRITE_TAC[th]);
      FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `y:cbdapx_ig` THEN DISCH_TAC THEN
      USE_THEN "sup" MATCH_MP_TAC THEN EXISTS_TAC `n:num` THEN
      USE_THEN "val" (fun th -> REWRITE_TAC[th; CX_INJ]) THEN
      FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "int" MATCH_ACCEPT_TAC;
      MP_TAC(ISPECL
       [`general_linear_topology (adele_ring (k:A ring))
           (adele_topology k):(cbdapx_ag)topology`;
        `hs:cbdapx_ag->bool`] COMPACT_IN_SUBSET_TOPSPACE) THEN
      ASM_REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY; SUBSET] THEN
      DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `y:cbdapx_ig` THEN DISCH_TAC THEN
      MATCH_MP_TAC REAL_LT_IMP_LE THEN USE_THEN "N" MATCH_MP_TAC THEN
      EXISTS_TAC `n:num` THEN
      USE_THEN "val" (fun th -> REWRITE_TAC[th; CX_INJ]) THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    USE_THEN "enn" (fun th -> REWRITE_TAC[th]) THEN
    MATCH_MP_TAC(REAL_ARITH `&0 < e ==> x <= e / &2 ==> x < e`) THEN
    FIRST_ASSUM ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* THE THEOREM.                                                              *)
(* ------------------------------------------------------------------------- *)

let ARCH_ALGEBRA_APPROXIMATE_UNIT =
  let glmul = el 3 (CONJUNCTS GENERAL_LINEAR_GROUP) in
  prove
 (`!(k:A ring).
     number_field k /\ real_infinite_places k = {}
     ==> ?en cn.
           (!n:num. en n IN cbd_arch_algebra k (cbd_ktypes k)) /\
           (!n:num. ~(cn n = Cx(&0))) /\
           (!hf h.
              continuous_map
               (general_linear_topology (adele_ring k) (adele_topology k),
                euclidean) hf /\
              (!w m x. w IN infinite_places k /\ complex_row_isometry m /\
                       ring_matrix_det complex_ring m = Cx(&1) /\
                       x IN group_carrier(general_linear_group(adele_ring k))
                       ==> hf(ring_matrix_mul (adele_ring k) x
                              (arch_gl_incl_at k w m)) = hf x) /\
              h IN group_carrier(general_linear_group(adele_ring k))
              ==> ((\n. cbd_arch_conv k (en n) hf h / cn n) --> hf h)
                  sequentially) /\
           (!hf q cs h.
              continuous_map
               (general_linear_topology (adele_ring k) (adele_topology k),
                euclidean) hf /\
              (!w m x. w IN infinite_places k /\ complex_row_isometry m /\
                       ring_matrix_det complex_ring m = Cx(&1) /\
                       x IN group_carrier(general_linear_group(adele_ring k))
                       ==> hf(ring_matrix_mul (adele_ring k) x
                              (arch_gl_incl_at k w m)) = hf x) /\
              continuous_map
               (general_linear_topology (infinite_adele_ring k)
                  (infinite_adele_topology k),euclidean) q /\
              compact_in (general_linear_topology (infinite_adele_ring k)
                            (infinite_adele_topology k)) cs /\
              (!y. y IN group_carrier
                         (general_linear_group(infinite_adele_ring k)) /\
                   ~(y IN cs) ==> q y = Cx(&0)) /\
              h IN group_carrier(general_linear_group(adele_ring k))
              ==> ((\n. cbd_arch_conv k q (cbd_arch_conv k (en n) hf) h /
                        cn n) --> cbd_arch_conv k q hf h) sequentially)`,
  X_GEN_TAC `k:A ring` THEN STRIP_TAC THEN
  MP_TAC(SPEC `k:A ring` CBDAPX_UNIT_DATA) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `en:num->cbdapx_ig->complex`
   (X_CHOOSE_THEN `gn:num->cbdapx_ig->real`
     (X_CHOOSE_THEN `c0:cbdapx_ig->bool`
       (CONJUNCTS_THEN2 (LABEL_TAC "alg") (CONJUNCTS_THEN2 (LABEL_TAC "val")
         (CONJUNCTS_THEN2 (LABEL_TAC "pos") (CONJUNCTS_THEN2
           (LABEL_TAC "cont") (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
             (LABEL_TAC "sup") (CONJUNCTS_THEN2 (LABEL_TAC "int")
               (LABEL_TAC "rr"))))))))))) THEN
  MAP_EVERY EXISTS_TAC
   [`en:num->cbdapx_ig->complex`;
    `\n:num. Cx(measure_real_integral (arch_haar_gl2 (k:A ring))
                  ((gn:num->cbdapx_ig->real) n))`] THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [USE_THEN "alg" ACCEPT_TAC;
    GEN_TAC THEN REWRITE_TAC[CX_INJ] THEN
    USE_THEN "int" (MP_TAC o SPEC `n:num`) THEN REAL_ARITH_TAC;
    MAP_EVERY X_GEN_TAC [`hf:cbdapx_ag->complex`; `h:cbdapx_ag`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "inv") ASSUME_TAC)) THEN
    REWRITE_TAC[LIM_SEQUENTIALLY; dist] THEN
    X_GEN_TAC `e:real` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `hf:cbdapx_ag->complex`; `en:num->cbdapx_ig->complex`;
      `gn:num->cbdapx_ig->real`; `c0:cbdapx_ig->bool`; `{h:cbdapx_ag}`;
      `e:real`] CBDAPX_UNIT_UNIFORM) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[COMPACT_IN_SING; TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
      TRY(REPEAT CONJ_TAC THEN FIRST_ASSUM MATCH_ACCEPT_TAC);
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `N:num` THEN DISCH_TAC THEN
      X_GEN_TAC `n:num` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[IN_SING]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC
   [`hf:cbdapx_ag->complex`; `q:cbdapx_ig->complex`; `cs:cbdapx_ig->bool`;
    `h:cbdapx_ag`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "inv")
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "van") ASSUME_TAC))))) THEN
  REWRITE_TAC[LIM_SEQUENTIALLY; dist] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  ABBREV_TAC
   `qn = measure_real_integral (arch_haar_gl2 (k:A ring))
           (\z:cbdapx_ig. norm((q:cbdapx_ig->complex) z))` THEN
  SUBGOAL_THEN `&0 < abs qn + &1` ASSUME_TAC THENL
   [REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < e / (abs qn + &1)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_DIV]; ALL_TAC] THEN
  SUBGOAL_THEN `e / (abs qn + &1) * qn < e` ASSUME_TAC THENL
   [TRANS_TAC REAL_LET_TRANS `e / (abs qn + &1) * abs qn` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_ABS_LE] THEN
      MATCH_MP_TAC REAL_LT_IMP_LE THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    TRANS_TAC REAL_LTE_TRANS `e / (abs qn + &1) * (abs qn + &1)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_LMUL THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_EQ_IMP_LE THEN MATCH_MP_TAC REAL_DIV_RMUL THEN
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `compact_in
     (general_linear_topology (adele_ring (k:A ring)) (adele_topology k))
     (IMAGE (\z:cbdapx_ig.
               ring_matrix_mul (adele_ring k) (h:cbdapx_ag)
                 (arch_gl_embedding k z)) cs)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC IMAGE_COMPACT_IN THEN
    EXISTS_TAC
     `general_linear_topology (infinite_adele_ring (k:A ring))
        (infinite_adele_topology k):(cbdapx_ig)topology` THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[GSYM glmul] THEN MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
    ASM_SIMP_TAC[TOPOLOGICAL_GROUP_GL2_ADELE_RING; CONTINUOUS_MAP_CONST;
                 TOPSPACE_GENERAL_LINEAR_TOPOLOGY; CBDAPX_EMBED_CONTINUOUS;
                 ETA_AX];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `hf:cbdapx_ag->complex`; `en:num->cbdapx_ig->complex`;
    `gn:num->cbdapx_ig->real`; `c0:cbdapx_ig->bool`;
    `IMAGE (\z:cbdapx_ig.
              ring_matrix_mul (adele_ring (k:A ring)) (h:cbdapx_ag)
                (arch_gl_embedding k z)) cs`;
    `e / (abs qn + &1)`] CBDAPX_UNIT_UNIFORM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    TRY(REPEAT CONJ_TAC THEN FIRST_ASSUM MATCH_ACCEPT_TAC);
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `N:num` THEN
  DISCH_THEN(LABEL_TAC "N") THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `cbd_arch_conv (k:A ring) ((en:num->cbdapx_ig->complex) n)
       (hf:cbdapx_ag->complex)`;
    `hf:cbdapx_ag->complex`; `q:cbdapx_ig->complex`; `cs:cbdapx_ig->bool`;
    `h:cbdapx_ag`;
    `Cx(measure_real_integral (arch_haar_gl2 (k:A ring))
          ((gn:num->cbdapx_ig->real) n))`;
    `e / (abs qn + &1)`] CBDAPX_CONV_DIFFERENCE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC ARCH_CONV_CONTINUOUS THEN
      EXISTS_TAC `c0:cbdapx_ig->bool` THEN REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC;
        USE_THEN "cont" MATCH_ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC;
        X_GEN_TAC `y:cbdapx_ig` THEN STRIP_TAC THEN
        USE_THEN "sup" (MP_TAC o SPECL [`n:num`; `y:cbdapx_ig`]) THEN
        FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
        CONV_TAC TAUT];
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "van" ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `z:cbdapx_ig` THEN STRIP_TAC THEN
      MATCH_MP_TAC REAL_LT_IMP_LE THEN USE_THEN "N" MATCH_MP_TAC THEN
      CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `z:cbdapx_ig` THEN
      ASM_REWRITE_TAC[]];
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(REAL_ARITH `y < e ==> x <= y ==> x < e`) THEN
    FIRST_ASSUM ACCEPT_TAC]);;

remove_type_abbrev "cbdapx_ag";;
remove_type_abbrev "cbdapx_ig";;
the_interface := cbd_ann_approx_unit_saved_interface;;
type_invention_error := cbd_ann_approx_unit_saved_tie;;
