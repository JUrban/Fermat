(* ========================================================================= *)
(* Langlands-Tunnell at 3: the convolution and the flat of test functions    *)
(* on GL2 of the adeles of a number field are test functions (definitions:   *)
(* FLT/cbd_defs.ml, FLT/unitfactor.ml, FLT/spectralcusp.ml).                 *)
(*                                                                           *)
(* GENERAL STATEMENTS:                                                       *)
(*   OPEN_IN_FORALL_FINITE                                                   *)
(*   VSUM_NUMSEG_LT_ADD, VSUM_NUMSEG_LT_FAMILY_CLOSED                        *)
(*   CONVOLUTION_INTEGRAND_CONTINUOUS_BOREL_INTEGRABLE,                      *)
(*     LOCALLY_CONSTANT_COMPACT_SUPPORT_CONVOLUTION,                         *)
(*     CONVOLUTION_INTEGRAL_VSUM: convolution integrals for a Haar measure   *)
(*   COMPLEX_FUNCTION_SPAN_INDUCT                                            *)
(*   CX_RPOW_PRODUCT                                                         *)
(*                                                                           *)
(* THE MAIN STATEMENTS:                                                      *)
(*   STF_CONV_PURE         the convolution of two functions with unit        *)
(*                         factorizations over s has one: c times the        *)
(*                         archimedean convolution, the local convolutions   *)
(*                         (c > 0 does not depend on s). From the product    *)
(*                         formula of the Haar measure,                      *)
(*                         ADELE_GL2_HAAR_INTEGRAL_LOCAL_PRODUCT (           *)
(*                         FLT/cbd_orb_measure.ml): c is its                 *)
(*                         constant (STFC_CONV_PURE_POINT).                  *)
(*   STF_CONVOLUTION_TEST_FN  the convolution of two test functions for a    *)
(*                         level is one: pure tensors by STF_CONV_PURE,      *)
(*                         the archimedean algebra of the two weight         *)
(*                         types is closed under convolution                 *)
(*                         (STFC_ARCH_ALGEBRA_CONVOLUTION: left type of      *)
(*                         the first, right type of the second factor;       *)
(*                         different weights give 0 by the central           *)
(*                         element -1 at a real place), bilinearity          *)
(*                         (STFC_CONVOLUTION_VSUM).                          *)
(*   STF_CONVOLUTION       with it, conv_op of the convolution is the        *)
(*                         composition (STF_CONVOLUTION_CONV_OP).            *)
(*   STF_FLAT_TEST_FN      the flat of a test function is one: the idele     *)
(*                         norm of the determinant is the product of its     *)
(*                         archimedean and local parts on elements           *)
(*                         integral outside s (STFC_NORM_SPLIT, from         *)
(*                         IDELE_NORM_DET_EQ_1_COMPACT_SUBGROUP), so the     *)
(*                         flat of a unit factorization is one               *)
(*                         (STFC_FLAT_UNIT_FACTORIZATION); the flat keeps    *)
(*                         the two weight types (STFC_ARCH_FLAT_ALGEBRA).    *)
(*                                                                           *)
(* FLT/cbd_stf_testfn.ml is a needs line:                                    *)
(* STF_UNIT_FACT_CONTINUOUS_COMPACT gives continuity and compact support of  *)
(* functions with a unit factorization, and STF_TENSOR_COMPACT_SUPPORT the   *)
(* support of a restricted tensor. Numeral priorities are pinned for the     *)
(* text and the interface is restored at the end; type_invention_error is    *)
(* on for the text.                                                          *)
(* ========================================================================= *)

let cbd_stf_convolution_saved_tie = !type_invention_error;;
(* The 17 needs lines of FLT/cbd_defs.ml that come before its Fourier        *)
(* file, in its order, then FLT/adele_glhaar.ml (it must be loaded           *)
(* before Autoformalization/fourier_transform.ml, which defines the constant *)
(* eta that adele_glhaar.ml uses as a variable), then the definitions and    *)
(* the needs lines of the files on the trace formula.                        *)
type_invention_error := false;;
needs "FLT/spectralcusp.ml";;
type_invention_error := false;;
needs "FLT/cuttrace.ml";;
type_invention_error := false;;
needs "FLT/unitfactor.ml";;
type_invention_error := false;;
needs "FLT/adelickernel.ml";;
needs "FLT/twistednormclass.ml";;
type_invention_error := false;;
needs "FLT/oddvanishing.ml";;
type_invention_error := false;;
needs "FLT/casimirshift.ml";;
type_invention_error := false;;
needs "FLT/archoccurs.ml";;
type_invention_error := false;;
needs "FLT/localgl2hecke.ml";;
type_invention_error := false;;
needs "FLT/mf_analysis.ml";;
type_invention_error := false;;
needs "FLT/spectralleaves.ml";;
type_invention_error := false;;
needs "FLT/spectralcuspops.ml";;
type_invention_error := false;;
needs "FLT/spectralcuspfd.ml";;
type_invention_error := false;;
needs "FLT/ltlines.ml";;
type_invention_error := false;;
needs "FLT/cfunhaarint.ml";;
type_invention_error := false;;
needs "FLT/cbd_hs_defs.ml";;
type_invention_error := false;;
needs "FLT/archorbsplit.ml";;
type_invention_error := false;;
needs "FLT/archabel.ml";;
type_invention_error := false;;
needs "FLT/adele_glhaar.ml";;
type_invention_error := false;;
needs "FLT/cbd_gps_defs.ml";;
type_invention_error := false;;
needs "FLT/spectralcuspcosetsum.ml";;
type_invention_error := false;;
needs "FLT/convcomm.ml";;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/adelicheckecoset.ml";;
(* The product structure of the Haar measure of GL2 of the adeles            *)
(* (ADELE_GL2_HAAR_INTEGRAL_LOCAL_PRODUCT) and its needs lines.              *)
type_invention_error := false;;
needs "FLT/localhaar.ml";;
type_invention_error := false;;
needs "FLT/haaropensub.ml";;
type_invention_error := false;;
needs "FLT/adele_haargl2.ml";;
type_invention_error := false;;
needs "FLT/cbd_orb_measure.ml";;
(* FLT/cbd_stf_testfn.ml (test functions, unit factorizations, the           *)
(* level unit): its theorems are used here.                                  *)
type_invention_error := false;;
needs "FLT/cbd_stf_testfn.ml";;
type_invention_error := true;;

let cbd_stf_convolution_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* ========================================================================= *)
(* General lemmas (no prefix).                                               *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Open sets given by finitely many open conditions.                         *)
(* ------------------------------------------------------------------------- *)

let OPEN_IN_FORALL_FINITE = prove
 (`!(top:A topology) (u:K->A->bool) (s:K->bool).
        FINITE s
        ==> (!p. p IN s ==> open_in top (u p))
            ==> open_in top {x | x IN topspace top /\ !p. p IN s ==> x IN u
              p}`,
  GEN_TAC THEN GEN_TAC THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  REWRITE_TAC[NOT_IN_EMPTY; FORALL_IN_INSERT] THEN CONJ_TAC THENL
   [REWRITE_TAC[SET_RULE `{x:A | x IN t} = t`; OPEN_IN_TOPSPACE];
    MAP_EVERY X_GEN_TAC [`a:K`; `s:K->bool`] THEN REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `{x:A | x IN topspace top /\ x IN u (a:K) /\ !p. p IN s ==> x IN u p} =
      u a INTER {x | x IN topspace top /\ !p. p IN s ==> x IN u p}`
    SUBST1_TAC THENL [SET_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC OPEN_IN_INTER THEN ASM_MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Sums over {j | j < m + n}, and finite sums of finite sums of members of   *)
(* a class of functions.                                                     *)
(* ------------------------------------------------------------------------- *)

let VSUM_NUMSEG_LT_ADD = prove
 (`!(f:num->real^N) m n.
        vsum {j | j < m + n} f =
        vsum {j | j < m} f + vsum {j | j < n} (\j. f(m + j))`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[ADD_CLAUSES; CONJUNCT1 LT; EMPTY_GSPEC; VSUM_CLAUSES;
                VECTOR_ADD_RID];
    SUBGOAL_THEN
     `{j | j < m + SUC n} = (m + n) INSERT {j | j < m + n} /\
      {j | j < SUC n} = n INSERT {j | j < n}`
    (CONJUNCTS_THEN SUBST1_TAC) THENL
     [REWRITE_TAC[EXTENSION; IN_INSERT; IN_ELIM_THM] THEN ARITH_TAC;
      ALL_TAC] THEN
    SIMP_TAC[VSUM_CLAUSES; FINITE_NUMSEG_LT; IN_ELIM_THM; LT_REFL] THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_ACCEPT_TAC(VECTOR_ARITH `!a b c:real^N. a + b + c = b + a + c`)]);;

let VSUM_NUMSEG_LT_FAMILY_CLOSED = prove
 (`!(P:(A->real^N)->bool) (n:num) (ft:num->A->real^N).
        (!i. i < n
             ==> ?(m:num) fj. (!j. j < m ==> P (fj j)) /\
                              !x. ft i x = vsum {j | j < m} (\j. fj j x))
        ==> ?(m:num) fj. (!j. j < m ==> P (fj j)) /\
                         !x. vsum {i | i < n} (\i. ft i x) =
                             vsum {j | j < m} (\j. fj j x)`,
  GEN_TAC THEN INDUCT_TAC THEN GEN_TAC THENL
   [DISCH_TAC THEN
    MAP_EVERY EXISTS_TAC [`0`; `(\j x. vec 0):num->A->real^N`] THEN
    REWRITE_TAC[CONJUNCT1 LT; EMPTY_GSPEC; VSUM_CLAUSES];
    ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "hyp") THEN
  USE_THEN "hyp" (MP_TAC o SPEC `n:num`) THEN
  ANTS_TAC THENL [ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `m2:num` (X_CHOOSE_THEN `f2:num->A->real^N`
   (CONJUNCTS_THEN2 (LABEL_TAC "p2") (LABEL_TAC "e2")))) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `ft:num->A->real^N`) THEN ANTS_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    USE_THEN "hyp" MATCH_MP_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `m1:num` (X_CHOOSE_THEN `f1:num->A->real^N`
   (CONJUNCTS_THEN2 (LABEL_TAC "p1") (LABEL_TAC "e1")))) THEN
  MAP_EVERY EXISTS_TAC
   [`m2 + m1:num`;
    `(\j. if j < m2 then f2 j else f1 (j - m2)):num->A->real^N`] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN BETA_TAC THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[] THEN
    USE_THEN "p1" MATCH_MP_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `x:A` THEN
  SUBGOAL_THEN `{i | i < SUC n} = n INSERT {i | i < n}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_INSERT; IN_ELIM_THM] THEN ARITH_TAC;
    ALL_TAC] THEN
  SIMP_TAC[VSUM_CLAUSES; FINITE_NUMSEG_LT; IN_ELIM_THM; LT_REFL] THEN
  ASM_REWRITE_TAC[VSUM_NUMSEG_LT_ADD] THEN
  REWRITE_TAC[ARITH_RULE `~(m2 + j < m2:num)`; ADD_SUB2] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC VSUM_EQ THEN
  SIMP_TAC[IN_ELIM_THM]);;

(* ------------------------------------------------------------------------- *)
(* Convolution integrals on a group with a Haar measure: the integrand       *)
(* y |-> f1 y * f2 (y^-1 x) is continuous, Borel measurable and integrable   *)
(* when f1, f2 are continuous and f1 has compact support; the convolution    *)
(* of a compactly supported function with a locally constant compactly       *)
(* supported one is locally constant with compact support (any measure on    *)
(* the group; model: IS_FIN_TEST_FACTOR_INTEGRAL_MUL of                      *)
(* FLT/fintestconv.ml); bilinearity over finite sums.                        *)
(* ------------------------------------------------------------------------- *)

let CONVOLUTION_INTEGRAND_CONTINUOUS_BOREL_INTEGRABLE = prove
 (`!(G:A group) top m (f1:A->complex) (f2:A->complex) c1 x.
        haar_measure G top m /\
        continuous_map (top,euclidean) f1 /\
        continuous_map (top,euclidean) f2 /\
        compact_in top c1 /\
        (!y. y IN group_carrier G /\ ~(y IN c1) ==> f1 y = Cx(&0)) /\
        x IN group_carrier G
        ==> continuous_map (top,euclidean)
              (\y. f1 y * f2 (group_mul G (group_inv G y) x)) /\
            borel_measurable_map (top,euclidean)
              (\y. f1 y * f2 (group_mul G (group_inv G y) x)) /\
            measure_integrable m
              (\y. f1 y * f2 (group_mul G (group_inv G y) x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [haar_measure]) THEN
  SUBGOAL_THEN `topspace top = group_carrier (G:A group)` ASSUME_TAC THENL
   [ASM_MESON_TAC[topological_group]; ALL_TAC] THEN
  SUBGOAL_THEN
   `continuous_map (top,euclidean)
      (\y:A. (f1:A->complex) y * f2 (group_mul G (group_inv G y) x))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL_EUCLIDEAN THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[ETA_AX]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(\y:A. (f2:A->complex) (group_mul G (group_inv G y) x)) =
      f2 o (\y. group_mul G (group_inv G y) x)`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN EXISTS_TAC `top:A topology` THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_GROUP_INV THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_ID];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_IMP_BOREL_MEASURABLE_MAP THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC HAAR_MEASURE_INTEGRABLE_CONTINUOUS_COMPACT_SUPPORT THEN
    MAP_EVERY EXISTS_TAC [`G:A group`; `top:A topology`; `c1:A->bool`] THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:A` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[COMPLEX_MUL_LZERO]]);;

let LOCALLY_CONSTANT_COMPACT_SUPPORT_CONVOLUTION = prove
 (`!(G:A group) top (m:A measure_space) (f1:A->complex) (f2:A->complex).
        topological_group G top /\ hausdorff_space top /\
        measure_carrier m SUBSET group_carrier G /\
        (?c. compact_in top c /\
             !x. x IN group_carrier G /\ ~(x IN c) ==> f1 x = Cx(&0)) /\
        (!x. x IN group_carrier G
             ==> ?u. open_in top u /\ x IN u /\ !y. y IN u ==> f2 y = f2 x) /\
        (?c. compact_in top c /\
             !x. x IN group_carrier G /\ ~(x IN c) ==> f2 x = Cx(&0))
        ==> (!x. x IN group_carrier G
                 ==> ?u. open_in top u /\ x IN u /\
                         !y. y IN u
                             ==> measure_integral m
                                  (\z. f1 z *
                                       f2 (group_mul G (group_inv G z) y)) =
                                 measure_integral m
                                  (\z. f1 z *
                                       f2 (group_mul G (group_inv G z) x))) /\
            (?c. compact_in top c /\
                 !x. x IN group_carrier G /\ ~(x IN c)
                     ==> measure_integral m
                          (\z. f1 z * f2 (group_mul G (group_inv G z) x)) =
                         Cx(&0))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
     (X_CHOOSE_THEN `c1:A->bool`
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "s1")))
     (CONJUNCTS_THEN2 (LABEL_TAC "lc")
       (X_CHOOSE_THEN `c2:A->bool`
         (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "s2")))))))) THEN
  SUBGOAL_THEN `topspace top = group_carrier (G:A group)` ASSUME_TAC THENL
   [ASM_MESON_TAC[topological_group]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`G:A group`; `top:A topology`; `f2:A->complex`; `Cx(&0)`]
      LOCALLY_CONSTANT_COMPACT_SUPPORT_BIINVARIANT) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        USE_THEN "lc" ACCEPT_TAC;
        MATCH_MP_TAC COMPACT_IN_CLOSURE_OF_SUPPORT THEN
        EXISTS_TAC `c2:A->bool` THEN ASM_REWRITE_TAC[]];
      DISCH_THEN(X_CHOOSE_THEN `v:A->bool`
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
         (LABEL_TAC "bi"))))] THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    EXISTS_TAC
     `{y:A | y IN topspace top /\ group_mul G (group_inv G x) y IN v}` THEN
    REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`\y:A. group_mul G (group_inv G x) y`; `top:A topology`;
        `top:A topology`; `v:A->bool`] OPEN_IN_CONTINUOUS_MAP_PREIMAGE) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
      ASM_REWRITE_TAC[CONTINUOUS_MAP_ID; CONTINUOUS_MAP_CONST] THEN
      ASM_SIMP_TAC[GROUP_INV];
      REWRITE_TAC[IN_ELIM_THM] THEN ASM_SIMP_TAC[GROUP_MUL_LINV];
      X_GEN_TAC `y:A` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
      SUBGOAL_THEN `(y:A) IN group_carrier G` ASSUME_TAC THENL
       [ASM_MESON_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC(MESON[MEASURE_INTEGRAL_EQ_ON]
       `!(m:A measure_space) (f:A->complex) f'.
          (!x. x IN measure_carrier m ==> f x = f' x)
          ==> measure_integral m f = measure_integral m f'`) THEN
      X_GEN_TAC `z:A` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(z:A) IN group_carrier G` ASSUME_TAC THENL
       [ASM SET_TAC[]; ALL_TAC] THEN
      BETA_TAC THEN AP_TERM_TAC THEN
      REMOVE_THEN "bi" (MP_TAC o SPECL
       [`group_id G:A`; `group_mul G (group_inv G x) y:A`;
        `group_mul G (group_inv G z) x:A`]) THEN
      ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GROUP_ID; GROUP_RULE
       `group_mul G (group_mul G (group_id G) (group_mul G (group_inv G z) x))
                    (group_mul G (group_inv G x) y) =
        group_mul (G:A group) (group_inv G z) y`]];
    ALL_TAC] THEN
  EXISTS_TAC `IMAGE (\p:A#A. group_mul G (FST p) (SND p)) (c1 CROSS c2)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC IMAGE_COMPACT_IN THEN
    EXISTS_TAC `prod_topology (top:A topology) top` THEN
    ASM_REWRITE_TAC[COMPACT_IN_CROSS] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_FST; CONTINUOUS_MAP_SND];
    ALL_TAC] THEN
  X_GEN_TAC `x:A` THEN STRIP_TAC THEN REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN
  MATCH_MP_TAC(MESON[MEASURE_INTEGRAL_ZERO_ON]
   `!(m:A measure_space) (f:A->complex).
      (!x. x IN measure_carrier m ==> f x = vec 0)
      ==> measure_integral m f = vec 0`) THEN
  X_GEN_TAC `z:A` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(z:A) IN group_carrier G` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  BETA_TAC THEN REWRITE_TAC[COMPLEX_VEC_0; COMPLEX_ENTIRE] THEN
  ASM_CASES_TAC `(z:A) IN c1` THENL [ALL_TAC; ASM_MESON_TAC[]] THEN
  DISJ2_TAC THEN USE_THEN "s2" MATCH_MP_TAC THEN
  ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(x:A) IN IMAGE (\p:A#A. group_mul G (FST p) (SND p)) (c1 CROSS c2)`
  MP_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
  REWRITE_TAC[IN_IMAGE; EXISTS_PAIR_THM; IN_CROSS] THEN
  MAP_EVERY EXISTS_TAC [`z:A`; `group_mul G (group_inv G z) x:A`] THEN
  ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV; GROUP_MUL_LID]);;

let CONVOLUTION_INTEGRAL_VSUM = prove
 (`!(G:A group) top m (m1:num) (m2:num) (a:num->A->complex)
    (b:num->A->complex) x.
        haar_measure G top m /\
        (!i. i < m1
             ==> continuous_map (top,euclidean) (a i) /\
                 ?c. compact_in top c /\
                     !z. z IN group_carrier G /\ ~(z IN c)
                         ==> a i z = Cx(&0)) /\
        (!j. j < m2 ==> continuous_map (top,euclidean) (b j)) /\
        x IN group_carrier G
        ==> measure_integral m
             (\y. vsum {i | i < m1} (\i. a i y) *
                  vsum {j | j < m2}
                       (\j. b j (group_mul G (group_inv G y) x))) =
            vsum {i | i < m1}
             (\i. vsum {j | j < m2}
                   (\j. measure_integral m
                         (\y. a i y *
                              b j (group_mul G (group_inv G y) x))))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "ha")
   (CONJUNCTS_THEN2 (LABEL_TAC "hb") ASSUME_TAC))) THEN
  SUBGOAL_THEN
   `!i j. i < m1 /\ j < m2
          ==> measure_integrable m
               (\y:A. (a:num->A->complex) i y *
                      (b:num->A->complex) j (group_mul G (group_inv G y) x))`
  (LABEL_TAC "int") THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "ha" (MP_TAC o SPEC `i:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `c:A->bool` STRIP_ASSUME_TAC)) THEN
    MP_TAC(ISPECL
     [`G:A group`; `top:A topology`; `m:A measure_space`;
      `(a:num->A->complex) i`; `(b:num->A->complex) j`; `c:A->bool`; `x:A`]
     CONVOLUTION_INTEGRAND_CONTINUOUS_BOREL_INTEGRABLE) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[]; DISCH_THEN(ACCEPT_TAC o CONJUNCT2 o CONJUNCT2)];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i < m1
        ==> measure_integrable m
             (\y:A. vsum {j | j < m2}
                     (\j. (a:num->A->complex) i y *
                          (b:num->A->complex) j (group_mul G (group_inv G y)
                            x))) /\
            measure_integral m
             (\y:A. vsum {j | j < m2}
                     (\j. a i y * (b:num->A->complex) j (group_mul G (group_inv
                       G y) x))) =
            vsum {j | j < m2}
             (\j. measure_integral m
                   (\y. a i y * (b:num->A->complex) j (group_mul G (group_inv G
                     y) x)))`
  (LABEL_TAC "inner") THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`m:A measure_space`;
      `\(j:num) (y:A). (a:num->A->complex) i y *
                       (b:num->A->complex) j (group_mul G (group_inv G y) x)`;
      `{j:num | j < m2}`] MEASURE_INTEGRAL_VSUM) THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    DISCH_THEN MATCH_MP_TAC THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    USE_THEN "int" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\y:A. vsum {i | i < m1} (\i. (a:num->A->complex) i y) *
           vsum {j | j < m2} (\j. (b:num->A->complex) j (group_mul G (group_inv
             G y) x))) =
    (\y. vsum {i | i < m1}
          (\i. vsum {j | j < m2}
                (\j. a i y * (b:num->A->complex) j (group_mul G (group_inv G y)
                  x))))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `y:A` THEN
    SIMP_TAC[GSYM VSUM_COMPLEX_RMUL; FINITE_NUMSEG_LT] THEN
    SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; FINITE_NUMSEG_LT];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`m:A measure_space`;
    `\(i:num) (y:A). vsum {j | j < m2}
        (\j. (a:num->A->complex) i y *
             (b:num->A->complex) j (group_mul G (group_inv G y) x))`;
    `{i:num | i < m1}`] MEASURE_INTEGRAL_VSUM) THEN
  REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN ANTS_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    USE_THEN "inner" (MP_TAC o SPEC `i:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(ACCEPT_TAC o CONJUNCT1);
    ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `i:num` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  USE_THEN "inner" (MP_TAC o SPEC `i:num`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(ACCEPT_TAC o CONJUNCT2));;

(* ------------------------------------------------------------------------- *)
(* Induction over the span of a set of complex functions.                    *)
(* ------------------------------------------------------------------------- *)

let COMPLEX_FUNCTION_SPAN_INDUCT = prove
 (`!(s:(X->complex)->bool) P.
        (!f. f IN s ==> P f) /\ P (\x. Cx(&0)) /\
        (!f1 f2 c1 c2. P f1 /\ P f2 ==> P (\x. c1 * f1 x + c2 * f2 x))
        ==> !f. f IN complex_function_span s ==> P f`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`s:(X->complex)->bool`; `{f:X->complex | P f}`]
    COMPLEX_FUNCTION_SPAN_SUBSET_SUBSPACE) THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM]);;

(* ------------------------------------------------------------------------- *)
(* A real power of a finite product, as a complex product.                   *)
(* ------------------------------------------------------------------------- *)

let CX_RPOW_PRODUCT = prove
 (`!(f:A->real) t s.
        FINITE s
        ==> Cx(product s f rpow t) = cproduct s (\x. Cx(f x rpow t))`,
  GEN_TAC THEN GEN_TAC THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[PRODUCT_CLAUSES; CPRODUCT_CLAUSES; RPOW_ONE; RPOW_MUL; CX_MUL]);;

(* ========================================================================= *)
(* TOOLS OF THIS FILE (prefix STFC_).                                        *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Products in a general linear group, and the Haar measure of GL2 of the    *)
(* infinite adeles (from STF_HAAR_FUBINI).                                   *)
(* ------------------------------------------------------------------------- *)

let STFC_GL_MUL = prove
 (`!r:A ring. group_mul(general_linear_group r:(A^N^N)group) =
              ring_matrix_mul r`,
  REWRITE_TAC[GENERAL_LINEAR_GROUP]);;

let STFC_HAAR_ARCH = prove
 (`!k:A ring.
     number_field k
     ==> haar_measure (general_linear_group(infinite_adele_ring k))
       (general_linear_topology (infinite_adele_ring k)
         (infinite_adele_topology k)) (arch_haar_gl2 k) /\
         measure_carrier (arch_haar_gl2 k) = group_carrier
           (general_linear_group(infinite_adele_ring k)) /\
         topological_group (general_linear_group(infinite_adele_ring
           k):(((A->complex)->complex)^2^2)group) (general_linear_topology
             (infinite_adele_ring k) (infinite_adele_topology k)) /\
         hausdorff_space (general_linear_topology (infinite_adele_ring k)
           (infinite_adele_topology k):(((A->complex)->complex)^2^2)topology)`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP STF_HAAR_FUBINI) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The component at a prime: local_at k p is ring_matrix_map (\a. SND a p),  *)
(* a continuous homomorphism from GL2 of the adeles to GL2 of the            *)
(* completion; the facts on the local group that this file uses.             *)
(* ------------------------------------------------------------------------- *)

let STFC_LOCAL_AT = prove
 (`!(k:A ring) p. local_at k p = ring_matrix_map (\a. SND a p)`,
  REWRITE_TAC[FUN_EQ_THM; local_at; ring_matrix_map]);;

let STFC_LOCAL_FACTS = prove
 (`!(k:A ring) p.
     number_field k /\ prime_ideal (ring_of_integers k) p /\
     ~(p = {ring_0 k})
     ==> haar_measure (general_linear_group (fraction_ring(adic_completion_ring
       (ring_of_integers k) p))) (general_linear_topology
         (fraction_ring(adic_completion_ring (ring_of_integers k) p))
           (adic_completion_field_topology (ring_of_integers k) p)) (local_haar
             k p) /\
         measure_carrier (local_haar k p) = group_carrier (general_linear_group
           (fraction_ring(adic_completion_ring (ring_of_integers k) p))) /\
         topological_group (general_linear_group
           (fraction_ring(adic_completion_ring (ring_of_integers k)
             p)):(((num->A->bool)#(num->A->bool)->bool)^2^2)group)
               (general_linear_topology (fraction_ring(adic_completion_ring
                 (ring_of_integers k) p)) (adic_completion_field_topology
                   (ring_of_integers k) p)) /\
         hausdorff_space (general_linear_topology
           (fraction_ring(adic_completion_ring (ring_of_integers k) p))
             (adic_completion_field_topology (ring_of_integers k)
               p):(((num->A->bool)#(num->A->bool)->bool)^2^2)topology) /\
         local_integral_set k p subgroup_of (general_linear_group
           (fraction_ring(adic_completion_ring (ring_of_integers k) p))) /\
         compact_in (general_linear_topology
           (fraction_ring(adic_completion_ring (ring_of_integers k) p))
             (adic_completion_field_topology (ring_of_integers k) p))
               (local_integral_set k p) /\
         open_in (general_linear_topology (fraction_ring(adic_completion_ring
           (ring_of_integers k) p)) (adic_completion_field_topology
             (ring_of_integers k) p)) (local_integral_set k p) /\
         group_homomorphism (general_linear_group(adele_ring
           k),general_linear_group (fraction_ring(adic_completion_ring
             (ring_of_integers k) p))) (local_at k p) /\
         continuous_map (general_linear_topology (adele_ring k) (adele_topology
           k),general_linear_topology (fraction_ring(adic_completion_ring
             (ring_of_integers k) p)) (adic_completion_field_topology
               (ring_of_integers k) p)) (local_at k p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:A->bool`] LOCAL_HAAR) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:A->bool`] ORBM_GL2_ADELE_LOCAL_FAMILY) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ORBM_HAAR_MEASURE_CARRIER) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
  ASM_REWRITE_TAC[STFC_LOCAL_AT]);;

(* ------------------------------------------------------------------------- *)
(* The infinite and the finite part of an adelic matrix: homomorphisms.      *)
(* ------------------------------------------------------------------------- *)

let STFC_ADELE_PARTS = prove
 (`!k:A ring.
     (!x:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2. x IN
         group_carrier (general_linear_group(adele_ring k))
              ==> ring_matrix_map FST x IN group_carrier
                (general_linear_group(infinite_adele_ring k)) /\
                  ring_matrix_map SND x IN group_carrier (general_linear_group
                    (finite_adele_ring(ring_of_integers k)))) /\
     (!(x:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) y.
        x IN group_carrier (general_linear_group(adele_ring k)) /\ y IN
          group_carrier (general_linear_group(adele_ring k))
        ==> ring_matrix_map FST (group_mul (general_linear_group(adele_ring k))
          x y) =
            group_mul (general_linear_group(infinite_adele_ring k))
              (ring_matrix_map FST x)
                               (ring_matrix_map FST y) /\
            ring_matrix_map SND (group_mul (general_linear_group(adele_ring k))
              x y) =
            group_mul (general_linear_group (finite_adele_ring(ring_of_integers
              k))) (ring_matrix_map SND x)
                               (ring_matrix_map SND y)) /\
     (!x:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2. x IN
         group_carrier (general_linear_group(adele_ring k))
              ==> ring_matrix_map FST (group_inv
                (general_linear_group(adele_ring k)) x) =
                  group_inv (general_linear_group(infinite_adele_ring k))
                    (ring_matrix_map FST x) /\
                  ring_matrix_map SND (group_inv
                    (general_linear_group(adele_ring k)) x) =
                  group_inv (general_linear_group
                    (finite_adele_ring(ring_of_integers k))) (ring_matrix_map
                      SND x))`,
  GEN_TAC THEN
  MP_TAC(MATCH_MP GROUP_FRAME_CLAUSES
   (ISPEC `k:A ring` GROUP_FRAME_GENERAL_LINEAR_ADELE)) THEN
  DISCH_THEN STRIP_ASSUME_TAC THEN ASM_SIMP_TAC[]);;

let STFC_PARTS_LAMBDA = prove
 (`(!x:(((A->complex)->complex)#
   ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2. (lambda i j.
     FST(x$i$j)):((A->complex)->complex)^2^2 = ring_matrix_map FST x) /\
   (!x:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2. (lambda i j.
       SND(x$i$j)):((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2 =
         ring_matrix_map SND x) /\
   (!(k:A ring) p (x:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2).
        (lambda i j. ((ring_matrix_map SND x:((A->bool)->(num->A->bool)#
          (num->A->bool)->bool)^2^2)$i$j)
            p):((num->A->bool)#(num->A->bool)->bool)^2^2 =
        local_at k p x)`,
  REWRITE_TAC[ring_matrix_map; local_at] THEN
  SIMP_TAC[CART_EQ; LAMBDA_BETA]);;

(* ------------------------------------------------------------------------- *)
(* The value of a function with a unit factorization over s at a point x of  *)
(* GL2 of the adeles: the archimedean factor times the product over s of the *)
(* local components when x is integral at the primes outside s, and 0        *)
(* otherwise. This is the form of the function in ADELE_GL2_HAAR_INTEGRAL_   *)
(* LOCAL_PRODUCT. Then: integrality outside s of y^-1 x for an integral y,   *)
(* and the integrand of the convolution of two such functions.               *)
(* ------------------------------------------------------------------------- *)

let STFC_UNIT_FACT_VALUE = prove
 (`!(k:A ring) s f fa fb fs (x:(((A->complex)->complex)#
   ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2).
     number_field k /\ is_unit_factorization k s f fa fb fs /\ x IN
       group_carrier (general_linear_group(adele_ring k))
     ==> f x = if (!p. prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})
       /\ ~(p IN s) ==> local_at k p (x) IN local_integral_set k p)
               then fa (lambda i j. FST(x$i$j)) *
                    cproduct s (\p. fs p (local_at k p x))
               else Cx(&0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[is_unit_factorization] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC))
    THEN
  DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (MP_TAC o SPEC `ring_matrix_map SND (x:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2):((A->bool)->
        (num->A->bool)# (num->A->bool)->bool)^2^2`)
    (CONJUNCTS_THEN2
      (MP_TAC o SPEC `ring_matrix_map SND (x:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2):((A->bool)->
          (num->A->bool)# (num->A->bool)->bool)^2^2`)
      (MP_TAC o SPEC `x:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`))) THEN
  REWRITE_TAC[RING_OF_INTEGERS; STFC_PARTS_LAMBDA] THEN
  ASM_SIMP_TAC[STFC_ADELE_PARTS] THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_TAC THEN DISCH_TAC THEN
  COND_CASES_TAC THENL
   [AP_TERM_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    SUBGOAL_THEN
     `(fb:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2->complex)
       (ring_matrix_map SND (x:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)) = Cx(&0)`
     (fun th -> REWRITE_TAC[th; COMPLEX_MUL_RZERO]) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SMT_TAC[]]);;

let STFC_INTEGRAL_OUTSIDE_INV_MUL = prove
 (`!(k:A ring) (s:(A->bool)->bool) (x:(((A->complex)->complex)#
   ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
     (y:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2).
     number_field k /\ x IN group_carrier (general_linear_group(adele_ring k))
       /\ y IN group_carrier (general_linear_group(adele_ring k)) /\ (!p.
         prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\ ~(p IN s)
           ==> local_at k p (y) IN local_integral_set k p)
     ==> ((!p. prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\ ~(p
       IN s) ==> local_at k p (group_mul (general_linear_group(adele_ring k))
         (group_inv (general_linear_group(adele_ring k)) y) x) IN
           local_integral_set k p) <=> (!p. prime_ideal (ring_of_integers k) p
             /\ ~(p = {ring_0 k}) /\ ~(p IN s) ==> local_at k p (x) IN
               local_integral_set k p))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "iy")))) THEN
  MATCH_MP_TAC(MESON[]
   `(!p:A->bool. P p ==> (Q p <=> R p))
    ==> ((!p. P p ==> Q p) <=> (!p. P p ==> R p))`) THEN
  X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:A->bool`] STFC_LOCAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  USE_THEN "iy" (MP_TAC o SPEC `p:A->bool`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_homomorphism])
    THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subgroup_of]) THEN
  SUBGOAL_THEN
   `local_at k p (x:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN group_carrier
       (general_linear_group (fraction_ring(adic_completion_ring
         (ring_of_integers k) p))) /\ local_at k p (y:(((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN
             group_carrier (general_linear_group
               (fraction_ring(adic_completion_ring (ring_of_integers k) p)))`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `local_at k p (group_mul (general_linear_group(adele_ring k)) (group_inv
     (general_linear_group(adele_ring k)) y) (x:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)) =
    group_mul (general_linear_group (fraction_ring(adic_completion_ring
      (ring_of_integers k) p))) (group_inv (general_linear_group
        (fraction_ring(adic_completion_ring (ring_of_integers k) p))) (local_at
          k p y)) (local_at k p x)`
  SUBST1_TAC THENL [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
  EQ_TAC THEN DISCH_TAC THENL [ALL_TAC; ASM_SIMP_TAC[]] THEN
  SUBGOAL_THEN
   `local_at k p (x:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) =
    group_mul (general_linear_group (fraction_ring(adic_completion_ring
      (ring_of_integers k) p))) (local_at k p (y:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2))
      (group_mul (general_linear_group (fraction_ring(adic_completion_ring
        (ring_of_integers k) p))) (group_inv (general_linear_group
          (fraction_ring(adic_completion_ring (ring_of_integers k) p)))
            (local_at k p y))
                          (local_at k p x))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV; GROUP_MUL_LID];
    ASM_SIMP_TAC[]]);;

let STFC_CONV_INTEGRAND = prove
 (`!(k:A ring) s f1 fa1 ff1 fs1 f2 fa2 ff2 fs2 (x:(((A->complex)->complex)#
   ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
     (y:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2).
     number_field k /\ FINITE s /\ (!p. p IN s ==> prime_ideal
       (ring_of_integers k) p /\ ~(p = {ring_0 k})) /\
     is_unit_factorization k s f1 fa1 ff1 fs1 /\
     is_unit_factorization k s f2 fa2 ff2 fs2 /\
     x IN group_carrier (general_linear_group(adele_ring k)) /\ y IN
       group_carrier (general_linear_group(adele_ring k))
     ==> f1 y * f2 (ring_matrix_mul (adele_ring k) (group_inv
       (general_linear_group(adele_ring k)) y) x) =
         if (!p. prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\ ~(p
           IN s) ==> local_at k p (x) IN local_integral_set k p)
         then (if (!p. prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})
           /\ ~(p IN s) ==> local_at k p (y) IN local_integral_set k p)
               then (fa1 (lambda i j. FST(y$i$j)) *
                     fa2 (ring_matrix_mul (infinite_adele_ring k)
                            (group_inv
                              (general_linear_group(infinite_adele_ring k))
                                (lambda i j. FST(y$i$j)))
                            (lambda i j. FST(x$i$j)))) *
                    cproduct s
                     (\p. fs1 p (local_at k p y) *
                          fs2 p (ring_matrix_mul
                            (fraction_ring(adic_completion_ring
                              (ring_of_integers k) p))
                                   (group_inv (general_linear_group
                                     (fraction_ring(adic_completion_ring
                                       (ring_of_integers k) p))) (local_at k p
                                         y))
                                   (local_at k p x)))
               else Cx(&0))
         else Cx(&0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "pr") (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC))))) THEN
  REWRITE_TAC[GSYM STFC_GL_MUL] THEN
  SUBGOAL_THEN
   `group_mul (general_linear_group(adele_ring k)) (group_inv
     (general_linear_group(adele_ring k)) y) (x:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN group_carrier
         (general_linear_group(adele_ring k))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s:(A->bool)->bool`; `f1:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`;
    `fa1:((A->complex)->complex)^2^2->complex`;
      `ff1:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2->complex`;
    `fs1:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->complex`;
      `y:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`]
          STFC_UNIT_FACT_VALUE) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s:(A->bool)->bool`; `f2:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`;
    `fa2:((A->complex)->complex)^2^2->complex`;
      `ff2:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2->complex`;
    `fs2:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->complex`;
    `group_mul (general_linear_group(adele_ring k)) (group_inv
      (general_linear_group(adele_ring k)) y) (x:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)`]
   STFC_UNIT_FACT_VALUE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
  ASM_CASES_TAC `(!p. prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})
    /\ ~(p IN s) ==> local_at k p (y:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN
        local_integral_set k p)` THEN
  ASM_REWRITE_TAC[COMPLEX_MUL_LZERO; COND_ID] THEN
  MP_TAC(ISPECL [`k:A ring`; `s:(A->bool)->bool`; `x:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`;
      `y:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`]
    STFC_INTEGRAL_OUTSIDE_INV_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[COMPLEX_MUL_RZERO] THEN
  SUBGOAL_THEN
   `(lambda i j. FST((group_mul (general_linear_group(adele_ring k)) (group_inv
     (general_linear_group(adele_ring k)) y) (x:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2))$i$j))
    :((A->complex)->complex)^2^2 =
    group_mul (general_linear_group(infinite_adele_ring k)) (group_inv
      (general_linear_group(infinite_adele_ring k)) (lambda i j. FST(y$i$j)))
                       (lambda i j. FST(x$i$j))`
  SUBST1_TAC THENL
   [REWRITE_TAC[STFC_PARTS_LAMBDA] THEN
    ASM_SIMP_TAC[STFC_ADELE_PARTS; GROUP_INV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `cproduct s
     (\p. (fs2:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->complex) p
          (local_at k p (group_mul (general_linear_group(adele_ring k))
            (group_inv (general_linear_group(adele_ring k)) y)
              (x:(((A->complex)->complex)#
                ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)))) =
    cproduct s
     (\p. fs2 p (group_mul (general_linear_group
       (fraction_ring(adic_completion_ring (ring_of_integers k) p))) (group_inv
         (general_linear_group (fraction_ring(adic_completion_ring
           (ring_of_integers k) p))) (local_at k p y))
                           (local_at k p x)))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC CPRODUCT_EQ THEN X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN
    BETA_TAC THEN AP_TERM_TAC THEN
    USE_THEN "pr" (MP_TAC o SPEC `p:A->bool`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `p:A->bool`] STFC_LOCAL_FACTS) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o el 7 o CONJUNCTS) THEN
    REWRITE_TAC[group_homomorphism] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[GROUP_INV];
    ALL_TAC] THEN
  ASM_SIMP_TAC[CPRODUCT_MUL] THEN CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* An archimedean test factor is one by its values on GL2 of the infinite    *)
(* adeles alone (the lines x + t u stay in the group for small t:            *)
(* GL_INFINITE_ADELE_LINE_OPEN of FLT/glinfadeleopen.ml).                    *)
(* ------------------------------------------------------------------------- *)

let STFC_ARCH_TEST_FACTOR_EQ_ON_GROUP = prove
 (`!(k:A ring) (fa:((A->complex)->complex)^2^2->complex) fa'.
     number_field k /\ is_arch_test_factor k fa /\
     (!x. x IN group_carrier (general_linear_group(infinite_adele_ring k)) ==>
       fa' x = fa x)
     ==> is_arch_test_factor k fa'`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[is_arch_test_factor; LET_DEF; LET_END_DEF;
              TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
  BETA_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
   (CONJUNCTS_THEN2
     (X_CHOOSE_THEN `d:(((A->complex)->complex)^2^2->complex)->bool`
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "fam")))
     (X_CHOOSE_THEN `c:((A->complex)->complex)^2^2->bool` STRIP_ASSUME_TAC))
   (LABEL_TAC "eq"))) THEN
  CONJ_TAC THENL
   [ALL_TAC;
    EXISTS_TAC `c:((A->complex)->complex)^2^2->bool` THEN ASM_REWRITE_TAC[]
      THEN
    X_GEN_TAC `y:((A->complex)->complex)^2^2` THEN STRIP_TAC THEN
      ASM_SIMP_TAC[]] THEN
  EXISTS_TAC
   `{q':((A->complex)->complex)^2^2->complex | ?q. q IN d /\ !x. x IN
     group_carrier (general_linear_group(infinite_adele_ring k)) ==> q' x = q
       x}` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
   [EXISTS_TAC `fa:((A->complex)->complex)^2^2->complex` THEN
     ASM_REWRITE_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `q':((A->complex)->complex)^2^2->complex` THEN
  DISCH_THEN(X_CHOOSE_THEN `q:((A->complex)->complex)^2^2->complex`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "qq"))) THEN
  USE_THEN "fam" (MP_TAC o SPEC `q:((A->complex)->complex)^2^2->complex`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "der")) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN EXISTS_TAC
     `q:((A->complex)->complex)^2^2->complex` THEN
    ASM_REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `u:((A->complex)->complex)^2^2` THEN DISCH_TAC THEN
  USE_THEN "der" (MP_TAC o SPEC `u:((A->complex)->complex)^2^2`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "dif") ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!x:((A->complex)->complex)^2^2. x IN group_carrier
     (general_linear_group(infinite_adele_ring k))
        ==> ?d0. &0 < d0 /\
                 !t:real^1. dist(t,lift(&0)) < d0
                     ==> (q':((A->complex)->complex)^2^2->complex) ((lambda i
                       j. RESTRICTION (complex_embeddings k) (\em.
                         ((x:((A->complex)->complex)^2^2)$i$j) em + Cx(drop t)
                           * ((u:((A->complex)->complex)^2^2)$i$j)
                             em)):((A->complex)->complex)^2^2) =
                         q ((lambda i j. RESTRICTION (complex_embeddings k)
                           (\em. ((x:((A->complex)->complex)^2^2)$i$j) em +
                             Cx(drop t) * ((u:((A->complex)->complex)^2^2)$i$j)
                               em)):((A->complex)->complex)^2^2)`
  (LABEL_TAC "ev") THENL
   [X_GEN_TAC `x:((A->complex)->complex)^2^2` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `x:((A->complex)->complex)^2^2`;
      `u:((A->complex)->complex)^2^2`]
      GL_INFINITE_ADELE_LINE_OPEN) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `d0:real`
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "line"))) THEN
    EXISTS_TAC `d0:real` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `t:real^1` THEN
    REWRITE_TAC[DIST_1; LIFT_DROP; REAL_SUB_RZERO] THEN DISCH_TAC THEN
    USE_THEN "qq" MATCH_MP_TAC THEN
    USE_THEN "line" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `x:((A->complex)->complex)^2^2` THEN DISCH_TAC THEN
    USE_THEN "ev" (MP_TAC o SPEC `x:((A->complex)->complex)^2^2`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `d0:real`
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "evx"))) THEN
    MATCH_MP_TAC DIFFERENTIABLE_TRANSFORM_AT THEN
    MAP_EVERY EXISTS_TAC
     [`\t:real^1. (q:((A->complex)->complex)^2^2->complex) ((lambda i j.
       RESTRICTION (complex_embeddings k) (\em.
         ((x:((A->complex)->complex)^2^2)$i$j) em + Cx(drop t) *
           ((u:((A->complex)->complex)^2^2)$i$j)
             em)):((A->complex)->complex)^2^2)`; `d0:real`] THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `t:real^1` THEN DISCH_TAC THEN BETA_TAC THEN
      CONV_TAC SYM_CONV THEN USE_THEN "evx" MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "dif" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  EXISTS_TAC
   `\x:((A->complex)->complex)^2^2. vector_derivative
       (\t:real^1. (q:((A->complex)->complex)^2^2->complex) ((lambda i j.
         RESTRICTION (complex_embeddings k) (\em.
           ((x:((A->complex)->complex)^2^2)$i$j) em + Cx(drop t) *
             ((u:((A->complex)->complex)^2^2)$i$j)
               em)):((A->complex)->complex)^2^2)) (at (lift(&0)))` THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  X_GEN_TAC `x:((A->complex)->complex)^2^2` THEN DISCH_TAC THEN
  USE_THEN "ev" (MP_TAC o SPEC `x:((A->complex)->complex)^2^2`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `d0:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "evx"))) THEN
  REWRITE_TAC[vector_derivative] THEN AP_TERM_TAC THEN ABS_TAC THEN
  EQ_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_TRANSFORM_AT THENL
   [MAP_EVERY EXISTS_TAC
     [`\t:real^1. (q':((A->complex)->complex)^2^2->complex) ((lambda i j.
       RESTRICTION (complex_embeddings k) (\em.
         ((x:((A->complex)->complex)^2^2)$i$j) em + Cx(drop t) *
           ((u:((A->complex)->complex)^2^2)$i$j)
             em)):((A->complex)->complex)^2^2)`; `d0:real`] THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `t:real^1` THEN DISCH_TAC THEN BETA_TAC THEN
      USE_THEN "evx" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC];
    MAP_EVERY EXISTS_TAC
     [`\t:real^1. (q:((A->complex)->complex)^2^2->complex) ((lambda i j.
       RESTRICTION (complex_embeddings k) (\em.
         ((x:((A->complex)->complex)^2^2)$i$j) em + Cx(drop t) *
           ((u:((A->complex)->complex)^2^2)$i$j)
             em)):((A->complex)->complex)^2^2)`; `d0:real`] THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `t:real^1` THEN DISCH_TAC THEN BETA_TAC THEN
      CONV_TAC SYM_CONV THEN USE_THEN "evx" MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* The convolution of two archimedean test factors is one                    *)
(* (IS_ARCH_TEST_FACTOR_INTEGRAL_MUL of FLT/archtestconv.ml after the        *)
(* substitution y = x a; constant multiples by SPM_ARCH_TEST_FACTOR_CMUL of  *)
(* FLT/archsplitfam.ml).                                                     *)
(* ------------------------------------------------------------------------- *)

let STFC_ARCH_CONVOLUTION_TEST_FACTOR = prove
 (`!(k:A ring) fa1 fa2.
     number_field k /\ is_arch_test_factor k fa1 /\ is_arch_test_factor k fa2
     ==> is_arch_test_factor k (cbd_arch_convolution k fa1 fa2)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP STFC_HAAR_ARCH) THEN
  MP_TAC(ISPECL [`k:A ring`; `fa2:((A->complex)->complex)^2^2->complex`]
    IS_ARCH_TEST_FACTOR_CONTINUOUS_COMPACT_SUPPORT) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `c2:((A->complex)->complex)^2^2->bool`
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "s2")))) THEN
  SUBGOAL_THEN `continuous_map (general_linear_topology (infinite_adele_ring k)
    (infinite_adele_topology k),general_linear_topology (infinite_adele_ring k)
      (infinite_adele_topology k)) (group_inv
        (general_linear_group(infinite_adele_ring
          k):(((A->complex)->complex)^2^2)group))`
  ASSUME_TAC THENL
   [UNDISCH_TAC `topological_group (general_linear_group(infinite_adele_ring
     k):(((A->complex)->complex)^2^2)group) (general_linear_topology
       (infinite_adele_ring k) (infinite_adele_topology k))` THEN
    SIMP_TAC[topological_group];
    ALL_TAC] THEN
  MATCH_MP_TAC STFC_ARCH_TEST_FACTOR_EQ_ON_GROUP THEN
  EXISTS_TAC
   `\x:((A->complex)->complex)^2^2. measure_integral (arch_haar_gl2 (k:A ring))
       (\a. (fa1:((A->complex)->complex)^2^2->complex) (group_mul
         (general_linear_group(infinite_adele_ring k)) x a) *
            fa2 (group_inv (general_linear_group(infinite_adele_ring k)) a))`
              THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC IS_ARCH_TEST_FACTOR_INTEGRAL_MUL THEN
    EXISTS_TAC `IMAGE (group_inv (general_linear_group(infinite_adele_ring k)))
      (c2:((A->complex)->complex)^2^2->bool)` THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [SUBGOAL_THEN
       `(\a:((A->complex)->complex)^2^2.
         (fa2:((A->complex)->complex)^2^2->complex) (group_inv
           (general_linear_group(infinite_adele_ring k)) a)) =
        fa2 o group_inv (general_linear_group(infinite_adele_ring k))`
      SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
      EXISTS_TAC `general_linear_topology (infinite_adele_ring k)
        (infinite_adele_topology k):(((A->complex)->complex)^2^2)topology` THEN
          ASM_REWRITE_TAC[];
      MATCH_MP_TAC IMAGE_COMPACT_IN THEN
      EXISTS_TAC `general_linear_topology (infinite_adele_ring k)
        (infinite_adele_topology k):(((A->complex)->complex)^2^2)topology` THEN
          ASM_REWRITE_TAC[];
      X_GEN_TAC `x:((A->complex)->complex)^2^2` THEN
      REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY; IN_IMAGE] THEN
      STRIP_TAC THEN USE_THEN "s2" MATCH_MP_TAC THEN
      ASM_SIMP_TAC[GROUP_INV] THEN ASM_MESON_TAC[GROUP_INV_INV]];
    ALL_TAC] THEN
  X_GEN_TAC `x:((A->complex)->complex)^2^2` THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[cbd_arch_convolution] THEN
  MP_TAC(ISPECL
   [`general_linear_group(infinite_adele_ring
     k):(((A->complex)->complex)^2^2)group`; `general_linear_topology
       (infinite_adele_ring k) (infinite_adele_topology
         k):(((A->complex)->complex)^2^2)topology`;
    `arch_haar_gl2 (k:A ring)`;
    `\y:((A->complex)->complex)^2^2. (fa1:((A->complex)->complex)^2^2->complex)
      y *
              (fa2:((A->complex)->complex)^2^2->complex)
                (ring_matrix_mul (infinite_adele_ring k) (group_inv
                  (general_linear_group(infinite_adele_ring k)) y)
                    (x:((A->complex)->complex)^2^2))`;
    `x:((A->complex)->complex)^2^2`] STF_HAAR_INTEGRAL_LEFT_TRANSLATE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC(SMT[MEASURE_INTEGRAL_EQ_ON]
   `!(m:(((A->complex)->complex)^2^2)measure_space)
     (f:((A->complex)->complex)^2^2->complex) f'.
      (!x. x IN measure_carrier m ==> f x = f' x)
      ==> measure_integral m f = measure_integral m f'`) THEN
  X_GEN_TAC `a:((A->complex)->complex)^2^2` THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[GSYM STFC_GL_MUL] THEN
  ASM_SIMP_TAC[GROUP_RULE
   `group_mul G (group_inv G (group_mul G x a)) x =
    group_inv (G:A group) a`]);;

let STFC_ARCH_CONVOLUTION_CMUL_TEST_FACTOR = prove
 (`!(k:A ring) fa1 fa2 c.
     number_field k /\ is_arch_test_factor k fa1 /\ is_arch_test_factor k fa2
     ==> is_arch_test_factor k (\x. Cx c * cbd_arch_convolution k fa1 fa2 x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `cbd_arch_convolution (k:A ring) fa1 fa2`; `Cx c`]
   SPM_ARCH_TEST_FACTOR_CMUL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC STFC_ARCH_CONVOLUTION_TEST_FACTOR THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The convolution of two local test functions is a local test function.     *)
(* ------------------------------------------------------------------------- *)

let STFC_LOCAL_CONVOLUTION_TEST_FN = prove
 (`!(k:A ring) p h1 h2.
     number_field k /\ prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})
       /\
     is_local_test_fn k p h1 /\ is_local_test_fn k p h2
     ==> is_local_test_fn k p (cbd_local_convolution k p h1 h2)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[is_local_test_fn; LET_DEF; LET_END_DEF;
              TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
     (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "s1"))
     (CONJUNCTS_THEN2 (LABEL_TAC "l2") (LABEL_TAC "s2")))))) THEN
  MP_TAC(ISPECL [`k:A ring`; `p:A->bool`] STFC_LOCAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`general_linear_group (fraction_ring(adic_completion_ring (ring_of_integers
     k) p)):(((num->A->bool)#(num->A->bool)->bool)^2^2)group`;
       `general_linear_topology (fraction_ring(adic_completion_ring
         (ring_of_integers k) p)) (adic_completion_field_topology
           (ring_of_integers k)
             p):(((num->A->bool)#(num->A->bool)->bool)^2^2)topology`;
               `local_haar (k:A ring) p`;
    `h1:((num->A->bool)#(num->A->bool)->bool)^2^2->complex`;
      `h2:((num->A->bool)#(num->A->bool)->bool)^2^2->complex`]
   LOCALLY_CONSTANT_COMPACT_SUPPORT_CONVOLUTION) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[SUBSET_REFL] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[cbd_local_convolution; STFC_GL_MUL] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "lc")
   (X_CHOOSE_THEN `c:((num->A->bool)#(num->A->bool)->bool)^2^2->bool`
     STRIP_ASSUME_TAC)) THEN
  CONJ_TAC THENL
   [X_GEN_TAC `x:((num->A->bool)#(num->A->bool)->bool)^2^2` THEN DISCH_TAC THEN
    USE_THEN "lc" (MP_TAC o SPEC `x:((num->A->bool)#(num->A->bool)->bool)^2^2`)
      THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN
      `u:((num->A->bool)#(num->A->bool)->bool)^2^2->bool`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (LABEL_TAC "eq")))) THEN
    EXISTS_TAC `u:((num->A->bool)#(num->A->bool)->bool)^2^2->bool` THEN
      ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `y:((num->A->bool)#(num->A->bool)->bool)^2^2` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(y:((num->A->bool)#(num->A->bool)->bool)^2^2) IN
      group_carrier (general_linear_group (fraction_ring(adic_completion_ring
        (ring_of_integers k) p)))` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`general_linear_topology
       (fraction_ring(adic_completion_ring (ring_of_integers k) p))
         (adic_completion_field_topology (ring_of_integers k)
           p):(((num->A->bool)#(num->A->bool)->bool)^2^2)topology`;
             `u:((num->A->bool)#(num->A->bool)->bool)^2^2->bool`]
        OPEN_IN_SUBSET) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY; SUBSET] THEN
      DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "eq" MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    EXISTS_TAC `c:((num->A->bool)#(num->A->bool)->bool)^2^2->bool` THEN
      ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `x:((num->A->bool)#(num->A->bool)->bool)^2^2` THEN STRIP_TAC THEN
      ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The component at a prime of a finite adelic matrix, as a continuous map   *)
(* from GL2 of the finite adeles to GL2 of the completion.                   *)
(* ------------------------------------------------------------------------- *)

let STFC_FIN_COMPONENT = prove
 (`!(k:A ring) p.
     number_field k /\ prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})
     ==> continuous_map (general_linear_topology
       (finite_adele_ring(ring_of_integers k))
         (finite_adele_topology(ring_of_integers k)),general_linear_topology
           (fraction_ring(adic_completion_ring (ring_of_integers k) p))
             (adic_completion_field_topology (ring_of_integers k) p))
               (\b:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2.
                 ((lambda i j. (b$i$j)
                   p):((num->A->bool)#(num->A->bool)->bool)^2^2)) /\
         (!b:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2. b IN
           group_carrier (general_linear_group
             (finite_adele_ring(ring_of_integers k))) ==> ((lambda i j. (b$i$j)
               p):((num->A->bool)#(num->A->bool)->bool)^2^2) IN group_carrier
                 (general_linear_group (fraction_ring(adic_completion_ring
                   (ring_of_integers k) p)))) /\
         (!b:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2. local_at k
           p (finite_gl_embedding k b) = ((lambda i j. (b$i$j)
             p):((num->A->bool)#(num->A->bool)->bool)^2^2))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:A->bool`] STF_CONTINUOUS_COMPONENT) THEN
  MP_TAC(ISPECL [`k:A ring`; `p:A->bool`] STF_COMPONENT_CLAUSES) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS; STF_LOCAL_AT_FINITE_GL_EMBEDDING] THEN
  SIMP_TAC[]);;

let STFC_LOCAL_COMPONENT_FGE = prove
 (`!(k:A ring) p (b:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2).
     ring_matrix_map (\a. SND a p) (finite_gl_embedding k b) = ((lambda i j.
       (b$i$j) p):((num->A->bool)#(num->A->bool)->bool)^2^2)`,
  REWRITE_TAC[ring_matrix_map; finite_gl_embedding] THEN
  SIMP_TAC[CART_EQ; LAMBDA_BETA]);;

(* ------------------------------------------------------------------------- *)
(* Neighbourhoods in GL2 of the finite adeles: of a point that is not        *)
(* integral outside s (points that are not integral outside s), and of a     *)
(* point that is (points integral outside s at which given local test        *)
(* functions at the primes of s take the same values).                       *)
(* ------------------------------------------------------------------------- *)

let STFC_FIN_NONINTEGRAL_NBHD = prove
 (`!(k:A ring) (s:(A->bool)->bool) (b:((A->bool)->(num->A->bool)#
   (num->A->bool)->bool)^2^2).
     number_field k /\ b IN group_carrier (general_linear_group
       (finite_adele_ring(ring_of_integers k))) /\ ~((!p. prime_ideal
         (ring_of_integers k) p /\ ~(p = {ring_0(ring_of_integers k)}) /\ ~(p
           IN s) ==> ((lambda i j. (b$i$j)
             p):((num->A->bool)#(num->A->bool)->bool)^2^2) IN
               local_integral_set k p))
     ==> ?v. open_in (general_linear_topology
       (finite_adele_ring(ring_of_integers k))
         (finite_adele_topology(ring_of_integers k))) v /\ b IN v /\
             !b'. b' IN v ==> b' IN group_carrier (general_linear_group
               (finite_adele_ring(ring_of_integers k))) /\ ~((!p. prime_ideal
                 (ring_of_integers k) p /\ ~(p = {ring_0(ring_of_integers k)})
                   /\ ~(p IN s) ==> ((lambda i j. (b'$i$j)
                     p):((num->A->bool)#(num->A->bool)->bool)^2^2) IN
                       local_integral_set k p))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[RING_OF_INTEGERS; NOT_FORALL_THM; NOT_IMP] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `p:A->bool` STRIP_ASSUME_TAC))) THEN
  MP_TAC(ISPECL [`k:A ring`; `p:A->bool`] STFC_LOCAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:A->bool`] STFC_FIN_COMPONENT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  EXISTS_TAC
   `{b':((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2 | b' IN topspace
     (general_linear_topology (finite_adele_ring(ring_of_integers k))
       (finite_adele_topology(ring_of_integers k))) /\
               (\b:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2.
                 ((lambda i j. (b$i$j)
                   p):((num->A->bool)#(num->A->bool)->bool)^2^2)) b' IN
               topspace (general_linear_topology
                 (fraction_ring(adic_completion_ring (ring_of_integers k) p))
                   (adic_completion_field_topology (ring_of_integers k) p))
                     DIFF local_integral_set k p}` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC OPEN_IN_CONTINUOUS_MAP_PREIMAGE THEN
    EXISTS_TAC `general_linear_topology (fraction_ring(adic_completion_ring
      (ring_of_integers k) p)) (adic_completion_field_topology
        (ring_of_integers k)
          p):(((num->A->bool)#(num->A->bool)->bool)^2^2)topology` THEN
            ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC OPEN_IN_DIFF THEN REWRITE_TAC[OPEN_IN_TOPSPACE] THEN
    MATCH_MP_TAC COMPACT_IN_IMP_CLOSED_IN THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[IN_ELIM_THM; IN_DIFF; TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
    ASM_SIMP_TAC[];
    X_GEN_TAC `b':((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2` THEN
    REWRITE_TAC[IN_ELIM_THM; IN_DIFF; TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN EXISTS_TAC `p:A->bool` THEN
    ASM_REWRITE_TAC[]]);;

let STFC_FIN_INTEGRAL_NBHD = prove
 (`!(k:A ring) s
   (h:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->complex)
     (b:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2).
     number_field k /\ FINITE s /\ (!p. p IN s ==> prime_ideal
       (ring_of_integers k) p /\ ~(p = {ring_0 k})) /\
     (!p. p IN s ==> is_local_test_fn k p (h p)) /\
     b IN group_carrier (general_linear_group
       (finite_adele_ring(ring_of_integers k))) /\ (!p. prime_ideal
         (ring_of_integers k) p /\ ~(p = {ring_0(ring_of_integers k)}) /\ ~(p
           IN s) ==> ((lambda i j. (b$i$j)
             p):((num->A->bool)#(num->A->bool)->bool)^2^2) IN
               local_integral_set k p)
     ==> ?v. open_in (general_linear_topology
       (finite_adele_ring(ring_of_integers k))
         (finite_adele_topology(ring_of_integers k))) v /\ b IN v /\
             !b'. b' IN v
                  ==> b' IN group_carrier (general_linear_group
                    (finite_adele_ring(ring_of_integers k))) /\ (!p.
                      prime_ideal (ring_of_integers k) p /\ ~(p =
                        {ring_0(ring_of_integers k)}) /\ ~(p IN s) ==> ((lambda
                          i j. (b'$i$j)
                            p):((num->A->bool)#(num->A->bool)->bool)^2^2) IN
                              local_integral_set k p) /\
                      !p. p IN s ==> h p ((lambda i j. (b'$i$j)
                        p):((num->A->bool)#(num->A->bool)->bool)^2^2) = h p
                          ((lambda i j. (b$i$j)
                            p):((num->A->bool)#(num->A->bool)->bool)^2^2)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[RING_OF_INTEGERS] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "pr") (CONJUNCTS_THEN2 (LABEL_TAC "lt")
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ib")))))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP STF_CONTINUOUS_FINITE_GL_EMBEDDING) THEN
  SUBGOAL_THEN
   `!p. p IN s
        ==> ?v. open_in (general_linear_topology
          (fraction_ring(adic_completion_ring (ring_of_integers k) p))
            (adic_completion_field_topology (ring_of_integers k) p)) v /\
              ((lambda i j. (b:((A->bool)->(num->A->bool)#
                (num->A->bool)->bool)^2^2$i$j)
                  p):((num->A->bool)#(num->A->bool)->bool)^2^2) IN v /\
                !y. y IN v
                    ==>
                      (h:(A->bool)->((num->A->bool)#(num->A->bool)->
                        bool)^2^2->complex) p y = h p ((lambda i j. (b$i$j)
                          p):((num->A->bool)#(num->A->bool)->bool)^2^2)`
  (MP_TAC o REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THENL
   [X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN
    USE_THEN "pr" (MP_TAC o SPEC `p:A->bool`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    USE_THEN "lt" (MP_TAC o SPEC `p:A->bool`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[is_local_test_fn; LET_DEF; LET_END_DEF;
                TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN
    MP_TAC(ISPECL [`k:A ring`; `p:A->bool`] STFC_FIN_COMPONENT) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN
    `vnb:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->bool` (LABEL_TAC
      "vv")) THEN
  SUBGOAL_THEN
   `open_in (general_linear_topology (finite_adele_ring(ring_of_integers k))
     (finite_adele_topology(ring_of_integers k)))
     {b':((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2 | b' IN topspace
       (general_linear_topology (finite_adele_ring(ring_of_integers k))
         (finite_adele_topology(ring_of_integers k))) /\
                finite_gl_embedding k b' IN
                {x:(((A->complex)->complex)#
                  ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2 | x IN
                    group_carrier (general_linear_group(adele_ring k)) /\
                         !p. p IN {p | prime_ideal (ring_of_integers k) p /\
                           ~(p = {ring_0 k})} DIFF s
                             ==> ring_matrix_map (\a. SND a p) x IN
                                 local_integral_set k p}}`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`finite_gl_embedding (k:A ring):((A->bool)->(num->A->bool)#
       (num->A->bool)->bool)^2^2->(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`;
           `general_linear_topology (finite_adele_ring(ring_of_integers k))
             (finite_adele_topology(ring_of_integers
               k)):(((A->bool)->(num->A->bool)#
                 (num->A->bool)->bool)^2^2)topology`;
      `general_linear_topology (adele_ring k) (adele_topology
        k):((((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology`;
      `{x:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2 | x IN
          group_carrier (general_linear_group(adele_ring k)) /\
                !p. p IN {p | prime_ideal (ring_of_integers k) p /\ ~(p =
                  {ring_0 k})} DIFF s
                    ==> ring_matrix_map (\a. SND a p) x IN
                        local_integral_set k p}`]
     OPEN_IN_CONTINUOUS_MAP_PREIMAGE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC ORBM_GL2_ADELE_OPEN_BOX THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `open_in (general_linear_topology (finite_adele_ring(ring_of_integers k))
     (finite_adele_topology(ring_of_integers k)))
     {b':((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2 | b' IN topspace
       (general_linear_topology (finite_adele_ring(ring_of_integers k))
         (finite_adele_topology(ring_of_integers k))) /\
                !p. p IN s
                    ==> b' IN {b'':((A->bool)->(num->A->bool)#
                      (num->A->bool)->bool)^2^2 | b'' IN topspace
                        (general_linear_topology
                          (finite_adele_ring(ring_of_integers k))
                            (finite_adele_topology(ring_of_integers k))) /\
                                         ((lambda i j. (b''$i$j)
                                           p):((num->A->bool)#(num->A->bool)->
                                             bool)^2^2) IN
                                         (vnb:(A->bool)->((num->A->bool)#
                                           (num->A->bool)->bool)^2^2->bool)
                                             p}}`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`general_linear_topology (finite_adele_ring(ring_of_integers k))
       (finite_adele_topology(ring_of_integers k)):(((A->bool)->(num->A->bool)#
         (num->A->bool)->bool)^2^2)topology`;
      `\p:A->bool. {b'':((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2 |
        b'' IN topspace (general_linear_topology
          (finite_adele_ring(ring_of_integers k))
            (finite_adele_topology(ring_of_integers k))) /\
                               ((lambda i j. (b''$i$j)
                                 p):((num->A->bool)#(num->A->bool)->bool)^2^2)
                                   IN
                               (vnb:(A->bool)->((num->A->bool)#(num->A->
                                 bool)->bool)^2^2->bool) p}`;
      `s:(A->bool)->bool`] OPEN_IN_FORALL_FINITE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN
    USE_THEN "pr" (MP_TAC o SPEC `p:A->bool`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    MP_TAC(ISPECL
     [`\b:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2. ((lambda i j.
       (b$i$j) p):((num->A->bool)#(num->A->bool)->bool)^2^2)`;
         `general_linear_topology (finite_adele_ring(ring_of_integers k))
           (finite_adele_topology(ring_of_integers
             k)):(((A->bool)->(num->A->bool)#
               (num->A->bool)->bool)^2^2)topology`; `general_linear_topology
                 (fraction_ring(adic_completion_ring (ring_of_integers k) p))
                   (adic_completion_field_topology (ring_of_integers k)
                     p):(((num->A->bool)#(num->A->bool)->bool)^2^2)topology`;
      `(vnb:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->bool) p`]
        OPEN_IN_CONTINUOUS_MAP_PREIMAGE) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `p:A->bool`] STFC_FIN_COMPONENT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1 th]) THEN
    USE_THEN "vv" (MP_TAC o SPEC `p:A->bool`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(ACCEPT_TAC o CONJUNCT1);
    ALL_TAC] THEN
  EXISTS_TAC
   `{b':((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2 | b' IN topspace
     (general_linear_topology (finite_adele_ring(ring_of_integers k))
       (finite_adele_topology(ring_of_integers k))) /\
               finite_gl_embedding k b' IN
               {x:(((A->complex)->complex)#
                 ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2 | x IN
                   group_carrier (general_linear_group(adele_ring k)) /\
                        !p. p IN {p | prime_ideal (ring_of_integers k) p /\ ~(p
                          = {ring_0 k})} DIFF s
                            ==> ring_matrix_map (\a. SND a p) x IN
                                local_integral_set k p}} INTER
    {b':((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2 | b' IN topspace
      (general_linear_topology (finite_adele_ring(ring_of_integers k))
        (finite_adele_topology(ring_of_integers k))) /\
               !p. p IN s
                   ==> b' IN {b'':((A->bool)->(num->A->bool)#
                     (num->A->bool)->bool)^2^2 | b'' IN topspace
                       (general_linear_topology
                         (finite_adele_ring(ring_of_integers k))
                           (finite_adele_topology(ring_of_integers k))) /\
                                        ((lambda i j. (b''$i$j)
                                          p):((num->A->bool)#(num->A->bool)->
                                            bool)^2^2) IN
                                        (vnb:(A->bool)->((num->A->bool)#(num->
                                          A->bool)->bool)^2^2->bool) p}}` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC OPEN_IN_INTER THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[IN_INTER; IN_ELIM_THM; IN_DIFF; GSYM CONJ_ASSOC;
                TOPSPACE_GENERAL_LINEAR_TOPOLOGY;
                STFC_LOCAL_COMPONENT_FGE] THEN
    ASM_SIMP_TAC[ADELE_GL2_EMBEDDINGS_IN];
    X_GEN_TAC `b':((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2` THEN
    REWRITE_TAC[IN_INTER; IN_ELIM_THM; IN_DIFF; GSYM CONJ_ASSOC;
                TOPSPACE_GENERAL_LINEAR_TOPOLOGY;
                STFC_LOCAL_COMPONENT_FGE] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
       (LABEL_TAC "in"))))) THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN
    USE_THEN "vv" (MP_TAC o SPEC `p:A->bool`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
    USE_THEN "in" (MP_TAC o SPEC `p:A->bool`) THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The function that is the product over s of local test functions of the    *)
(* components on the points integral outside s, and 0 elsewhere, is a finite *)
(* test factor.                                                              *)
(* ------------------------------------------------------------------------- *)

let STFC_FIN_PRODUCT_TEST_FACTOR = prove
 (`!(k:A ring) s
   (h:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->complex).
     number_field k /\ FINITE s /\ (!p. p IN s ==> prime_ideal
       (ring_of_integers k) p /\ ~(p = {ring_0 k})) /\
     (!p. p IN s ==> is_local_test_fn k p (h p))
     ==> is_fin_test_factor k
          (\b. if b IN group_carrier (general_linear_group
            (finite_adele_ring(ring_of_integers k))) /\ (!p. prime_ideal
              (ring_of_integers k) p /\ ~(p = {ring_0(ring_of_integers k)}) /\
                ~(p IN s) ==> ((lambda i j. (b$i$j)
                  p):((num->A->bool)#(num->A->bool)->bool)^2^2) IN
                    local_integral_set k p)
               then cproduct s (\p. h p ((lambda i j. (b$i$j)
                 p):((num->A->bool)#(num->A->bool)->bool)^2^2))
               else Cx(&0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[is_fin_test_factor; LET_DEF; LET_END_DEF;
              TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `b:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2` THEN
     DISCH_TAC THEN
    ASM_CASES_TAC `(!p. prime_ideal (ring_of_integers k) p /\ ~(p =
      {ring_0(ring_of_integers k)}) /\ ~(p IN s) ==> ((lambda i j.
        (b:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2$i$j)
          p):((num->A->bool)#(num->A->bool)->bool)^2^2) IN local_integral_set k
            p)` THENL
     [MP_TAC(ISPECL
       [`k:A ring`; `s:(A->bool)->bool`;
         `h:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->complex`;
        `b:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2`]
          STFC_FIN_INTEGRAL_NBHD) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `v:((A->bool)->(num->A->bool)#
        (num->A->bool)->bool)^2^2->bool` THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        (LABEL_TAC "nb"))) THEN
      ASM_REWRITE_TAC[] THEN X_GEN_TAC `b':((A->bool)->(num->A->bool)#
        (num->A->bool)->bool)^2^2` THEN DISCH_TAC THEN
      USE_THEN "nb" (MP_TAC o SPEC `b':((A->bool)->(num->A->bool)#
        (num->A->bool)->bool)^2^2`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        (LABEL_TAC "hh"))) THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CPRODUCT_EQ THEN
      X_GEN_TAC `q:A->bool` THEN DISCH_TAC THEN BETA_TAC THEN
      USE_THEN "hh" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      MP_TAC(ISPECL [`k:A ring`; `s:(A->bool)->bool`;
        `b:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2`]
        STFC_FIN_NONINTEGRAL_NBHD) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `v:((A->bool)->(num->A->bool)#
        (num->A->bool)->bool)^2^2->bool` THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        (LABEL_TAC "nb"))) THEN
      ASM_REWRITE_TAC[] THEN X_GEN_TAC `b':((A->bool)->(num->A->bool)#
        (num->A->bool)->bool)^2^2` THEN DISCH_TAC THEN
      USE_THEN "nb" (MP_TAC o SPEC `b':((A->bool)->(num->A->bool)#
        (num->A->bool)->bool)^2^2`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s:(A->bool)->bool`;
    `\b:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2. if b IN
      group_carrier (general_linear_group (finite_adele_ring(ring_of_integers
        k))) /\ (!p. prime_ideal (ring_of_integers k) p /\ ~(p =
          {ring_0(ring_of_integers k)}) /\ ~(p IN s) ==> ((lambda i j. (b$i$j)
            p):((num->A->bool)#(num->A->bool)->bool)^2^2) IN local_integral_set
              k p)
              then cproduct s
                    (\p.
                      (h:(A->bool)->((num->A->bool)#(num->A->bool)->
                        bool)^2^2->complex) p ((lambda i j. (b$i$j)
                          p):((num->A->bool)#(num->A->bool)->bool)^2^2))
              else Cx(&0)`;
    `h:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->complex`]
      STF_TENSOR_COMPACT_SUPPORT) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN CONJ_TAC THENL
   [X_GEN_TAC `b:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2` THEN
     STRIP_TAC THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `b:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `q:A->bool` STRIP_ASSUME_TAC)) THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `q:A->bool` o CONJUNCT2) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The integrands of the archimedean and of the local convolutions are       *)
(* Borel measurable and integrable.                                          *)
(* ------------------------------------------------------------------------- *)

let STFC_LOCAL_TEST_FN_FACTS = prove
 (`!(k:A ring) p h.
     is_local_test_fn k p h
     ==> continuous_map (general_linear_topology
       (fraction_ring(adic_completion_ring (ring_of_integers k) p))
         (adic_completion_field_topology (ring_of_integers k) p),euclidean) h
           /\
         ?c. compact_in (general_linear_topology
           (fraction_ring(adic_completion_ring (ring_of_integers k) p))
             (adic_completion_field_topology (ring_of_integers k) p)) c /\
             !y. y IN group_carrier (general_linear_group
               (fraction_ring(adic_completion_ring (ring_of_integers k) p))) /\
                 ~(y IN c) ==> h y = Cx(&0)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[is_local_test_fn; LET_DEF; LET_END_DEF;
              TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `c:((num->A->bool)#(num->A->bool)->bool)^2^2->bool`
     STRIP_ASSUME_TAC)) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_MAP_LOCALLY_CONSTANT THEN
    ASM_REWRITE_TAC[TOPSPACE_EUCLIDEAN; IN_UNIV;
                    TOPSPACE_GENERAL_LINEAR_TOPOLOGY];
    EXISTS_TAC `c:((num->A->bool)#(num->A->bool)->bool)^2^2->bool` THEN
      ASM_REWRITE_TAC[]]);;

let STFC_ARCH_CONV_INTEGRAND_FACTS = prove
 (`!(k:A ring) fa1 fa2 (a0:((A->complex)->complex)^2^2).
     number_field k /\ is_arch_test_factor k fa1 /\
     is_arch_test_factor k fa2 /\ a0 IN group_carrier
       (general_linear_group(infinite_adele_ring k))
     ==> borel_measurable_map (general_linear_topology (infinite_adele_ring k)
       (infinite_adele_topology k),euclidean)
           (\a. fa1 a *
                fa2 (ring_matrix_mul (infinite_adele_ring k) (group_inv
                  (general_linear_group(infinite_adele_ring k)) a) a0)) /\
         measure_integrable (arch_haar_gl2 k)
           (\a. fa1 a *
                fa2 (ring_matrix_mul (infinite_adele_ring k) (group_inv
                  (general_linear_group(infinite_adele_ring k)) a) a0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP STFC_HAAR_ARCH) THEN
  MP_TAC(ISPECL [`k:A ring`; `fa1:((A->complex)->complex)^2^2->complex`]
    IS_ARCH_TEST_FACTOR_CONTINUOUS_COMPACT_SUPPORT) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `c1:((A->complex)->complex)^2^2->bool` STRIP_ASSUME_TAC))
     THEN
  MP_TAC(ISPECL [`k:A ring`; `fa2:((A->complex)->complex)^2^2->complex`]
    IS_ARCH_TEST_FACTOR_CONTINUOUS_COMPACT_SUPPORT) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL
   [`general_linear_group(infinite_adele_ring
     k):(((A->complex)->complex)^2^2)group`; `general_linear_topology
       (infinite_adele_ring k) (infinite_adele_topology
         k):(((A->complex)->complex)^2^2)topology`;
    `arch_haar_gl2 (k:A ring)`; `fa1:((A->complex)->complex)^2^2->complex`;
      `fa2:((A->complex)->complex)^2^2->complex`;
    `c1:((A->complex)->complex)^2^2->bool`; `a0:((A->complex)->complex)^2^2`]
   CONVOLUTION_INTEGRAND_CONTINUOUS_BOREL_INTEGRABLE) THEN
  ASM_REWRITE_TAC[STFC_GL_MUL] THEN SIMP_TAC[]);;

let STFC_LOCAL_CONV_INTEGRAND_FACTS = prove
 (`!(k:A ring) p h1 h2 (x0:((num->A->bool)#(num->A->bool)->bool)^2^2).
     number_field k /\ prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})
       /\
     is_local_test_fn k p h1 /\ is_local_test_fn k p h2 /\ x0 IN group_carrier
       (general_linear_group (fraction_ring(adic_completion_ring
         (ring_of_integers k) p)))
     ==> borel_measurable_map (general_linear_topology
       (fraction_ring(adic_completion_ring (ring_of_integers k) p))
         (adic_completion_field_topology (ring_of_integers k) p),euclidean)
           (\z. h1 z *
                h2 (ring_matrix_mul (fraction_ring(adic_completion_ring
                  (ring_of_integers k) p)) (group_inv (general_linear_group
                    (fraction_ring(adic_completion_ring (ring_of_integers k)
                      p))) z) x0)) /\
         measure_integrable (local_haar k p)
           (\z. h1 z *
                h2 (ring_matrix_mul (fraction_ring(adic_completion_ring
                  (ring_of_integers k) p)) (group_inv (general_linear_group
                    (fraction_ring(adic_completion_ring (ring_of_integers k)
                      p))) z) x0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:A->bool`] STFC_LOCAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`k:A ring`; `p:A->bool`;
    `h1:((num->A->bool)#(num->A->bool)->bool)^2^2->complex`]
    STFC_LOCAL_TEST_FN_FACTS) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `c1:((num->A->bool)#(num->A->bool)->bool)^2^2->bool`
     STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`k:A ring`; `p:A->bool`;
    `h2:((num->A->bool)#(num->A->bool)->bool)^2^2->complex`]
    STFC_LOCAL_TEST_FN_FACTS) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL
   [`general_linear_group (fraction_ring(adic_completion_ring (ring_of_integers
     k) p)):(((num->A->bool)#(num->A->bool)->bool)^2^2)group`;
       `general_linear_topology (fraction_ring(adic_completion_ring
         (ring_of_integers k) p)) (adic_completion_field_topology
           (ring_of_integers k)
             p):(((num->A->bool)#(num->A->bool)->bool)^2^2)topology`;
    `local_haar (k:A ring) p`;
      `h1:((num->A->bool)#(num->A->bool)->bool)^2^2->complex`;
        `h2:((num->A->bool)#(num->A->bool)->bool)^2^2->complex`;
    `c1:((num->A->bool)#(num->A->bool)->bool)^2^2->bool`;
      `x0:((num->A->bool)#(num->A->bool)->bool)^2^2`]
   CONVOLUTION_INTEGRAND_CONTINUOUS_BOREL_INTEGRABLE) THEN
  ASM_REWRITE_TAC[STFC_GL_MUL] THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The hypotheses of ADELE_GL2_HAAR_INTEGRAL_LOCAL_PRODUCT for the integrand *)
(* of the convolution of two functions with unit factorizations over s.      *)
(* ------------------------------------------------------------------------- *)

let STFC_CONV_PURE_HYPS = prove
 (`!(k:A ring) s f1 fa1 ff1 fs1 f2 fa2 ff2 fs2 (x:(((A->complex)->complex)#
   ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2).
     number_field k /\ (!p. p IN s ==> prime_ideal (ring_of_integers k) p /\
       ~(p = {ring_0 k})) /\
     is_unit_factorization k s f1 fa1 ff1 fs1 /\
     is_unit_factorization k s f2 fa2 ff2 fs2 /\
     x IN group_carrier (general_linear_group(adele_ring k))
     ==> ((lambda i j. FST(x$i$j)):((A->complex)->complex)^2^2) IN
       group_carrier (general_linear_group(infinite_adele_ring k)) /\
         (!p. p IN s ==> local_at k p x IN group_carrier (general_linear_group
           (fraction_ring(adic_completion_ring (ring_of_integers k) p)))) /\
         borel_measurable_map (general_linear_topology (infinite_adele_ring k)
           (infinite_adele_topology k),euclidean)
           (\a. fa1 a *
                fa2 (ring_matrix_mul (infinite_adele_ring k) (group_inv
                  (general_linear_group(infinite_adele_ring k)) a)
                       (lambda i j. FST(x$i$j)))) /\
         measure_integrable (arch_haar_gl2 k)
           (\a. fa1 a *
                fa2 (ring_matrix_mul (infinite_adele_ring k) (group_inv
                  (general_linear_group(infinite_adele_ring k)) a)
                       (lambda i j. FST(x$i$j)))) /\
         (!p. p IN s
              ==> borel_measurable_map (general_linear_topology
                (fraction_ring(adic_completion_ring (ring_of_integers k) p))
                  (adic_completion_field_topology (ring_of_integers k)
                    p),euclidean)
                    (\z. fs1 p z *
                         fs2 p (ring_matrix_mul
                           (fraction_ring(adic_completion_ring
                             (ring_of_integers k) p)) (group_inv
                               (general_linear_group
                                 (fraction_ring(adic_completion_ring
                                   (ring_of_integers k) p))) z)
                                  (local_at k p x))) /\
                  measure_integrable (local_haar k p)
                    (\z. fs1 p z *
                         fs2 p (ring_matrix_mul
                           (fraction_ring(adic_completion_ring
                             (ring_of_integers k) p)) (group_inv
                               (general_linear_group
                                 (fraction_ring(adic_completion_ring
                                   (ring_of_integers k) p))) z)
                                  (local_at k p x))))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[is_unit_factorization] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "pr")
   (CONJUNCTS_THEN2
     (fun th -> ASSUME_TAC(CONJUNCT1 th) THEN
                LABEL_TAC "l1" (CONJUNCT1(CONJUNCT2(CONJUNCT2 th))))
     (CONJUNCTS_THEN2
       (fun th -> ASSUME_TAC(CONJUNCT1 th) THEN
                  LABEL_TAC "l2" (CONJUNCT1(CONJUNCT2(CONJUNCT2 th))))
       ASSUME_TAC)))) THEN
  SUBGOAL_THEN `((lambda i j. FST((x:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)$i$j)):((A->
      complex)->complex)^2^2) IN group_carrier
        (general_linear_group(infinite_adele_ring k))`
  ASSUME_TAC THENL
   [REWRITE_TAC[STFC_PARTS_LAMBDA] THEN ASM_SIMP_TAC[STFC_ADELE_PARTS];
    ALL_TAC] THEN
  SUBGOAL_THEN `!p. p IN s ==> local_at k p (x:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN group_carrier
      (general_linear_group (fraction_ring(adic_completion_ring
        (ring_of_integers k) p)))`
  (LABEL_TAC "xp") THENL
   [X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN
    USE_THEN "pr" (MP_TAC o SPEC `p:A->bool`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `p:A->bool`] STFC_LOCAL_FACTS) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o el 7 o CONJUNCTS) THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `(a /\ b) /\ c ==> a /\ b /\ c`) THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `fa1:((A->complex)->complex)^2^2->complex`;
       `fa2:((A->complex)->complex)^2^2->complex`;
      `(lambda i j. FST((x:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)$i$j)):((A->
          complex)->complex)^2^2`]
     STFC_ARCH_CONV_INTEGRAND_FACTS) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[]];
    X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN
    USE_THEN "pr" (MP_TAC o SPEC `p:A->bool`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `p:A->bool`;
       `(fs1:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->complex) p`;
      `(fs2:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->complex) p`;
        `local_at k p (x:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)`]
     STFC_LOCAL_CONV_INTEGRAND_FACTS) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The value of the convolution of two functions with unit factorizations    *)
(* over s, with the constant c of ADELE_GL2_HAAR_INTEGRAL_LOCAL_PRODUCT.     *)
(* ------------------------------------------------------------------------- *)

let STFC_CONV_PURE_POINT = prove
 (`!k:A ring.
     number_field k
     ==> ?c. &0 < c /\
             !s f1 fa1 ff1 fs1 f2 fa2 ff2 fs2 (x:(((A->complex)->complex)#
               ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2).
                FINITE s /\ (!p. p IN s ==> prime_ideal (ring_of_integers k) p
                  /\ ~(p = {ring_0 k})) /\
                is_unit_factorization k s f1 fa1 ff1 fs1 /\
                is_unit_factorization k s f2 fa2 ff2 fs2 /\
                x IN group_carrier (general_linear_group(adele_ring k))
                ==> cbd_convolution k f1 f2 x =
                    if (!p. prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0
                      k}) /\ ~(p IN s) ==> local_at k p (x) IN
                        local_integral_set k p)
                    then (Cx c * cbd_arch_convolution k fa1 fa2
                                   (lambda i j. FST(x$i$j))) *
                         cproduct s
                          (\p. cbd_local_convolution k p (fs1 p) (fs2 p)
                                 (local_at k p x))
                    else Cx(&0)`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP ADELE_GL2_HAAR_INTEGRAL_LOCAL_PRODUCT) THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `c:real` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "prod")) THEN
  ASM_REWRITE_TAC[] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "pr")
   (CONJUNCTS_THEN2 (LABEL_TAC "u1") (CONJUNCTS_THEN2 (LABEL_TAC "u2")
     ASSUME_TAC)))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP STF_HAAR_ADELE_GL2) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s:(A->bool)->bool`; `f1:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`;
       `fa1:((A->complex)->complex)^2^2->complex`;
    `ff1:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2->complex`;
      `fs1:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->complex`;
        `f2:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`;
    `fa2:((A->complex)->complex)^2^2->complex`;
      `ff2:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2->complex`;
    `fs2:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->complex`;
      `x:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`]
          STFC_CONV_PURE_HYPS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "xp")
   (LABEL_TAC "hyps"))) THEN
  SUBGOAL_THEN
   `!y:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2. y IN group_carrier
       (general_linear_group(adele_ring k))
        ==> f1 y * f2 (ring_matrix_mul (adele_ring k) (group_inv
          (general_linear_group(adele_ring k)) y) x) =
            if (!p. prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
              ~(p IN s) ==> local_at k p (x:(((A->complex)->complex)#
                ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN
                  local_integral_set k p)
            then (if (!p. prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0
              k}) /\ ~(p IN s) ==> local_at k p (y) IN local_integral_set k p)
                  then ((fa1:((A->complex)->complex)^2^2->complex) (lambda i j.
                    FST(y$i$j)) *
                        (fa2:((A->complex)->complex)^2^2->complex)
                         (ring_matrix_mul (infinite_adele_ring k)
                           (group_inv (general_linear_group(infinite_adele_ring
                             k))
                              ((lambda i j.
                                FST(y$i$j)):((A->complex)->complex)^2^2))
                           ((lambda i j.
                             FST(x$i$j)):((A->complex)->complex)^2^2))) *
                       cproduct s
                        (\p. fs1 p (local_at k p y) *
                             fs2 p (ring_matrix_mul
                               (fraction_ring(adic_completion_ring
                                 (ring_of_integers k) p))
                                      (group_inv (general_linear_group
                                        (fraction_ring(adic_completion_ring
                                          (ring_of_integers k) p))) (local_at k
                                            p y))
                                      (local_at k p x)))
                  else Cx(&0))
            else Cx(&0)`
  (LABEL_TAC "ig") THENL
   [X_GEN_TAC `y:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` THEN DISCH_TAC THEN
    MATCH_MP_TAC STFC_CONV_INTEGRAND THEN
    MAP_EVERY EXISTS_TAC [`ff1:((A->bool)->(num->A->bool)#
      (num->A->bool)->bool)^2^2->complex`; `ff2:((A->bool)->(num->A->bool)#
        (num->A->bool)->bool)^2^2->complex`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[cbd_convolution] THEN
  ASM_CASES_TAC `(!p. prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})
    /\ ~(p IN s) ==> local_at k p (x:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN
        local_integral_set k p)` THEN ASM_REWRITE_TAC[] THENL
   [ALL_TAC;
    REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN
    MATCH_MP_TAC(SMT[MEASURE_INTEGRAL_ZERO_ON]
     `!(m:((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)measure_space)
         (f:(((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex).
        (!x. x IN measure_carrier m ==> f x = vec 0)
        ==> measure_integral m f = vec 0`) THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` THEN DISCH_TAC
        THEN
    USE_THEN "ig" (MP_TAC o SPEC `y:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[COMPLEX_VEC_0]] THEN
  USE_THEN "prod" (MP_TAC o SPECL
   [`s:(A->bool)->bool`;
    `\a:((A->complex)->complex)^2^2. (fa1:((A->complex)->complex)^2^2->complex)
      a *
              (fa2:((A->complex)->complex)^2^2->complex)
                (ring_matrix_mul (infinite_adele_ring k) (group_inv
                  (general_linear_group(infinite_adele_ring k)) a)
                   (lambda i j. FST((x:(((A->complex)->complex)#
                     ((A->bool)->(num->A->bool)#(num->A->bool)->
                       bool))^2^2)$i$j)))`;
    `\(p:A->bool) (z:((num->A->bool)#(num->A->bool)->bool)^2^2).
        (fs1:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->complex) p z
          *
        fs2 p (ring_matrix_mul (fraction_ring(adic_completion_ring
          (ring_of_integers k) p)) (group_inv (general_linear_group
            (fraction_ring(adic_completion_ring (ring_of_integers k) p))) z)
                 (local_at k p (x:(((A->complex)->complex)#
                   ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)))`])
                     THEN
  REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN USE_THEN "hyps" ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  MATCH_MP_TAC(MESON[]
   `(i1:complex) = i2 /\ r2 = r1 ==> (i2 = r2 ==> i1 = r1)`) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC(SMT[MEASURE_INTEGRAL_EQ_ON]
     `!(m:((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)measure_space)
         (f:(((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex) f'.
        (!x. x IN measure_carrier m ==> f x = f' x)
        ==> measure_integral m f = measure_integral m f'`) THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` THEN DISCH_TAC
        THEN
    USE_THEN "ig" (MP_TAC o SPEC `y:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_MUL_ASSOC] THEN BINOP_TAC THENL
   [ASM_REWRITE_TAC[cbd_arch_convolution];
    MATCH_MP_TAC CPRODUCT_EQ THEN X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[cbd_local_convolution]]);;

(* ------------------------------------------------------------------------- *)
(* STF_CONV_PURE: the convolution of two functions with unit factorizations  *)
(* over s has the unit factorization with the archimedean factor c times     *)
(* the archimedean convolution and the local convolutions as components; c   *)
(* is the constant of the product formula and does not depend on s.          *)
(* ------------------------------------------------------------------------- *)

let STF_CONV_PURE = prove
 (`!(k:A ring).
     number_field k
     ==> ?c. &0 < c /\
             !s f1 fa1 ff1 fs1 f2 fa2 ff2 fs2.
                FINITE s /\
                (!p. p IN s
                     ==> prime_ideal (ring_of_integers k) p /\
                         ~(p = {ring_0 k})) /\
                is_unit_factorization k s f1 fa1 ff1 fs1 /\
                is_unit_factorization k s f2 fa2 ff2 fs2
                ==> ?ffn. is_unit_factorization k s (cbd_convolution k f1 f2)
                           (\x. Cx c * cbd_arch_convolution k fa1 fa2 x) ffn
                           (\p. cbd_local_convolution k p (fs1 p) (fs2 p))`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP STFC_CONV_PURE_POINT) THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `c:real` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "pt")) THEN
  ASM_REWRITE_TAC[] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "pr")
   (CONJUNCTS_THEN2 (LABEL_TAC "u1") (LABEL_TAC "u2")))) THEN
  EXISTS_TAC
   `\b:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2. if b IN
     group_carrier (general_linear_group (finite_adele_ring(ring_of_integers
       k))) /\ (!p. prime_ideal (ring_of_integers k) p /\ ~(p =
         {ring_0(ring_of_integers k)}) /\ ~(p IN s) ==> ((lambda i j. (b$i$j)
           p):((num->A->bool)#(num->A->bool)->bool)^2^2) IN local_integral_set
             k p)
             then cproduct s
                   (\p. cbd_local_convolution k p
                          ((fs1:(A->bool)->((num->A->bool)#(num->A->bool)->
                            bool)^2^2->complex) p) (fs2 p) ((lambda i j.
                              (b$i$j)
                                p):((num->A->bool)#(num->A->bool)->bool)^2^2))
             else Cx(&0)` THEN
  SUBGOAL_THEN
   `!p. p IN s
        ==> is_local_test_fn k p
             (cbd_local_convolution k p
                ((fs1:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->
                  complex) p) (fs2 p))`
  (LABEL_TAC "lc") THENL
   [X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN
    MATCH_MP_TAC STFC_LOCAL_CONVOLUTION_TEST_FN THEN
    USE_THEN "pr" (MP_TAC o SPEC `p:A->bool`) THEN
    USE_THEN "u1" (MP_TAC o SPEC `p:A->bool` o el 2 o CONJUNCTS o
      GEN_REWRITE_RULE I [is_unit_factorization]) THEN
    USE_THEN "u2" (MP_TAC o SPEC `p:A->bool` o el 2 o CONJUNCTS o
      GEN_REWRITE_RULE I [is_unit_factorization]) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  GEN_REWRITE_TAC I [is_unit_factorization] THEN BETA_TAC THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC STFC_ARCH_CONVOLUTION_CMUL_TEST_FACTOR THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [USE_THEN "u1" (ACCEPT_TAC o CONJUNCT1 o
        GEN_REWRITE_RULE I [is_unit_factorization]);
      USE_THEN "u2" (ACCEPT_TAC o CONJUNCT1 o
        GEN_REWRITE_RULE I [is_unit_factorization])];
    MP_TAC(ISPECL
     [`k:A ring`; `s:(A->bool)->bool`;
      `\p:A->bool. cbd_local_convolution (k:A ring) p
          ((fs1:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->complex)
            p) (fs2 p)`]
     STFC_FIN_PRODUCT_TEST_FACTOR) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    USE_THEN "lc" ACCEPT_TAC;
    X_GEN_TAC `b:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2` THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `b:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2` THEN
      STRIP_TAC THEN
    SUBGOAL_THEN `~((!p. prime_ideal (ring_of_integers k) p /\ ~(p =
      {ring_0(ring_of_integers k)}) /\ ~(p IN s) ==> ((lambda i j.
        (b:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2$i$j)
          p):((num->A->bool)#(num->A->bool)->bool)^2^2) IN local_integral_set k
            p))` (fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN(MP_TAC o SPEC `p:A->bool`) THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `x:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` THEN DISCH_TAC
        THEN
    USE_THEN "pt" (MP_TAC o SPECL
     [`s:(A->bool)->bool`; `f1:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`;
         `fa1:((A->complex)->complex)^2^2->complex`;
      `ff1:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2->complex`;
        `fs1:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->complex`;
      `f2:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`;
          `fa2:((A->complex)->complex)^2^2->complex`;
            `ff2:((A->bool)->(num->A->bool)#
              (num->A->bool)->bool)^2^2->complex`;
      `fs2:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->complex`;
        `x:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[RING_OF_INTEGERS; STFC_PARTS_LAMBDA] THEN
    ASM_SIMP_TAC[STFC_ADELE_PARTS] THEN
    COND_CASES_TAC THEN REWRITE_TAC[COMPLEX_MUL_RZERO]]);;

(* ------------------------------------------------------------------------- *)
(* K-types given by characters. A member of the type submodule at the place  *)
(* w of a one-dimensional type (1, \m r s. c m) vanishes off the group and   *)
(* satisfies f(x * incl m) = c m * f x for m in the isometry group at w, and *)
(* conversely.                                                               *)
(* ------------------------------------------------------------------------- *)

let STFC_TYPE_ONE_EQUIVARIANT = prove
 (`!(k:A ring) w (c:complex^2^2->complex)
   (f:((A->complex)->complex)^2^2->complex).
     f IN arch_factor_type_submodule_at k w (1,(\m (r:num) (s:num). c m))
     ==> (!y. ~(y IN group_carrier (general_linear_group(infinite_adele_ring
       k))) ==> f y = Cx(&0)) /\
         (!m x. m IN arch_row_isometry0 k w /\ x IN group_carrier
           (general_linear_group(infinite_adele_ring k))
                ==> f (ring_matrix_mul (infinite_adele_ring k) x
                  (arch_inf_gl_incl_at k w m)) =
                    c m * f x)`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[arch_factor_type_submodule_at; LET_DEF; LET_END_DEF] THEN
  MATCH_MP_TAC COMPLEX_FUNCTION_SPAN_INDUCT THEN
  CONJ_TAC THENL [ALL_TAC; CONJ_TAC] THENL
   [GEN_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `t:num->((A->complex)->complex)^2^2->complex`
     (X_CHOOSE_THEN `cj:num->complex`
       (CONJUNCTS_THEN2 (LABEL_TAC "z")
         (CONJUNCTS_THEN2 (LABEL_TAC "e") SUBST1_TAC)))) THEN
    USE_THEN "z" (ASSUME_TAC o REWRITE_RULE[IN_NUMSEG; LE_REFL] o SPEC `1`)
      THEN
    USE_THEN "e" (ASSUME_TAC o
      REWRITE_RULE[IN_NUMSEG; LE_REFL; VSUM_SING_NUMSEG] o SPEC `1`) THEN
    REWRITE_TAC[VSUM_SING_NUMSEG] THEN
    ASM_SIMP_TAC[COMPLEX_MUL_RZERO] THEN REPEAT STRIP_TAC THEN
    CONV_TAC COMPLEX_RING;
    REWRITE_TAC[COMPLEX_MUL_RZERO];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_SIMP_TAC[COMPLEX_MUL_RZERO; COMPLEX_ADD_RID] THEN
    REPEAT STRIP_TAC THEN CONV_TAC COMPLEX_RING]);;

let STFC_TYPE_ONE_MEMBER = prove
 (`!(k:A ring) w (c:complex^2^2->complex)
   (f:((A->complex)->complex)^2^2->complex).
     (!y. ~(y IN group_carrier (general_linear_group(infinite_adele_ring k)))
       ==> f y = Cx(&0)) /\
     (!m x. m IN arch_row_isometry0 k w /\ x IN group_carrier
       (general_linear_group(infinite_adele_ring k))
            ==> f (ring_matrix_mul (infinite_adele_ring k) x
              (arch_inf_gl_incl_at k w m)) =
                c m * f x)
     ==> f IN complex_function_span
               (UNIONS (IMAGE (\i:num. arch_factor_type_submodule_at k w
                                         (1,(\m (r:num) (s:num). c m)))
                              {i | i < 1}))`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(REWRITE_RULE[SUBSET] COMPLEX_FUNCTION_SPAN_SUPERSET) THEN
  REWRITE_TAC[IN_UNIONS; EXISTS_IN_IMAGE; IN_ELIM_THM] THEN
  EXISTS_TAC `0` THEN CONV_TAC(LAND_CONV NUM_REDUCE_CONV) THEN
  REWRITE_TAC[arch_factor_type_submodule_at; LET_DEF; LET_END_DEF] THEN
  MATCH_MP_TAC(REWRITE_RULE[SUBSET] COMPLEX_FUNCTION_SPAN_SUPERSET) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  MAP_EVERY EXISTS_TAC [`\j:num. (f:((A->complex)->complex)^2^2->complex)`;
    `\j:num. Cx(&1)`] THEN
  REWRITE_TAC[VSUM_SING_NUMSEG; COMPLEX_MUL_LID; ETA_AX] THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* An archimedean factor is bi-finite of the type of a character chi iff it  *)
(* vanishes off the group and is equivariant on the right (with chi at the   *)
(* adjugate) and on the left (through the inverse, with chi).                *)
(* ------------------------------------------------------------------------- *)

let STFC_BI_FINITE_CHAR_IMP = prove
 (`!(k:A ring) chi (fa:((A->complex)->complex)^2^2->complex).
     is_arch_factor_bi_finite k (arch_type_of_char chi) fa
     ==> (!y. ~(y IN group_carrier (general_linear_group(infinite_adele_ring
       k))) ==> fa y = Cx(&0)) /\
         (!w m x. w IN infinite_places k /\ m IN arch_row_isometry0 k w /\
                  x IN group_carrier (general_linear_group(infinite_adele_ring
                    k))
                  ==> fa (ring_matrix_mul (infinite_adele_ring k) x
                            (arch_inf_gl_incl_at k w m)) =
                      chi w (ring_mat2 (m$2$2) (--(m$1$2)) (--(m$2$1))
                                       (m$1$1)) * fa x) /\
         (!w m x. w IN infinite_places k /\ m IN arch_row_isometry0 k w /\
                  x IN group_carrier (general_linear_group(infinite_adele_ring
                    k))
                  ==> fa (group_inv (general_linear_group(infinite_adele_ring
                    k))
                            (ring_matrix_mul (infinite_adele_ring k) x
                               (arch_inf_gl_incl_at k w m))) =
                      chi w m * fa (group_inv
                        (general_linear_group(infinite_adele_ring k)) x))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o
    REWRITE_RULE[is_arch_factor_bi_finite; arch_type_of_char;
                 arch_factor_dual_cut_submodule; arch_factor_cut_submodule;
                 LET_DEF; LET_END_DEF; IN_ELIM_THM]) THEN
  SUBGOAL_THEN
   `is_arch_factor_bi_finite (k:A ring)
     ((\w:A->real. 1),
      (\(w:A->real) (i:num).
          (\w:A->real. 1,(\(m:complex^2^2) (r:num) (s:num).
               (chi:(A->real)->complex^2^2->complex) w m)) w))
     (fa:((A->complex)->complex)^2^2->complex)`
  (LABEL_TAC "bf") THENL
   [UNDISCH_TAC
     `is_arch_factor_bi_finite (k:A ring) (arch_type_of_char chi)
        (fa:((A->complex)->complex)^2^2->complex)` THEN
    REWRITE_TAC[arch_type_of_char];
    ALL_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THEN
  MAP_EVERY X_GEN_TAC [`w:A->real`; `m:complex^2^2`;
    `x:((A->complex)->complex)^2^2`] THEN
  STRIP_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`;
      `\w:A->real. 1,(\(m:complex^2^2) (r:num) (s:num).
           (chi:(A->real)->complex^2^2->complex) w m)`;
      `fa:((A->complex)->complex)^2^2->complex`; `w:A->real`]
     ARCH_FACTOR_BI_FINITE_TYPE_ONE_DUAL) THEN
    ANTS_TAC THENL
     [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[arch_rep_dual] THEN
    DISCH_THEN(MP_TAC o MATCH_MP STFC_TYPE_ONE_EQUIVARIANT) THEN
    DISCH_THEN(MP_TAC o SPECL [`m:complex^2^2`;
      `x:((A->complex)->complex)^2^2`] o CONJUNCT2) THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL
     [`k:A ring`;
      `\w:A->real. 1,(\(m:complex^2^2) (r:num) (s:num).
           (chi:(A->real)->complex^2^2->complex) w m)`;
      `fa:((A->complex)->complex)^2^2->complex`; `w:A->real`]
     ARCH_FACTOR_BI_FINITE_TYPE_ONE_INV) THEN
    ANTS_TAC THENL
     [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP STFC_TYPE_ONE_EQUIVARIANT) THEN
    DISCH_THEN(MP_TAC o SPECL [`m:complex^2^2`;
      `x:((A->complex)->complex)^2^2`] o CONJUNCT2) THEN
    SUBGOAL_THEN
     `ring_matrix_mul (infinite_adele_ring k) (x:((A->complex)->complex)^2^2)
       (arch_inf_gl_incl_at k w m) IN group_carrier
         (general_linear_group(infinite_adele_ring k))`
    ASSUME_TAC THENL
     [REWRITE_TAC[GSYM STFC_GL_MUL] THEN MATCH_MP_TAC GROUP_MUL THEN
      ASM_SIMP_TAC[ARCH_INF_GL_INCL_AT_IN_GL];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[]]);;

let STFC_BI_FINITE_CHAR = prove
 (`!(k:A ring) chi (fa:((A->complex)->complex)^2^2->complex).
     (!y. ~(y IN group_carrier (general_linear_group(infinite_adele_ring k)))
       ==> fa y = Cx(&0)) /\
     (!w m x. w IN infinite_places k /\ m IN arch_row_isometry0 k w /\
              x IN group_carrier (general_linear_group(infinite_adele_ring k))
              ==> fa (ring_matrix_mul (infinite_adele_ring k) x
                        (arch_inf_gl_incl_at k w m)) =
                  chi w (ring_mat2 (m$2$2) (--(m$1$2)) (--(m$2$1))
                                   (m$1$1)) * fa x) /\
     (!w m x. w IN infinite_places k /\ m IN arch_row_isometry0 k w /\
              x IN group_carrier (general_linear_group(infinite_adele_ring k))
              ==> fa (group_inv (general_linear_group(infinite_adele_ring k))
                        (ring_matrix_mul (infinite_adele_ring k) x
                           (arch_inf_gl_incl_at k w m))) =
                  chi w m * fa (group_inv
                    (general_linear_group(infinite_adele_ring k)) x))
     ==> is_arch_factor_bi_finite k (arch_type_of_char chi) fa`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "z")
   (CONJUNCTS_THEN2 (LABEL_TAC "r") (LABEL_TAC "l"))) THEN
  REWRITE_TAC[is_arch_factor_bi_finite; arch_type_of_char;
              arch_factor_dual_cut_submodule; arch_factor_cut_submodule;
              arch_rep_dual; LET_DEF; LET_END_DEF; IN_ELIM_THM] THEN
  REPEAT CONJ_TAC THENL
   [SIMP_TAC[];
    X_GEN_TAC `w:A->real` THEN DISCH_TAC THEN
    MATCH_MP_TAC STFC_TYPE_ONE_MEMBER THEN CONJ_TAC THENL
     [SIMP_TAC[]; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`m:complex^2^2`; `x:((A->complex)->complex)^2^2`] THEN
      STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_matrix_mul (infinite_adele_ring k) (x:((A->complex)->complex)^2^2)
       (arch_inf_gl_incl_at k w m) IN group_carrier
         (general_linear_group(infinite_adele_ring k))`
    ASSUME_TAC THENL
     [REWRITE_TAC[GSYM STFC_GL_MUL] THEN MATCH_MP_TAC GROUP_MUL THEN
      ASM_SIMP_TAC[ARCH_INF_GL_INCL_AT_IN_GL];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "l" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    USE_THEN "z" ACCEPT_TAC;
    X_GEN_TAC `w:A->real` THEN DISCH_TAC THEN
    MATCH_MP_TAC STFC_TYPE_ONE_MEMBER THEN CONJ_TAC THENL
     [USE_THEN "z" ACCEPT_TAC; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`m:complex^2^2`; `x:((A->complex)->complex)^2^2`] THEN
      STRIP_TAC THEN
    BETA_TAC THEN USE_THEN "r" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The convolution of two archimedean test factors of the types of chi1 and  *)
(* chi2 is equivariant on the right as the second factor (chi2) and on the   *)
(* left as the first (chi1).                                                 *)
(* ------------------------------------------------------------------------- *)

let STFC_ARCH_CONV_EQUIVARIANT = prove
 (`!(k:A ring) chi1 chi2 (a:((A->complex)->complex)^2^2->complex)
   (b:((A->complex)->complex)^2^2->complex).
     number_field k /\ is_arch_test_factor k a /\ is_arch_test_factor k b /\
     is_arch_factor_bi_finite k (arch_type_of_char chi1) a /\
     is_arch_factor_bi_finite k (arch_type_of_char chi2) b
     ==> (!w m x. w IN infinite_places k /\ m IN arch_row_isometry0 k w /\
                  x IN group_carrier (general_linear_group(infinite_adele_ring
                    k))
                  ==> cbd_arch_convolution k a b
                        (ring_matrix_mul (infinite_adele_ring k) x
                           (arch_inf_gl_incl_at k w m)) =
                      chi2 w (ring_mat2 (m$2$2) (--(m$1$2)) (--(m$2$1))
                                        (m$1$1)) *
                      cbd_arch_convolution k a b x) /\
         (!w m x. w IN infinite_places k /\ m IN arch_row_isometry0 k w /\
                  x IN group_carrier (general_linear_group(infinite_adele_ring
                    k))
                  ==> cbd_arch_convolution k a b
                        (group_inv (general_linear_group(infinite_adele_ring
                          k))
                           (ring_matrix_mul (infinite_adele_ring k) x
                              (arch_inf_gl_incl_at k w m))) =
                      chi1 w m *
                      cbd_arch_convolution k a b (group_inv
                        (general_linear_group(infinite_adele_ring k)) x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP STFC_HAAR_ARCH) THEN
  MP_TAC(ISPECL [`k:A ring`; `chi1:(A->real)->complex^2^2->complex`;
                 `a:((A->complex)->complex)^2^2->complex`]
                   STFC_BI_FINITE_CHAR_IMP) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "al" o CONJUNCT2 o CONJUNCT2) THEN
  MP_TAC(ISPECL [`k:A ring`; `chi2:(A->real)->complex^2^2->complex`;
                 `b:((A->complex)->complex)^2^2->complex`]
                   STFC_BI_FINITE_CHAR_IMP) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "br" o CONJUNCT1 o CONJUNCT2) THEN
  SUBGOAL_THEN
   `!z:((A->complex)->complex)^2^2. z IN group_carrier
     (general_linear_group(infinite_adele_ring k))
        ==> measure_integrable (arch_haar_gl2 (k:A ring))
             (\y. (a:((A->complex)->complex)^2^2->complex) y *
                  b (group_mul (general_linear_group(infinite_adele_ring k))
                    (group_inv (general_linear_group(infinite_adele_ring k)) y)
                      z))`
  (LABEL_TAC "int") THENL
   [X_GEN_TAC `z:((A->complex)->complex)^2^2` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `a:((A->complex)->complex)^2^2->complex`;
      `b:((A->complex)->complex)^2^2->complex`;
                   `z:((A->complex)->complex)^2^2`]
                     STFC_ARCH_CONV_INTEGRAND_FACTS) THEN
    ASM_SIMP_TAC[GSYM STFC_GL_MUL];
    ALL_TAC] THEN
  REWRITE_TAC[cbd_arch_convolution; GSYM STFC_GL_MUL] THEN
  CONJ_TAC THEN
  MAP_EVERY X_GEN_TAC [`w:A->real`; `m:complex^2^2`;
    `x:((A->complex)->complex)^2^2`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `arch_inf_gl_incl_at (k:A ring) w m IN group_carrier
    (general_linear_group(infinite_adele_ring k))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[ARCH_INF_GL_INCL_AT_IN_GL]; ALL_TAC;
    ASM_SIMP_TAC[ARCH_INF_GL_INCL_AT_IN_GL]; ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THENL
   [MP_TAC(ISPECL
     [`arch_haar_gl2 (k:A ring)`;
      `\y:((A->complex)->complex)^2^2. (a:((A->complex)->complex)^2^2->complex)
        y *
                b (group_mul (general_linear_group(infinite_adele_ring k))
                  (group_inv (general_linear_group(infinite_adele_ring k)) y)
                    x)`;
      `(chi2:(A->real)->complex^2^2->complex) w
         (ring_mat2 ((m:complex^2^2)$2$2) (--(m$1$2)) (--(m$2$1)) (m$1$1))`]
     MEASURE_INTEGRAL_COMPLEX_LMUL) THEN
    ANTS_TAC THENL
     [USE_THEN "int" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
    MATCH_MP_TAC(SMT[MEASURE_INTEGRAL_EQ_ON]
     `!(mm:(((A->complex)->complex)^2^2)measure_space)
       (f:((A->complex)->complex)^2^2->complex) f'.
        (!x. x IN measure_carrier mm ==> f x = f' x)
        ==> measure_integral mm f = measure_integral mm f'`) THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:((A->complex)->complex)^2^2` THEN
      DISCH_TAC THEN
    ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV] THEN
    USE_THEN "br" (MP_TAC o SPECL
     [`w:A->real`; `m:complex^2^2`;
      `group_mul (general_linear_group(infinite_adele_ring k)) (group_inv
        (general_linear_group(infinite_adele_ring k)) y)
          (x:((A->complex)->complex)^2^2)`]) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
    REWRITE_TAC[GSYM STFC_GL_MUL] THEN DISCH_THEN SUBST1_TAC THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_INV_MUL] THEN
  MP_TAC(ISPECL
   [`general_linear_group(infinite_adele_ring
     k):(((A->complex)->complex)^2^2)group`; `general_linear_topology
       (infinite_adele_ring k) (infinite_adele_topology
         k):(((A->complex)->complex)^2^2)topology`;
    `arch_haar_gl2 (k:A ring)`;
    `\y:((A->complex)->complex)^2^2. (a:((A->complex)->complex)^2^2->complex) y
      *
              b (group_mul (general_linear_group(infinite_adele_ring k))
                (group_inv (general_linear_group(infinite_adele_ring k)) y)
                   (group_mul (general_linear_group(infinite_adele_ring k))
                      (group_inv (general_linear_group(infinite_adele_ring k))
                        (arch_inf_gl_incl_at k w m))
                      (group_inv (general_linear_group(infinite_adele_ring k))
                        x)))`;
    `group_inv (general_linear_group(infinite_adele_ring k))
      (arch_inf_gl_incl_at (k:A ring) w m)`]
   STF_HAAR_INTEGRAL_LEFT_TRANSLATE) THEN
  ASM_SIMP_TAC[GROUP_INV] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL
   [`arch_haar_gl2 (k:A ring)`;
    `\y:((A->complex)->complex)^2^2. (a:((A->complex)->complex)^2^2->complex) y
      *
              b (group_mul (general_linear_group(infinite_adele_ring k))
                (group_inv (general_linear_group(infinite_adele_ring k)) y)
                   (group_inv (general_linear_group(infinite_adele_ring k))
                     x))`;
    `(chi1:(A->real)->complex^2^2->complex) w m`]
   MEASURE_INTEGRAL_COMPLEX_LMUL) THEN
  ANTS_TAC THENL
   [USE_THEN "int" MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
  MATCH_MP_TAC(SMT[MEASURE_INTEGRAL_EQ_ON]
   `!(mm:(((A->complex)->complex)^2^2)measure_space)
     (f:((A->complex)->complex)^2^2->complex) f'.
      (!x. x IN measure_carrier mm ==> f x = f' x)
      ==> measure_integral mm f = measure_integral mm f'`) THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:((A->complex)->complex)^2^2` THEN
    DISCH_TAC THEN
  SUBGOAL_THEN
   `(a:((A->complex)->complex)^2^2->complex)
      (group_mul (general_linear_group(infinite_adele_ring k)) (group_inv
        (general_linear_group(infinite_adele_ring k)) (arch_inf_gl_incl_at k w
          m)) y) =
    chi1 w m * a y`
  SUBST1_TAC THENL
   [USE_THEN "al" (MP_TAC o SPECL
     [`w:A->real`; `m:complex^2^2`; `group_inv
       (general_linear_group(infinite_adele_ring k))
         (y:((A->complex)->complex)^2^2)`]) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
    REWRITE_TAC[GSYM STFC_GL_MUL] THEN
    ASM_SIMP_TAC[GROUP_INV; GROUP_INV_INV; GROUP_INV_MUL];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_INV; GROUP_RULE
   `group_mul G (group_inv G (group_mul G (group_inv G i) y))
                (group_mul G (group_inv G i) z) =
    group_mul (G:A group) (group_inv G y) z`] THEN
  CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* The matrix -1 at a place: it lies in the isometry group, its image in     *)
(* GL2 of the infinite adeles is central (a scalar matrix), and the weight   *)
(* characters 0 and -1 take the values 1 and -1 at it at a real place.       *)
(* ------------------------------------------------------------------------- *)

let STFC_MINUS_ONE_ISOMETRY = prove
 (`!(k:A ring) w. (ring_mat2 (--Cx(&1)) (Cx(&0)) (Cx(&0))
   (--Cx(&1)):complex^2^2) IN arch_row_isometry0 k w`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ARCH_ROW_ISOMETRY0_MEM] THEN
  MAP_EVERY EXISTS_TAC [`--Cx(&1)`; `Cx(&0)`] THEN
  REWRITE_TAC[CNJ_NEG; CNJ_CX; COMPLEX_NEG_0; NORM_NEG; COMPLEX_NORM_CX] THEN
  SIMP_TAC[REAL_NEG; REAL_CX] THEN CONV_TAC REAL_RAT_REDUCE_CONV);;

let STFC_MINUS_ONE_CENTRAL = prove
 (`!(k:A ring) w (x:((A->complex)->complex)^2^2).
     w IN infinite_places k /\ x IN group_carrier
       (general_linear_group(infinite_adele_ring k))
     ==> ring_matrix_mul (infinite_adele_ring k) (arch_inf_gl_incl_at k w
       (ring_mat2 (--Cx(&1)) (Cx(&0)) (Cx(&0)) (--Cx(&1)):complex^2^2)) x =
         ring_matrix_mul (infinite_adele_ring k) x (arch_inf_gl_incl_at k w
           (ring_mat2 (--Cx(&1)) (Cx(&0)) (Cx(&0)) (--Cx(&1)):complex^2^2))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->real`; `(ring_mat2 (--Cx(&1)) (Cx(&0))
    (Cx(&0)) (--Cx(&1)):complex^2^2)`]
    ARCH_INF_GL_INCL_AT_IN_GL) THEN
  ASM_REWRITE_TAC[STFC_MINUS_ONE_ISOMETRY] THEN
  REWRITE_TAC[IN_GENERAL_LINEAR_GROUP] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `arch_inf_gl_incl_at (k:A ring) w (ring_mat2 (--Cx(&1)) (Cx(&0)) (Cx(&0))
     (--Cx(&1)):complex^2^2) =
    ring_matrix_scalar (infinite_adele_ring k) ((arch_inf_gl_incl_at k w
      (ring_mat2 (--Cx(&1)) (Cx(&0)) (Cx(&0)) (--Cx(&1)):complex^2^2))$1$1)`
  SUBST1_TAC THENL
   [REWRITE_TAC[arch_inf_gl_incl_at; arch_gl_incl_at; ring_matrix_scalar] THEN
    SIMP_TAC[CART_EQ; LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
    REWRITE_TAC[FORALL_2; RING_MAT2_COMPONENT; ARITH; CNJ_NEG; CNJ_CX;
                COND_ID; INFINITE_ADELE_RING];
    ALL_TAC] THEN
  MATCH_MP_TAC RING_MATRIX_SCALAR_CENTRAL THEN CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_matrix]) THEN
    DISCH_THEN(MP_TAC o SPECL [`1`; `1`]) THEN
    REWRITE_TAC[DIMINDEX_2; ARITH];
    UNDISCH_TAC `(x:((A->complex)->complex)^2^2) IN group_carrier
      (general_linear_group(infinite_adele_ring k))` THEN
        SIMP_TAC[IN_GENERAL_LINEAR_GROUP]]);;

let STFC_WEIGHT_AT_MINUS_ONE = prove
 (`!(k:A ring) w.
     w IN real_infinite_places k
     ==> cbd_weight_type k (&0) w (ring_mat2 (--Cx(&1)) (Cx(&0)) (Cx(&0))
       (--Cx(&1)):complex^2^2) = Cx(&1) /\
         cbd_weight_type k (-- &1) w (ring_mat2 (--Cx(&1)) (Cx(&0)) (Cx(&0))
           (--Cx(&1)):complex^2^2) = --Cx(&1)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[cbd_weight_type; arch_weight_char_real; LET_DEF;
                  LET_END_DEF; RING_MAT2_COMPONENT; RE_NEG; RE_CX] THEN
  CONV_TAC INT_REDUCE_CONV THEN
  REWRITE_TAC[NUM_OF_INT_OF_NUM; complex_pow; COMPLEX_POW_1] THEN
  SUBGOAL_THEN `complex(-- &1,&0) = --Cx(&1)` SUBST1_TAC THENL
   [REWRITE_TAC[COMPLEX_EQ; RE; IM; RE_NEG; IM_NEG; RE_CX; IM_CX] THEN
    REAL_ARITH_TAC;
    REWRITE_TAC[COMPLEX_INV_NEG; COMPLEX_INV_1]]);;

(* ------------------------------------------------------------------------- *)
(* The convolution of two archimedean test factors of the two different      *)
(* weights vanishes when there is a real place: it is multiplied by the      *)
(* values 1 and -1 of the two characters at the central element -1.          *)
(* ------------------------------------------------------------------------- *)

let STFC_ARCH_CONV_TYPES_VANISH = prove
 (`!(k:A ring) n1 n2 (a:((A->complex)->complex)^2^2->complex)
   (b:((A->complex)->complex)^2^2->complex) w0 (x:((A->complex)->complex)^2^2).
     number_field k /\ is_arch_test_factor k a /\ is_arch_test_factor k b /\
     is_arch_factor_bi_finite k (arch_type_of_char (cbd_weight_type k n1)) a /\
     is_arch_factor_bi_finite k (arch_type_of_char (cbd_weight_type k n2)) b /\
     (n1 = &0 /\ n2 = -- &1 \/ n1 = -- &1 /\ n2 = &0) /\
     w0 IN real_infinite_places k /\ x IN group_carrier
       (general_linear_group(infinite_adele_ring k))
     ==> cbd_arch_convolution k a b x = Cx(&0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "nn")
       STRIP_ASSUME_TAC)))))) THEN
  SUBGOAL_THEN `(w0:A->real) IN infinite_places k` ASSUME_TAC THENL
   [UNDISCH_TAC `(w0:A->real) IN real_infinite_places k` THEN
    REWRITE_TAC[real_infinite_places; infinite_places; real_embeddings] THEN
    SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `w0:A->real`] STFC_WEIGHT_AT_MINUS_ONE) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN `arch_inf_gl_incl_at (k:A ring) w0 (ring_mat2 (--Cx(&1))
    (Cx(&0)) (Cx(&0)) (--Cx(&1)):complex^2^2) IN group_carrier
      (general_linear_group(infinite_adele_ring k))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC ARCH_INF_GL_INCL_AT_IN_GL THEN
    ASM_REWRITE_TAC[STFC_MINUS_ONE_ISOMETRY];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_inv (general_linear_group(infinite_adele_ring k))
     (arch_inf_gl_incl_at (k:A ring) w0 (ring_mat2 (--Cx(&1)) (Cx(&0)) (Cx(&0))
       (--Cx(&1)):complex^2^2)) =
    arch_inf_gl_incl_at k w0 (ring_mat2 (--Cx(&1)) (Cx(&0)) (Cx(&0))
      (--Cx(&1)):complex^2^2)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `w0:A->real`; `(ring_mat2 (--Cx(&1)) (Cx(&0))
     (Cx(&0)) (--Cx(&1)):complex^2^2)`]
      ARCH_INF_GL_INCL_AT_GROUP_INV) THEN
    ASM_REWRITE_TAC[STFC_MINUS_ONE_ISOMETRY; RING_MAT2_COMPONENT;
                    COMPLEX_NEG_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `cbd_weight_type (k:A ring) n1`;
    `cbd_weight_type (k:A ring) n2`; `a:((A->complex)->complex)^2^2->complex`;
      `b:((A->complex)->complex)^2^2->complex`]
   STFC_ARCH_CONV_EQUIVARIANT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (MP_TAC o SPECL [`w0:A->real`; `(ring_mat2 (--Cx(&1)) (Cx(&0)) (Cx(&0))
     (--Cx(&1)):complex^2^2)`; `x:((A->complex)->complex)^2^2`])
   (MP_TAC o SPECL [`w0:A->real`; `(ring_mat2 (--Cx(&1)) (Cx(&0)) (Cx(&0))
     (--Cx(&1)):complex^2^2)`; `group_inv
       (general_linear_group(infinite_adele_ring k))
         (x:((A->complex)->complex)^2^2)`])) THEN
  ASM_SIMP_TAC[STFC_MINUS_ONE_ISOMETRY; GROUP_INV; GROUP_INV_INV;
               RING_MAT2_COMPONENT; COMPLEX_NEG_0] THEN
  MP_TAC(ISPECL [`k:A ring`; `w0:A->real`; `x:((A->complex)->complex)^2^2`]
    STFC_MINUS_ONE_CENTRAL) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[GSYM STFC_GL_MUL] THEN
  ASM_SIMP_TAC[GROUP_INV_MUL; GROUP_INV; GROUP_INV_INV] THEN
  DISCH_THEN SUBST1_TAC THEN
  REMOVE_THEN "nn" (DISJ_CASES_THEN (CONJUNCTS_THEN SUBST_ALL_TAC)) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* c times the convolution of two archimedean test factors of types in       *)
(* cbd_ktypes k is an archimedean test factor of a type in cbd_ktypes k (the *)
(* type of the first factor; when the types differ it is 0 or the two types  *)
(* are the same character).                                                  *)
(* ------------------------------------------------------------------------- *)

let STFC_ARCH_TYPE_CONVOLUTION = prove
 (`!(k:A ring) c chi1 chi2 (a:((A->complex)->complex)^2^2->complex)
   (b:((A->complex)->complex)^2^2->complex).
     number_field k /\ chi1 IN cbd_ktypes k /\ chi2 IN cbd_ktypes k /\
     is_arch_test_factor k a /\
     is_arch_factor_bi_finite k (arch_type_of_char chi1) a /\
     is_arch_test_factor k b /\
     is_arch_factor_bi_finite k (arch_type_of_char chi2) b
     ==> ?chi. chi IN cbd_ktypes k /\
               is_arch_test_factor k
                 (\x. Cx c * cbd_arch_convolution k a b x) /\
               is_arch_factor_bi_finite k (arch_type_of_char chi)
                 (\x. Cx c * cbd_arch_convolution k a b x)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "c1")
   (CONJUNCTS_THEN2 (LABEL_TAC "c2") STRIP_ASSUME_TAC))) THEN
  EXISTS_TAC `chi1:(A->real)->complex^2^2->complex` THEN
  CONJ_TAC THENL [USE_THEN "c1" ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC STFC_ARCH_CONVOLUTION_CMUL_TEST_FACTOR THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `chi1:(A->real)->complex^2^2->complex`;
    `chi2:(A->real)->complex^2^2->complex`;
      `a:((A->complex)->complex)^2^2->complex`;
    `b:((A->complex)->complex)^2^2->complex`] STFC_ARCH_CONV_EQUIVARIANT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "tr") (LABEL_TAC "tl")) THEN
  SUBGOAL_THEN
   `!w m (x:((A->complex)->complex)^2^2).
        w IN infinite_places k /\ m IN arch_row_isometry0 k w /\ x IN
          group_carrier (general_linear_group(infinite_adele_ring k))
        ==> (chi2:(A->real)->complex^2^2->complex) w m *
            cbd_arch_convolution k a b x =
            chi1 w m * cbd_arch_convolution k a b x`
  (LABEL_TAC "key") THENL
   [USE_THEN "c1" (X_CHOOSE_THEN `n1:int`
      (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC) o
      REWRITE_RULE[cbd_ktypes; IN_IMAGE; IN_INSERT; NOT_IN_EMPTY]) THEN
    USE_THEN "c2" (X_CHOOSE_THEN `n2:int`
      (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC) o
      REWRITE_RULE[cbd_ktypes; IN_IMAGE; IN_INSERT; NOT_IN_EMPTY]) THEN
    ASM_CASES_TAC `n1:int = n2` THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_CASES_TAC `real_infinite_places (k:A ring) = {}` THENL
     [ASM_REWRITE_TAC[cbd_weight_type; NOT_IN_EMPTY]; ALL_TAC] THEN
    FIRST_X_ASSUM(X_CHOOSE_TAC `w0:A->real` o
      GEN_REWRITE_RULE I [GSYM MEMBER_NOT_EMPTY]) THEN
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `cbd_arch_convolution (k:A ring) a b
      (x:((A->complex)->complex)^2^2) = Cx(&0)`
     (fun th -> REWRITE_TAC[th; COMPLEX_MUL_RZERO]) THEN
    MATCH_MP_TAC STFC_ARCH_CONV_TYPES_VANISH THEN
    MAP_EVERY EXISTS_TAC [`n1:int`; `n2:int`; `w0:A->real`] THEN
    ASM_REWRITE_TAC[] THEN
    MAP_EVERY UNDISCH_TAC
     [`~(n1:int = n2)`; `n2:int = &0 \/ n2 = -- &1`;
      `n1:int = &0 \/ n1 = -- &1`] THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC STFC_BI_FINITE_CHAR THEN BETA_TAC THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `y:((A->complex)->complex)^2^2` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[cbd_arch_convolution; COMPLEX_MUL_RZERO];
    MAP_EVERY X_GEN_TAC [`w:A->real`; `m:complex^2^2`;
      `x:((A->complex)->complex)^2^2`] THEN
    STRIP_TAC THEN
    USE_THEN "tr" (MP_TAC o SPECL [`w:A->real`; `m:complex^2^2`;
      `x:((A->complex)->complex)^2^2`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "key" (MP_TAC o SPECL
     [`w:A->real`;
      `ring_mat2 ((m:complex^2^2)$2$2) (--(m$1$2)) (--(m$2$1)) (m$1$1)`;
      `x:((A->complex)->complex)^2^2`]) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[ARCH_ROW_ISOMETRY0_ADJUGATE]; CONV_TAC COMPLEX_RING];
    MAP_EVERY X_GEN_TAC [`w:A->real`; `m:complex^2^2`;
      `x:((A->complex)->complex)^2^2`] THEN
    STRIP_TAC THEN
    USE_THEN "tl" (MP_TAC o SPECL [`w:A->real`; `m:complex^2^2`;
      `x:((A->complex)->complex)^2^2`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    CONV_TAC COMPLEX_RING]);;

(* ------------------------------------------------------------------------- *)
(* The archimedean convolution is bilinear over finite sums of test factors, *)
(* and the archimedean algebra of cbd_ktypes k is closed under c times the   *)
(* convolution.                                                              *)
(* ------------------------------------------------------------------------- *)

let STFC_ARCH_CONVOLUTION_VSUM = prove
 (`!(k:A ring) (m1:num) (m2:num) (aj:num->((A->complex)->complex)^2^2->complex)
    (bj:num->((A->complex)->complex)^2^2->complex) x.
     number_field k /\
     (!i. i < m1 ==> is_arch_test_factor k (aj i)) /\
     (!j. j < m2 ==> is_arch_test_factor k (bj j))
     ==> cbd_arch_convolution k (\y. vsum {i | i < m1} (\i. aj i y))
                                (\y. vsum {j | j < m2} (\j. bj j y)) x =
         vsum {i | i < m1}
          (\i. vsum {j | j < m2}
                (\j. cbd_arch_convolution k (aj i) (bj j) x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP STFC_HAAR_ARCH) THEN
  REWRITE_TAC[cbd_arch_convolution] THEN
  ASM_CASES_TAC `(x:((A->complex)->complex)^2^2) IN group_carrier
    (general_linear_group(infinite_adele_ring k))` THEN ASM_REWRITE_TAC[] THENL
   [ALL_TAC; REWRITE_TAC[GSYM COMPLEX_VEC_0; VSUM_0]] THEN
  MP_TAC(ISPECL
   [`general_linear_group(infinite_adele_ring
     k):(((A->complex)->complex)^2^2)group`; `general_linear_topology
       (infinite_adele_ring k) (infinite_adele_topology
         k):(((A->complex)->complex)^2^2)topology`;
    `arch_haar_gl2 (k:A ring)`; `m1:num`; `m2:num`;
    `aj:num->((A->complex)->complex)^2^2->complex`;
      `bj:num->((A->complex)->complex)^2^2->complex`;
        `x:((A->complex)->complex)^2^2`]
   CONVOLUTION_INTEGRAL_VSUM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN X_GEN_TAC `i:num` THEN
    DISCH_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`;
       `(aj:num->((A->complex)->complex)^2^2->complex) i`]
        IS_ARCH_TEST_FACTOR_CONTINUOUS_COMPACT_SUPPORT) THEN
      ASM_SIMP_TAC[];
      MP_TAC(ISPECL [`k:A ring`;
        `(bj:num->((A->complex)->complex)^2^2->complex) i`]
        IS_ARCH_TEST_FACTOR_CONTINUOUS_COMPACT_SUPPORT) THEN
      ASM_SIMP_TAC[]];
    REWRITE_TAC[STFC_GL_MUL]]);;

let STFC_ARCH_ALGEBRA_CONVOLUTION = prove
 (`!(k:A ring) c fa1 fa2.
     number_field k /\
     fa1 IN cbd_arch_algebra k (cbd_ktypes k) /\
     fa2 IN cbd_arch_algebra k (cbd_ktypes k)
     ==> (\x. Cx c * cbd_arch_convolution k fa1 fa2 x) IN
         cbd_arch_algebra k (cbd_ktypes k)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cbd_arch_algebra; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
   (X_CHOOSE_THEN `m1:num` (X_CHOOSE_THEN
     `aj:num->((A->complex)->complex)^2^2->complex`
     (CONJUNCTS_THEN2 (LABEL_TAC "a") SUBST1_TAC)))
   (X_CHOOSE_THEN `m2:num` (X_CHOOSE_THEN
     `bj:num->((A->complex)->complex)^2^2->complex`
     (CONJUNCTS_THEN2 (LABEL_TAC "b") SUBST1_TAC))))) THEN
  MP_TAC(ISPECL
   [`\f:((A->complex)->complex)^2^2->complex.
       ?chi. chi IN cbd_ktypes (k:A ring) /\ is_arch_test_factor k f /\
             is_arch_factor_bi_finite k (arch_type_of_char chi) f`;
    `m1:num`;
    `\(i:num) (x:((A->complex)->complex)^2^2). vsum {j | j < m2}
        (\j. Cx c * cbd_arch_convolution (k:A ring)
                      ((aj:num->((A->complex)->complex)^2^2->complex) i)
                      ((bj:num->((A->complex)->complex)^2^2->complex) j) x)`]
   VSUM_NUMSEG_LT_FAMILY_CLOSED) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MAP_EVERY EXISTS_TAC
     [`m2:num`;
      `\(j:num) (x:((A->complex)->complex)^2^2).
          Cx c * cbd_arch_convolution (k:A ring)
                   ((aj:num->((A->complex)->complex)^2^2->complex) i)
                   ((bj:num->((A->complex)->complex)^2^2->complex) j) x`] THEN
    REWRITE_TAC[] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    USE_THEN "a" (MP_TAC o SPEC `i:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `chi1:(A->real)->complex^2^2->complex`
      STRIP_ASSUME_TAC) THEN
    USE_THEN "b" (MP_TAC o SPEC `j:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `chi2:(A->real)->complex^2^2->complex`
      STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC STFC_ARCH_TYPE_CONVOLUTION THEN
    MAP_EVERY EXISTS_TAC
     [`chi1:(A->real)->complex^2^2->complex`;
      `chi2:(A->real)->complex^2^2->complex`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `m:num` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC
    `fj:num->((A->complex)->complex)^2^2->complex` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "e")) THEN
  ASM_REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:((A->complex)->complex)^2^2`
    THEN
  USE_THEN "e" (SUBST1_TAC o SYM o SPEC `x:((A->complex)->complex)^2^2`) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `m1:num`; `m2:num`;
     `aj:num->((A->complex)->complex)^2^2->complex`;
    `bj:num->((A->complex)->complex)^2^2->complex`;
      `x:((A->complex)->complex)^2^2`] STFC_ARCH_CONVOLUTION_VSUM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN X_GEN_TAC `i:num` THEN
    DISCH_TAC THENL
     [USE_THEN "a" (MP_TAC o SPEC `i:num`);
      USE_THEN "b" (MP_TAC o SPEC `i:num`)] THEN
    (ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
    STRIP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; FINITE_NUMSEG_LT]);;

(* ------------------------------------------------------------------------- *)
(* The convolution of two functions that are bi-invariant under a subgroup   *)
(* is bi-invariant; the convolution of two pure test functions is a pure     *)
(* test function (STF_CONV_PURE, STFC_ARCH_ALGEBRA_CONVOLUTION, and          *)
(* STF_UNIT_FACT_CONTINUOUS_COMPACT for continuity and compact support).     *)
(* ------------------------------------------------------------------------- *)

let STFC_CONVOLUTION_BI_INVARIANT = prove
 (`!(k:A ring) lev (f1:(((A->complex)->complex)#
   ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex) f2.
     number_field k /\ lev subgroup_of (general_linear_group(adele_ring k)) /\
     is_bi_invariant_under k lev f1 /\ is_bi_invariant_under k lev f2
     ==> is_bi_invariant_under k lev (cbd_convolution k f1 f2)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2
     (LABEL_TAC "b1" o GEN_REWRITE_RULE I [is_bi_invariant_under])
     (LABEL_TAC "b2" o GEN_REWRITE_RULE I [is_bi_invariant_under])))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP STF_HAAR_ADELE_GL2) THEN
  REWRITE_TAC[is_bi_invariant_under] THEN
  MAP_EVERY X_GEN_TAC [`u:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`;
      `x:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`] THEN STRIP_TAC
          THEN
  SUBGOAL_THEN `(u:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN group_carrier
      (general_linear_group(adele_ring k))` ASSUME_TAC THENL
   [UNDISCH_TAC `(lev:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool) subgroup_of
       (general_linear_group(adele_ring k))` THEN
    REWRITE_TAC[subgroup_of; SUBSET] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[cbd_convolution] THEN ASM_SIMP_TAC[GROUP_MUL] THEN
  REWRITE_TAC[GSYM STFC_GL_MUL] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`general_linear_group(adele_ring k):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group`;
         `general_linear_topology (adele_ring k) (adele_topology
           k):((((A->complex)->complex)#
             ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology`;
      `(@m. haar_measure (general_linear_group(adele_ring k))
        (general_linear_topology (adele_ring k) (adele_topology k))
          m):((((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->
              bool))^2^2)measure_space`;
      `\y:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2.
          (f1:(((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex) y *
               f2 (group_mul (general_linear_group(adele_ring k)) (group_inv
                 (general_linear_group(adele_ring k)) y)
                     (group_mul (general_linear_group(adele_ring k)) u x))`;
      `u:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`]
          STF_HAAR_INTEGRAL_LEFT_TRANSLATE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC MEASURE_INTEGRAL_EQ_ON_CARRIER THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `y:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` THEN DISCH_TAC
        THEN BINOP_TAC THENL
     [USE_THEN "b1" (MP_TAC o SPECL [`u:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`;
         `y:(((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`]) THEN
             ASM_SIMP_TAC[];
      AP_TERM_TAC THEN
      ASM_SIMP_TAC[GROUP_RULE
       `group_mul G (group_inv G (group_mul G u y)) (group_mul G u x) =
        group_mul (G:A group) (group_inv G y) x`]];
    MATCH_MP_TAC MEASURE_INTEGRAL_EQ_ON_CARRIER THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `y:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` THEN DISCH_TAC
        THEN AP_TERM_TAC THEN
    ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV] THEN
    USE_THEN "b2" (MP_TAC o SPECL
     [`u:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`; `group_mul
         (general_linear_group(adele_ring k)) (group_inv
           (general_linear_group(adele_ring k)) y) (x:(((A->complex)->complex)#
             ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)`]) THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]]);;

let STFC_CONVOLUTION_PURE_TEST_FN = prove
 (`!(k:A ring) s lev s1 f1 f2.
     number_field k /\ cbd_level k s lev /\
     cbd_pure_test_fn k (cbd_ktypes k) lev s1 f1 /\
     cbd_pure_test_fn k (cbd_ktypes k) lev s1 f2
     ==> cbd_pure_test_fn k (cbd_ktypes k) lev s1 (cbd_convolution k f1 f2)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cbd_pure_test_fn] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "lev")
   (CONJUNCTS_THEN2
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "pr")
       (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
         (CONJUNCTS_THEN2 (LABEL_TAC "b1")
           (X_CHOOSE_THEN `fa1:((A->complex)->complex)^2^2->complex`
             (X_CHOOSE_THEN `ff1:((A->bool)->(num->A->bool)#
               (num->A->bool)->bool)^2^2->complex`
               (X_CHOOSE_THEN
                 `fs1:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->
                   complex`
                 (CONJUNCTS_THEN2 (LABEL_TAC "u1") (LABEL_TAC "a1"))))))))))
     (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
       (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
         (CONJUNCTS_THEN2 (LABEL_TAC "b2")
           (X_CHOOSE_THEN `fa2:((A->complex)->complex)^2^2->complex`
             (X_CHOOSE_THEN `ff2:((A->bool)->(num->A->bool)#
               (num->A->bool)->bool)^2^2->complex`
               (X_CHOOSE_THEN
                 `fs2:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->
                   complex`
                 (CONJUNCTS_THEN2 (LABEL_TAC "u2")
                   (LABEL_TAC "a2"))))))))))))) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP STF_CONV_PURE) THEN
  DISCH_THEN(X_CHOOSE_THEN `c:real` (CONJUNCTS_THEN2 ASSUME_TAC
   (MP_TAC o SPECL
     [`s1:(A->bool)->bool`; `f1:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`;
         `fa1:((A->complex)->complex)^2^2->complex`;
      `ff1:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2->complex`;
        `fs1:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->complex`;
      `f2:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`;
          `fa2:((A->complex)->complex)^2^2->complex`;
            `ff2:((A->bool)->(num->A->bool)#
              (num->A->bool)->bool)^2^2->complex`;
      `fs2:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->complex`])))
        THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `ffc:((A->bool)->(num->A->bool)#
    (num->A->bool)->bool)^2^2->complex` (LABEL_TAC "uc")) THEN
  USE_THEN "uc" (fun th ->
    MP_TAC(MATCH_MP STF_UNIT_FACT_CONTINUOUS_COMPACT
     (CONJ (ASSUME `number_field (k:A ring)`) th))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `cpt:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`
       STRIP_ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [EXISTS_TAC `cpt:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool` THEN
       ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `x:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` THEN DISCH_TAC
        THEN
    ASM_CASES_TAC `(x:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN group_carrier
        (general_linear_group(adele_ring k))` THENL
     [ASM_SIMP_TAC[]; ASM_REWRITE_TAC[cbd_convolution]];
    MATCH_MP_TAC STFC_CONVOLUTION_BI_INVARIANT THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "lev" (ACCEPT_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [cbd_level]);
    MAP_EVERY EXISTS_TAC
     [`\x:((A->complex)->complex)^2^2. Cx c * cbd_arch_convolution (k:A ring)
       fa1 fa2 x`;
      `ffc:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2->complex`;
      `\p:A->bool. cbd_local_convolution (k:A ring) p
          ((fs1:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->complex)
            p) (fs2 p)`] THEN
    CONJ_TAC THENL
     [USE_THEN "uc" ACCEPT_TAC;
      MATCH_MP_TAC STFC_ARCH_ALGEBRA_CONVOLUTION THEN ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The convolution is bilinear over finite sums of continuous functions with *)
(* compact support.                                                          *)
(* ------------------------------------------------------------------------- *)

let STFC_CONVOLUTION_VSUM = prove
 (`!(k:A ring) (m1:num) (m2:num) (aj:num->(((A->complex)->complex)#
   ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex)
    (bj:num->(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex) x.
     number_field k /\
     (!i. i < m1
          ==> continuous_map (general_linear_topology (adele_ring k)
            (adele_topology k),euclidean) (aj i) /\
              ?c. compact_in (general_linear_topology (adele_ring k)
                (adele_topology k)) c /\
                  !y. ~(y IN c) ==> aj i y = Cx(&0)) /\
     (!j. j < m2 ==> continuous_map (general_linear_topology (adele_ring k)
       (adele_topology k),euclidean) (bj j))
     ==> cbd_convolution k (\y. vsum {i | i < m1} (\i. aj i y))
                           (\y. vsum {j | j < m2} (\j. bj j y)) x =
         vsum {i | i < m1}
          (\i. vsum {j | j < m2} (\j. cbd_convolution k (aj i) (bj j) x))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "ha") ASSUME_TAC)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP STF_HAAR_ADELE_GL2) THEN
  REWRITE_TAC[cbd_convolution] THEN
  ASM_CASES_TAC `(x:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN group_carrier
      (general_linear_group(adele_ring k))` THEN ASM_REWRITE_TAC[] THENL
   [ALL_TAC; REWRITE_TAC[GSYM COMPLEX_VEC_0; VSUM_0]] THEN
  MP_TAC(ISPECL
   [`general_linear_group(adele_ring k):((((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group`;
       `general_linear_topology (adele_ring k) (adele_topology
         k):((((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology`;
    `(@m. haar_measure (general_linear_group(adele_ring k))
      (general_linear_topology (adele_ring k) (adele_topology k))
        m):((((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)measure_space`;
            `m1:num`; `m2:num`;
    `aj:num->(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`;
        `bj:num->(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`;
            `x:(((A->complex)->complex)#
              ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`]
   CONVOLUTION_INTEGRAL_VSUM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    USE_THEN "ha" (MP_TAC o SPEC `i:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; MESON_TAC[]];
    REWRITE_TAC[STFC_GL_MUL]]);;

(* ------------------------------------------------------------------------- *)
(* STF_CONVOLUTION_TEST_FN: the test functions of a level are closed under   *)
(* convolution.                                                              *)
(* ------------------------------------------------------------------------- *)

let STF_CONVOLUTION_TEST_FN = prove
 (`!(k:A ring) s lev s1 f1 f2.
     number_field k /\ cbd_level k s lev /\
     cbd_test_fn k (cbd_ktypes k) lev s1 f1 /\
     cbd_test_fn k (cbd_ktypes k) lev s1 f2
     ==> cbd_test_fn k (cbd_ktypes k) lev s1 (cbd_convolution k f1 f2)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "lev")
   (CONJUNCTS_THEN2
     (X_CHOOSE_THEN `m1:num` (X_CHOOSE_THEN `aj:num->(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`
        (CONJUNCTS_THEN2 (LABEL_TAC "a") SUBST1_TAC)) o
      GEN_REWRITE_RULE I [cbd_test_fn])
     (X_CHOOSE_THEN `m2:num` (X_CHOOSE_THEN `bj:num->(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`
        (CONJUNCTS_THEN2 (LABEL_TAC "b") SUBST1_TAC)) o
      GEN_REWRITE_RULE I [cbd_test_fn])))) THEN
  REWRITE_TAC[cbd_test_fn; FUN_EQ_THM] THEN
  MP_TAC(ISPECL
   [`\f:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex.
       cbd_pure_test_fn (k:A ring) (cbd_ktypes k) lev s1 f`;
    `m1:num`;
    `\(i:num) (x:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2). vsum {j | j < m2}
        (\j. cbd_convolution (k:A ring) ((aj:num->(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex) i)
               ((bj:num->(((A->complex)->complex)#
                 ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->
                   complex) j) x)`]
   VSUM_NUMSEG_LT_FAMILY_CLOSED) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MAP_EVERY EXISTS_TAC
     [`m2:num`;
      `\(j:num) (x:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2). cbd_convolution
          (k:A ring)
          ((aj:num->(((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex) i)
              ((bj:num->(((A->complex)->complex)#
                ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex)
                  j) x`] THEN
    REWRITE_TAC[] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    REWRITE_TAC[ETA_AX] THEN MATCH_MP_TAC STFC_CONVOLUTION_PURE_TEST_FN THEN
    EXISTS_TAC `s:(A->bool)->bool` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `m:num` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `fj:num->(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "e")) THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` THEN
  USE_THEN "e" (SUBST1_TAC o SYM o SPEC `x:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`) THEN
  MATCH_MP_TAC STFC_CONVOLUTION_VSUM THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THENL
   [USE_THEN "a" (MP_TAC o SPEC `i:num`);
    USE_THEN "b" (MP_TAC o SPEC `i:num`)] THEN
  (ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
  REWRITE_TAC[cbd_pure_test_fn] THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* STF_CONVOLUTION: from STF_CONVOLUTION_TEST_FN above and                   *)
(* STF_CONVOLUTION_CONV_OP, STF_TEST_FN_CONTINUOUS_COMPACT of                *)
(* FLT/cbd_stf_testfn.ml.                                                    *)
(* ------------------------------------------------------------------------- *)

let STF_CONVOLUTION = prove
 (`!(k:A ring) xc lev s f1 f2.
     number_field k /\ hecke_character k xc /\ cbd_level k s lev /\
     cbd_test_fn k (cbd_ktypes k) lev s f1 /\
     cbd_test_fn k (cbd_ktypes k) lev s f2
     ==> cbd_test_fn k (cbd_ktypes k) lev s (cbd_convolution k f1 f2) /\
         !v. is_ls_xi_function k {x | ring_unit (adele_ring k) x} xc v /\
             continuous_map
               (general_linear_topology (adele_ring k) (adele_topology k),
                euclidean) v
             ==> conv_op k (cbd_convolution k f1 f2) v =
                 conv_op k f1 (conv_op k f2 v)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC STF_CONVOLUTION_TEST_FN THEN
    EXISTS_TAC `s:(A->bool)->bool` THEN ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC STF_CONVOLUTION_CONV_OP THEN
    MP_TAC(ISPECL
     [`k:A ring`; `cbd_ktypes (k:A ring)`; `lev:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`;
      `s:(A->bool)->bool`; `f1:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`]
     STF_TEST_FN_CONTINUOUS_COMPACT) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `cbd_ktypes (k:A ring)`; `lev:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`;
      `s:(A->bool)->bool`; `f2:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`]
     STF_TEST_FN_CONTINUOUS_COMPACT) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The flat. The adelic matrices with infinite part 1 and integral           *)
(* components at all primes form a compact subgroup of GL2 of the adeles     *)
(* (compact: ORBM_GL2_ADELE_COMPACT_BOX), so the idele norm of the           *)
(* determinant is 1 on it (IDELE_NORM_DET_EQ_1_COMPACT_SUBGROUP of           *)
(* FLT/adelic_height_compact.ml).                                            *)
(* ------------------------------------------------------------------------- *)

let STFC_INTEGRAL_BOX_COMPACT = prove
 (`!k:A ring. number_field k ==> compact_in (general_linear_topology
   (adele_ring k) (adele_topology k)) {x:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2 | x IN group_carrier
       (general_linear_group(adele_ring k)) /\ ring_matrix_map FST x IN
         {ring_matrix_1 (infinite_adele_ring k):((A->complex)->complex)^2^2} /\
           !p. p IN {p | prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0
             k})} ==> ring_matrix_map (\a. SND a p) x IN local_integral_set k
               p}`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `{ring_matrix_1 (infinite_adele_ring
     k):((A->complex)->complex)^2^2}`;
    `\p:A->bool. local_integral_set (k:A ring) p`]
   ORBM_GL2_ADELE_COMPACT_BOX) THEN
  REWRITE_TAC[SUBSET_REFL; EMPTY_GSPEC; FINITE_EMPTY] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[COMPACT_IN_SING; TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[GSYM(CONJUNCT1(CONJUNCT2 GENERAL_LINEAR_GROUP)); GROUP_ID];
    X_GEN_TAC `p:A->bool` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `p:A->bool`] STFC_LOCAL_FACTS) THEN
    ASM_SIMP_TAC[]]);;

let STFC_INTEGRAL_BOX_SUBGROUP = prove
 (`!k:A ring. number_field k ==> {x:(((A->complex)->complex)#
   ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2 | x IN group_carrier
     (general_linear_group(adele_ring k)) /\ ring_matrix_map FST x IN
       {ring_matrix_1 (infinite_adele_ring k):((A->complex)->complex)^2^2} /\
         !p. p IN {p | prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})}
           ==> ring_matrix_map (\a. SND a p) x IN local_integral_set k p}
             subgroup_of (general_linear_group(adele_ring k))`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(REWRITE_RULE[group_homomorphism; SUBSET; FORALL_IN_IMAGE]
   (ISPEC `k:A ring` GROUP_HOMOMORPHISM_GL2_ADELE_ARCH)) THEN
  DISCH_THEN(STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!p. prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})
        ==> group_homomorphism (general_linear_group(adele_ring
          k),general_linear_group (fraction_ring(adic_completion_ring
            (ring_of_integers k) p)))
              (ring_matrix_map (\a. SND a p):(((A->complex)->complex)#
                ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->((num->
                  A->bool)#(num->A->bool)->bool)^2^2) /\
            local_integral_set k p subgroup_of (general_linear_group
              (fraction_ring(adic_completion_ring (ring_of_integers k) p)))`
  (LABEL_TAC "loc") THENL
   [X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `p:A->bool`] ORBM_GL2_ADELE_LOCAL_FAMILY) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[subgroup_of; SUBSET; IN_ELIM_THM; IN_SING;
              GSYM(CONJUNCT1(CONJUNCT2 GENERAL_LINEAR_GROUP))] THEN
  REPEAT CONJ_TAC THENL
   [SIMP_TAC[];
    REWRITE_TAC[GROUP_ID];
    ASM_REWRITE_TAC[];
    X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN
    USE_THEN "loc" (MP_TAC o SPEC `p:A->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[group_homomorphism; subgroup_of] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `x:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` THEN STRIP_TAC
        THEN
    ASM_SIMP_TAC[GROUP_INV; GROUP_INV_ID] THEN
    X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN
    USE_THEN "loc" (MP_TAC o SPEC `p:A->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[group_homomorphism; subgroup_of] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`x:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`;
        `y:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`] THEN
            STRIP_TAC THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_MUL_LID; GROUP_ID] THEN
    X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN
    USE_THEN "loc" (MP_TAC o SPEC `p:A->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[group_homomorphism; subgroup_of] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[]]);;

let STFC_NORM_INTEGRAL = prove
 (`!(k:A ring) (b:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2).
     number_field k /\ b IN group_carrier (general_linear_group
       (finite_adele_ring(ring_of_integers k))) /\
     (!p. prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) ==> ((lambda
       i j. (b$i$j) p):((num->A->bool)#(num->A->bool)->bool)^2^2) IN
         local_integral_set k p)
     ==> idele_norm k (ring_matrix_det (adele_ring k) (finite_gl_embedding k
       b)) = &1`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC IDELE_NORM_DET_EQ_1_COMPACT_SUBGROUP THEN
  EXISTS_TAC `{x:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2 | x IN group_carrier
      (general_linear_group(adele_ring k)) /\ ring_matrix_map FST x IN
        {ring_matrix_1 (infinite_adele_ring k):((A->complex)->complex)^2^2} /\
          !p. p IN {p | prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0
            k})} ==> ring_matrix_map (\a. SND a p) x IN local_integral_set k
              p}` THEN
  ASM_SIMP_TAC[STFC_INTEGRAL_BOX_SUBGROUP; STFC_INTEGRAL_BOX_COMPACT] THEN
  REWRITE_TAC[IN_ELIM_THM; IN_SING; FINITE_GL_EMBEDDING_COMPONENTS;
              STFC_LOCAL_COMPONENT_FGE] THEN
  ASM_SIMP_TAC[ADELE_GL2_EMBEDDINGS_IN]);;

(* ------------------------------------------------------------------------- *)
(* The norm of a finite adelic matrix that is integral outside s is the      *)
(* product over s of the norms of its local components (induction on s:      *)
(* STF_LOCAL_DIVIDE splits off one component).                               *)
(* ------------------------------------------------------------------------- *)

let STFC_NORM_PRODUCT = prove
 (`!(k:A ring) s.
     FINITE s
     ==> number_field k /\ (!p. p IN s ==> prime_ideal (ring_of_integers k) p
       /\ ~(p = {ring_0 k}))
         ==> !b:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2.
                b IN group_carrier (general_linear_group
                  (finite_adele_ring(ring_of_integers k))) /\
                (!p. prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
                  ~(p IN s)
                     ==> ((lambda i j. (b$i$j)
                       p):((num->A->bool)#(num->A->bool)->bool)^2^2) IN
                         local_integral_set k p)
                ==> idele_norm k (ring_matrix_det (adele_ring k)
                  (finite_gl_embedding k b)) =
                    product s
                     (\p. idele_norm k (ring_matrix_det (adele_ring k)
                       (finite_gl_embedding k
                               (local_gl_embedding (ring_of_integers k) p
                                  ((lambda i j. (b$i$j)
                                    p):((num->A->bool)#(num->A->bool)->
                                      bool)^2^2)))))`,
  GEN_TAC THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[NOT_IN_EMPTY; PRODUCT_CLAUSES] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC STFC_NORM_INTEGRAL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`q:A->bool`; `s:(A->bool)->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[FORALL_IN_INSERT; IN_INSERT; DE_MORGAN_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 STRIP_ASSUME_TAC (LABEL_TAC "pr"))) THEN
  X_GEN_TAC `b:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ib")) THEN
  MP_TAC(ISPECL [`k:A ring`; `q:A->bool`; `b:((A->bool)->(num->A->bool)#
    (num->A->bool)->bool)^2^2`] STF_LOCAL_DIVIDE) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN
  DISCH_THEN(X_CHOOSE_THEN `b1:((A->bool)->(num->A->bool)#
    (num->A->bool)->bool)^2^2` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "d")
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "c1"))))) THEN
  SUBGOAL_THEN
   `local_gl_embedding (ring_of_integers k) q
      ((lambda i j. ((b:((A->bool)->(num->A->bool)#
        (num->A->bool)->bool)^2^2)$i$j)
          q):((num->A->bool)#(num->A->bool)->bool)^2^2) IN group_carrier
            (general_linear_group (finite_adele_ring(ring_of_integers k)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `q:A->bool`]
     (INST_TYPE [`:2`,`:N`] GROUP_MONOMORPHISM_LOCAL_GL_EMBEDDING)) THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS; group_monomorphism;
                    group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1 o CONJUNCT1) THEN
    MP_TAC(ISPECL [`k:A ring`; `q:A->bool`] STF_COMPONENT_CLAUSES) THEN
    ASM_SIMP_TAC[RING_OF_INTEGERS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `idele_norm k (ring_matrix_det (adele_ring k) (finite_gl_embedding k
     (b:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2))) =
    idele_norm k (ring_matrix_det (adele_ring k) (finite_gl_embedding k
          (local_gl_embedding (ring_of_integers k) q
             ((lambda i j. (b$i$j)
               q):((num->A->bool)#(num->A->bool)->bool)^2^2)))) *
    idele_norm k (ring_matrix_det (adele_ring k) (finite_gl_embedding k
      (b1:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2)))`
  SUBST1_TAC THENL
   [USE_THEN "d" (fun th ->
      GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [GSYM th]) THEN
    MP_TAC(ISPEC `k:A ring`
     (INST_TYPE [`:2`,`:N`] GROUP_MONOMORPHISM_FINITE_GL_EMBEDDING)) THEN
    REWRITE_TAC[group_monomorphism; group_homomorphism] THEN
    DISCH_THEN(MP_TAC o SPECL
     [`local_gl_embedding (ring_of_integers k) q
         ((lambda i j. ((b:((A->bool)->(num->A->bool)#
           (num->A->bool)->bool)^2^2)$i$j)
             q):((num->A->bool)#(num->A->bool)->bool)^2^2)`;
               `b1:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2`] o
     last o CONJUNCTS o CONJUNCT1) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[STFC_GL_MUL] THEN
    MATCH_MP_TAC IDELE_NORM_DET_RING_MATRIX_MUL THEN
    ASM_SIMP_TAC[ADELE_GL2_EMBEDDINGS_IN];
    ALL_TAC] THEN
  ASM_SIMP_TAC[PRODUCT_CLAUSES] THEN AP_TERM_TAC THEN
  USE_THEN "ih" MP_TAC THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `b1:((A->bool)->(num->A->bool)#
    (num->A->bool)->bool)^2^2`) THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN
    ASM_CASES_TAC `p:A->bool = q` THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "c1" (MP_TAC o SPEC `p:A->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "ib" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC PRODUCT_EQ THEN X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN
  BETA_TAC THEN
  USE_THEN "c1" (MP_TAC o SPEC `p:A->bool`) THEN ANTS_TAC THENL
   [USE_THEN "pr" (MP_TAC o SPEC `p:A->bool`) THEN ASM_SIMP_TAC[] THEN
    ASM_SMT_TAC[];
    DISCH_THEN SUBST1_TAC THEN REFL_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The norm of the image of GL2 of the completion at p: multiplicative, and  *)
(* 1 on the integral units.                                                  *)
(* ------------------------------------------------------------------------- *)

let STFC_LOCAL_NORM_MUL = prove
 (`!(k:A ring) p.
     number_field k /\ prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})
     ==> (!x:((num->A->bool)#(num->A->bool)->bool)^2^2. x IN group_carrier
       (general_linear_group (fraction_ring(adic_completion_ring
         (ring_of_integers k) p)))
                   ==> local_gl_embedding (ring_of_integers k) p x IN
                     group_carrier (general_linear_group
                       (finite_adele_ring(ring_of_integers k)))) /\
         (!(x:((num->A->bool)#(num->A->bool)->bool)^2^2) y.
            x IN group_carrier (general_linear_group
              (fraction_ring(adic_completion_ring (ring_of_integers k) p))) /\
                y IN group_carrier (general_linear_group
                  (fraction_ring(adic_completion_ring (ring_of_integers k) p)))
            ==> idele_norm k (ring_matrix_det (adele_ring k)
              (finite_gl_embedding k
                      (local_gl_embedding (ring_of_integers k) p
                         (group_mul (general_linear_group
                           (fraction_ring(adic_completion_ring
                             (ring_of_integers k) p))) x y)))) =
                idele_norm k (ring_matrix_det (adele_ring k)
                  (finite_gl_embedding k
                      (local_gl_embedding (ring_of_integers k) p x))) *
                idele_norm k (ring_matrix_det (adele_ring k)
                  (finite_gl_embedding k
                      (local_gl_embedding (ring_of_integers k) p y)))) /\
         (!u:((num->A->bool)#(num->A->bool)->bool)^2^2. u IN local_integral_set
           k p
                   ==> idele_norm k (ring_matrix_det (adele_ring k)
                     (finite_gl_embedding k
                             (local_gl_embedding (ring_of_integers k) p u))) =
                       &1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `p:A->bool`]
   (INST_TYPE [`:2`,`:N`] GROUP_MONOMORPHISM_LOCAL_GL_EMBEDDING)) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS; group_monomorphism; group_homomorphism;
                  SUBSET; FORALL_IN_IMAGE] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPEC `k:A ring`
   (INST_TYPE [`:2`,`:N`] GROUP_MONOMORPHISM_FINITE_GL_EMBEDDING)) THEN
  REWRITE_TAC[group_monomorphism; group_homomorphism; SUBSET;
              FORALL_IN_IMAGE] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT1) THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN REWRITE_TAC[STFC_GL_MUL] THEN
    MATCH_MP_TAC IDELE_NORM_DET_RING_MATRIX_MUL THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `u:((num->A->bool)#(num->A->bool)->bool)^2^2` THEN DISCH_TAC THEN
  MATCH_MP_TAC STFC_NORM_INTEGRAL THEN
  MP_TAC(ISPECL [`k:A ring`; `p:A->bool`] STF_LOCAL_INTEGRAL_SET_SUBGROUP) THEN
  REWRITE_TAC[subgroup_of; SUBSET] THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
  X_GEN_TAC `q:A->bool` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:A->bool`; `q:A->bool`;
    `u:((num->A->bool)#(num->A->bool)->bool)^2^2`]
    STF_LOCAL_EMBEDDING_COMPONENT) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN DISCH_THEN SUBST1_TAC THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `q:A->bool`] STF_LOCAL_INTEGRAL_SET_SUBGROUP) THEN
  REWRITE_TAC[subgroup_of; CONJUNCT1(CONJUNCT2 GENERAL_LINEAR_GROUP)] THEN
  SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The local flat x |-> cnj(h(x^-1)) * (norm of x) rpow --md of a local test *)
(* function is a local test function.                                        *)
(* ------------------------------------------------------------------------- *)

let STFC_LOCAL_FLAT_TEST_FN = prove
 (`!(k:A ring) p md h.
     number_field k /\ prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})
       /\ is_local_test_fn k p h
     ==> is_local_test_fn k p (\x:((num->A->bool)#(num->A->bool)->bool)^2^2. if
       x IN group_carrier (general_linear_group
         (fraction_ring(adic_completion_ring (ring_of_integers k) p))) then
           cnj(h (group_inv (general_linear_group
             (fraction_ring(adic_completion_ring (ring_of_integers k) p))) x))
               * Cx(idele_norm k (ring_matrix_det (adele_ring k)
                 (finite_gl_embedding k (local_gl_embedding (ring_of_integers
                   k) p x))) rpow --md) else Cx(&0))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
  MP_TAC(ISPECL [`k:A ring`; `p:A->bool`] STFC_LOCAL_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `p:A->bool`] STFC_LOCAL_NORM_MUL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "nm") (LABEL_TAC "n1"))) THEN
  SUBGOAL_THEN `continuous_map (general_linear_topology
    (fraction_ring(adic_completion_ring (ring_of_integers k) p))
      (adic_completion_field_topology (ring_of_integers k)
        p),general_linear_topology (fraction_ring(adic_completion_ring
          (ring_of_integers k) p)) (adic_completion_field_topology
            (ring_of_integers k) p)) (group_inv (general_linear_group
              (fraction_ring(adic_completion_ring (ring_of_integers k)
                p)):(((num->A->bool)#(num->A->bool)->bool)^2^2)group))`
  ASSUME_TAC THENL
   [UNDISCH_TAC `topological_group (general_linear_group
     (fraction_ring(adic_completion_ring (ring_of_integers k)
       p)):(((num->A->bool)#(num->A->bool)->bool)^2^2)group)
         (general_linear_topology (fraction_ring(adic_completion_ring
           (ring_of_integers k) p)) (adic_completion_field_topology
             (ring_of_integers k) p))` THEN
    SIMP_TAC[topological_group];
    ALL_TAC] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subgroup_of]) THEN
  REWRITE_TAC[is_local_test_fn; LET_DEF; LET_END_DEF;
              TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "lc")
   (X_CHOOSE_THEN `c:((num->A->bool)#(num->A->bool)->bool)^2^2->bool`
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "sup")))) THEN
  CONJ_TAC THENL
   [ALL_TAC;
    EXISTS_TAC `IMAGE (group_inv (general_linear_group
      (fraction_ring(adic_completion_ring (ring_of_integers k) p))))
        (c:((num->A->bool)#(num->A->bool)->bool)^2^2->bool)` THEN CONJ_TAC
          THENL
     [MATCH_MP_TAC IMAGE_COMPACT_IN THEN
      EXISTS_TAC `general_linear_topology (fraction_ring(adic_completion_ring
        (ring_of_integers k) p)) (adic_completion_field_topology
          (ring_of_integers k)
            p):(((num->A->bool)#(num->A->bool)->bool)^2^2)topology` THEN
              ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `y:((num->A->bool)#(num->A->bool)->bool)^2^2` THEN
      REWRITE_TAC[IN_IMAGE] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(h:((num->A->bool)#(num->A->bool)->bool)^2^2->complex)
      (group_inv (general_linear_group (fraction_ring(adic_completion_ring
        (ring_of_integers k) p))) y) = Cx(&0)`
     (fun th -> REWRITE_TAC[th; CNJ_CX; COMPLEX_MUL_LZERO]) THEN
    USE_THEN "sup" MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_INV] THEN
    ASM_SMT_TAC[GROUP_INV_INV]] THEN
  X_GEN_TAC `x:((num->A->bool)#(num->A->bool)->bool)^2^2` THEN DISCH_TAC THEN
  USE_THEN "lc" (MP_TAC o SPEC `group_inv (general_linear_group
    (fraction_ring(adic_completion_ring (ring_of_integers k) p)))
      (x:((num->A->bool)#(num->A->bool)->bool)^2^2)`) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:((num->A->bool)#(num->A->bool)->bool)^2^2->bool`
    (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "hv")))) THEN
  EXISTS_TAC
   `{y:((num->A->bool)#(num->A->bool)->bool)^2^2 | y IN topspace
     (general_linear_topology (fraction_ring(adic_completion_ring
       (ring_of_integers k) p)) (adic_completion_field_topology
         (ring_of_integers k) p)) /\ group_inv (general_linear_group
           (fraction_ring(adic_completion_ring (ring_of_integers k) p))) y IN
             v} INTER
    {y:((num->A->bool)#(num->A->bool)->bool)^2^2 | y IN topspace
      (general_linear_topology (fraction_ring(adic_completion_ring
        (ring_of_integers k) p)) (adic_completion_field_topology
          (ring_of_integers k) p)) /\
              (\y. group_mul (general_linear_group
                (fraction_ring(adic_completion_ring (ring_of_integers k) p)))
                  (group_inv (general_linear_group
                    (fraction_ring(adic_completion_ring (ring_of_integers k)
                      p))) x) y) y IN
              local_integral_set k p}` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC OPEN_IN_INTER THEN CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`group_inv (general_linear_group (fraction_ring(adic_completion_ring
         (ring_of_integers k)
           p)):(((num->A->bool)#(num->A->bool)->bool)^2^2)group)`;
             `general_linear_topology (fraction_ring(adic_completion_ring
               (ring_of_integers k) p)) (adic_completion_field_topology
                 (ring_of_integers k)
                   p):(((num->A->bool)#(num->A->bool)->bool)^2^2)topology`;
        `general_linear_topology (fraction_ring(adic_completion_ring
          (ring_of_integers k) p)) (adic_completion_field_topology
            (ring_of_integers k)
              p):(((num->A->bool)#(num->A->bool)->bool)^2^2)topology`;
                `v:((num->A->bool)#(num->A->bool)->bool)^2^2->bool`]
       OPEN_IN_CONTINUOUS_MAP_PREIMAGE) THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC OPEN_IN_CONTINUOUS_MAP_PREIMAGE THEN
      EXISTS_TAC `general_linear_topology (fraction_ring(adic_completion_ring
        (ring_of_integers k) p)) (adic_completion_field_topology
          (ring_of_integers k)
            p):(((num->A->bool)#(num->A->bool)->bool)^2^2)topology` THEN
              ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
      ASM_REWRITE_TAC[CONTINUOUS_MAP_ID; CONTINUOUS_MAP_CONST;
                      TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
      ASM_SIMP_TAC[GROUP_INV]];
    REWRITE_TAC[IN_INTER; IN_ELIM_THM; TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
    ASM_SIMP_TAC[GROUP_MUL_LINV];
    X_GEN_TAC `y:((num->A->bool)#(num->A->bool)->bool)^2^2` THEN
    REWRITE_TAC[IN_INTER; IN_ELIM_THM; TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN BINOP_TAC THENL
     [AP_TERM_TAC THEN USE_THEN "hv" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      SUBGOAL_THEN
       `(y:((num->A->bool)#(num->A->bool)->bool)^2^2) =
        group_mul (general_linear_group (fraction_ring(adic_completion_ring
          (ring_of_integers k) p))) x (group_mul (general_linear_group
            (fraction_ring(adic_completion_ring (ring_of_integers k) p)))
              (group_inv (general_linear_group
                (fraction_ring(adic_completion_ring (ring_of_integers k) p)))
                  x) y)`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV;
                     GROUP_MUL_LID];
        ALL_TAC] THEN
      USE_THEN "nm" (MP_TAC o SPECL
       [`x:((num->A->bool)#(num->A->bool)->bool)^2^2`; `group_mul
         (general_linear_group (fraction_ring(adic_completion_ring
           (ring_of_integers k) p))) (group_inv (general_linear_group
             (fraction_ring(adic_completion_ring (ring_of_integers k) p))) x)
               (y:((num->A->bool)#(num->A->bool)->bool)^2^2)`]) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
      DISCH_THEN SUBST1_TAC THEN
      USE_THEN "n1" (MP_TAC o SPEC
       `group_mul (general_linear_group (fraction_ring(adic_completion_ring
         (ring_of_integers k) p))) (group_inv (general_linear_group
           (fraction_ring(adic_completion_ring (ring_of_integers k) p))) x)
             (y:((num->A->bool)#(num->A->bool)->bool)^2^2)`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[REAL_MUL_RID]]]);;

(* ------------------------------------------------------------------------- *)
(* The weight characters at the adjugate of an isometry are the conjugates;  *)
(* the norm on the image of GL2 of the infinite adeles is multiplicative and *)
(* 1 on the isometries at a place (they lie in the compact subgroup of       *)
(* COMPACT_SPACE_ARCH_MAXIMAL_COMPACT, FLT/archmaxcompact.ml).               *)
(* ------------------------------------------------------------------------- *)

let STFC_WEIGHT_ADJUGATE = prove
 (`!(k:A ring) chi w m.
     chi IN cbd_ktypes k /\ m IN arch_row_isometry0 k w
     ==> chi w (ring_mat2 (m$2$2) (--(m$1$2)) (--(m$2$1)) (m$1$1)) =
         cnj(chi w m)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[cbd_ktypes; IN_IMAGE; IN_INSERT; NOT_IN_EMPTY;
              ARCH_ROW_ISOMETRY0_MEM] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `n:int` (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC))
   (X_CHOOSE_THEN `a:complex` (X_CHOOSE_THEN `c:complex`
     (CONJUNCTS_THEN2 SUBST1_TAC (K ALL_TAC))))) THEN
  REWRITE_TAC[cbd_weight_type; arch_weight_char_real; LET_DEF; LET_END_DEF;
              RING_MAT2_COMPONENT] THEN
  COND_CASES_TAC THEN REWRITE_TAC[CNJ_CX] THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC) THEN
  CONV_TAC INT_REDUCE_CONV THEN
  REWRITE_TAC[NUM_OF_INT_OF_NUM; complex_pow; COMPLEX_POW_1; CNJ_CX;
              CNJ_INV] THEN
  AP_TERM_TAC THEN
  REWRITE_TAC[COMPLEX_EQ; RE; IM; RE_CNJ; IM_CNJ; RE_NEG] THEN
  REAL_ARITH_TAC);;

let STFC_ARCH_NORM_FACTS = prove
 (`!k:A ring.
     number_field k
     ==> (!a:((A->complex)->complex)^2^2. a IN group_carrier
       (general_linear_group(infinite_adele_ring k)) ==> arch_gl_embedding k a
         IN group_carrier (general_linear_group(adele_ring k))) /\
         (!(a:((A->complex)->complex)^2^2) b.
            a IN group_carrier (general_linear_group(infinite_adele_ring k)) /\
              b IN group_carrier (general_linear_group(infinite_adele_ring k))
            ==> idele_norm k (ring_matrix_det (adele_ring k) (arch_gl_embedding
              k (group_mul (general_linear_group(infinite_adele_ring k)) a b)))
                =
                idele_norm k (ring_matrix_det (adele_ring k) (arch_gl_embedding
                  k a)) * idele_norm k (ring_matrix_det (adele_ring k)
                    (arch_gl_embedding k b))) /\
         (!w m. w IN infinite_places k /\ m IN arch_row_isometry0 k w
                ==> idele_norm k (ring_matrix_det (adele_ring k)
                  (arch_gl_embedding k (arch_inf_gl_incl_at k w m))) =
                    &1)`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(MATCH_MP GROUP_FRAME_CLAUSES
   (ISPEC `k:A ring` ADELE_GL2_GROUP_FRAME_EMBEDDINGS)) THEN
  DISCH_THEN STRIP_ASSUME_TAC THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN REWRITE_TAC[STFC_GL_MUL] THEN
    MATCH_MP_TAC IDELE_NORM_DET_RING_MATRIX_MUL THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `arch_gl_embedding (k:A ring) (arch_inf_gl_incl_at k w m) =
    arch_gl_incl_at k w m`
  SUBST1_TAC THENL
   [REWRITE_TAC[arch_gl_embedding; arch_inf_gl_incl_at; arch_gl_incl_at] THEN
    SIMP_TAC[CART_EQ; LAMBDA_BETA];
    ALL_TAC] THEN
  MATCH_MP_TAC IDELE_NORM_DET_EQ_1_COMPACT_SUBGROUP THEN
  EXISTS_TAC
   `group_carrier
     (subgroup_generated (general_linear_group(adele_ring k))
       (UNIONS (IMAGE (\w. IMAGE (arch_gl_incl_at (k:A ring) w)
                                 (arch_row_isometry0 k w))
                      (infinite_places k))))` THEN
  ASM_REWRITE_TAC[SUBGROUP_SUBGROUP_GENERATED; COMPACT_IN_SUBSPACE] THEN
  ASM_SIMP_TAC[COMPACT_SPACE_ARCH_MAXIMAL_COMPACT;
               TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`general_linear_group(adele_ring k):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group`;
      `UNIONS (IMAGE (\w. IMAGE (arch_gl_incl_at (k:A ring) w)
                                (arch_row_isometry0 k w))
                     (infinite_places k))`] SUBGROUP_SUBGROUP_GENERATED) THEN
    SIMP_TAC[subgroup_of];
    MATCH_MP_TAC SUBGROUP_GENERATED_INC THEN
    REWRITE_TAC[SUBSET; IN_UNIONS; EXISTS_IN_IMAGE; IN_IMAGE] THEN
    CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[ARCH_GL_INCL_AT_IN_GL];
      EXISTS_TAC `w:A->real` THEN ASM_REWRITE_TAC[] THEN
      EXISTS_TAC `m:complex^2^2` THEN ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The archimedean flat of a test factor of the type of a character of       *)
(* cbd_ktypes k is a test factor of the same type.                           *)
(* ------------------------------------------------------------------------- *)

let STFC_ARCH_FLAT_TYPE = prove
 (`!(k:A ring) md chi (a:((A->complex)->complex)^2^2->complex).
     number_field k /\ chi IN cbd_ktypes k /\ is_arch_test_factor k a /\
     is_arch_factor_bi_finite k (arch_type_of_char chi) a
     ==> is_arch_test_factor k (\x:((A->complex)->complex)^2^2. if x IN
       group_carrier (general_linear_group(infinite_adele_ring k)) then cnj(a
         (group_inv (general_linear_group(infinite_adele_ring k)) x)) *
           Cx(idele_norm k (ring_matrix_det (adele_ring k) (arch_gl_embedding k
             x)) rpow --md) else Cx(&0)) /\
         is_arch_factor_bi_finite k (arch_type_of_char chi)
           (\x:((A->complex)->complex)^2^2. if x IN group_carrier
             (general_linear_group(infinite_adele_ring k)) then cnj(a
               (group_inv (general_linear_group(infinite_adele_ring k)) x)) *
                 Cx(idele_norm k (ring_matrix_det (adele_ring k)
                   (arch_gl_embedding k x)) rpow --md) else Cx(&0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC STFC_ARCH_TEST_FACTOR_EQ_ON_GROUP THEN
    EXISTS_TAC
     `\y:((A->complex)->complex)^2^2.
       cnj((a:((A->complex)->complex)^2^2->complex) (ring_matrix_inv
         (infinite_adele_ring k) y)) *
               Cx(idele_norm k (ring_matrix_det (adele_ring k)
                 (arch_gl_embedding k y)) rpow --md)` THEN
    ASM_SIMP_TAC[ARCH_TEST_FACTOR_CONJ_INV_IDELE_NORM_RPOW] THEN
    SIMP_TAC[el 2 (CONJUNCTS GENERAL_LINEAR_GROUP)];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP STFC_BI_FINITE_CHAR_IMP) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (LABEL_TAC "ar") (LABEL_TAC "al"))) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP STFC_ARCH_NORM_FACTS) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (LABEL_TAC "nm") (LABEL_TAC "n1"))) THEN
  MATCH_MP_TAC STFC_BI_FINITE_CHAR THEN BETA_TAC THEN
  CONJ_TAC THENL [SIMP_TAC[]; ALL_TAC] THEN
  CONJ_TAC THEN
  MAP_EVERY X_GEN_TAC [`w:A->real`; `m:complex^2^2`;
    `x:((A->complex)->complex)^2^2`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `arch_inf_gl_incl_at (k:A ring) w m IN group_carrier
    (general_linear_group(infinite_adele_ring k))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[ARCH_INF_GL_INCL_AT_IN_GL]; ALL_TAC;
    ASM_SIMP_TAC[ARCH_INF_GL_INCL_AT_IN_GL]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `chi:(A->real)->complex^2^2->complex`;
                 `w:A->real`; `m:complex^2^2`] STFC_WEIGHT_ADJUGATE) THEN
  (ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC]) THEN
  REWRITE_TAC[GSYM STFC_GL_MUL] THEN
  ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GROUP_INV_INV] THENL
   [USE_THEN "al" (MP_TAC o SPECL [`w:A->real`; `m:complex^2^2`;
     `x:((A->complex)->complex)^2^2`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[GSYM STFC_GL_MUL] THEN DISCH_THEN SUBST1_TAC THEN
    USE_THEN "nm" (MP_TAC o SPECL
     [`x:((A->complex)->complex)^2^2`; `arch_inf_gl_incl_at (k:A ring) w m`])
       THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "n1" (MP_TAC o SPECL [`w:A->real`; `m:complex^2^2`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[CNJ_MUL; REAL_MUL_RID] THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  USE_THEN "ar" (MP_TAC o SPECL [`w:A->real`; `m:complex^2^2`;
    `x:((A->complex)->complex)^2^2`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[GSYM STFC_GL_MUL] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[GROUP_INV_MUL; ARCH_INF_GL_INCL_AT_GROUP_INV] THEN
  USE_THEN "nm" (MP_TAC o SPECL
   [`arch_inf_gl_incl_at (k:A ring) w
       (ring_mat2 ((m:complex^2^2)$2$2) (--(m$1$2)) (--(m$2$1)) (m$1$1))`;
    `group_inv (general_linear_group(infinite_adele_ring k))
      (x:((A->complex)->complex)^2^2)`]) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[GROUP_INV; ARCH_INF_GL_INCL_AT_IN_GL;
                 ARCH_ROW_ISOMETRY0_ADJUGATE];
    DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "n1" (MP_TAC o SPECL
   [`w:A->real`;
    `ring_mat2 ((m:complex^2^2)$2$2) (--(m$1$2)) (--(m$2$1)) (m$1$1)`]) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[ARCH_ROW_ISOMETRY0_ADJUGATE]; DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[CNJ_MUL; CNJ_CNJ; REAL_MUL_LID] THEN
  CONV_TAC COMPLEX_RING);;

let STFC_ARCH_FLAT_ALGEBRA = prove
 (`!(k:A ring) md fa.
     number_field k /\ fa IN cbd_arch_algebra k (cbd_ktypes k)
     ==> (\x:((A->complex)->complex)^2^2. if x IN group_carrier
       (general_linear_group(infinite_adele_ring k)) then cnj(fa (group_inv
         (general_linear_group(infinite_adele_ring k)) x)) * Cx(idele_norm k
           (ring_matrix_det (adele_ring k) (arch_gl_embedding k x)) rpow --md)
             else Cx(&0)) IN cbd_arch_algebra k (cbd_ktypes k)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cbd_arch_algebra; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `m:num` (X_CHOOSE_THEN
     `aj:num->((A->complex)->complex)^2^2->complex`
     (CONJUNCTS_THEN2 (LABEL_TAC "a") SUBST1_TAC)))) THEN
  MAP_EVERY EXISTS_TAC [`m:num`; `\j:num. (\x:((A->complex)->complex)^2^2. if x
    IN group_carrier (general_linear_group(infinite_adele_ring k)) then
      cnj((aj:num->((A->complex)->complex)^2^2->complex) j (group_inv
        (general_linear_group(infinite_adele_ring k)) x)) * Cx(idele_norm k
          (ring_matrix_det (adele_ring k) (arch_gl_embedding k x)) rpow --md)
            else Cx(&0))`] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN BETA_TAC THEN
    USE_THEN "a" (MP_TAC o SPEC `j:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `chi:(A->real)->complex^2^2->complex`
      STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `chi:(A->real)->complex^2^2->complex` THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `md:real`; `chi:(A->real)->complex^2^2->complex`;
      `(aj:num->((A->complex)->complex)^2^2->complex) j`] STFC_ARCH_FLAT_TYPE)
        THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC];
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:((A->complex)->complex)^2^2` THEN
      BETA_TAC THEN
    COND_CASES_TAC THENL
     [SIMP_TAC[CNJ_VSUM; FINITE_NUMSEG_LT; GSYM VSUM_COMPLEX_RMUL];
      REWRITE_TAC[GSYM COMPLEX_VEC_0; VSUM_0]]]);;

(* ------------------------------------------------------------------------- *)
(* The flat of a function that is bi-invariant under a level is bi-invariant *)
(* (a level is a compact subgroup: STF_LEVEL_COMPACT, so the norm is 1 on    *)
(* it).                                                                      *)
(* ------------------------------------------------------------------------- *)

let STFC_FLAT_BI_INVARIANT = prove
 (`!(k:A ring) s lev md (f:(((A->complex)->complex)#
   ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex).
     number_field k /\ cbd_level k s lev /\ is_bi_invariant_under k lev f
     ==> is_bi_invariant_under k lev (spectrum_flat k md f)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (LABEL_TAC "bi" o GEN_REWRITE_RULE I [is_bi_invariant_under]))) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [cbd_level]) THEN
  MP_TAC(ISPECL [`k:A ring`; `s:(A->bool)->bool`;
    `lev:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`]
    STF_LEVEL_COMPACT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  REWRITE_TAC[is_bi_invariant_under; spectrum_flat] THEN
  MAP_EVERY X_GEN_TAC [`u:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`;
      `x:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`] THEN STRIP_TAC
          THEN
  SUBGOAL_THEN
   `(u:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN group_carrier
       (general_linear_group(adele_ring k)) /\ group_inv
         (general_linear_group(adele_ring k)) u IN lev /\ idele_norm k
           (ring_matrix_det (adele_ring k) (u:(((A->complex)->complex)#
             ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)) = &1`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [UNDISCH_TAC `(lev:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool) subgroup_of
         (general_linear_group(adele_ring k))` THEN
      REWRITE_TAC[subgroup_of; SUBSET] THEN ASM_SIMP_TAC[];
      UNDISCH_TAC `(lev:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool)
          subgroup_of (general_linear_group(adele_ring k))` THEN
      REWRITE_TAC[subgroup_of] THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC IDELE_NORM_DET_EQ_1_COMPACT_SUBGROUP THEN
      EXISTS_TAC `lev:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool` THEN
          ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_MUL; GROUP_INV_MUL] THEN
  SUBGOAL_THEN
   `idele_norm k (ring_matrix_det (adele_ring k) (group_mul
     (general_linear_group(adele_ring k)) u (x:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2))) = idele_norm k
         (ring_matrix_det (adele_ring k) (x)) /\
    idele_norm k (ring_matrix_det (adele_ring k) (group_mul
      (general_linear_group(adele_ring k)) x (u:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2))) = idele_norm k
          (ring_matrix_det (adele_ring k) (x))`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [REWRITE_TAC[STFC_GL_MUL] THEN
    ASM_SIMP_TAC[IDELE_NORM_DET_RING_MATRIX_MUL; REAL_MUL_LID; REAL_MUL_RID];
    ALL_TAC] THEN
  USE_THEN "bi" (MP_TAC o SPECL
   [`group_inv (general_linear_group(adele_ring k))
     (u:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)`; `group_inv
         (general_linear_group(adele_ring k)) (x:(((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)`]) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_INV]; SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Integrality outside s of the inverse; the norm of an adelic matrix that   *)
(* is integral outside s as the norm of its infinite part times the product  *)
(* over s of the norms of its local components (in the form used below).     *)
(* ------------------------------------------------------------------------- *)

let STFC_INTEGRAL_OUTSIDE_INV = prove
 (`!(k:A ring) (s:(A->bool)->bool) (x:(((A->complex)->complex)#
   ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2).
     number_field k /\ x IN group_carrier (general_linear_group(adele_ring k))
     ==> ((!p. prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\ ~(p
       IN s) ==> local_at k p (group_inv (general_linear_group(adele_ring k))
         x) IN local_integral_set k p) <=> (!p. prime_ideal (ring_of_integers
           k) p /\ ~(p = {ring_0 k}) /\ ~(p IN s) ==> local_at k p (x) IN
             local_integral_set k p))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(MESON[]
   `(!p:A->bool. P p ==> (Q p <=> R p))
    ==> ((!p. P p ==> Q p) <=> (!p. P p ==> R p))`) THEN
  X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:A->bool`] STFC_LOCAL_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_homomorphism])
    THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subgroup_of]) THEN
  SUBGOAL_THEN `local_at k p (x:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN group_carrier
      (general_linear_group (fraction_ring(adic_completion_ring
        (ring_of_integers k) p)))` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN EQ_TAC THEN DISCH_TAC THENL
   [SUBGOAL_THEN
     `local_at k p (x:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) =
      group_inv (general_linear_group (fraction_ring(adic_completion_ring
        (ring_of_integers k) p))) (group_inv (general_linear_group
          (fraction_ring(adic_completion_ring (ring_of_integers k) p)))
            (local_at k p x))`
    SUBST1_TAC THENL [ASM_SIMP_TAC[GROUP_INV_INV]; ASM_SIMP_TAC[]];
    ASM_SIMP_TAC[]]);;

let STFC_NORM_SPLIT = prove
 (`!(k:A ring) s t (x:(((A->complex)->complex)#
   ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2).
     number_field k /\ FINITE s /\ (!p. p IN s ==> prime_ideal
       (ring_of_integers k) p /\ ~(p = {ring_0 k})) /\
     x IN group_carrier (general_linear_group(adele_ring k)) /\ (!p.
       prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\ ~(p IN s) ==>
         local_at k p (x) IN local_integral_set k p)
     ==> Cx(idele_norm k (ring_matrix_det (adele_ring k) (x)) rpow t) =
         Cx(idele_norm k (ring_matrix_det (adele_ring k) (arch_gl_embedding k
           ((lambda i j. FST(x$i$j)):((A->complex)->complex)^2^2))) rpow t) *
         cproduct s
          (\p. Cx(idele_norm k (ring_matrix_det (adele_ring k)
            (finite_gl_embedding k
                       (local_gl_embedding (ring_of_integers k) p
                          (local_at k p x)))) rpow t))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "pr")
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ix"))))) THEN
  MP_TAC(SPEC `x:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` (CONJUNCT1(ISPEC
      `k:A ring` STFC_ADELE_PARTS))) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `ring_matrix_map FST (x:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2):((A->complex)->
       complex)^2^2`;
    `ring_matrix_map SND (x:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2):((A->bool)->
        (num->A->bool)# (num->A->bool)->bool)^2^2`] ADELE_GL2_PAIR_EMBEDDINGS)
          THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `((lambda i j. ((ring_matrix_map FST (x:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2):((A->complex)->
       complex)^2^2)$i$j,
                   (ring_matrix_map SND x:((A->bool)->(num->A->bool)#
                     (num->A->bool)->bool)^2^2)$i$j)):(((A->complex)->complex)#
                       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) =
                         x`
  SUBST1_TAC THENL
   [SIMP_TAC[CART_EQ; LAMBDA_BETA; ring_matrix_map; PAIR]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(CONJUNCT1 th) THEN ASSUME_TAC(CONJUNCT1(CONJUNCT2 th)) THEN
    LABEL_TAC "xe" (last(CONJUNCTS th))) THEN
  REWRITE_TAC[STFC_PARTS_LAMBDA] THEN
  SUBGOAL_THEN
   `idele_norm k (ring_matrix_det (adele_ring k) (x:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)) =
    idele_norm k (ring_matrix_det (adele_ring k) (arch_gl_embedding k
      (ring_matrix_map FST (x:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2):((A->complex)->
          complex)^2^2))) *
    idele_norm k (ring_matrix_det (adele_ring k) (finite_gl_embedding k
      (ring_matrix_map SND (x:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2):((A->bool)->
          (num->A->bool)# (num->A->bool)->bool)^2^2)))`
  SUBST1_TAC THENL
   [USE_THEN "xe" (fun th ->
      GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [th]) THEN
    MATCH_MP_TAC IDELE_NORM_DET_RING_MATRIX_MUL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `s:(A->bool)->bool`] STFC_NORM_PRODUCT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `ring_matrix_map SND (x:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2):((A->bool)->(num->
      A->bool)# (num->A->bool)->bool)^2^2`) THEN
  REWRITE_TAC[STFC_PARTS_LAMBDA] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[RPOW_MUL; CX_MUL; CX_RPOW_PRODUCT]);;

(* ------------------------------------------------------------------------- *)
(* The value of the flat of a function with a unit factorization over s, in  *)
(* the form of a unit factorization with the archimedean and local flats.    *)
(* ------------------------------------------------------------------------- *)

let STFC_FLAT_VALUE = prove
 (`!(k:A ring) s md f fa fb fs (x:(((A->complex)->complex)#
   ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2).
     number_field k /\ FINITE s /\ (!p. p IN s ==> prime_ideal
       (ring_of_integers k) p /\ ~(p = {ring_0 k})) /\
     is_unit_factorization k s f fa fb fs /\ x IN group_carrier
       (general_linear_group(adele_ring k))
     ==> spectrum_flat k md f x =
         if (!p. prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\ ~(p
           IN s) ==> local_at k p (x) IN local_integral_set k p)
         then (cnj(fa (group_inv (general_linear_group(infinite_adele_ring k))
           (lambda i j. FST(x$i$j)))) *
               Cx(idele_norm k (ring_matrix_det (adele_ring k)
                 (arch_gl_embedding k ((lambda i j.
                   FST(x$i$j)):((A->complex)->complex)^2^2)))
                  rpow --md)) *
              cproduct s
               (\p. cnj(fs p (group_inv (general_linear_group
                 (fraction_ring(adic_completion_ring (ring_of_integers k) p)))
                   (local_at k p x))) *
                    Cx(idele_norm k (ring_matrix_det (adele_ring k)
                      (finite_gl_embedding k
                            (local_gl_embedding (ring_of_integers k) p
                               (local_at k p x)))) rpow --md))
         else Cx(&0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "pr")
     (CONJUNCTS_THEN2 (LABEL_TAC "u") ASSUME_TAC)))) THEN
  ASM_REWRITE_TAC[spectrum_flat] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s:(A->bool)->bool`; `f:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`;
       `fa:((A->complex)->complex)^2^2->complex`;
    `fb:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2->complex`;
      `fs:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->complex`;
    `group_inv (general_linear_group(adele_ring k))
      (x:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)`]
          STFC_UNIT_FACT_VALUE) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_INV]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `s:(A->bool)->bool`; `x:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`]
    STFC_INTEGRAL_OUTSIDE_INV) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  COND_CASES_TAC THEN REWRITE_TAC[CNJ_CX; COMPLEX_MUL_LZERO] THEN
  MP_TAC(ISPECL [`k:A ring`; `s:(A->bool)->bool`; `--md:real`;
    `x:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`]
    STFC_NORM_SPLIT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `(lambda i j. FST((group_inv (general_linear_group(adele_ring k))
     (x:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2))$i$j)):((A->
         complex)->complex)^2^2 =
    group_inv (general_linear_group(infinite_adele_ring k)) (lambda i j.
      FST(x$i$j))`
  SUBST1_TAC THENL
   [REWRITE_TAC[STFC_PARTS_LAMBDA] THEN ASM_SIMP_TAC[STFC_ADELE_PARTS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `cproduct s (\p.
     (fs:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->complex) p
                     (local_at k p (group_inv (general_linear_group(adele_ring
                       k)) (x:(((A->complex)->complex)#
                         ((A->bool)->(num->A->bool)#(num->A->bool)->
                           bool))^2^2)))) =
    cproduct s (\p. fs p (group_inv (general_linear_group
      (fraction_ring(adic_completion_ring (ring_of_integers k) p))) (local_at k
        p x)))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC CPRODUCT_EQ THEN X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN
    BETA_TAC THEN AP_TERM_TAC THEN
    USE_THEN "pr" (MP_TAC o SPEC `p:A->bool`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `p:A->bool`] STFC_LOCAL_FACTS) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o el 7 o CONJUNCTS) THEN
    REWRITE_TAC[group_homomorphism] THEN STRIP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[CNJ_MUL; CNJ_CPRODUCT; CPRODUCT_MUL] THEN
  MATCH_ACCEPT_TAC(COMPLEX_RING
   `!a p n q:complex. (a * p) * (n * q) = (a * n) * (p * q)`));;

let STFC_ARCH_FLAT_TEST_FACTOR = prove
 (`!(k:A ring) md (a:((A->complex)->complex)^2^2->complex).
     number_field k /\ is_arch_test_factor k a
     ==> is_arch_test_factor k (\x:((A->complex)->complex)^2^2. if x IN
       group_carrier (general_linear_group(infinite_adele_ring k)) then cnj(a
         (group_inv (general_linear_group(infinite_adele_ring k)) x)) *
           Cx(idele_norm k (ring_matrix_det (adele_ring k) (arch_gl_embedding k
             x)) rpow --md) else Cx(&0))`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC STFC_ARCH_TEST_FACTOR_EQ_ON_GROUP THEN
  EXISTS_TAC
   `\y:((A->complex)->complex)^2^2.
     cnj((a:((A->complex)->complex)^2^2->complex) (ring_matrix_inv
       (infinite_adele_ring k) y)) *
             Cx(idele_norm k (ring_matrix_det (adele_ring k) (arch_gl_embedding
               k y)) rpow --md)` THEN
  ASM_SIMP_TAC[ARCH_TEST_FACTOR_CONJ_INV_IDELE_NORM_RPOW] THEN
  SIMP_TAC[el 2 (CONJUNCTS GENERAL_LINEAR_GROUP)]);;

(* ------------------------------------------------------------------------- *)
(* The flat of a function with a unit factorization over s has one, with the *)
(* archimedean flat and the local flats as factors.                          *)
(* ------------------------------------------------------------------------- *)

let STFC_FLAT_UNIT_FACTORIZATION = prove
 (`!(k:A ring) s md f fa fb fs.
     number_field k /\ FINITE s /\ (!p. p IN s ==> prime_ideal
       (ring_of_integers k) p /\ ~(p = {ring_0 k})) /\
     is_unit_factorization k s f fa fb fs
     ==> ?fb'. is_unit_factorization k s (spectrum_flat k md f)
                 (\x:((A->complex)->complex)^2^2. if x IN group_carrier
                   (general_linear_group(infinite_adele_ring k)) then cnj(fa
                     (group_inv (general_linear_group(infinite_adele_ring k))
                       x)) * Cx(idele_norm k (ring_matrix_det (adele_ring k)
                         (arch_gl_embedding k x)) rpow --md) else Cx(&0)) fb'
                           (\p. (\x:((num->A->bool)#(num->A->bool)->bool)^2^2.
                             if x IN group_carrier (general_linear_group
                               (fraction_ring(adic_completion_ring
                                 (ring_of_integers k) p))) then cnj(fs p
                                   (group_inv (general_linear_group
                                     (fraction_ring(adic_completion_ring
                                       (ring_of_integers k) p))) x)) *
                                         Cx(idele_norm k (ring_matrix_det
                                           (adele_ring k) (finite_gl_embedding
                                             k (local_gl_embedding
                                               (ring_of_integers k) p x))) rpow
                                                 --md) else Cx(&0)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "pr") (LABEL_TAC "u")))) THEN
  EXISTS_TAC
   `\b:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2. if b IN
     group_carrier (general_linear_group (finite_adele_ring(ring_of_integers
       k))) /\ (!p. prime_ideal (ring_of_integers k) p /\ ~(p =
         {ring_0(ring_of_integers k)}) /\ ~(p IN s) ==> ((lambda i j. (b$i$j)
           p):((num->A->bool)#(num->A->bool)->bool)^2^2) IN local_integral_set
             k p)
             then cproduct s
                   (\p. (\x:((num->A->bool)#(num->A->bool)->bool)^2^2. if x IN
                     group_carrier (general_linear_group
                       (fraction_ring(adic_completion_ring (ring_of_integers k)
                         p))) then
                           cnj((fs:(A->bool)->((num->A->bool)#(num->A->bool)->
                             bool)^2^2->complex) p (group_inv
                               (general_linear_group
                                 (fraction_ring(adic_completion_ring
                                   (ring_of_integers k) p))) x)) *
                                     Cx(idele_norm k (ring_matrix_det
                                       (adele_ring k) (finite_gl_embedding k
                                         (local_gl_embedding (ring_of_integers
                                           k) p x))) rpow --md) else Cx(&0))
                                             ((lambda i j. (b$i$j)
                                               p):((num->A->bool)#(num->A->
                                                 bool)->bool)^2^2))
             else Cx(&0)` THEN
  SUBGOAL_THEN
   `!p. p IN s
        ==> is_local_test_fn k p
              (\x:((num->A->bool)#(num->A->bool)->bool)^2^2. if x IN
                group_carrier (general_linear_group
                  (fraction_ring(adic_completion_ring (ring_of_integers k) p)))
                    then
                      cnj((fs:(A->bool)->((num->A->bool)#(num->A->bool)->
                        bool)^2^2->complex) p (group_inv (general_linear_group
                          (fraction_ring(adic_completion_ring (ring_of_integers
                            k) p))) x)) * Cx(idele_norm k (ring_matrix_det
                              (adele_ring k) (finite_gl_embedding k
                                (local_gl_embedding (ring_of_integers k) p x)))
                                  rpow --md) else Cx(&0))`
  (LABEL_TAC "lc") THENL
   [X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN
    USE_THEN "pr" (MP_TAC o SPEC `p:A->bool`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    USE_THEN "u" (MP_TAC o SPEC `p:A->bool` o el 2 o CONJUNCTS o
      GEN_REWRITE_RULE I [is_unit_factorization]) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `p:A->bool`; `md:real`;
      `(fs:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->complex) p`]
        STFC_LOCAL_FLAT_TEST_FN) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  GEN_REWRITE_TAC I [is_unit_factorization] THEN BETA_TAC THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC STFC_ARCH_FLAT_TEST_FACTOR THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "u" (ACCEPT_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [is_unit_factorization]);
    MP_TAC(ISPECL
     [`k:A ring`; `s:(A->bool)->bool`;
      `\p:A->bool. (\x:((num->A->bool)#(num->A->bool)->bool)^2^2. if x IN
        group_carrier (general_linear_group (fraction_ring(adic_completion_ring
          (ring_of_integers k) p))) then
            cnj((fs:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->
              complex) p (group_inv (general_linear_group
                (fraction_ring(adic_completion_ring (ring_of_integers k) p)))
                  x)) * Cx(idele_norm k (ring_matrix_det (adele_ring k)
                    (finite_gl_embedding k (local_gl_embedding
                      (ring_of_integers k) p x))) rpow --md) else Cx(&0))`]
     STFC_FIN_PRODUCT_TEST_FACTOR) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    USE_THEN "lc" ACCEPT_TAC;
    X_GEN_TAC `b:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2` THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `b:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2` THEN
      STRIP_TAC THEN
    SUBGOAL_THEN `~((!p. prime_ideal (ring_of_integers k) p /\ ~(p =
      {ring_0(ring_of_integers k)}) /\ ~(p IN s) ==> ((lambda i j.
        (b:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2$i$j)
          p):((num->A->bool)#(num->A->bool)->bool)^2^2) IN local_integral_set k
            p))` (fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN(MP_TAC o SPEC `p:A->bool`) THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `x:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` THEN DISCH_TAC
        THEN
    MP_TAC(ISPECL
     [`k:A ring`; `s:(A->bool)->bool`; `md:real`; `f:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`;
      `fa:((A->complex)->complex)^2^2->complex`;
        `fb:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2->complex`;
      `fs:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->complex`;
        `x:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`]
            STFC_FLAT_VALUE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[RING_OF_INTEGERS; STFC_PARTS_LAMBDA] THEN
    ASM_SIMP_TAC[STFC_ADELE_PARTS] THEN
    COND_CASES_TAC THEN REWRITE_TAC[COMPLEX_MUL_RZERO] THEN
    AP_TERM_TAC THEN MATCH_MP_TAC CPRODUCT_EQ THEN
    X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN BETA_TAC THEN
    SUBGOAL_THEN `local_at k p (x:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN group_carrier
        (general_linear_group (fraction_ring(adic_completion_ring
          (ring_of_integers k) p)))`
     (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "pr" (MP_TAC o SPEC `p:A->bool`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `p:A->bool`] STFC_LOCAL_FACTS) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o el 7 o CONJUNCTS) THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o SPEC `x:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` o CONJUNCT1) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The flat of a pure test function is one, and the flat of a test function  *)
(* is one (spectrum_flat is conjugate linear).                               *)
(* ------------------------------------------------------------------------- *)

let STFC_FLAT_PURE_TEST_FN = prove
 (`!(k:A ring) s lev s1 md f.
     number_field k /\ cbd_level k s lev /\
     cbd_pure_test_fn k (cbd_ktypes k) lev s1 f
     ==> cbd_pure_test_fn k (cbd_ktypes k) lev s1 (spectrum_flat k md f)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cbd_pure_test_fn] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "lev")
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "pr")
     (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
       (CONJUNCTS_THEN2 (LABEL_TAC "bi")
         (X_CHOOSE_THEN `fa1:((A->complex)->complex)^2^2->complex`
           (X_CHOOSE_THEN `ff1:((A->bool)->(num->A->bool)#
             (num->A->bool)->bool)^2^2->complex`
             (X_CHOOSE_THEN
               `fs1:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->
                 complex`
               (CONJUNCTS_THEN2 (LABEL_TAC "u")
                 (LABEL_TAC "a")))))))))))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s1:(A->bool)->bool`; `md:real`; `f:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`;
    `fa1:((A->complex)->complex)^2^2->complex`;
      `ff1:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2->complex`;
    `fs1:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->complex`]
      STFC_FLAT_UNIT_FACTORIZATION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `ffc:((A->bool)->(num->A->bool)#
    (num->A->bool)->bool)^2^2->complex` (LABEL_TAC "uc")) THEN
  USE_THEN "uc" (fun th ->
    MP_TAC(MATCH_MP STF_UNIT_FACT_CONTINUOUS_COMPACT
     (CONJ (ASSUME `number_field (k:A ring)`) th))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `cpt:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`
       STRIP_ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [EXISTS_TAC `cpt:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool` THEN
       ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `x:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` THEN DISCH_TAC
        THEN
    ASM_CASES_TAC `(x:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN group_carrier
        (general_linear_group(adele_ring k))` THENL
     [ASM_SIMP_TAC[]; ASM_REWRITE_TAC[spectrum_flat]];
    MATCH_MP_TAC STFC_FLAT_BI_INVARIANT THEN
    EXISTS_TAC `s:(A->bool)->bool` THEN ASM_REWRITE_TAC[];
    MAP_EVERY EXISTS_TAC
     [`(\x:((A->complex)->complex)^2^2. if x IN group_carrier
       (general_linear_group(infinite_adele_ring k)) then
         cnj((fa1:((A->complex)->complex)^2^2->complex) (group_inv
           (general_linear_group(infinite_adele_ring k)) x)) * Cx(idele_norm k
             (ring_matrix_det (adele_ring k) (arch_gl_embedding k x)) rpow
               --md) else Cx(&0))`; `ffc:((A->bool)->(num->A->bool)#
                 (num->A->bool)->bool)^2^2->complex`;
      `\p:A->bool. (\x:((num->A->bool)#(num->A->bool)->bool)^2^2. if x IN
        group_carrier (general_linear_group (fraction_ring(adic_completion_ring
          (ring_of_integers k) p))) then
            cnj((fs1:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->
              complex) p (group_inv (general_linear_group
                (fraction_ring(adic_completion_ring (ring_of_integers k) p)))
                  x)) * Cx(idele_norm k (ring_matrix_det (adele_ring k)
                    (finite_gl_embedding k (local_gl_embedding
                      (ring_of_integers k) p x))) rpow --md) else Cx(&0))`]
                        THEN
    CONJ_TAC THENL
     [USE_THEN "uc" ACCEPT_TAC;
      MATCH_MP_TAC STFC_ARCH_FLAT_ALGEBRA THEN ASM_REWRITE_TAC[]]]);;

let STF_FLAT_TEST_FN = prove
 (`!(k:A ring) s lev s1 md f.
     number_field k /\ cbd_level k s lev /\
     cbd_test_fn k (cbd_ktypes k) lev s1 f
     ==> cbd_test_fn k (cbd_ktypes k) lev s1 (spectrum_flat k md f)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cbd_test_fn] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `m:num` (X_CHOOSE_THEN `fj:num->(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`
     (CONJUNCTS_THEN2 (LABEL_TAC "p") SUBST1_TAC))))) THEN
  MAP_EVERY EXISTS_TAC
   [`m:num`; `\j:num. spectrum_flat (k:A ring) md (fj
     j:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex)`] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN BETA_TAC THEN
    MATCH_MP_TAC STFC_FLAT_PURE_TEST_FN THEN
    EXISTS_TAC `s:(A->bool)->bool` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[FUN_EQ_THM; spectrum_flat] THEN X_GEN_TAC
    `x:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` THEN
  COND_CASES_TAC THENL
   [SIMP_TAC[CNJ_VSUM; FINITE_NUMSEG_LT; VSUM_COMPLEX_RMUL];
    REWRITE_TAC[GSYM COMPLEX_VEC_0; VSUM_0]]);;

the_interface := cbd_stf_convolution_saved_interface;;
type_invention_error := cbd_stf_convolution_saved_tie;;
