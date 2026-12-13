(* ========================================================================= *)
(* Langlands-Tunnell, cyclic base change for GL2 by a simple trace formula:  *)
(* volumes, and the comparison of the terms of one class on the two sides of *)
(* the elliptic comparison.                                                  *)
(*                                                                           *)
(* Notation of this header: (k,l) h a cyclic extension of number fields of   *)
(* prime degree n with the generator sg (cbd_cyclic_extension), GL2 of the   *)
(* adeles of k (resp. of l) with the Haar measure chosen by the definitions  *)
(* of FLT/cbd_defs.ml, c an elliptic matrix over k, d a matrix over l whose  *)
(* norm is conjugate to c (is_norm_rep), T = the centralizer of c in GL2 of  *)
(* the adeles of k, T' = the twisted centralizer of d in GL2 of the adeles   *)
(* of l, N = the idelic norm.                                                *)
(*                                                                           *)
(* STATEMENTS PROVED:                                                        *)
(*  ORB_CLASS_VANISH      the lower term over the idelic norms is 0 for a    *)
(*                        class that is not a norm.                          *)
(*  ORB_CLASS_COMPARISON  (with cbd_arch_kind) the upper term of the         *)
(*                        class of d is Cx cst times the lower term of the   *)
(*                        class of c, with cst > 0 the same for all classes: *)
(*                        cst = log(betal/alphal) / (n log(betak/alphak)) *  *)
(*                        r * lam, r the constant of ORB_ADELIC_MATCHING,    *)
(*                        lam the constant of ORBV_NORM_PUSHFORWARD.         *)
(*                                                                           *)
(* THE MAIN STEPS:                                                           *)
(*  ORBV_LOWER   the lower term = (band of T) * INT over u of chi(z) times   *)
(*      the orbital integral at z c, written with one continuous weight.     *)
(*  ORBV_UPPER_DOMAIN_P1   an exact Borel domain om of the principal ideles  *)
(*      of norm one in the ideles of l; compact traces of the supports.      *)
(*  ORBV_UPPER_FOLDED   the upper term = (band of T') * INT over om of       *)
(*      xil(z) times the twisted orbital integral at sg(z) d (PROD_          *)
(*      FUNDAMENTAL_DOMAIN_FOLD for the group of the pairs (w,gq) with       *)
(*      gq d = sg(w) d sg(gq), then ORBV_UPPER_UNFOLD_Z for every z).        *)
(*  ORBV_NORM_PUSHFORWARD   INT over om of F(N z) dz = lam * INT over the    *)
(*      norms of F, for every F measurable there.                            *)
(*  ORBV_UPPER_BAND_COMPARE   for coupled measures the band of T' is         *)
(*      log(betal/alphal) / (n log(betak/alphak)) times the band of T        *)
(*      (transport by the map th of ORBV_UPPER_COUPLED_MAP, and the          *)
(*      logarithmic law ORBV_LOWER_BAND_LOG of the bands).                   *)
(*                                                                           *)
(* CONVENTIONS THAT THE PROOFS USE (FLT/measurespace.ml): the value of       *)
(* a set that is not of finite measure is &0, the integral of a function     *)
(* that is not integrable is vec 0.                                          *)
(*                                                                           *)
(* GENERAL PART (no notion of the trace formula): small facts on             *)
(* integrals (MEASURE_INTEGRAL_RESTRICT_INDICATOR, ...),                     *)
(* FUNDAMENTAL_DOMAIN_EXTEND_INVARIANT_SUBSET,                               *)
(* HAAR_QUOTIENT_INTEGRAL_FUNDAMENTAL_DOMAIN_BAND (the unfolding             *)
(* theorem), MEASURE_INTEGRAL_PARAMETER_FUBINI,                              *)
(* MEASURE_MEASURABLE_PARAMETER_INTEGRAL, PROD_FUNDAMENTAL_DOMAIN_FOLD,      *)
(* EXACT_FUNDAMENTAL_DOMAIN_DISCRETE_SUBGROUP_COMPACT,                       *)
(* PROD_MEASURE_INTEGRABLE_OF_SECTIONS, SCALED_MEASURE_INTEGRAL,             *)
(* RADON_MEASURE_BOREL_SCALED_INTEGRAL, MEASURE_BAND_FUNCTION_LOG,           *)
(* FUNDAMENTAL_DOMAIN_PREIMAGE_ISOMORPHISM, IDELE_NORM_BASECHANGE.           *)
(*                                                                           *)
(* STATEMENTS OF OTHER FILES that the proofs use: ORB_ADELIC_MATCHING,       *)
(* ORB_ADELIC_COUPLED_EXISTS, ORB_ADELIC_VANISH (FLT/cbd_orb_adelic.ml);     *)
(* ORB_TWISTED_CENTRALIZER_ADELE, ORB_TWISTED_CENTRALIZER_FIELD              *)
(* (FLT/cbd_orb_normclass.ml); ADELE_GL2_CENTRALIZER_HAAR_EXISTS and         *)
(* ADELE_GL2_CENTRALIZER_BAND_POS_FINITE (FLT/cbd_orb_torus.ml; of the       *)
(* second only the finiteness of the bands is used); ORB_TWISTED_COMPACT     *)
(* (FLT/cbd_orb_twisted_compact.ml).                                         *)
(*                                                                           *)
(* Loading: the needs lines below (the closure of the definitions,           *)
(* FLT/cbd_defs.ml, first). The file pins the numeral priorities after them  *)
(* and restores the interface at the end; type_invention_error is on for its *)
(* own text.                                                                 *)
(* ========================================================================= *)
(* Pruned for this repository: 137 of 140 theorems of this file are kept.    *)

let cbd_orb_volume_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/cbd_defs.ml";;
type_invention_error := false;;
needs "FLT/idelefundomain.ml";;
type_invention_error := false;;
needs "FLT/twistedsum.ml";;
type_invention_error := false;;
needs "FLT/twistednormclass.ml";;
type_invention_error := false;;
needs "FLT/gl2conjcells.ml";;
type_invention_error := false;;
needs "FLT/quadideles.ml";;
type_invention_error := false;;
needs "FLT/haaropensub.ml";;
type_invention_error := false;;
needs "Library/mat2_algebra.ml";;
(* IDELE_NORM_RING_1, MEASURE_MEASURABLE_RESTRICT_MEASURE.                   *)
type_invention_error := false;;
needs "FLT/spectralcuspintegral.ml";;
(* ORB_ADELIC_MATCHING, ORB_ADELIC_COUPLED_EXISTS, ORB_ADELIC_VANISH (o4).   *)
type_invention_error := false;;
needs "FLT/cbd_orb_adelic.ml";;
(* ORBM_MEASURE_INTEGRABLE_CX.                                               *)
type_invention_error := false;;
needs "FLT/cbd_orb_measure.ml";;
(* ORB_TWISTED_CENTRALIZER_ADELE, ORB_TWISTED_CENTRALIZER_FIELD (o1).        *)
type_invention_error := false;;
needs "FLT/cbd_orb_normclass.ml";;
(* ADELE_GL2_CENTRALIZER_HAAR_EXISTS, ADELE_GL2_CENTRALIZER_BAND_POS_FINITE  *)
(* and the lemma ORBTI_CONTINUOUS_MAP_INTO_IDELE_TOPOLOGY.                   *)
type_invention_error := false;;
needs "FLT/cbd_orb_torus.ml";;
(* ORB_TWISTED_COMPACT.                                                      *)
type_invention_error := false;;
needs "FLT/cbd_orb_twisted_compact.ml";;
(* GROUP_CENTRALIZER_CENTRAL_MUL, GROUP_TWISTED_CENTRALIZER_CENTRAL_LMUL.    *)
type_invention_error := false;;
needs "FLT/cbd_orb_good.ml";;
(* FUNDAMENTAL_DOMAIN_INTEGRAL_EQ.                                           *)
type_invention_error := false;;
needs "FLT/fundomain_unfold.ml";;
type_invention_error := true;;

let cbd_orb_volume_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* The types of an adele of a field on the type A and of one on the type B   *)
(* (abbreviations for this file only: they are removed at its end).          *)

new_type_abbrev("orbv_ak",
 `:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->bool)`);;
new_type_abbrev("orbv_al",
 `:((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->bool)->bool)`);;

(* A labelled assumption that has just been instantiated into the goal must  *)
(* not rewrite its own instance to T: the tactic runs without the labelled   *)
(* assumptions, which are put back afterwards.                               *)

let ORBV_WITHOUT (labs:string list) (tac:tactic) : tactic =
  itlist (fun lab t -> REMOVE_THEN lab (fun th -> t THEN LABEL_TAC lab th))
         labs tac;;
(* ========================================================================= *)
(* PART 1. Integrals over restricted measures, the norm of an integrable     *)
(* function, and the unfolding of an integral over a fundamental domain of   *)
(* a discrete subgroup along a closed subgroup.                              *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Small facts about measure_integral.                                       *)
(* ------------------------------------------------------------------------- *)

let MEASURE_REAL_INTEGRAL_EQ_ON_IMP = prove
 (`!(m:A measure_space) f f2.
        (!x. x IN measure_carrier m ==> f x = f2 x)
        ==> measure_real_integral m f = measure_real_integral m f2`,
  MESON_TAC[MEASURE_REAL_INTEGRAL_EQ_ON]);;

let MEASURE_REAL_INTEGRABLE_EQ_ON_IMP = prove
 (`!(m:A measure_space) f f2.
        (!x. x IN measure_carrier m ==> f x = f2 x) /\
        measure_real_integrable m f
        ==> measure_real_integrable m f2`,
  MESON_TAC[MEASURE_REAL_INTEGRAL_EQ_ON]);;

let MEASURE_INTEGRAL_EQ_ON_IMP = prove
 (`!(m:A measure_space) (f:A->real^N) f2.
        (!x. x IN measure_carrier m ==> f x = f2 x)
        ==> measure_integral m f = measure_integral m f2`,
  MESON_TAC[MEASURE_INTEGRAL_EQ_ON]);;

let MEASURE_INTEGRABLE_EQ_ON_IMP = prove
 (`!(m:A measure_space) (f:A->real^N) f2.
        (!x. x IN measure_carrier m ==> f x = f2 x) /\
        measure_integrable m f
        ==> measure_integrable m f2`,
  MESON_TAC[MEASURE_INTEGRAL_EQ_ON]);;

let MEASURE_INTEGRAL_RESTRICT_INDICATOR = prove
 (`!(m:A measure_space) e (f:A->real^N).
        e IN measure_sets m
        ==> (measure_integrable (restrict_measure m e) f <=>
             measure_integrable m (\x. if x IN e then f x else vec 0)) /\
            measure_integral (restrict_measure m e) f =
            measure_integral m (\x. if x IN e then f x else vec 0)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!i. (measure_real_integrable (restrict_measure m e)
           (\x:A. (f:A->real^N) x$i) <=>
         measure_real_integrable m (\x. if x IN e then f x$i else &0)) /\
        measure_real_integral (restrict_measure m e) (\x. f x$i) =
        measure_real_integral m (\x. if x IN e then f x$i else &0)`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`m:A measure_space`; `e:A->bool`;
                   `\x:A. (f:A->real^N) x$i`]
      MEASURE_REAL_INTEGRAL_RESTRICT) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[measure_integral; measure_integrable; COND_COMPONENT;
                  VEC_COMPONENT]);;

let MEASURE_MEASURABLE_COMPLEX_MUL_CX = prove
 (`!(m:A measure_space) (f:A->complex) (w:A->real).
        measure_measurable m f /\ measure_measurable m (lift o w)
        ==> measure_measurable m (\x. f x * Cx(w x))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`m:A measure_space`;
    `\x:A. pastecart ((f:A->complex) x) ((lift o (w:A->real)) x)`;
    `\v:real^(2,1)finite_sum. fstcart v * Cx(drop(sndcart v))`]
    MEASURE_MEASURABLE_COMPOSE_CONTINUOUS) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC MEASURE_MEASURABLE_PASTECART THEN
      ASM_REWRITE_TAC[ETA_AX];
      GEN_TAC THEN MATCH_MP_TAC CONTINUOUS_COMPLEX_MUL THEN
      REWRITE_TAC[ETA_AX] THEN CONJ_TAC THENL
       [SIMP_TAC[LINEAR_CONTINUOUS_AT; LINEAR_FSTCART];
        MATCH_MP_TAC LINEAR_CONTINUOUS_AT THEN
        REWRITE_TAC[linear; SNDCART_ADD; SNDCART_CMUL; DROP_ADD; DROP_CMUL;
                    CX_ADD; COMPLEX_CMUL; CX_MUL]]];
    REWRITE_TAC[o_DEF; FSTCART_PASTECART; SNDCART_PASTECART; LIFT_DROP]]);;

let MEASURE_MEASURABLE_LIFT_NORM = prove
 (`!(m:A measure_space) (f:A->real^N).
        measure_measurable m f
        ==> measure_measurable m (lift o (\x. norm(f x)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`m:A measure_space`; `f:A->real^N`;
                 `\y:real^N. lift(norm y)`]
    MEASURE_MEASURABLE_COMPOSE_CONTINUOUS) THEN
  ASM_REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[REWRITE_RULE[o_DEF] CONTINUOUS_AT_LIFT_NORM]);;

let MEASURE_INTEGRABLE_IMP_NORM_INTEGRABLE = prove
 (`!(m:A measure_space) (f:A->complex).
        measure_integrable m f
        ==> measure_measurable m f /\
            measure_real_integrable m (\x. norm(f x))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `measure_real_integrable m (\x:A. Re((f:A->complex) x)) /\
    measure_real_integrable m (\x. Im(f x))`
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [measure_integrable]) THEN
    REWRITE_TAC[DIMINDEX_2; FORALL_2; GSYM RE_DEF; GSYM IM_DEF];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!t. {x:A | x IN measure_carrier m /\ t < Re((f:A->complex) x)} IN
         measure_sets m) /\
    (!t. {x:A | x IN measure_carrier m /\ t < Im((f:A->complex) x)} IN
         measure_sets m)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`m:A measure_space`; `\x:A. Re((f:A->complex) x)`]
        MEASURE_MEASURABLE_REAL);
      MP_TAC(ISPECL [`m:A measure_space`; `\x:A. Im((f:A->complex) x)`]
        MEASURE_MEASURABLE_REAL)] THEN
    REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
    MATCH_MP_TAC MEASURE_REAL_INTEGRABLE_IMP_MEASURABLE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `measure_measurable m (f:A->complex)` ASSUME_TAC THENL
   [REWRITE_TAC[MEASURE_MEASURABLE_COMPONENTWISE; DIMINDEX_2] THEN
    MAP_EVERY X_GEN_TAC [`i:num`; `t:real`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `i = 1 \/ i = 2` STRIP_ASSUME_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[GSYM RE_DEF; GSYM IM_DEF];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`m:A measure_space`; `\x:A. norm((f:A->complex) x)`;
                 `\x:A. abs(Re((f:A->complex) x)) + abs(Im(f x))`]
    MEASURE_REAL_INTEGRABLE_POS_MONO) THEN
  REWRITE_TAC[NORM_POS_LE; COMPLEX_NORM_LE_RE_IM] THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN CONJ_TAC THENL
   [MATCH_MP_TAC MEASURE_MEASURABLE_LIFT_NORM THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`m:A measure_space`; `\x:A. abs(Re((f:A->complex) x))`;
                 `\x:A. abs(Im((f:A->complex) x))`]
    MEASURE_REAL_INTEGRAL_ADD) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  MP_TAC(ISPECL [`m:A measure_space`; `\x:A. Re((f:A->complex) x)`]
    MEASURE_REAL_INTEGRABLE_ABS_EQ) THEN
  MP_TAC(ISPECL [`m:A measure_space`; `\x:A. Im((f:A->complex) x)`]
    MEASURE_REAL_INTEGRABLE_ABS_EQ) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

let MEASURE_REAL_INTEGRABLE_INDICATOR_IMP_FINITE = prove
 (`!(m:A measure_space) e c.
        &0 < c /\ e SUBSET measure_carrier m /\
        measure_real_integrable m (\x. if x IN e then c else &0)
        ==> e IN measure_finite m`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`m:A measure_space`; `\x:A. if x IN e then c else &0`]
    MEASURE_REAL_INTEGRABLE_POS) THEN
  ANTS_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[] THEN COND_CASES_TAC THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `c / &2` o CONJUNCT1 o CONJUNCT2) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `x:A` THEN
  ASM_CASES_TAC `(x:A) IN e` THEN ASM_REWRITE_TAC[] THENL
   [CONJ_TAC THENL [ASM SET_TAC[]; ASM_REAL_ARITH_TAC];
    REWRITE_TAC[DE_MORGAN_THM] THEN DISJ2_TAC THEN ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* A set that is stable under a subgroup is stable in both directions.       *)
(* ------------------------------------------------------------------------- *)

let SUBGROUP_STABLE_SET_IFF = prove
 (`!(G:A group) gam (sl:A->bool).
        gam subgroup_of G /\
        (!z x. z IN gam /\ x IN sl ==> group_mul G z x IN sl)
        ==> !z x. z IN gam /\ x IN group_carrier G
                  ==> (group_mul G z x IN sl <=> x IN sl)`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL [DISCH_TAC; ASM_MESON_TAC[]] THEN
  SUBGOAL_THEN `(z:A) IN group_carrier G /\ group_inv G z IN gam`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `x:A = group_mul G (group_inv G z) (group_mul G z x)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV; GROUP_MUL_LID];
    ASM_MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* A fundamental domain of a discrete subgroup for the Haar measure          *)
(* restricted to a stable measurable set extends to a fundamental domain of  *)
(* the whole group: outside the set take an exact Borel domain.              *)
(* ------------------------------------------------------------------------- *)

let FUNDAMENTAL_DOMAIN_EXTEND_INVARIANT_SUBSET = prove
 (`!(G:A group) top m gam (sl:A->bool) s.
        haar_measure G top m /\ second_countable top /\
        gam subgroup_of G /\
        (?v. open_in top v /\ v INTER gam = {group_id G}) /\
        sl IN measure_sets m /\
        (!z x. z IN gam /\ x IN sl ==> group_mul G z x IN sl) /\
        s SUBSET sl /\
        fundamental_domain gam (group_mul G) (restrict_measure m sl) s
        ==> ?s0. fundamental_domain gam (group_mul G) m s0 /\
                 s0 INTER sl = s`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN
   `topological_group (G:A group) top /\
    radon_measure top (m:A measure_space) /\
    left_invariant_measure G m`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[haar_measure]; ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_carrier (m:A measure_space) = group_carrier (G:A group)`
  ASSUME_TAC THENL [ASM_MESON_TAC[left_invariant_measure]; ALL_TAC] THEN
  SUBGOAL_THEN `!u:A->bool. borel_in top u ==> u IN measure_sets m`
  (LABEL_TAC "bor") THENL [ASM_SMT_TAC[radon_measure]; ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `top:A topology`; `gam:A->bool`]
    EXACT_FUNDAMENTAL_DOMAIN_DISCRETE_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:A->bool` (CONJUNCTS_THEN2
    MP_TAC (LABEL_TAC "uniq"))) THEN
  DISCH_THEN(fun th ->
    SUBGOAL_THEN `(d:A->bool) IN measure_sets m` ASSUME_TAC THENL
     [MP_TAC th THEN STRIP_TAC THEN
      USE_THEN "bor" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC BOREL_IN_UNIONS THEN
      REWRITE_TAC[SIMPLE_IMAGE; FORALL_IN_IMAGE; IN_UNIV] THEN
      SIMP_TAC[COUNTABLE_IMAGE; NUM_COUNTABLE] THEN GEN_TAC THEN
      MATCH_MP_TAC BOREL_IN_DIFF THEN ASM_SIMP_TAC[OPEN_IMP_BOREL_IN];
      ALL_TAC]) THEN
  MP_TAC(ISPECL [`m:A measure_space`; `sl:A->bool`] RESTRICT_MEASURE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(s:A->bool) IN measure_sets m /\
    measure_ae (restrict_measure m sl)
      (\x:A. ?z. z IN gam /\ group_mul G z x IN s) /\
    (!z w. z IN gam /\ w IN gam /\ ~(z = w)
           ==> measure_null (restrict_measure m sl)
                 (IMAGE (group_mul G z) s INTER
                  IMAGE (group_mul (G:A group) w) s))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `fundamental_domain gam (group_mul (G:A group))
        (restrict_measure m sl) s` THEN
    ASM_REWRITE_TAC[fundamental_domain; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(s:A->bool) SUBSET group_carrier G /\ sl SUBSET group_carrier G /\
    (d:A->bool) SUBSET group_carrier G /\ gam SUBSET group_carrier G`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`m:A measure_space`; `s:A->bool`]
        MEASURE_SETS_SUBSET_CARRIER);
      MP_TAC(ISPECL [`m:A measure_space`; `sl:A->bool`]
        MEASURE_SETS_SUBSET_CARRIER);
      MP_TAC(ISPECL [`m:A measure_space`; `d:A->bool`]
        MEASURE_SETS_SUBSET_CARRIER);
      MP_TAC(ISPECL [`G:A group`; `gam:A->bool`] SUBGROUP_OF_IMP_SUBSET)] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `gam:A->bool`; `sl:A->bool`]
    SUBGROUP_STABLE_SET_IFF) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "inv2") THEN
  EXISTS_TAC `s UNION (d DIFF sl):A->bool` THEN
  CONJ_TAC THENL
   [ALL_TAC; UNDISCH_TAC `(s:A->bool) SUBSET sl` THEN SET_TAC[]] THEN
  REWRITE_TAC[fundamental_domain] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC MEASURE_SETS_UNION THEN ASM_SIMP_TAC[MEASURE_SETS_DIFF];
    UNDISCH_TAC
     `measure_ae (restrict_measure m sl)
        (\x:A. ?z. z IN gam /\ group_mul G z x IN s)` THEN
    ASM_SIMP_TAC[measure_ae; MEASURE_NULL_RESTRICT] THEN
    DISCH_THEN(X_CHOOSE_THEN `n:A->bool` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `n:A->bool` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `x:A` THEN STRIP_TAC THEN
    ASM_CASES_TAC `(x:A) IN sl` THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `x:A`) THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC MONO_EXISTS THEN SIMP_TAC[IN_UNION];
      USE_THEN "uniq" (MP_TAC o SPEC `x:A`) THEN
      ORBV_WITHOUT ["uniq"]
     (ASM_REWRITE_TAC[EXISTS_UNIQUE_THM]) THEN
      DISCH_THEN(X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC o CONJUNCT1) THEN
      EXISTS_TAC `z:A` THEN ASM_REWRITE_TAC[IN_UNION; IN_DIFF] THEN
      DISJ2_TAC THEN
      USE_THEN "inv2" (MP_TAC o SPECL [`z:A`; `x:A`]) THEN
      ORBV_WITHOUT ["inv2"]
     (ASM_REWRITE_TAC[]) THEN ASM_MESON_TAC[]];
    MAP_EVERY X_GEN_TAC [`z:A`; `w:A`] THEN STRIP_TAC THEN
    MATCH_MP_TAC MEASURE_NULL_SUBSET THEN
    EXISTS_TAC
     `IMAGE (group_mul G z) s INTER IMAGE (group_mul (G:A group) w) s` THEN
    CONJ_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPECL [`z:A`; `w:A`] o check (fun th ->
        can (find_term (fun t -> is_const t &&
                                 fst(dest_const t) = "measure_null"))
            (concl th))) THEN
      ASM_SIMP_TAC[MEASURE_NULL_RESTRICT];
      ALL_TAC] THEN
    SUBGOAL_THEN `(z:A) IN group_carrier G /\ w IN group_carrier G`
    STRIP_ASSUME_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`(z:A) IN gam`; `(w:A) IN gam`;
        `(gam:A->bool) SUBSET group_carrier G`] THEN
      SET_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[SUBSET; IN_INTER; IN_IMAGE; IN_UNION; IN_DIFF] THEN
    X_GEN_TAC `y:A` THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `a:A` (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))
     (X_CHOOSE_THEN `c:A` (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))) THEN
    SUBGOAL_THEN `(a:A) IN group_carrier G /\ c IN group_carrier G`
    STRIP_ASSUME_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`(a:A) IN s \/ a IN d /\ ~(a IN sl)`;
        `(c:A) IN s \/ c IN d /\ ~(c IN sl)`;
        `(s:A->bool) SUBSET group_carrier G`;
        `(d:A->bool) SUBSET group_carrier G`] THEN
      SET_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `((a:A) IN sl <=> c IN sl)` ASSUME_TAC THENL
     [USE_THEN "inv2" (fun th ->
        MP_TAC(SPECL [`z:A`; `a:A`] th) THEN
        MP_TAC(SPECL [`w:A`; `c:A`] th)) THEN
      ORBV_WITHOUT ["inv2"]
     (ASM_REWRITE_TAC[]) THEN
      UNDISCH_TAC `y:A = group_mul G w c` THEN
      UNDISCH_TAC `y:A = group_mul G z a` THEN MESON_TAC[];
      ALL_TAC] THEN
    ASM_CASES_TAC `(a:A) IN sl` THENL
     [SUBGOAL_THEN `(a:A) IN s /\ c IN s` STRIP_ASSUME_TAC THENL
       [MAP_EVERY UNDISCH_TAC
         [`(a:A) IN s \/ a IN d /\ ~(a IN sl)`;
          `(c:A) IN s \/ c IN d /\ ~(c IN sl)`;
          `(a:A) IN sl <=> c IN sl`; `(a:A) IN sl`] THEN
        MESON_TAC[];
        MAP_EVERY UNDISCH_TAC
         [`(a:A) IN s`; `(c:A) IN s`; `y:A = group_mul G w c`;
          `y:A = group_mul G z a`] THEN
        MESON_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN `(a:A) IN d /\ c IN d` STRIP_ASSUME_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`(a:A) IN s \/ a IN d /\ ~(a IN sl)`;
        `(c:A) IN s \/ c IN d /\ ~(c IN sl)`;
        `(a:A) IN sl <=> c IN sl`; `~((a:A) IN sl)`;
        `(s:A->bool) SUBSET sl`] THEN
      SET_TAC[];
      ALL_TAC] THEN
    USE_THEN "uniq" (MP_TAC o SPEC `a:A`) THEN
    ORBV_WITHOUT ["uniq"]
     (ASM_REWRITE_TAC[EXISTS_UNIQUE_THM]) THEN
    DISCH_THEN(MP_TAC o SPECL
     [`group_id G:A`; `group_mul G (group_inv G w) z:A`] o CONJUNCT2) THEN
    SUBGOAL_THEN
     `group_mul G (group_mul G (group_inv G w) z) a:A = c`
    ASSUME_TAC THENL
     [SUBGOAL_THEN `group_mul G z a:A = group_mul G w c` MP_TAC THENL
       [UNDISCH_TAC `y:A = group_mul G w c` THEN
        UNDISCH_TAC `y:A = group_mul G z a` THEN MESON_TAC[];
        ALL_TAC] THEN
      ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV] THEN
      DISCH_THEN SUBST1_TAC THEN
      ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV;
                   GROUP_MUL_LID];
      ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_MUL_LID; IN_SUBGROUP_ID; IN_SUBGROUP_MUL;
                 IN_SUBGROUP_INV] THEN
    DISCH_THEN(MP_TAC o AP_TERM `group_mul G w:A->A`) THEN
    ASM_SIMP_TAC[GROUP_MUL_RID; GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV;
                 GROUP_MUL_LID] THEN
    UNDISCH_TAC `~(z:A = w)` THEN MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The two inner integrals of the unfolding theorem.                         *)
(* ------------------------------------------------------------------------- *)

let ORBV_INNER_BAND = prove
 (`!(G:A group) hs (mh:A measure_space) t (sl:A->bool) (f:A->complex) x0 b.
        hs SUBSET group_carrier G /\ measure_carrier mh = hs /\
        t IN measure_sets mh /\ x0 IN group_carrier G /\
        (!y. y IN hs ==> f(group_mul G y x0) = f x0) /\
        t INTER {y | y IN hs /\ group_mul G y x0 IN sl} IN
        measure_finite mh /\
        measure_value mh
          (t INTER {y | y IN hs /\ group_mul G y x0 IN sl}) = b
        ==> measure_real_integrable (restrict_measure mh t)
              (\y. norm(f(group_mul G y x0) *
                        Cx(if group_mul G y x0 IN sl then &1 else &0))) /\
            measure_real_integral (restrict_measure mh t)
              (\y. norm(f(group_mul G y x0) *
                        Cx(if group_mul G y x0 IN sl then &1 else &0))) =
            norm(f x0) * b /\
            measure_integrable (restrict_measure mh t)
              (\y. f(group_mul G y x0) *
                   Cx(if group_mul G y x0 IN sl then &1 else &0)) /\
            measure_integral (restrict_measure mh t)
              (\y. f(group_mul G y x0) *
                   Cx(if group_mul G y x0 IN sl then &1 else &0)) =
            f x0 * Cx b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `e = {y:A | y IN hs /\ group_mul G y x0 IN sl}` THEN
  SUBGOAL_THEN `(t:A->bool) SUBSET hs` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`mh:A measure_space`; `t:A->bool`]
      MEASURE_SETS_SUBSET_CARRIER) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`mh:A measure_space`; `t:A->bool`] RESTRICT_MEASURE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `measure_real_integrable (restrict_measure mh t)
      (\y:A. if y IN e then &1 else &0) /\
    measure_real_integral (restrict_measure mh t)
      (\y:A. if y IN e then &1 else &0) = b`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`restrict_measure (mh:A measure_space) t`;
                   `t INTER e:A->bool`; `&1`]
      MEASURE_REAL_INTEGRAL_INDICATOR_CONST) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; INTER_SUBSET; REAL_MUL_LID] THEN
    MATCH_MP_TAC EQ_IMP THEN
    MP_TAC(ISPECL [`restrict_measure (mh:A measure_space) t`;
                   `\y:A. if y IN t INTER e then &1 else &0`;
                   `\y:A. if y IN e then &1 else &0`]
      MEASURE_REAL_INTEGRAL_EQ_ON) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [SIMP_TAC[IN_INTER]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC SUBST1_TAC) THEN REFL_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y:A. y IN t
          ==> f(group_mul G y x0) *
              Cx(if group_mul G y x0 IN sl then &1 else &0) =
              (f:A->complex) x0 * Cx(if y IN e then &1 else &0)`
  ASSUME_TAC THENL
   [X_GEN_TAC `y:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(y:A) IN hs` ASSUME_TAC THENL
     [UNDISCH_TAC `(y:A) IN t` THEN UNDISCH_TAC `(t:A->bool) SUBSET hs` THEN
      SET_TAC[];
      ALL_TAC] THEN
    EXPAND_TAC "e" THEN ASM_SIMP_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`restrict_measure (mh:A measure_space) t`;
                 `\y:A. if y IN e then &1 else &0`; `norm((f:A->complex) x0)`]
    MEASURE_REAL_INTEGRAL_LMUL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`restrict_measure (mh:A measure_space) t`;
                 `\y:A. norm((f:A->complex)(group_mul G y x0) *
                             Cx(if group_mul G y x0 IN sl then &1 else &0))`;
                 `\y:A. norm((f:A->complex) x0) *
                        (if y IN e then &1 else &0)`]
    MEASURE_REAL_INTEGRAL_EQ_ON) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `y:A` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX] THEN
    AP_TERM_TAC THEN COND_CASES_TAC THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`restrict_measure (mh:A measure_space) t`;
                 `\y:A. Cx(if y IN e then &1 else &0)`; `(f:A->complex) x0`]
    MEASURE_INTEGRAL_COMPLEX_LMUL) THEN
  ASM_REWRITE_TAC[ORBM_MEASURE_INTEGRABLE_CX; MEASURE_INTEGRAL_CX] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`restrict_measure (mh:A measure_space) t`;
                 `\y:A. (f:A->complex)(group_mul G y x0) *
                        Cx(if group_mul G y x0 IN sl then &1 else &0)`;
                 `\y:A. (f:A->complex) x0 * Cx(if y IN e then &1 else &0)`]
    MEASURE_INTEGRAL_EQ_ON) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN ASM_REWRITE_TAC[]);;

let ORBV_INNER_WEIGHT = prove
 (`!(G:A group) hs (mh:A measure_space) (f:A->complex) (wt:A->real) x0.
        hs SUBSET group_carrier G /\ measure_carrier mh = hs /\
        x0 IN group_carrier G /\
        (!y. y IN hs ==> f(group_mul G y x0) = f x0) /\
        (~(f x0 = Cx(&0))
         ==> measure_real_integrable mh (\y. wt(group_mul G y x0)) /\
             measure_real_integral mh (\y. wt(group_mul G y x0)) = &1)
        ==> measure_real_integral mh
              (\y. norm(f(group_mul G y x0)) * wt(group_mul G y x0)) =
            norm(f x0) /\
            measure_integral mh
              (\y. f(group_mul G y x0) * Cx(wt(group_mul G y x0))) = f x0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `(f:A->complex) x0 = Cx(&0)` THENL
   [MP_TAC(ISPECL [`mh:A measure_space`;
                   `\y:A. norm((f:A->complex)(group_mul G y x0)) *
                          wt(group_mul G y x0)`]
      MEASURE_REAL_INTEGRAL_ZERO_ON) THEN
    MP_TAC(ISPECL [`mh:A measure_space`;
                   `\y:A. (f:A->complex)(group_mul G y x0) *
                          Cx(wt(group_mul G y x0))`]
      MEASURE_INTEGRAL_ZERO_ON) THEN
    ASM_SIMP_TAC[COMPLEX_NORM_CX; REAL_ABS_NUM; REAL_MUL_LZERO;
                 COMPLEX_MUL_LZERO; COMPLEX_VEC_0];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`mh:A measure_space`; `\y:A. (wt:A->real)(group_mul G y
     x0)`;
                   `norm((f:A->complex) x0)`]
      MEASURE_REAL_INTEGRAL_LMUL) THEN
    ASM_REWRITE_TAC[REAL_MUL_RID] THEN
    DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
    MATCH_MP_TAC MEASURE_REAL_INTEGRAL_EQ_ON_IMP THEN
    ASM_SIMP_TAC[];
    MP_TAC(ISPECL [`mh:A measure_space`;
                   `\y:A. Cx((wt:A->real)(group_mul G y x0))`;
                   `(f:A->complex) x0`]
      MEASURE_INTEGRAL_COMPLEX_LMUL) THEN
    ASM_REWRITE_TAC[ORBM_MEASURE_INTEGRABLE_CX; MEASURE_INTEGRAL_CX;
                    COMPLEX_MUL_RID] THEN
    DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
    MATCH_MP_TAC MEASURE_INTEGRAL_EQ_ON_IMP THEN
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* THE UNFOLDING THEOREM.                                                    *)
(* ------------------------------------------------------------------------- *)

let HAAR_QUOTIENT_INTEGRAL_FUNDAMENTAL_DOMAIN_BAND = prove
 (`!(G:A group) top m hs mh gam (sl:A->bool) s t (f:A->complex) (wt:A->real)
    fin b.
        haar_measure G top m /\ second_countable top /\
        hs subgroup_of G /\ closed_in top hs /\
        haar_measure (subgroup_generated G hs) (subtopology top hs) mh /\
        right_invariant_measure (subgroup_generated G hs) mh /\
        gam subgroup_of G /\ gam SUBSET hs /\ COUNTABLE gam /\
        (?v. open_in top v /\ v INTER gam = {group_id G}) /\
        sl IN measure_sets m /\
        (!z x. z IN gam /\ x IN sl ==> group_mul G z x IN sl) /\
        s SUBSET sl /\
        fundamental_domain gam (group_mul G) (restrict_measure m sl) s /\
        fundamental_domain gam (group_mul G) mh t /\
        measure_measurable m f /\
        (!y x. y IN hs /\ x IN group_carrier G
               ==> f(group_mul G y x) = f x) /\
        (!x. x IN group_carrier G
             ==> (t INTER {y | y IN hs /\ group_mul G y x IN sl} IN
                  measure_finite mh <=> fin) /\
                 measure_value mh
                   (t INTER {y | y IN hs /\ group_mul G y x IN sl}) = b) /\
        measure_measurable m (lift o wt) /\
        (!x. x IN group_carrier G ==> &0 <= wt x) /\
        (!x. x IN group_carrier G /\ ~(f x = Cx(&0))
             ==> measure_real_integrable mh (\y. wt(group_mul G y x)) /\
                 measure_real_integral mh (\y. wt(group_mul G y x)) = &1) /\
        measure_real_integrable m (\x. norm(f x) * wt x)
        ==> measure_integral (restrict_measure m s) f =
            Cx b * measure_integral m (\x. f x * Cx(wt x))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (l,th) -> LABEL_TAC l th)
     (zip ["haar"; "sc"; "hsub"; "hcl"; "hmh"; "rinv"; "gsub"; "ginh";
           "gcount"; "disc"; "slm"; "slinv"; "ssub"; "fds"; "fdt"; "fmeas";
           "finv"; "band"; "wmeas"; "wpos"; "wone"; "fwint"]
          (CONJUNCTS th))) THEN
  ABBREV_TAC `qm = haar_quotient_measure (G:A group) top m hs mh` THEN
  ABBREV_TAC
   `fs = \x:A. (f:A->complex) x * Cx(if x IN sl then &1 else &0)` THEN
  SUBGOAL_THEN
   `measure_carrier (m:A measure_space) = group_carrier (G:A group)`
  (LABEL_TAC "cm") THENL
   [USE_THEN "haar" MP_TAC THEN
    REWRITE_TAC[haar_measure; left_invariant_measure] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `measure_carrier (mh:A measure_space) = hs`
  (LABEL_TAC "cmh") THENL
   [USE_THEN "hmh" MP_TAC THEN
    REWRITE_TAC[haar_measure; left_invariant_measure] THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(hs:A->bool) SUBSET group_carrier G /\ gam SUBSET group_carrier G`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC SUBGROUP_OF_IMP_SUBSET THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(t:A->bool) IN measure_sets mh` (LABEL_TAC "tm") THENL
   [USE_THEN "fdt" MP_TAC THEN SIMP_TAC[fundamental_domain]; ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `gam:A->bool`; `sl:A->bool`]
    SUBGROUP_STABLE_SET_IFF) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "inv2") THEN
  (* the extension of the domain *)
  MP_TAC(ISPECL [`G:A group`; `top:A topology`; `m:A measure_space`;
                 `gam:A->bool`; `sl:A->bool`; `s:A->bool`]
    FUNDAMENTAL_DOMAIN_EXTEND_INVARIANT_SUBSET) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `s0:A->bool`
   (CONJUNCTS_THEN2 (LABEL_TAC "fd0") (LABEL_TAC "s0s"))) THEN
  SUBGOAL_THEN `(s0:A->bool) IN measure_sets m /\ s IN measure_sets m`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [USE_THEN "fd0" MP_TAC THEN SIMP_TAC[fundamental_domain];
      USE_THEN "fds" MP_TAC THEN
      ORBV_WITHOUT ["fds"]
     (ASM_SIMP_TAC[fundamental_domain; RESTRICT_MEASURE; IN_ELIM_THM])];
    ALL_TAC] THEN
  (* the cut-off function *)
  SUBGOAL_THEN `measure_measurable m (fs:A->complex)` (LABEL_TAC "fsm") THENL
   [EXPAND_TAC "fs" THEN MATCH_MP_TAC MEASURE_MEASURABLE_COMPLEX_MUL_CX THEN
    ASM_SIMP_TAC[MEASURE_MEASURABLE_REAL_INDICATOR];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y x:A. y IN gam /\ x IN group_carrier G
            ==> (fs:A->complex)(group_mul G y x) = fs x`
  (LABEL_TAC "fsinv") THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "fs" THEN REWRITE_TAC[] THEN
    USE_THEN "inv2" (MP_TAC o SPECL [`y:A`; `x:A`]) THEN
    USE_THEN "finv" (MP_TAC o SPECL [`y:A`; `x:A`]) THEN
    ORBV_WITHOUT ["inv2"; "finv"]
     (ASM_REWRITE_TAC[]) THEN
    ANTS_TAC THENL
     [UNDISCH_TAC `(y:A) IN gam` THEN
      UNDISCH_TAC `(gam:A->bool) SUBSET hs` THEN SET_TAC[];
      SIMP_TAC[]];
    ALL_TAC] THEN
  (* the integral over s is the integral of the cut-off over s0 *)
  SUBGOAL_THEN
   `(\x:A. if x IN s0 then (fs:A->complex) x else vec 0) =
    (\x. if x IN s then f x else vec 0)`
  (LABEL_TAC "cut") THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:A` THEN EXPAND_TAC "fs" THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN `((x:A) IN s <=> x IN s0 /\ x IN sl)` SUBST1_TAC THENL
     [USE_THEN "s0s" MP_TAC THEN SET_TAC[]; ALL_TAC] THEN
    ASM_CASES_TAC `(x:A) IN s0` THEN ASM_REWRITE_TAC[] THEN
    COND_CASES_TAC THEN
    REWRITE_TAC[COMPLEX_MUL_RID; COMPLEX_MUL_RZERO; COMPLEX_VEC_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(measure_integrable (restrict_measure m s) (f:A->complex) <=>
     measure_integrable (restrict_measure m s0) (fs:A->complex)) /\
    measure_integral (restrict_measure m s) (f:A->complex) =
    measure_integral (restrict_measure m s0) (fs:A->complex)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[MEASURE_INTEGRAL_RESTRICT_INDICATOR]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  (* the carrier of the quotient measure *)
  SUBGOAL_THEN
   `!q:A->bool. q IN measure_carrier qm ==> CHOICE q IN group_carrier G`
  (LABEL_TAC "chq") THENL
   [EXPAND_TAC "qm" THEN
    MP_TAC(ISPECL [`G:A group`; `top:A topology`; `m:A measure_space`;
                   `hs:A->bool`; `mh:A measure_space`]
      HAAR_QUOTIENT_MEASURE_CARRIER) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    X_GEN_TAC `q:A->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`G:A group`; `hs:A->bool`; `q:A->bool`]
      RIGHT_COSET_CHOICE_IMAGE) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x0:A. x0 IN group_carrier G
           ==> !y. y IN hs ==> (f:A->complex)(group_mul G y x0) = f x0`
  (LABEL_TAC "finv1") THENL
   [REPEAT STRIP_TAC THEN USE_THEN "finv" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `fin:bool` THENL
   [(* ---- the band has finite measure ---- *)
    USE_THEN "band" MP_TAC THEN ORBV_WITHOUT ["band"]
     (ASM_REWRITE_TAC[]) THEN
    DISCH_THEN(LABEL_TAC "bandf") THEN
    SUBGOAL_THEN
     `!q:A->bool.
        q IN measure_carrier qm
        ==> measure_real_integrable (restrict_measure mh t)
              (\y. norm((fs:A->complex)(group_mul G y (CHOICE q)))) /\
            measure_real_integral (restrict_measure mh t)
              (\y. norm(fs(group_mul G y (CHOICE q)))) =
            norm((f:A->complex)(CHOICE q)) * b /\
            measure_integrable (restrict_measure mh t)
              (\y. fs(group_mul G y (CHOICE q))) /\
            measure_integral (restrict_measure mh t)
              (\y. fs(group_mul G y (CHOICE q))) =
            f(CHOICE q) * Cx b`
    (LABEL_TAC "inn") THENL
     [X_GEN_TAC `q:A->bool` THEN DISCH_TAC THEN
      EXPAND_TAC "fs" THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC ORBV_INNER_BAND THEN EXISTS_TAC `hs:A->bool` THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!q:A->bool.
        q IN measure_carrier qm
        ==> measure_real_integral mh
              (\y. norm((f:A->complex)(group_mul G y (CHOICE q))) *
                   wt(group_mul G y (CHOICE q))) =
            norm(f(CHOICE q)) /\
            measure_integral mh
              (\y. f(group_mul G y (CHOICE q)) *
                   Cx(wt(group_mul G y (CHOICE q)))) = f(CHOICE q)`
    (LABEL_TAC "inw") THENL
     [X_GEN_TAC `q:A->bool` THEN DISCH_TAC THEN
      MATCH_MP_TAC ORBV_INNER_WEIGHT THEN EXISTS_TAC `hs:A->bool` THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    (* HAAR_QUOTIENT_INTEGRAL_ITERATED for norm(f) wt *)
    MP_TAC(BETA_RULE(ISPECL
     [`G:A group`; `top:A topology`; `m:A measure_space`; `hs:A->bool`;
      `mh:A measure_space`; `\x:A. norm((f:A->complex) x) * wt x`]
      HAAR_QUOTIENT_INTEGRAL_ITERATED)) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC MEASURE_REAL_INTEGRABLE_IMP_MEASURABLE THEN
        ASM_REWRITE_TAC[];
        REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN
        ASM_SIMP_TAC[NORM_POS_LE]];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT1) THEN
    DISCH_THEN(fun th ->
      SUBGOAL_THEN
       `measure_real_integrable qm
          (\q:A->bool. norm((f:A->complex)(CHOICE q)))`
      (LABEL_TAC "nq") THENL
       [MP_TAC th THEN
        MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] MEASURE_REAL_INTEGRABLE_EQ_ON_IMP)
        THEN ASM_SIMP_TAC[];
        ALL_TAC]) THEN
    (* HAAR_QUOTIENT_INTEGRAL_ITERATED_DOMAINS for the norm of the cut-off *)
    MP_TAC(BETA_RULE(ISPECL
     [`G:A group`; `top:A topology`; `m:A measure_space`; `hs:A->bool`;
      `mh:A measure_space`; `gam:A->bool`;
      `\x:A. norm((fs:A->complex) x)`; `s0:A->bool`; `t:A->bool`]
      HAAR_QUOTIENT_INTEGRAL_ITERATED_DOMAINS)) THEN
    ASM_REWRITE_TAC[NORM_POS_LE] THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC MEASURE_MEASURABLE_LIFT_NORM THEN ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    SUBGOAL_THEN
     `measure_ae qm
       (\q:A->bool. measure_real_integrable (restrict_measure mh t)
          (\x. norm((fs:A->complex)(group_mul G x (CHOICE q))))) /\
      measure_real_integrable qm
       (\q:A->bool. measure_real_integral (restrict_measure mh t)
          (\x. norm((fs:A->complex)(group_mul G x (CHOICE q)))))`
    (fun th -> REWRITE_TAC[th]) THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC MEASURE_AE_TRIVIAL THEN ASM_SIMP_TAC[];
        MP_TAC(ISPECL [`qm:(A->bool)measure_space`;
                       `\q:A->bool. norm((f:A->complex)(CHOICE q))`; `b:real`]
          MEASURE_REAL_INTEGRAL_LMUL) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
        MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] MEASURE_REAL_INTEGRABLE_EQ_ON_IMP)
        THEN ASM_SIMP_TAC[REAL_MUL_SYM]];
      ALL_TAC] THEN
    DISCH_THEN(LABEL_TAC "nint") THEN
    (* HAAR_QUOTIENT_INTEGRAL_ITERATED_DOMAINS_COMPLEX for the cut-off *)
    MP_TAC(BETA_RULE(ISPECL
     [`G:A group`; `top:A topology`; `m:A measure_space`; `hs:A->bool`;
      `mh:A measure_space`; `gam:A->bool`; `fs:A->complex`; `s0:A->bool`;
      `t:A->bool`]
      HAAR_QUOTIENT_INTEGRAL_ITERATED_DOMAINS_COMPLEX)) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT2 o CONJUNCT2) THEN
    (* HAAR_QUOTIENT_INTEGRAL_ITERATED_COMPLEX on the whole group for f wt *)
    MP_TAC(BETA_RULE(ISPECL
     [`G:A group`; `top:A topology`; `m:A measure_space`; `hs:A->bool`;
      `mh:A measure_space`; `\x:A. (f:A->complex) x * Cx(wt x)`]
      HAAR_QUOTIENT_INTEGRAL_ITERATED_COMPLEX)) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC MEASURE_MEASURABLE_COMPLEX_MUL_CX THEN
        ASM_REWRITE_TAC[];
        USE_THEN "fwint" MP_TAC THEN
        MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] MEASURE_REAL_INTEGRABLE_EQ_ON_IMP)
        THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
        REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX] THEN AP_TERM_TAC THEN
        USE_THEN "wpos" (MP_TAC o SPEC `x:A`) THEN ORBV_WITHOUT ["wpos"]
     (ASM_REWRITE_TAC[]) THEN
        REAL_ARITH_TAC];
      ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
     (CONJUNCTS_THEN2 (LABEL_TAC "qint") SUBST1_TAC)) THEN
    SUBGOAL_THEN
     `measure_integrable qm (\q:A->bool. (f:A->complex)(CHOICE q)) /\
      measure_integral qm
       (\q:A->bool. measure_integral mh
          (\x. (f:A->complex)(group_mul G x (CHOICE q)) *
               Cx(wt(group_mul G x (CHOICE q))))) =
      measure_integral qm (\q. f(CHOICE q))`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [USE_THEN "qint" MP_TAC THEN
        MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] MEASURE_INTEGRABLE_EQ_ON_IMP) THEN
        ASM_SIMP_TAC[];
        MATCH_MP_TAC MEASURE_INTEGRAL_EQ_ON_IMP THEN ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`qm:(A->bool)measure_space`;
                   `\q:A->bool. (f:A->complex)(CHOICE q)`; `Cx b`]
      MEASURE_INTEGRAL_COMPLEX_LMUL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
    MATCH_MP_TAC MEASURE_INTEGRAL_EQ_ON_IMP THEN
    ASM_SIMP_TAC[COMPLEX_MUL_SYM];
    ALL_TAC] THEN
  (* ---- the band does not have finite measure ---- *)
  USE_THEN "band" MP_TAC THEN ORBV_WITHOUT ["band"]
     (ASM_REWRITE_TAC[]) THEN
  DISCH_THEN(LABEL_TAC "bandi") THEN
  SUBGOAL_THEN `b = &0` SUBST1_TAC THENL
   [USE_THEN "bandi" (MP_TAC o SPEC `group_id G:A`) THEN
    REWRITE_TAC[GROUP_ID] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
    MATCH_MP_TAC MEASURE_VALUE_NOT_FINITE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_MUL_LZERO] THEN
  ASM_CASES_TAC
   `measure_integrable (restrict_measure m s0) (fs:A->complex)` THENL
   [ALL_TAC; ASM_REWRITE_TAC[measure_integral; COMPLEX_VEC_0]] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
    MEASURE_INTEGRABLE_IMP_NORM_INTEGRABLE) THEN
  MP_TAC(BETA_RULE(ISPECL
   [`G:A group`; `top:A topology`; `m:A measure_space`; `hs:A->bool`;
    `mh:A measure_space`; `gam:A->bool`;
    `\x:A. norm((fs:A->complex) x)`; `s0:A->bool`; `t:A->bool`]
    HAAR_QUOTIENT_INTEGRAL_ITERATED_DOMAINS)) THEN
  ASM_REWRITE_TAC[NORM_POS_LE] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC MEASURE_MEASURABLE_LIFT_NORM THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "aeint" o CONJUNCT1)
                             (LABEL_TAC "eqq")) THEN
  SUBGOAL_THEN
   `measure_ae qm
     (\q:A->bool. measure_real_integral (restrict_measure mh t)
        (\x. norm((fs:A->complex)(group_mul G x (CHOICE q)))) = &0)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MEASURE_AE_MONO THEN
    EXISTS_TAC
     `\q:A->bool. measure_real_integrable (restrict_measure mh t)
        (\x. norm((fs:A->complex)(group_mul G x (CHOICE q))))` THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `q:A->bool` THEN STRIP_TAC THEN
    SUBGOAL_THEN `CHOICE(q:A->bool) IN group_carrier (G:A group)`
    ASSUME_TAC THENL
     [USE_THEN "chq" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ABBREV_TAC `x0:A = CHOICE(q:A->bool)` THEN
    ABBREV_TAC `e = {y:A | y IN hs /\ group_mul G y x0 IN sl}` THEN
    SUBGOAL_THEN `(t:A->bool) SUBSET hs` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`mh:A measure_space`; `t:A->bool`]
        MEASURE_SETS_SUBSET_CARRIER) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`mh:A measure_space`; `t:A->bool`] RESTRICT_MEASURE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!y:A. y IN t
            ==> norm((fs:A->complex)(group_mul G y x0)) =
                (if y IN t INTER e then norm((f:A->complex) x0) else &0)`
    ASSUME_TAC THENL
     [X_GEN_TAC `y:A` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(y:A) IN hs` ASSUME_TAC THENL
       [UNDISCH_TAC `(y:A) IN t` THEN
        UNDISCH_TAC `(t:A->bool) SUBSET hs` THEN SET_TAC[];
        ALL_TAC] THEN
      EXPAND_TAC "fs" THEN EXPAND_TAC "e" THEN
      ASM_SIMP_TAC[IN_INTER; IN_ELIM_THM] THEN
      COND_CASES_TAC THEN
      REWRITE_TAC[COMPLEX_MUL_RID; COMPLEX_MUL_RZERO; COMPLEX_NORM_0];
      ALL_TAC] THEN
    ASM_CASES_TAC `norm((f:A->complex) x0) = &0` THENL
     [MATCH_MP_TAC(MESON[MEASURE_REAL_INTEGRAL_ZERO_ON]
       `(!x:A. x IN measure_carrier mm ==> fq x = &0)
        ==> measure_real_integral mm fq = &0`) THEN
      ASM_SIMP_TAC[] THEN GEN_TAC THEN DISCH_TAC THEN
      COND_CASES_TAC THEN REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`restrict_measure (mh:A measure_space) t`;
                   `t INTER e:A->bool`; `norm((f:A->complex) x0)`]
      MEASURE_REAL_INTEGRABLE_INDICATOR_IMP_FINITE) THEN
    ASM_REWRITE_TAC[INTER_SUBSET; IN_ELIM_THM] THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [ASM_REWRITE_TAC[REAL_LT_LE; NORM_POS_LE] THEN
        UNDISCH_TAC `~(norm((f:A->complex) x0) = &0)` THEN MESON_TAC[];
        UNDISCH_TAC
         `measure_real_integrable (restrict_measure mh t)
           (\x:A. norm((fs:A->complex)(group_mul G x x0)))` THEN
        MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] MEASURE_REAL_INTEGRABLE_EQ_ON_IMP)
        THEN ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    USE_THEN "bandi" (MP_TAC o SPEC `x0:A`) THEN ORBV_WITHOUT ["bandi"]
     (ASM_REWRITE_TAC[]) THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_real_integral (restrict_measure m s0)
      (\x:A. norm((fs:A->complex) x)) = &0`
  ASSUME_TAC THENL
   [USE_THEN "eqq" SUBST1_TAC THEN
    MP_TAC(ISPECL
     [`qm:(A->bool)measure_space`;
      `\q:A->bool. measure_real_integral (restrict_measure mh t)
         (\x. norm((fs:A->complex)(group_mul G x (CHOICE q))))`;
      `\q:A->bool. &0`]
      MEASURE_REAL_INTEGRABLE_INTEGRAL_AE_EQ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
    REWRITE_TAC[MEASURE_REAL_INTEGRAL_ZERO];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`restrict_measure (m:A measure_space) s0`;
                 `\x:A. norm((fs:A->complex) x)`]
    MEASURE_REAL_INTEGRAL_POS_EQ_0) THEN
  ORBV_WITHOUT ["eqq"] (ASM_REWRITE_TAC[NORM_POS_LE; NORM_EQ_0]) THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`restrict_measure (m:A measure_space) s0`;
                 `\x:A. (vec 0:complex)`; `fs:A->complex`]
    MEASURE_INTEGRAL_AE_EQ) THEN
  REWRITE_TAC[MEASURE_INTEGRAL_0] THEN ANTS_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th ->
      can (find_term ((=) `vec 0:complex`)) (concl th))) THEN
    MATCH_MP_TAC(MESON[MEASURE_AE_MONO]
     `(!x:A. x IN measure_carrier mm /\ p1 x ==> q1 x)
      ==> measure_ae mm p1 ==> measure_ae mm q1`) THEN
    SIMP_TAC[];
    SIMP_TAC[COMPLEX_VEC_0]]);;

(* ------------------------------------------------------------------------- *)
(* det : GL2 of the adeles -> ideles is continuous for the idele topology: a *)
(* map into the ideles is continuous when it and its pointwise inverse are   *)
(* continuous into the adeles (ORBTI_CONTINUOUS_MAP_INTO_IDELE_TOPOLOGY of   *)
(* FLT/cbd_orb_torus.ml).                                                    *)
(* ------------------------------------------------------------------------- *)

let ORBV_CONTINUOUS_MAP_RING_MATRIX_DET_IDELE = prove
 (`!k:A ring.
        number_field k
        ==> continuous_map
             (general_linear_topology (adele_ring k) (adele_topology k),
              idele_topology k)
             (ring_matrix_det (adele_ring k):orbv_ak^2^2->orbv_ak)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TOPOLOGICAL_RING_ADELE_RING) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [topological_ring]) THEN
  SUBGOAL_THEN
   `!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
          ==> continuous_map
               (general_linear_topology (adele_ring (k:A ring))
                                        (adele_topology k),
                adele_topology k)
               (\gm:orbv_ak^2^2. gm$i$j) /\
              continuous_map
               (general_linear_topology (adele_ring k) (adele_topology k),
                adele_topology k)
               (\gm:orbv_ak^2^2. (ring_matrix_inv (adele_ring k) gm)$i$j)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC CONTINUOUS_MAP_GENERAL_LINEAR_ENTRY THEN
    ASM_REWRITE_TAC[DIMINDEX_2];
    ALL_TAC] THEN
  MATCH_MP_TAC ORBTI_CONTINUOUS_MAP_INTO_IDELE_TOPOLOGY THEN
  ASM_REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
  REPEAT CONJ_TAC THENL
   [GEN_REWRITE_TAC RAND_CONV [GSYM ETA_AX] THEN
    REWRITE_TAC[ring_matrix_det; DIMINDEX_2] THEN
    MP_TAC(ISPECL
     [`adele_ring (k:A ring)`; `adele_topology (k:A ring)`;
      `general_linear_topology (adele_ring (k:A ring)) (adele_topology k):
       (orbv_ak^2^2)topology`;
      `\(i:num) (j:num) (gm:orbv_ak^2^2). gm$i$j`; `1..2`]
     CONTINUOUS_MAP_RING_DET) THEN
    ASM_SIMP_TAC[FINITE_NUMSEG; IN_NUMSEG];
    MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
    EXISTS_TAC
     `\gm:orbv_ak^2^2. ring_matrix_det (adele_ring (k:A ring))
                     (ring_matrix_inv (adele_ring k) gm)` THEN
    CONJ_TAC THENL
     [SIMP_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY; IN_GENERAL_LINEAR_GROUP;
               RING_MATRIX_DET_INV];
      REWRITE_TAC[ring_matrix_det; DIMINDEX_2] THEN
      MP_TAC(ISPECL
       [`adele_ring (k:A ring)`; `adele_topology (k:A ring)`;
        `general_linear_topology (adele_ring (k:A ring)) (adele_topology k):
         (orbv_ak^2^2)topology`;
        `\(i:num) (j:num) (gm:orbv_ak^2^2).
            (ring_matrix_inv (adele_ring (k:A ring)) gm)$i$j`; `1..2`]
       CONTINUOUS_MAP_RING_DET) THEN
      ASM_SIMP_TAC[FINITE_NUMSEG; IN_NUMSEG]];
    SIMP_TAC[IN_GENERAL_LINEAR_GROUP]]);;

let ORBV_RING_MATRIX_SCALAR_INV = prove
 (`!(r:A ring) c.
        ring_unit r c
        ==> ring_matrix_inv r (ring_matrix_scalar r c:A^N^N) =
            ring_matrix_scalar r (ring_inv r c)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`general_linear_group r:(A^N^N)group`;
                 `ring_matrix_scalar r c:A^N^N`;
                 `ring_matrix_scalar r (ring_inv r c):A^N^N`]
    GROUP_RINV_EQ) THEN
  ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_SCALAR; RING_UNIT_INV] THEN
  REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_SCALAR_MUL; RING_UNIT_IN_CARRIER; RING_UNIT_INV;
               RING_MUL_LINV; RING_MATRIX_SCALAR_1]);;

(* ------------------------------------------------------------------------- *)
(* Scalar matrices depend continuously on the scalar, for the topology of    *)
(* GL_N(r) of FLT/gltopology.ml: if h and \x. ring_inv r (h x) are           *)
(* continuous into r, then \x. ring_matrix_scalar r (h x) is continuous into *)
(* GL_N(r).                                                                  *)
(* ------------------------------------------------------------------------- *)

let ORBV_CONTINUOUS_MAP_RING_MATRIX_SCALAR = prove
 (`!(r:A ring) (top:A topology) (top':B topology) (h:B->A).
        topspace top = ring_carrier r /\
        (!x. x IN topspace top' ==> ring_unit r (h x)) /\
        continuous_map (top',top) h /\
        continuous_map (top',top) (\x. ring_inv r (h x))
        ==> continuous_map (top',general_linear_topology r top)
              (\x. ring_matrix_scalar r (h x):A^N^N)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[CONTINUOUS_MAP_INTO_GENERAL_LINEAR_TOPOLOGY;
               IN_GENERAL_LINEAR_GROUP_SCALAR] THEN
  MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_MATRIX_SCALAR_COMPONENT] THEN
    ASM_CASES_TAC `i:num = j` THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST; RING_0; ETA_AX];
    MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
    EXISTS_TAC
     `\x:B. if (i:num) = j then ring_inv r ((h:B->A) x) else ring_0 r` THEN
    CONJ_TAC THENL
     [X_GEN_TAC `x:B` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[ORBV_RING_MATRIX_SCALAR_INV; RING_MATRIX_SCALAR_COMPONENT];
      ASM_CASES_TAC `i:num = j` THEN
      ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST; RING_0]]]);;

(* ------------------------------------------------------------------------- *)
(* x |-> ring_matrix_scalar (adele_ring k) x is continuous from the ideles   *)
(* of a number field to GL_N of its adeles.                                  *)
(* ------------------------------------------------------------------------- *)

let ORBV_CONTINUOUS_MAP_IDELE_RING_MATRIX_SCALAR = prove
 (`!k:A ring.
        number_field k
        ==> continuous_map
             (idele_topology k,
              general_linear_topology (adele_ring k) (adele_topology k))
             (ring_matrix_scalar (adele_ring k):
              ((A->complex)->complex)#
              ((A->bool)->(num->A->bool)#(num->A->bool)->bool)
              ->(((A->complex)->complex)#
                 ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^N^N)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`adele_ring (k:A ring)`; `adele_topology (k:A ring)`;
    `idele_topology (k:A ring)`;
    `\x:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool). x`]
   ORBV_CONTINUOUS_MAP_RING_MATRIX_SCALAR) THEN
  ASM_SIMP_TAC[TOPSPACE_ADELE_TOPOLOGY; TOPSPACE_IDELE_TOPOLOGY; IN_ELIM_THM;
               CONTINUOUS_MAP_IDELE_INCLUSION; ETA_AX] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  SUBGOAL_THEN
   `ring_inv (adele_ring (k:A ring)) =
    (\x. x) o group_inv (unit_group(adele_ring k))`
  SUBST1_TAC THENL
   [REWRITE_TAC[UNIT_GROUP; FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
  EXISTS_TAC `idele_topology (k:A ring)` THEN
  ASM_SIMP_TAC[CONTINUOUS_MAP_IDELE_INCLUSION] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP TOPOLOGICAL_GROUP_IDELES) THEN
  SIMP_TAC[topological_group]);;

(* ------------------------------------------------------------------------- *)
(* Borel maps: complex products, Cx, composition with the projections; a     *)
(* Borel map is measurable for a measure whose measurable sets contain the   *)
(* Borel sets.                                                               *)
(* ------------------------------------------------------------------------- *)

let CONTINUOUS_MAP_EUCLIDEAN_LINEAR = prove
 (`!f:real^M->real^N. linear f ==> continuous_map (euclidean,euclidean) f`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:real^M->real^N`; `(:real^M)`] CONTINUOUS_MAP_EUCLIDEAN)
    THEN
  REWRITE_TAC[SUBTOPOLOGY_UNIV] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[LINEAR_CONTINUOUS_ON]);;

let BOREL_MEASURABLE_MAP_COMPLEX_MUL = prove
 (`!(top:A topology) (f:A->complex) (f':A->complex).
        borel_measurable_map (top,euclidean) f /\
        borel_measurable_map (top,euclidean) f'
        ==> borel_measurable_map (top,euclidean) (\x. f x * f' x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`top:A topology`; `euclidean:(real^(2,2)finite_sum)topology`;
    `euclidean:(complex)topology`;
    `\x:A. pastecart ((f:A->complex) x) ((f':A->complex) x)`;
    `\v:real^(2,2)finite_sum. fstcart v * sndcart v`]
    BOREL_MEASURABLE_MAP_COMPOSE) THEN
  REWRITE_TAC[o_DEF; FSTCART_PASTECART; SNDCART_PASTECART] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[BOREL_MEASURABLE_MAP_PASTECART] THEN
  MATCH_MP_TAC CONTINUOUS_IMP_BOREL_MEASURABLE_MAP THEN
  MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL THEN
  REWRITE_TAC[ETA_AX] THEN CONJ_TAC THEN
  MATCH_MP_TAC CONTINUOUS_MAP_EUCLIDEAN_LINEAR THEN
  REWRITE_TAC[LINEAR_FSTCART; LINEAR_SNDCART]);;

let BOREL_MEASURABLE_MAP_FST_COMPOSE = prove
 (`!(topx:A topology) (topy:B topology) (top:C topology) (f:A->C).
        borel_measurable_map (topx,top) f
        ==> borel_measurable_map (prod_topology topx topy,top)
                                 (\p. f(FST p))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`prod_topology (topx:A topology) (topy:B topology)`; `topx:A topology`;
    `top:C topology`; `FST:A#B->A`; `f:A->C`]
    BOREL_MEASURABLE_MAP_COMPOSE) THEN
  ASM_SIMP_TAC[o_DEF; CONTINUOUS_IMP_BOREL_MEASURABLE_MAP;
               CONTINUOUS_MAP_FST]);;

let BOREL_MEASURABLE_MAP_SND_COMPOSE = prove
 (`!(topx:A topology) (topy:B topology) (top:C topology) (f:B->C).
        borel_measurable_map (topy,top) f
        ==> borel_measurable_map (prod_topology topx topy,top)
                                 (\p. f(SND p))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`prod_topology (topx:A topology) (topy:B topology)`; `topy:B topology`;
    `top:C topology`; `SND:A#B->B`; `f:B->C`]
    BOREL_MEASURABLE_MAP_COMPOSE) THEN
  ASM_SIMP_TAC[o_DEF; CONTINUOUS_IMP_BOREL_MEASURABLE_MAP;
               CONTINUOUS_MAP_SND]);;

let BOREL_MEASURABLE_MAP_IMP_MEASURE_MEASURABLE = prove
 (`!(top:A topology) m (f:A->real^N).
        measure_carrier m = topspace top /\
        (!s. borel_in top s ==> s IN measure_sets m) /\
        borel_measurable_map (top,euclidean) f
        ==> measure_measurable m f`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[measure_measurable] THEN
  X_GEN_TAC `u:real^N->bool` THEN DISCH_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [borel_measurable_map]) THEN
  DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
  MATCH_MP_TAC OPEN_IMP_BOREL_IN THEN ASM_REWRITE_TAC[GSYM OPEN_IN]);;

(* ------------------------------------------------------------------------- *)
(* A measurable bounded complex function that vanishes outside a set of      *)
(* finite measure is integrable; the form for Borel functions on a product.  *)
(* ------------------------------------------------------------------------- *)

let MEASURE_INTEGRABLE_BOUNDED_FINITE_SUPPORT = prove
 (`!(m:A measure_space) (f:A->complex) k b.
        measure_measurable m f /\ k IN measure_finite m /\
        (!x. x IN measure_carrier m ==> norm(f x) <= b) /\
        (!x. x IN measure_carrier m /\ ~(x IN k) ==> f x = Cx(&0))
        ==> measure_integrable m f`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[measure_integrable; DIMINDEX_2] THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  ONCE_REWRITE_TAC[MEASURE_REAL_INTEGRABLE_ABS_EQ] THEN
  SUBGOAL_THEN `measure_measurable m (lift o (\x:A. (f:A->complex) x$i))`
  ASSUME_TAC THENL
   [REWRITE_TAC[MEASURE_MEASURABLE_REAL] THEN
    UNDISCH_TAC `measure_measurable m (f:A->complex)` THEN
    GEN_REWRITE_TAC LAND_CONV [MEASURE_MEASURABLE_COMPONENTWISE] THEN
    DISCH_THEN(fun th -> GEN_TAC THEN MATCH_MP_TAC th) THEN
    ASM_REWRITE_TAC[DIMINDEX_2];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`m:A measure_space`; `\x:A. abs((f:A->complex) x$i)`;
                 `\x:A. if x IN k then abs b else &0`]
    MEASURE_REAL_INTEGRABLE_POS_MONO) THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_INDICATOR_CONST] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`m:A measure_space`; `\x:A. (f:A->complex) x$i`]
      MEASURE_MEASURABLE_REAL_ABS) THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN REWRITE_TAC[REAL_ABS_POS] THEN
    ASM_CASES_TAC `(x:A) IN k` THEN ASM_REWRITE_TAC[] THENL
     [MATCH_MP_TAC(REAL_ARITH
       `!a n b. a <= n /\ n <= b ==> a <= abs b`) THEN
      EXISTS_TAC `norm((f:A->complex) x)` THEN
      ASM_SIMP_TAC[COMPONENT_LE_NORM];
      ASM_SIMP_TAC[GSYM COMPLEX_VEC_0; VEC_COMPONENT; REAL_ABS_NUM;
                   REAL_LE_REFL]]]);;

let MEASURE_INTEGRABLE_PROD_BOREL_BOUNDED_SUPPORT = prove
 (`!(topx:A topology) (topy:B topology) m1 m2 (f:A#B->complex) k1 k2 b.
        second_countable topx /\ second_countable topy /\
        sigma_finite_measure m1 /\ sigma_finite_measure m2 /\
        measure_carrier m1 = topspace topx /\
        measure_carrier m2 = topspace topy /\
        (!u. open_in topx u ==> u IN measure_sets m1) /\
        (!v. open_in topy v ==> v IN measure_sets m2) /\
        borel_measurable_map (prod_topology topx topy,euclidean) f /\
        k1 IN measure_finite m1 /\ k2 IN measure_finite m2 /\
        (!x z. x IN topspace topx /\ z IN topspace topy
               ==> norm(f(x,z)) <= b) /\
        (!x z. x IN topspace topx /\ z IN topspace topy /\
               ~(x IN k1 /\ z IN k2)
               ==> f(x,z) = Cx(&0))
        ==> measure_integrable (prod_measure m1 m2) f`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC MEASURE_INTEGRABLE_BOUNDED_FINITE_SUPPORT THEN
  MAP_EVERY EXISTS_TAC [`(k1:A->bool) CROSS (k2:B->bool)`; `b:real`] THEN
  ASM_SIMP_TAC[PROD_MEASURE_RECTANGLE; PROD_MEASURE_CARRIER;
               FORALL_PAIR_THM; IN_CROSS] THEN
  REWRITE_TAC[measure_measurable; PROD_MEASURE_CARRIER] THEN
  X_GEN_TAC `u:complex->bool` THEN DISCH_TAC THEN
  MATCH_MP_TAC BOREL_IN_PROD_MEASURE_SETS THEN
  MAP_EVERY EXISTS_TAC [`topx:A topology`; `topy:B topology`] THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC
   `borel_measurable_map (prod_topology topx topy,euclidean)
                         (f:A#B->complex)` THEN
  REWRITE_TAC[borel_measurable_map; TOPSPACE_PROD_TOPOLOGY] THEN
  DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
  MATCH_MP_TAC OPEN_IMP_BOREL_IN THEN ASM_REWRITE_TAC[GSYM OPEN_IN]);;

(* ------------------------------------------------------------------------- *)
(* Integrals with a parameter: Fubini for chi(z) ph(x,z) wt(x), chi bounded  *)
(* Borel, ph continuous and bounded on the product with support in z inside  *)
(* a set of finite measure, wt bounded Borel with support in a set of finite *)
(* measure; and the measurability of the parameter integral (by an           *)
(* exhaustion with compact sets).                                            *)
(* ------------------------------------------------------------------------- *)

let MEASURE_INTEGRAL_PARAMETER_FUBINI = prove
 (`!(top:A topology) (topz:B topology) (m:A measure_space)
    (nu:B measure_space) (chi:B->complex) (ph:A#B->complex) (wt:A->real)
    cz kw b1 b2 b3.
        second_countable top /\ second_countable topz /\
        sigma_finite_measure m /\ sigma_finite_measure nu /\
        measure_carrier m = topspace top /\
        measure_carrier nu = topspace topz /\
        (!s. borel_in top s ==> s IN measure_sets m) /\
        (!s. borel_in topz s ==> s IN measure_sets nu) /\
        borel_measurable_map (topz,euclidean) chi /\
        (!z. z IN topspace topz ==> norm(chi z) <= b1) /\
        continuous_map (prod_topology top topz,euclidean) ph /\
        (!x z. x IN topspace top /\ z IN topspace topz
               ==> norm(ph(x,z)) <= b2) /\
        cz IN measure_finite nu /\
        (!x z. x IN topspace top /\ z IN topspace topz /\ ~(z IN cz)
               ==> ph(x,z) = Cx(&0)) /\
        borel_measurable_map (top,euclidean) (\x. Cx(wt x)) /\
        kw IN measure_finite m /\
        (!x. x IN topspace top /\ ~(x IN kw) ==> wt x = &0) /\
        (!x. x IN topspace top ==> abs(wt x) <= b3)
        ==> measure_integrable m
              (\x. measure_integral nu (\z. chi z * ph(x,z)) * Cx(wt x)) /\
            measure_integrable nu
              (\z. chi z * measure_integral m (\x. ph(x,z) * Cx(wt x))) /\
            measure_integral m
              (\x. measure_integral nu (\z. chi z * ph(x,z)) * Cx(wt x)) =
            measure_integral nu
              (\z. chi z * measure_integral m (\x. ph(x,z) * Cx(wt x)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (l,th) -> LABEL_TAC l th)
     (zip ["sc1"; "sc2"; "sf1"; "sf2"; "c1"; "c2"; "bor1"; "bor2"; "chib";
           "chibd"; "phc"; "phbd"; "czf"; "phz"; "wb"; "kwf"; "wk"; "wbd"]
          (CONJUNCTS th))) THEN
  SUBGOAL_THEN
   `(!u:A->bool. open_in top u ==> u IN measure_sets m) /\
    (!v:B->bool. open_in topz v ==> v IN measure_sets nu)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[OPEN_IMP_BOREL_IN]; ALL_TAC] THEN
  (* the function on the product *)
  ABBREV_TAC
   `fq = \p:A#B. (chi:B->complex)(SND p) *
                 ((ph:A#B->complex) p * Cx(wt(FST p)))` THEN
  SUBGOAL_THEN `measure_integrable (prod_measure m nu) (fq:A#B->complex)`
  (LABEL_TAC "fpint") THENL
   [MATCH_MP_TAC MEASURE_INTEGRABLE_PROD_BOREL_BOUNDED_SUPPORT THEN
    MAP_EVERY EXISTS_TAC
     [`top:A topology`; `topz:B topology`; `kw:A->bool`; `cz:B->bool`;
      `b1 * b2 * b3:real`] THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "fq" THEN REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC BOREL_MEASURABLE_MAP_COMPLEX_MUL THEN CONJ_TAC THENL
       [MATCH_MP_TAC BOREL_MEASURABLE_MAP_SND_COMPOSE THEN
        ASM_REWRITE_TAC[];
        MATCH_MP_TAC BOREL_MEASURABLE_MAP_COMPLEX_MUL THEN CONJ_TAC THENL
         [REWRITE_TAC[ETA_AX] THEN
          MATCH_MP_TAC CONTINUOUS_IMP_BOREL_MEASURABLE_MAP THEN
          ASM_REWRITE_TAC[];
          MP_TAC(ISPECL
           [`top:A topology`; `topz:B topology`;
            `euclidean:(complex)topology`; `\x:A. Cx(wt x)`]
            BOREL_MEASURABLE_MAP_FST_COMPOSE) THEN
          ASM_REWRITE_TAC[]]];
      REPEAT STRIP_TAC THEN
      REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX] THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN
      ASM_SIMP_TAC[NORM_POS_LE; REAL_LE_MUL; REAL_ABS_POS] THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN
      ASM_SIMP_TAC[NORM_POS_LE; REAL_ABS_POS];
      REWRITE_TAC[DE_MORGAN_THM] THEN REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[COMPLEX_MUL_RZERO; COMPLEX_MUL_LZERO]];
    ALL_TAC] THEN
  (* the sections are integrable *)
  SUBGOAL_THEN
   `!x:A. x IN topspace top
          ==> measure_integrable nu (\z:B. (chi:B->complex) z * ph(x,z))`
  (LABEL_TAC "secz") THENL
   [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    MATCH_MP_TAC MEASURE_INTEGRABLE_BOUNDED_FINITE_SUPPORT THEN
    MAP_EVERY EXISTS_TAC [`cz:B->bool`; `b1 * b2:real`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC BOREL_MEASURABLE_MAP_IMP_MEASURE_MEASURABLE THEN
      EXISTS_TAC `topz:B topology` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC BOREL_MEASURABLE_MAP_COMPLEX_MUL THEN
      ASM_REWRITE_TAC[ETA_AX] THEN
      MATCH_MP_TAC CONTINUOUS_IMP_BOREL_MEASURABLE_MAP THEN
      SUBGOAL_THEN `(\z:B. (ph:A#B->complex)(x,z)) = ph o (\z. (x,z))`
      SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
      EXISTS_TAC `prod_topology (top:A topology) (topz:B topology)` THEN
      ASM_REWRITE_TAC[CONTINUOUS_MAP_PAIRWISE; o_DEF; CONTINUOUS_MAP_ID;
                      CONTINUOUS_MAP_CONST];
      REPEAT STRIP_TAC THEN REWRITE_TAC[COMPLEX_NORM_MUL] THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_SIMP_TAC[NORM_POS_LE];
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[COMPLEX_MUL_RZERO]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z:B. z IN topspace topz
          ==> measure_integrable m (\x:A. (ph:A#B->complex)(x,z) * Cx(wt x))`
  (LABEL_TAC "secx") THENL
   [X_GEN_TAC `z:B` THEN DISCH_TAC THEN
    MATCH_MP_TAC MEASURE_INTEGRABLE_BOUNDED_FINITE_SUPPORT THEN
    MAP_EVERY EXISTS_TAC [`kw:A->bool`; `b2 * b3:real`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC BOREL_MEASURABLE_MAP_IMP_MEASURE_MEASURABLE THEN
      EXISTS_TAC `top:A topology` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC BOREL_MEASURABLE_MAP_COMPLEX_MUL THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC CONTINUOUS_IMP_BOREL_MEASURABLE_MAP THEN
      SUBGOAL_THEN `(\x:A. (ph:A#B->complex)(x,z)) = ph o (\x. (x,z))`
      SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
      EXISTS_TAC `prod_topology (top:A topology) (topz:B topology)` THEN
      ASM_REWRITE_TAC[CONTINUOUS_MAP_PAIRWISE; o_DEF; CONTINUOUS_MAP_ID;
                      CONTINUOUS_MAP_CONST];
      REPEAT STRIP_TAC THEN
      REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX] THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN
      ASM_SIMP_TAC[NORM_POS_LE; REAL_ABS_POS];
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[COMPLEX_MUL_RZERO]];
    ALL_TAC] THEN
  (* the two iterated integrals *)
  SUBGOAL_THEN
   `!x:A. x IN topspace top
          ==> measure_integral nu (\z:B. (fq:A#B->complex)(x,z)) =
              measure_integral nu (\z. (chi:B->complex) z * ph(x,z)) *
              Cx(wt x)`
  (LABEL_TAC "idx") THENL
   [X_GEN_TAC `x:A` THEN DISCH_TAC THEN EXPAND_TAC "fq" THEN
    REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`nu:B measure_space`;
                   `\z:B. (chi:B->complex) z * ph(x:A,z)`; `Cx(wt(x:A))`]
      MEASURE_INTEGRAL_COMPLEX_LMUL) THEN
    ASM_SIMP_TAC[] THEN
    DISCH_THEN(fun th ->
      GEN_REWRITE_TAC RAND_CONV [COMPLEX_MUL_SYM] THEN
      REWRITE_TAC[GSYM(CONJUNCT2 th)]) THEN
    AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z:B. z IN topspace topz
          ==> measure_integral m (\x:A. (fq:A#B->complex)(x,z)) =
              (chi:B->complex) z *
              measure_integral m (\x. ph(x,z) * Cx(wt x))`
  (LABEL_TAC "idz") THENL
   [X_GEN_TAC `z:B` THEN DISCH_TAC THEN EXPAND_TAC "fq" THEN
    REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`m:A measure_space`;
                   `\x:A. (ph:A#B->complex)(x,z) * Cx(wt x)`;
                   `(chi:B->complex) z`]
      MEASURE_INTEGRAL_COMPLEX_LMUL) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`m:A measure_space`; `nu:B measure_space`;
                 `fq:A#B->complex`] PROD_FUBINI_VECTOR) THEN
  MP_TAC(ISPECL [`m:A measure_space`; `nu:B measure_space`;
                 `fq:A#B->complex`] PROD_FUBINI_VECTOR_SWAP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (LABEL_TAC "iz") (LABEL_TAC "ez"))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (LABEL_TAC "ix") (LABEL_TAC "ex"))) THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "ix" MP_TAC THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] MEASURE_INTEGRABLE_EQ_ON_IMP) THEN
    ASM_SIMP_TAC[];
    USE_THEN "iz" MP_TAC THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] MEASURE_INTEGRABLE_EQ_ON_IMP) THEN
    ASM_SIMP_TAC[];
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC
     `measure_integral m
       (\x:A. measure_integral nu (\z:B. (fq:A#B->complex)(x,z)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC MEASURE_INTEGRAL_EQ_ON_IMP THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    USE_THEN "ex" SUBST1_TAC THEN USE_THEN "ez" (SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC MEASURE_INTEGRAL_EQ_ON_IMP THEN ASM_SIMP_TAC[]]);;

let MEASURE_MEASURABLE_PARAMETER_INTEGRAL = prove
 (`!(top:A topology) (topz:B topology) (m:A measure_space)
    (nu:B measure_space) (chi:B->complex) (ph:A#B->complex) cz b1 b2.
        locally_compact_space top /\ hausdorff_space top /\
        second_countable top /\ second_countable topz /\
        sigma_finite_measure m /\ sigma_finite_measure nu /\
        measure_carrier m = topspace top /\
        measure_carrier nu = topspace topz /\
        (!s. borel_in top s ==> s IN measure_sets m) /\
        (!s. borel_in topz s ==> s IN measure_sets nu) /\
        (!c. compact_in top c ==> c IN measure_finite m) /\
        borel_measurable_map (topz,euclidean) chi /\
        (!z. z IN topspace topz ==> norm(chi z) <= b1) /\
        continuous_map (prod_topology top topz,euclidean) ph /\
        (!x z. x IN topspace top /\ z IN topspace topz
               ==> norm(ph(x,z)) <= b2) /\
        cz IN measure_finite nu /\
        (!x z. x IN topspace top /\ z IN topspace topz /\ ~(z IN cz)
               ==> ph(x,z) = Cx(&0))
        ==> measure_measurable m
              (\x. measure_integral nu (\z. chi z * ph(x,z)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC
   `psi = \x:A. measure_integral nu
                  (\z:B. (chi:B->complex) z * (ph:A#B->complex)(x,z))` THEN
  MP_TAC(ISPEC `top:A topology` COMPACT_EXHAUSTION) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `kn:num->A->bool = compact_exhaustion top` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!n. measure_measurable m
          (\x:A. (psi:A->complex) x *
                 Cx(if x IN (kn:num->A->bool) n then &1 else &0))`
  ASSUME_TAC THENL
   [X_GEN_TAC `n:num` THEN
    MP_TAC(ISPECL
     [`top:A topology`; `topz:B topology`; `m:A measure_space`;
      `nu:B measure_space`; `chi:B->complex`; `ph:A#B->complex`;
      `\x:A. if x IN kn (n:num) then &1 else &0`; `cz:B->bool`;
      `(kn:num->A->bool) n`; `b1:real`; `b2:real`; `&1`]
      MEASURE_INTEGRAL_PARAMETER_FUBINI) THEN
    ASM_SIMP_TAC[] THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [REWRITE_TAC[COND_RAND] THEN
        MATCH_MP_TAC BOREL_MEASURABLE_MAP_COND_CONST THEN
        MATCH_MP_TAC CLOSED_IMP_BOREL_IN THEN
        MATCH_MP_TAC COMPACT_IN_IMP_CLOSED_IN THEN ASM_REWRITE_TAC[];
        GEN_TAC THEN DISCH_TAC THEN COND_CASES_TAC THEN REAL_ARITH_TAC];
      DISCH_THEN(MP_TAC o CONJUNCT1) THEN
      DISCH_THEN(MP_TAC o MATCH_MP MEASURE_INTEGRABLE_IMP_NORM_INTEGRABLE) THEN
      EXPAND_TAC "psi" THEN SIMP_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[MEASURE_MEASURABLE_COMPONENTWISE] THEN
  MAP_EVERY X_GEN_TAC [`i:num`; `t:real`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `{x:A | x IN measure_carrier m /\ t < (psi:A->complex) x$i} =
    UNIONS {{x | x IN measure_carrier m /\
                 t < (psi x * Cx(if x IN kn n then &1 else &0))$i} INTER
            kn n | n IN (:num)}`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `x:A` THEN
    REWRITE_TAC[IN_UNIONS; EXISTS_IN_GSPEC; IN_UNIV; IN_INTER;
                IN_ELIM_THM] THEN
    EQ_TAC THENL
     [STRIP_TAC THEN
      SUBGOAL_THEN `(x:A) IN UNIONS {kn n | n IN (:num)}` MP_TAC THENL
       [ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[IN_UNIONS; EXISTS_IN_GSPEC; IN_UNIV] THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
      ASM_REWRITE_TAC[COMPLEX_MUL_RID];
      DISCH_THEN(X_CHOOSE_THEN `n:num` MP_TAC) THEN
      DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
      ASM_REWRITE_TAC[COMPLEX_MUL_RID]];
    ALL_TAC] THEN
  MATCH_MP_TAC MEASURE_SETS_UNIONS_SEQ THEN X_GEN_TAC `n:num` THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC MEASURE_SETS_INTER THEN CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN
    GEN_REWRITE_TAC LAND_CONV [MEASURE_MEASURABLE_COMPONENTWISE] THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC MEASURE_FINITE_IMP_SETS THEN ASM_SIMP_TAC[]]);;

(* ========================================================================= *)
(* PART 3. General lemmas on fundamental domains of a discrete subgroup of a *)
(* closed abelian subgroup: existence of a domain, and the measure of the    *)
(* trace of a domain on the translate of a band.                             *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* In an abelian group a left invariant measure is right invariant.          *)
(* ------------------------------------------------------------------------- *)

let ABELIAN_LEFT_INVARIANT_IMP_RIGHT_INVARIANT = prove
 (`!(G:A group) m.
        abelian_group G /\ left_invariant_measure G m
        ==> right_invariant_measure G m`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[left_invariant_measure; right_invariant_measure] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `a:A` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `a:A`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC RAND_CONV [GSYM th]) THEN
  REWRITE_TAC[pushforward_measure] THEN
  SUBGOAL_THEN
   `!t:A->bool. {x | x IN measure_carrier m /\ group_mul G x a IN t} =
                {x | x IN measure_carrier m /\ group_mul (G:A group) a x IN t}`
   (fun th -> REWRITE_TAC[th]) THEN
  GEN_TAC THEN REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `x:A` THEN
  ASM_CASES_TAC `(x:A) IN group_carrier G` THEN ASM_REWRITE_TAC[] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  UNDISCH_TAC `abelian_group (G:A group)` THEN REWRITE_TAC[abelian_group] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A discrete subgroup gam of a group G that lies in a subgroup hs has a     *)
(* fundamental domain in hs for every Haar measure of hs.                    *)
(* ------------------------------------------------------------------------- *)

let FUNDAMENTAL_DOMAIN_EXACT_SUBGROUP_EXISTS = prove
 (`!(G:A group) top hs mh gam.
        topological_group G top /\ second_countable top /\
        hs subgroup_of G /\
        haar_measure (subgroup_generated G hs) (subtopology top hs) mh /\
        gam subgroup_of G /\ gam SUBSET hs /\
        (?v. open_in top v /\ v INTER gam = {group_id G})
        ==> ?t. fundamental_domain gam (group_mul G) mh t`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN
   `left_invariant_measure (subgroup_generated (G:A group) hs)
                           (mh:A measure_space) /\
    radon_measure (subtopology top hs) mh`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `haar_measure (subgroup_generated (G:A group) hs) (subtopology top hs)
                   mh` THEN
    REWRITE_TAC[haar_measure] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `measure_carrier (mh:A measure_space) = hs` ASSUME_TAC THENL
   [UNDISCH_TAC
     `left_invariant_measure (subgroup_generated (G:A group) hs)
                             (mh:A measure_space)` THEN
    REWRITE_TAC[left_invariant_measure] THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s:A->bool. borel_in (subtopology top hs) s ==> s IN measure_sets mh`
  (LABEL_TAC "borm") THENL
   [UNDISCH_TAC `radon_measure (subtopology top hs) (mh:A measure_space)` THEN
    REWRITE_TAC[radon_measure] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(hs:A->bool) SUBSET group_carrier G /\ gam SUBSET group_carrier G`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC SUBGROUP_OF_IMP_SUBSET THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `top:A topology`; `gam:A->bool`]
    EXACT_FUNDAMENTAL_DOMAIN_DISCRETE_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:A->bool` (CONJUNCTS_THEN2
    MP_TAC (LABEL_TAC "uniq"))) THEN
  DISCH_THEN(fun th ->
    SUBGOAL_THEN `borel_in top (d:A->bool)` ASSUME_TAC THENL
     [MP_TAC th THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC BOREL_IN_UNIONS THEN
      REWRITE_TAC[SIMPLE_IMAGE; FORALL_IN_IMAGE; IN_UNIV] THEN
      SIMP_TAC[COUNTABLE_IMAGE; NUM_COUNTABLE] THEN GEN_TAC THEN
      MATCH_MP_TAC BOREL_IN_DIFF THEN ASM_SIMP_TAC[OPEN_IMP_BOREL_IN];
      ALL_TAC]) THEN
  EXISTS_TAC `d INTER hs:A->bool` THEN
  REWRITE_TAC[fundamental_domain] THEN REPEAT CONJ_TAC THENL
   [USE_THEN "borm" MATCH_MP_TAC THEN
    MATCH_MP_TAC BOREL_IN_INTER_SUBTOPOLOGY THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC MEASURE_AE_TRIVIAL THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    USE_THEN "uniq" (MP_TAC o SPEC `x:A`) THEN
    ANTS_TAC THENL
     [UNDISCH_TAC `(x:A) IN hs` THEN
      UNDISCH_TAC `(hs:A->bool) SUBSET group_carrier G` THEN SET_TAC[];
      REWRITE_TAC[EXISTS_UNIQUE_THM]] THEN
    DISCH_THEN(X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC o CONJUNCT1) THEN
    EXISTS_TAC `z:A` THEN ASM_REWRITE_TAC[IN_INTER] THEN
    MATCH_MP_TAC IN_SUBGROUP_MUL THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(z:A) IN gam` THEN
    UNDISCH_TAC `(gam:A->bool) SUBSET hs` THEN SET_TAC[];
    MAP_EVERY X_GEN_TAC [`z:A`; `w:A`] THEN STRIP_TAC THEN
    MATCH_MP_TAC(MESON[MEASURE_NULL_EMPTY]
     `s = {} ==> measure_null (mm:A measure_space) s`) THEN
    REWRITE_TAC[EXTENSION; IN_INTER; IN_IMAGE; NOT_IN_EMPTY] THEN
    X_GEN_TAC `y:A` THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC)
     (X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN
     `(z:A) IN group_carrier G /\ w IN group_carrier G /\
      a IN group_carrier G /\ c IN group_carrier G`
    STRIP_ASSUME_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`(z:A) IN gam`; `(w:A) IN gam`; `(a:A) IN hs`; `(c:A) IN hs`;
        `(gam:A->bool) SUBSET group_carrier G`;
        `(hs:A->bool) SUBSET group_carrier G`] THEN
      SET_TAC[];
      ALL_TAC] THEN
    USE_THEN "uniq" (MP_TAC o SPEC `a:A`) THEN
    ORBV_WITHOUT ["uniq"]
     (ASM_REWRITE_TAC[EXISTS_UNIQUE_THM]) THEN
    DISCH_THEN(MP_TAC o SPECL
     [`group_id G:A`; `group_mul G (group_inv G w) z:A`] o CONJUNCT2) THEN
    SUBGOAL_THEN
     `group_mul G (group_mul G (group_inv G w) z) a:A = c`
    ASSUME_TAC THENL
     [SUBGOAL_THEN `group_mul G z a:A = group_mul G w c` MP_TAC THENL
       [UNDISCH_TAC `y:A = group_mul G w c` THEN
        UNDISCH_TAC `y:A = group_mul G z a` THEN MESON_TAC[];
        ALL_TAC] THEN
      ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV] THEN
      DISCH_THEN SUBST1_TAC THEN
      ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV;
                   GROUP_MUL_LID];
      ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_MUL_LID; IN_SUBGROUP_ID; IN_SUBGROUP_MUL;
                 IN_SUBGROUP_INV] THEN
    DISCH_THEN(MP_TAC o AP_TERM `group_mul G w:A->A`) THEN
    ASM_SIMP_TAC[GROUP_MUL_RID; GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV;
                 GROUP_MUL_LID] THEN
    UNDISCH_TAC `~(z:A = w)` THEN MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Bands. hs an abelian subgroup of G with a left invariant measure mh, gam  *)
(* a countable subgroup of hs with the fundamental domain t, nm a            *)
(* multiplicative function on G that is 1 on gam. If some element of hs has  *)
(* the same nm as x, the trace of t on {y | a <= nm(y x) <= b} has the same  *)
(* measure (finite or not) as its trace on {y | a <= nm y <= b}.             *)
(* ------------------------------------------------------------------------- *)

let FUNDAMENTAL_DOMAIN_BAND_TRANSLATE = prove
 (`!(G:A group) hs mh gam t (nm:A->real) a b x.
        hs subgroup_of G /\
        (!y z. y IN hs /\ z IN hs ==> group_mul G y z = group_mul G z y) /\
        left_invariant_measure (subgroup_generated G hs) mh /\
        gam subgroup_of G /\ gam SUBSET hs /\ COUNTABLE gam /\
        fundamental_domain gam (group_mul G) mh t /\
        (!y z. y IN group_carrier G /\ z IN group_carrier G
               ==> nm(group_mul G y z) = nm y * nm z) /\
        (!z. z IN gam ==> nm z = &1) /\
        {y | y IN hs /\ a <= nm y /\ nm y <= b} IN measure_sets mh /\
        x IN group_carrier G /\ (?z. z IN hs /\ nm z = nm x)
        ==> (t INTER {y | y IN hs /\ a <= nm(group_mul G y x) /\
                          nm(group_mul G y x) <= b} IN measure_finite mh <=>
             t INTER {y | y IN hs /\ a <= nm y /\ nm y <= b} IN
             measure_finite mh) /\
            measure_value mh
              (t INTER {y | y IN hs /\ a <= nm(group_mul G y x) /\
                            nm(group_mul G y x) <= b}) =
            measure_value mh (t INTER {y | y IN hs /\ a <= nm y /\ nm y <=
              b})`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (l,th) -> LABEL_TAC l th)
     (zip ["hsub"; "hab"; "linv"; "gsub"; "ginh"; "gcount"; "fdt"; "nmul";
           "ngam"; "em"; "xg"; "zex"]
          (CONJUNCTS th))) THEN
  USE_THEN "zex" (X_CHOOSE_THEN `z0:A` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `hg = subgroup_generated (G:A group) hs` THEN
  ABBREV_TAC `e = {y:A | y IN hs /\ a <= nm y /\ nm y <= b}` THEN
  SUBGOAL_THEN
   `group_carrier (hg:A group) = hs /\ group_mul hg = group_mul (G:A group) /\
    (hs:A->bool) SUBSET group_carrier G /\ abelian_group hg`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "hg" THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 CONJUNCT2 SUBGROUP_GENERATED; abelian_group;
                 SUBGROUP_OF_IMP_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `measure_carrier (mh:A measure_space) = hs` ASSUME_TAC THENL
   [USE_THEN "linv" MP_TAC THEN ORBV_WITHOUT ["linv"]
     (ASM_SIMP_TAC[left_invariant_measure]);
    ALL_TAC] THEN
  SUBGOAL_THEN `(t:A->bool) IN measure_sets mh /\ t SUBSET hs`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [USE_THEN "fdt" MP_TAC THEN SIMP_TAC[fundamental_domain];
      DISCH_THEN(MP_TAC o MATCH_MP MEASURE_SETS_SUBSET_CARRIER) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(z0:A) IN group_carrier G` ASSUME_TAC THENL
   [UNDISCH_TAC `(z0:A) IN hs` THEN
    UNDISCH_TAC `(hs:A->bool) SUBSET group_carrier G` THEN SET_TAC[];
    ALL_TAC] THEN
  (* the translated band is the preimage of the band under z0 *)
  SUBGOAL_THEN
   `left_coset hg z0
      (t INTER {y:A | y IN hs /\ a <= nm(group_mul G y x) /\
                      nm(group_mul G y x) <= b}) =
    left_coset hg z0 t INTER e`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[LEFT_COSET_AS_IMAGE] THEN
    MATCH_MP_TAC(SET_RULE
     `(!y. y IN t ==> (y IN ex <=> f y IN e))
      ==> IMAGE (f:A->A) (t INTER ex) = IMAGE f t INTER e`) THEN
    X_GEN_TAC `y:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(y:A) IN hs` ASSUME_TAC THENL
     [UNDISCH_TAC `(y:A) IN t` THEN
      UNDISCH_TAC `(t:A->bool) SUBSET hs` THEN SET_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(y:A) IN group_carrier G` ASSUME_TAC THENL
     [UNDISCH_TAC `(y:A) IN hs` THEN
      UNDISCH_TAC `(hs:A->bool) SUBSET group_carrier G` THEN SET_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `group_mul G z0 y:A IN hs` ASSUME_TAC THENL
     [MATCH_MP_TAC IN_SUBGROUP_MUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    EXPAND_TAC "e" THEN ASM_SIMP_TAC[IN_ELIM_THM; REAL_MUL_SYM];
    ALL_TAC] THEN
  (* translation invariance of the measure *)
  MP_TAC(ISPECL
   [`hg:A group`; `mh:A measure_space`; `z0:A`;
    `t INTER {y:A | y IN hs /\ a <= nm(group_mul G y x) /\
                    nm(group_mul G y x) <= b}`]
    LEFT_INVARIANT_MEASURE_TRANSLATE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [UNDISCH_TAC `(t:A->bool) SUBSET hs` THEN SET_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
    (CONJUNCTS_THEN2 (SUBST1_TAC o SYM) (SUBST1_TAC o SYM))) THEN
  (* the two domains *)
  MATCH_MP_TAC FUNDAMENTAL_DOMAIN_MEASURE_SET_EQ THEN
  MAP_EVERY EXISTS_TAC [`hg:A group`; `gam:A->bool`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [EXPAND_TAC "hg" THEN MATCH_MP_TAC SUBGROUP_OF_SUBGROUP_GENERATED THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`hg:A group`; `gam:A->bool`; `mh:A measure_space`;
                   `t:A->bool`; `z0:A`] FUNDAMENTAL_DOMAIN_LEFT_COSET) THEN
    ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`z:A`; `y:A`] THEN EXPAND_TAC "e" THEN
    REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(z:A) IN hs` ASSUME_TAC THENL
     [UNDISCH_TAC `(z:A) IN gam` THEN
      UNDISCH_TAC `(gam:A->bool) SUBSET hs` THEN SET_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(z:A) IN group_carrier G /\ y IN group_carrier G`
    STRIP_ASSUME_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`(z:A) IN hs`; `(y:A) IN hs`;
        `(hs:A->bool) SUBSET group_carrier G`] THEN
      SET_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_MUL_LID] THEN
    MATCH_MP_TAC IN_SUBGROUP_MUL THEN ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* PART 4. The lower side: GL2 of the adeles of a number field k, the        *)
(* centralizer of a rational elliptic matrix, the term of its class.         *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Conjugation by x and a central element s of a group; conjugation by t x   *)
(* for t in the centralizer.                                                 *)
(* ------------------------------------------------------------------------- *)

let GROUP_CONJUGATE_CENTRAL_SHIFT = prove
 (`!(G:A group) x d s.
        x IN group_carrier G /\ d IN group_carrier G /\
        s IN group_carrier G /\
        (!y. y IN group_carrier G ==> group_mul G s y = group_mul G y s)
        ==> group_mul G (group_mul G (group_inv G x) d) (group_mul G s x) =
            group_mul G (group_inv G x) (group_mul G (group_mul G s d) x) /\
            group_mul G (group_mul G (group_inv G x) d) (group_mul G s x) =
            group_mul G s (group_mul G (group_inv G x) (group_mul G d x))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_MUL; GROUP_INV]);;

let GROUP_CONJUGATE_CENTRALIZER_TRANSLATE = prove
 (`!(G:A group) x d t.
        x IN group_carrier G /\ d IN group_carrier G /\
        t IN group_carrier G /\ group_mul G t d = group_mul G d t
        ==> group_mul G (group_inv G (group_mul G t x))
                        (group_mul G d (group_mul G t x)) =
            group_mul G (group_inv G x) (group_mul G d x)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `group_mul G d (group_mul G t x):A = group_mul G t (group_mul G d x)`
  SUBST1_TAC THENL
   [TRANS_TAC EQ_TRANS `group_mul G (group_mul G d t) x:A` THEN
    CONJ_TAC THENL [GROUP_TAC; ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN GROUP_TAC;
    GROUP_TAC]);;

(* ------------------------------------------------------------------------- *)
(* GL2 of the adeles: the facts of the tree in one statement.                *)
(* ------------------------------------------------------------------------- *)

let ORBV_ADELE_GL2_FACTS = prove
 (`!k:A ring.
      number_field k
      ==> topological_group
            (general_linear_group(adele_ring k):(orbv_ak^2^2)group)
            (general_linear_topology (adele_ring k) (adele_topology k)) /\
          locally_compact_space
            (general_linear_topology (adele_ring k) (adele_topology k)
             :(orbv_ak^2^2)topology) /\
          hausdorff_space
            (general_linear_topology (adele_ring k) (adele_topology k)
             :(orbv_ak^2^2)topology) /\
          second_countable
            (general_linear_topology (adele_ring k) (adele_topology k)
             :(orbv_ak^2^2)topology) /\
          haar_measure
            (general_linear_group(adele_ring k):(orbv_ak^2^2)group)
            (general_linear_topology (adele_ring k) (adele_topology k))
            (@m. haar_measure
                   (general_linear_group(adele_ring k):(orbv_ak^2^2)group)
                   (general_linear_topology (adele_ring k) (adele_topology k))
                   m) /\
          ring_homomorphism (k,adele_ring k) (adele_map k) /\
          ring_monomorphism (k,adele_ring k) (adele_map k)`,
  GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[LOCALLY_COMPACT_SPACE_GENERAL_LINEAR_ADELE_TOPOLOGY;
               HAUSDORFF_SPACE_GENERAL_LINEAR_ADELE_TOPOLOGY;
               SECOND_COUNTABLE_GENERAL_LINEAR_ADELE_TOPOLOGY;
               RING_MONOMORPHISM_ADELE_MAP;
               RING_MONOMORPHISM_IMP_HOMOMORPHISM] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC TOPOLOGICAL_GROUP_GENERAL_LINEAR THEN
    MP_TAC(SPEC `k:A ring` TOPOLOGICAL_RING_ADELE_RING) THEN
    ASM_REWRITE_TAC[topological_ring];
    CONV_TAC SELECT_CONV THEN
    MATCH_MP_TAC EXISTS_HAAR_MEASURE_GL2_ADELE_NUMBER_FIELD THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The adelic form of GL2_ELLIPTIC_REGULAR_SEMISIMPLE                        *)
(* (Library/mat2_algebra.ml: an elliptic matrix over a field of              *)
(* characteristic not 2 is regular semisimple).                              *)
(* ------------------------------------------------------------------------- *)

let ORBV_ELLIPTIC_ADELIC_FACTS = prove
 (`!(k:A ring) (c:A^2^2).
     number_field k /\ c IN gl2_elliptic_cell k
     ==> c IN group_carrier(general_linear_group k) /\
         (ring_matrix_map (adele_map k) c:orbv_ak^2^2) IN
         group_carrier(general_linear_group(adele_ring k)) /\
         ring_unit (adele_ring k)
          (ring_sub (adele_ring k)
            (ring_pow (adele_ring k)
              (ring_matrix_trace (adele_ring k)
                (ring_matrix_map (adele_map k) c:orbv_ak^2^2)) 2)
            (ring_mul (adele_ring k) (ring_of_num (adele_ring k) 4)
              (ring_matrix_det (adele_ring k)
                (ring_matrix_map (adele_map k) c:orbv_ak^2^2))))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_GL2_ELLIPTIC_CELL] THEN STRIP_TAC THEN
  MP_TAC(SPEC `k:A ring` ORBV_ADELE_GL2_FACTS) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `ring_matrix k (c:A^2^2)` ASSUME_TAC THENL
   [UNDISCH_TAC `(c:A^2^2) IN group_carrier(general_linear_group k)` THEN
    SIMP_TAC[IN_GENERAL_LINEAR_GROUP];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `adele_ring (k:A ring)`; `adele_map (k:A ring)`]
     (INST_TYPE [`:2`,`:N`] GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP)) THEN
    ASM_REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o SPEC `c:A^2^2` o CONJUNCT1) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MATRIX_TRACE_MAP; RING_MATRIX_DET_MAP] THEN
  SUBGOAL_THEN
   `ring_sub (adele_ring k)
      (ring_pow (adele_ring k) (adele_map k (ring_matrix_trace k (c:A^2^2))) 2)
      (ring_mul (adele_ring k) (ring_of_num (adele_ring k) 4)
                (adele_map k (ring_matrix_det k c))) =
    adele_map k
     (ring_sub k (ring_pow k (ring_matrix_trace k c) 2)
                 (ring_mul k (ring_of_num k 4) (ring_matrix_det k c)))`
  SUBST1_TAC THENL
   [FIRST_ASSUM(fun th ->
      SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB th;
               MATCH_MP RING_HOMOMORPHISM_MUL th;
               MATCH_MP RING_HOMOMORPHISM_POW th;
               MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th;
               RING_MATRIX_TRACE_IN_CARRIER; RING_MATRIX_DET; RING_POW;
               RING_MUL; RING_OF_NUM]);
    ALL_TAC] THEN
  MATCH_MP_TAC RING_UNIT_ADELE_MAP THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC GL2_ELLIPTIC_REGULAR_SEMISIMPLE THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN
  UNDISCH_TAC `number_field (k:A ring)` THEN REWRITE_TAC[number_field] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* GL2(k) is discrete in GL2 of the adeles: an open set that meets it in the *)
(* identity alone. (The local lemma disc26_l of FLT/spectralcuspops.ml       *)
(* is this statement; it is not bound there.)                                *)
(* ------------------------------------------------------------------------- *)

let ORBV_GLOBAL_POINTS_DISCRETE = prove
 (`!k:A ring.
      number_field k
      ==> ?v. open_in (general_linear_topology (adele_ring k)
                         (adele_topology k):(orbv_ak^2^2)topology) v /\
              v INTER IMAGE (ring_matrix_map (adele_map k))
                        (group_carrier(general_linear_group k:(A^2^2)group)) =
              {group_id(general_linear_group(adele_ring k))}`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC `k:A ring` ORBV_ADELE_GL2_FACTS) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  ABBREV_TAC
   `G = general_linear_group(adele_ring (k:A ring)):(orbv_ak^2^2)group` THEN
  ABBREV_TAC
   `top = general_linear_topology (adele_ring (k:A ring)) (adele_topology k)
          :(orbv_ak^2^2)topology` THEN
  ABBREV_TAC
   `rat = ring_matrix_map (adele_map (k:A ring)):A^2^2->orbv_ak^2^2` THEN
  SUBGOAL_THEN `topspace top = group_carrier (G:(orbv_ak^2^2)group)`
  ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["top"; "G"] THEN
    REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism (general_linear_group k,G:(orbv_ak^2^2)group)
                       (rat:A^2^2->orbv_ak^2^2)`
  ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["rat"; "G"] THEN
    MATCH_MP_TAC GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!q:A^2^2. q IN group_carrier(general_linear_group k)
               ==> (rat q:orbv_ak^2^2) IN group_carrier G) /\
    rat (group_id(general_linear_group k):A^2^2) =
    group_id (G:(orbv_ak^2^2)group)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `group_homomorphism (general_linear_group k,G:(orbv_ak^2^2)group)
                         (rat:A^2^2->orbv_ak^2^2)` THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  UNDISCH_TAC `locally_compact_space (top:(orbv_ak^2^2)topology)` THEN
  REWRITE_TAC[locally_compact_space] THEN
  DISCH_THEN(MP_TAC o SPEC `group_id (G:(orbv_ak^2^2)group)`) THEN
  ASM_REWRITE_TAC[GROUP_ID] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:orbv_ak^2^2->bool`
   (X_CHOOSE_THEN `kc:orbv_ak^2^2->bool` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `FINITE {q:A^2^2 | q IN group_carrier(general_linear_group k) /\
                      (rat q:orbv_ak^2^2) IN kc}`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `kc:orbv_ak^2^2->bool`;
      `group_id (G:(orbv_ak^2^2)group)`; `group_id (G:(orbv_ak^2^2)group)`]
     ADELE_GL2_GLOBAL_POINTS_COMPACT_FINITE) THEN
    ASM_REWRITE_TAC[GROUP_ID] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `q:A^2^2` THEN
    ASM_CASES_TAC `(q:A^2^2) IN group_carrier(general_linear_group k)` THEN
    ASM_REWRITE_TAC[] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    SUBGOAL_THEN
     `(ring_matrix_mul (adele_ring (k:A ring))
       :orbv_ak^2^2->orbv_ak^2^2->orbv_ak^2^2) = group_mul G /\
      (ring_matrix_inv (adele_ring (k:A ring)):orbv_ak^2^2->orbv_ak^2^2) =
      group_inv G`
     (CONJUNCTS_THEN SUBST1_TAC) THENL
     [EXPAND_TAC "G" THEN REWRITE_TAC[GENERAL_LINEAR_GROUP]; ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_INV_ID; GROUP_MUL_LID; GROUP_MUL_RID; GROUP_ID];
    ALL_TAC] THEN
  ABBREV_TAC
   `fs = IMAGE (rat:A^2^2->orbv_ak^2^2)
           {q | q IN group_carrier(general_linear_group k) /\ rat q IN kc}
         DELETE group_id (G:(orbv_ak^2^2)group)` THEN
  EXISTS_TAC `u DIFF fs:orbv_ak^2^2->bool` THEN CONJ_TAC THENL
   [MATCH_MP_TAC OPEN_IN_DIFF THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CLOSED_IN_HAUSDORFF_FINITE THEN ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "fs" THEN
    REWRITE_TAC[FINITE_DELETE; SUBSET; IN_DELETE; IN_IMAGE; IN_ELIM_THM] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `y:orbv_ak^2^2` THEN
      DISCH_THEN(X_CHOOSE_THEN `q:A^2^2` STRIP_ASSUME_TAC o CONJUNCT1) THEN
      ASM_SIMP_TAC[];
      MATCH_MP_TAC FINITE_IMAGE THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  EXPAND_TAC "fs" THEN
  REWRITE_TAC[EXTENSION; IN_INTER; IN_DIFF; IN_SING; IN_DELETE; IN_IMAGE;
              IN_ELIM_THM] THEN
  X_GEN_TAC `y:orbv_ak^2^2` THEN EQ_TAC THENL
   [DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)
     (X_CHOOSE_THEN `q:A^2^2` (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC))) THEN
    MATCH_MP_TAC(TAUT `p ==> (~(p /\ ~q) ==> q)`) THEN
    EXISTS_TAC `q:A^2^2` THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(rat (q:A^2^2):orbv_ak^2^2) IN u` THEN
    UNDISCH_TAC `(u:orbv_ak^2^2->bool) SUBSET kc` THEN SET_TAC[];
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `group_id(general_linear_group k):A^2^2` THEN
    ASM_REWRITE_TAC[GROUP_ID]]);;

(* ------------------------------------------------------------------------- *)
(* The centralizer of a regular semisimple element of GL2 of the adeles: a   *)
(* closed abelian subgroup.                                                  *)
(* ------------------------------------------------------------------------- *)

let ORBV_CENTRALIZER_FACTS = prove
 (`!(k:A ring) (d:orbv_ak^2^2).
      number_field k /\
      d IN group_carrier(general_linear_group(adele_ring k)) /\
      ring_unit (adele_ring k)
       (ring_sub (adele_ring k)
         (ring_pow (adele_ring k) (ring_matrix_trace (adele_ring k) d) 2)
         (ring_mul (adele_ring k) (ring_of_num (adele_ring k) 4)
           (ring_matrix_det (adele_ring k) d)))
      ==> group_centralizer (general_linear_group(adele_ring k)) {d}
          subgroup_of general_linear_group(adele_ring k) /\
          closed_in (general_linear_topology (adele_ring k) (adele_topology k))
            (group_centralizer (general_linear_group(adele_ring k)) {d}) /\
          (!x y. x IN group_centralizer
                        (general_linear_group(adele_ring k)) {d} /\
                 y IN group_centralizer
                        (general_linear_group(adele_ring k)) {d}
                 ==> group_mul (general_linear_group(adele_ring k)) x y =
                     group_mul (general_linear_group(adele_ring k)) y x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `k:A ring` ORBV_ADELE_GL2_FACTS) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  ABBREV_TAC
   `G = general_linear_group(adele_ring (k:A ring)):(orbv_ak^2^2)group` THEN
  ABBREV_TAC
   `top = general_linear_topology (adele_ring (k:A ring)) (adele_topology k)
          :(orbv_ak^2^2)topology` THEN
  SUBGOAL_THEN
   `group_centralizer G {d:orbv_ak^2^2} =
    {x | x IN group_carrier G /\ group_mul G x d = group_mul G d x}`
   (LABEL_TAC "ceq") THENL
   [MP_TAC(ISPECL [`G:(orbv_ak^2^2)group`; `{d:orbv_ak^2^2}`]
      GROUP_CENTRALIZER) THEN
    ASM_REWRITE_TAC[SING_SUBSET] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[IN_SING; FORALL_UNWIND_THM2];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[SUBGROUP_GROUP_CENTRALIZER];
    MP_TAC(ISPECL
     [`adele_ring (k:A ring)`; `adele_topology (k:A ring)`;
      `\x:orbv_ak. x`; `d:orbv_ak^2^2`]
     (INST_TYPE [`:2`,`:N`] CLOSED_IN_GENERAL_LINEAR_TWISTED_CENTRALIZER)) THEN
    ASM_SIMP_TAC[TOPOLOGICAL_RING_ADELE_RING; HAUSDORFF_SPACE_ADELE_TOPOLOGY;
                 RING_HOMOMORPHISM_ID; CONTINUOUS_MAP_ID;
                 RING_MATRIX_MAP_ID] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
    SUBGOAL_THEN
     `!x:orbv_ak^2^2.
        ring_matrix_mul (adele_ring k)
          (ring_matrix_mul (adele_ring k) (ring_matrix_inv (adele_ring k) x)
                           d) x =
        group_mul G (group_mul G (group_inv G x) d) x`
     (fun th -> REWRITE_TAC[th]) THENL
     [EXPAND_TAC "G" THEN REWRITE_TAC[GENERAL_LINEAR_GROUP]; ALL_TAC] THEN
    ASM_REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
    X_GEN_TAC `x:orbv_ak^2^2` THEN
    ASM_CASES_TAC `(x:orbv_ak^2^2) IN group_carrier G` THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`G:(orbv_ak^2^2)group`; `x:orbv_ak^2^2`;
                   `group_mul G (group_mul G (group_inv G x) d) x:orbv_ak^2^2`;
                   `d:orbv_ak^2^2`] GROUP_MUL_LCANCEL) THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_MUL; GROUP_INV; GROUP_MUL_RINV;
                 GROUP_MUL_LID] THEN
    MESON_TAC[];
    MAP_EVERY X_GEN_TAC [`x:orbv_ak^2^2`; `y:orbv_ak^2^2`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`adele_ring (k:A ring)`; `d:orbv_ak^2^2`;
                   `x:orbv_ak^2^2`; `y:orbv_ak^2^2`]
      GENERAL_LINEAR_GROUP_2_CENTRALIZER_ABELIAN) THEN
    ORBV_WITHOUT ["ceq"] (ASM_REWRITE_TAC[])]);;

(* ------------------------------------------------------------------------- *)
(* The determinant of x^-1 d (z x) for a central scalar z.                   *)
(* ------------------------------------------------------------------------- *)

let RING_MATRIX_DET_CONJUGATE_SCALAR_2 = prove
 (`!(r:A ring) (x:A^2^2) d z.
        x IN group_carrier(general_linear_group r) /\
        d IN group_carrier(general_linear_group r) /\ ring_unit r z
        ==> ring_matrix_det r
              (ring_matrix_mul r
                (ring_matrix_mul r (ring_matrix_inv r x) d)
                (ring_matrix_mul r (ring_matrix_scalar r z) x)) =
            ring_mul r (ring_matrix_det r d) (ring_mul r z z)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_GENERAL_LINEAR_GROUP] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(z:A) IN ring_carrier r` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MATRIX_DET_MUL; RING_MATRIX_MUL; RING_MATRIX_INV;
               RING_MATRIX_SCALAR; RING_MATRIX_DET_INV;
               RING_MATRIX_DET_SCALAR; DIMINDEX_2; RING_POW_2] THEN
  MP_TAC(ISPECL [`r:A ring`; `ring_matrix_det r (x:A^2^2)`] RING_MUL_LINV) THEN
  MP_TAC(ISPECL [`r:A ring`; `ring_matrix_det r (x:A^2^2)`] RING_INV) THEN
  MP_TAC(ISPECL [`r:A ring`; `x:A^2^2`] RING_MATRIX_DET) THEN
  MP_TAC(ISPECL [`r:A ring`; `d:A^2^2`] RING_MATRIX_DET) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `w:A = ring_inv r (ring_matrix_det r (x:A^2^2))` THEN
  ABBREV_TAC `a:A = ring_matrix_det r (x:A^2^2)` THEN
  ABBREV_TAC `b:A = ring_matrix_det r (d:A^2^2)` THEN
  REPEAT DISCH_TAC THEN
  MP_TAC(RING_RULE
   `ring_mul r w a = ring_1 r
    ==> ring_mul r (ring_mul r w b) (ring_mul r (ring_mul r z z) a) =
        ring_mul r b (ring_mul r z z):A`) THEN
  ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The supports. For f with compact support and c elliptic: the central      *)
(* units z for which f(x^-1 c (z x)) is not 0 for some x lie in a compact    *)
(* set of ideles (the determinant and COMPACT_IN_IDELE_SQUARE_PREIMAGE), and *)
(* the x lie in the centralizer times a compact set (GENERAL_LINEAR_GROUP_2_ *)
(* CONJ_COMPACT_PREIMAGE_ADELE).                                             *)
(* ------------------------------------------------------------------------- *)

let ORBV_LOWER_SUPPORT = prove
 (`!(k:A ring) (c:A^2^2) (f:orbv_ak^2^2->complex).
      number_field k /\ c IN gl2_elliptic_cell k /\
      (?cs. compact_in (general_linear_topology (adele_ring k)
                          (adele_topology k)) cs /\
            !x. ~(x IN cs) ==> f x = Cx(&0))
      ==> ?cz dx.
            compact_in (idele_topology k) cz /\
            compact_in (general_linear_topology (adele_ring k)
                          (adele_topology k)) dx /\
            !x z. x IN group_carrier(general_linear_group(adele_ring k)) /\
                  ring_unit (adele_ring k) z /\
                  ~(f(ring_matrix_mul (adele_ring k)
                        (ring_matrix_mul (adele_ring k)
                           (ring_matrix_inv (adele_ring k) x)
                           (ring_matrix_map (adele_map k) c))
                        (ring_matrix_mul (adele_ring k)
                           (ring_matrix_scalar (adele_ring k) z) x)) =
                    Cx(&0))
                  ==> z IN cz /\
                      ?t y. t IN group_centralizer
                                   (general_linear_group(adele_ring k))
                                   {ring_matrix_map (adele_map k) c} /\
                            y IN dx /\
                            x = group_mul (general_linear_group(adele_ring k))
                                          t y`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `cs:orbv_ak^2^2->bool` STRIP_ASSUME_TAC))) THEN
  MP_TAC(SPEC `k:A ring` ORBV_ADELE_GL2_FACTS) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `c:A^2^2`] ORBV_ELLIPTIC_ADELIC_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` ORBV_CONTINUOUS_MAP_RING_MATRIX_DET_IDELE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPEC `k:A ring`
    (INST_TYPE [`:2`,`:N`] ORBV_CONTINUOUS_MAP_IDELE_RING_MATRIX_SCALAR)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPEC `k:A ring` TOPOLOGICAL_GROUP_IDELES) THEN
  MP_TAC(ISPEC `k:A ring` TOPSPACE_IDELE_TOPOLOGY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(ring_matrix_mul (adele_ring (k:A ring))
     :orbv_ak^2^2->orbv_ak^2^2->orbv_ak^2^2) =
    group_mul (general_linear_group(adele_ring k)) /\
    (ring_matrix_inv (adele_ring (k:A ring)):orbv_ak^2^2->orbv_ak^2^2) =
    group_inv (general_linear_group(adele_ring k))`
  STRIP_ASSUME_TAC THENL [REWRITE_TAC[GENERAL_LINEAR_GROUP]; ALL_TAC] THEN
  ABBREV_TAC
   `ca:orbv_ak^2^2 = ring_matrix_map (adele_map (k:A ring)) (c:A^2^2)` THEN
  ABBREV_TAC
   `G = general_linear_group(adele_ring (k:A ring)):(orbv_ak^2^2)group` THEN
  ABBREV_TAC
   `top = general_linear_topology (adele_ring (k:A ring)) (adele_topology k)
          :(orbv_ak^2^2)topology` THEN
  ABBREV_TAC
   `dc:orbv_ak = ring_matrix_det (adele_ring (k:A ring)) (ca:orbv_ak^2^2)`
  THEN
  SUBGOAL_THEN `ring_unit (adele_ring (k:A ring)) (dc:orbv_ak)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `(ca:orbv_ak^2^2) IN group_carrier G` THEN
    MAP_EVERY EXPAND_TAC ["G"; "dc"] THEN SIMP_TAC[IN_GENERAL_LINEAR_GROUP];
    ALL_TAC] THEN
  ABBREV_TAC
   `d1 = IMAGE (ring_matrix_det (adele_ring (k:A ring)))
               (cs:orbv_ak^2^2->bool)` THEN
  ABBREV_TAC
   `d2 = IMAGE (\w:orbv_ak. ring_mul (adele_ring (k:A ring))
                              (ring_inv (adele_ring k) dc) w) d1` THEN
  ABBREV_TAC
   `cz = {u:orbv_ak | ring_unit (adele_ring (k:A ring)) u /\
                      group_pow (unit_group(adele_ring k)) u 2 IN d2}` THEN
  ABBREV_TAC
   `ek1 = IMAGE (\z:orbv_ak. group_inv G
                   (ring_matrix_scalar (adele_ring (k:A ring)) z
                    :orbv_ak^2^2)) cz` THEN
  SUBGOAL_THEN `compact_in (idele_topology (k:A ring)) (d1:orbv_ak->bool)`
  ASSUME_TAC THENL
   [EXPAND_TAC "d1" THEN MATCH_MP_TAC IMAGE_COMPACT_IN THEN
    EXISTS_TAC `top:(orbv_ak^2^2)topology` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `compact_in (idele_topology (k:A ring)) (d2:orbv_ak->bool)`
  ASSUME_TAC THENL
   [EXPAND_TAC "d2" THEN MATCH_MP_TAC IMAGE_COMPACT_IN THEN
    EXISTS_TAC `idele_topology (k:A ring)` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`unit_group(adele_ring (k:A ring))`; `idele_topology (k:A ring)`;
      `idele_topology (k:A ring)`;
      `\w:orbv_ak. ring_inv (adele_ring (k:A ring)) (dc:orbv_ak)`;
      `\w:orbv_ak. w`] CONTINUOUS_MAP_GROUP_MUL) THEN
    ASM_REWRITE_TAC[UNIT_GROUP; CONTINUOUS_MAP_ID; CONTINUOUS_MAP_CONST;
                    IN_ELIM_THM] THEN
    DISCH_THEN MATCH_MP_TAC THEN DISJ2_TAC THEN
    MATCH_MP_TAC RING_UNIT_INV THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `compact_in (idele_topology (k:A ring)) (cz:orbv_ak->bool)`
  ASSUME_TAC THENL
   [EXPAND_TAC "cz" THEN MATCH_MP_TAC COMPACT_IN_IDELE_SQUARE_PREIMAGE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `compact_in top (ek1:orbv_ak^2^2->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "ek1" THEN MATCH_MP_TAC IMAGE_COMPACT_IN THEN
    EXISTS_TAC `idele_topology (k:A ring)` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_GROUP_INV THEN ASM_REWRITE_TAC[ETA_AX];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:(orbv_ak^2^2)group`; `top:(orbv_ak^2^2)topology`;
                 `ek1:orbv_ak^2^2->bool`; `cs:orbv_ak^2^2->bool`]
    COMPACT_IN_GROUP_SETMUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `ca:orbv_ak^2^2`;
                 `group_setmul G (ek1:orbv_ak^2^2->bool) cs`]
    GENERAL_LINEAR_GROUP_2_CONJ_COMPACT_PREIMAGE_ADELE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `dx:orbv_ak^2^2->bool`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "dxp"))) THEN
  MAP_EVERY EXISTS_TAC [`cz:orbv_ak->bool`; `dx:orbv_ak^2^2->bool`] THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`x:orbv_ak^2^2`; `z:orbv_ak`] THEN STRIP_TAC THEN
  ABBREV_TAC
   `s:orbv_ak^2^2 = ring_matrix_scalar (adele_ring (k:A ring)) z` THEN
  ABBREV_TAC
   `kt:orbv_ak^2^2 =
    group_mul G (group_mul G (group_inv G x) ca) (group_mul G s x)` THEN
  SUBGOAL_THEN `(kt:orbv_ak^2^2) IN cs` ASSUME_TAC THENL
   [UNDISCH_TAC `~((f:orbv_ak^2^2->complex) kt = Cx(&0))` THEN
    UNDISCH_TAC
     `!x:orbv_ak^2^2. ~(x IN cs) ==> (f:orbv_ak^2^2->complex) x = Cx(&0)` THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(z:orbv_ak) IN ring_carrier(adele_ring (k:A ring))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(s:orbv_ak^2^2) IN group_carrier G /\
    (!y:orbv_ak^2^2. y IN group_carrier G
                     ==> group_mul G s y = group_mul G y s)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MAP_EVERY EXPAND_TAC ["s"; "G"] THENL
     [REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_SCALAR] THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
      REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_MATRIX_SCALAR_CENTRAL THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_det (adele_ring (k:A ring)) (kt:orbv_ak^2^2) =
    ring_mul (adele_ring k) dc (ring_mul (adele_ring k) z z)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`adele_ring (k:A ring)`; `x:orbv_ak^2^2`;
                   `ca:orbv_ak^2^2`; `z:orbv_ak`]
      RING_MATRIX_DET_CONJUGATE_SCALAR_2) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(z:orbv_ak) IN cz` ASSUME_TAC THENL
   [EXPAND_TAC "cz" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `group_pow (unit_group(adele_ring (k:A ring))) (z:orbv_ak) 2 =
      ring_mul (adele_ring k) z z`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL [`unit_group(adele_ring (k:A ring))`; `z:orbv_ak`]
        GROUP_POW_2) THEN
      ASM_REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM];
      ALL_TAC] THEN
    EXPAND_TAC "d2" THEN REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC `ring_matrix_det (adele_ring (k:A ring)) (kt:orbv_ak^2^2)` THEN
    CONJ_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`adele_ring (k:A ring)`; `dc:orbv_ak`] RING_MUL_LINV) THEN
      MP_TAC(ISPECL [`adele_ring (k:A ring)`; `dc:orbv_ak`] RING_INV) THEN
      MP_TAC(ISPECL [`adele_ring (k:A ring)`; `dc:orbv_ak`]
        RING_UNIT_IN_CARRIER) THEN
      ASM_REWRITE_TAC[] THEN
      ABBREV_TAC `w:orbv_ak = ring_inv (adele_ring (k:A ring)) dc` THEN
      ABBREV_TAC `r = adele_ring (k:A ring)` THEN
      REPEAT DISCH_TAC THEN
      MP_TAC(RING_RULE
       `ring_mul r w dc = ring_1 r
        ==> ring_mul r z z =
            ring_mul r w (ring_mul r dc (ring_mul r z z)):orbv_ak`) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      EXPAND_TAC "d1" THEN MATCH_MP_TAC FUN_IN_IMAGE THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  USE_THEN "dxp" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[group_setmul; IN_ELIM_THM] THEN
  MAP_EVERY EXISTS_TAC [`group_inv G (s:orbv_ak^2^2)`; `kt:orbv_ak^2^2`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [EXPAND_TAC "ek1" THEN REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC `z:orbv_ak` THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`G:(orbv_ak^2^2)group`; `x:orbv_ak^2^2`;
                   `ca:orbv_ak^2^2`; `s:orbv_ak^2^2`]
      GROUP_CONJUGATE_CENTRAL_SHIFT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
    ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL; GROUP_MUL_LINV;
                 GROUP_MUL_LID]]);;

(* ------------------------------------------------------------------------- *)
(* The groups of the lower side: hs = the centralizer of the image ca of an  *)
(* elliptic c in GL2 of the adeles, gam = the image of the centralizer of c  *)
(* in GL2(k).                                                                *)
(* ------------------------------------------------------------------------- *)

let ORBV_LOWER_GROUP_FACTS = prove
 (`!(k:A ring) (c:A^2^2) nu1.
     number_field k /\ c IN gl2_elliptic_cell k /\
     haar_measure
      (subgroup_generated (general_linear_group(adele_ring k))
        (group_centralizer (general_linear_group(adele_ring k))
          {ring_matrix_map (adele_map k) c:orbv_ak^2^2}))
      (subtopology (general_linear_topology (adele_ring k) (adele_topology k))
        (group_centralizer (general_linear_group(adele_ring k))
          {ring_matrix_map (adele_map k) c:orbv_ak^2^2})) nu1
     ==> right_invariant_measure
          (subgroup_generated (general_linear_group(adele_ring k))
            (group_centralizer (general_linear_group(adele_ring k))
              {ring_matrix_map (adele_map k) c:orbv_ak^2^2})) nu1 /\
         IMAGE (ring_matrix_map (adele_map k))
               (group_centralizer (general_linear_group k) {c})
         subgroup_of general_linear_group(adele_ring k) /\
         IMAGE (ring_matrix_map (adele_map k))
               (group_centralizer (general_linear_group k) {c})
         SUBSET group_centralizer (general_linear_group(adele_ring k))
                  {ring_matrix_map (adele_map k) c:orbv_ak^2^2} /\
         COUNTABLE (IMAGE (ring_matrix_map (adele_map k):A^2^2->orbv_ak^2^2)
                     (group_centralizer (general_linear_group k) {c})) /\
         (?v. open_in (general_linear_topology (adele_ring k)
                         (adele_topology k)) v /\
              v INTER IMAGE (ring_matrix_map (adele_map k):A^2^2->orbv_ak^2^2)
                        (group_centralizer (general_linear_group k) {c}) =
              {group_id(general_linear_group(adele_ring k))}) /\
         (!z. z IN IMAGE (ring_matrix_map (adele_map k):A^2^2->orbv_ak^2^2)
                     (group_centralizer (general_linear_group k) {c})
              ==> idele_norm k (ring_matrix_det (adele_ring k) z) = &1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `k:A ring` ORBV_ADELE_GL2_FACTS) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `c:A^2^2`] ORBV_ELLIPTIC_ADELIC_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`;
                 `ring_matrix_map (adele_map (k:A ring))
                   (c:A^2^2):orbv_ak^2^2`]
    ORBV_CENTRALIZER_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` ORBV_GLOBAL_POINTS_DISCRETE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:orbv_ak^2^2->bool` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC
   `rat = ring_matrix_map (adele_map (k:A ring)):A^2^2->orbv_ak^2^2` THEN
  ABBREV_TAC
   `G = general_linear_group(adele_ring (k:A ring)):(orbv_ak^2^2)group` THEN
  ABBREV_TAC `hk = group_centralizer (general_linear_group k) {c:A^2^2}` THEN
  SUBGOAL_THEN
   `group_homomorphism (general_linear_group k,G:(orbv_ak^2^2)group)
                       (rat:A^2^2->orbv_ak^2^2)`
  ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["rat"; "G"] THEN
    MATCH_MP_TAC GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!q:A^2^2. q IN group_carrier(general_linear_group k)
               ==> (rat q:orbv_ak^2^2) IN group_carrier G) /\
    rat (group_id(general_linear_group k):A^2^2) =
    group_id (G:(orbv_ak^2^2)group) /\
    (!p q:A^2^2. p IN group_carrier(general_linear_group k) /\
                 q IN group_carrier(general_linear_group k)
                 ==> rat(group_mul (general_linear_group k) p q) =
                     group_mul G (rat p) (rat q):orbv_ak^2^2)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `group_homomorphism (general_linear_group k,G:(orbv_ak^2^2)group)
                         (rat:A^2^2->orbv_ak^2^2)` THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(hk:A^2^2->bool) subgroup_of general_linear_group k /\
    hk = {q | q IN group_carrier(general_linear_group k) /\
              group_mul (general_linear_group k) q c =
              group_mul (general_linear_group k) c q}`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "hk" THEN REWRITE_TAC[SUBGROUP_GROUP_CENTRALIZER] THEN
    MP_TAC(ISPECL [`general_linear_group (k:A ring):(A^2^2)group`;
                   `{c:A^2^2}`] GROUP_CENTRALIZER) THEN
    ASM_REWRITE_TAC[SING_SUBSET] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[IN_SING; FORALL_UNWIND_THM2];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_centralizer G {rat (c:A^2^2):orbv_ak^2^2} =
    {x | x IN group_carrier G /\
         group_mul G x (rat c) = group_mul G (rat c) x}`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`G:(orbv_ak^2^2)group`; `{rat (c:A^2^2):orbv_ak^2^2}`]
      GROUP_CENTRALIZER) THEN
    ASM_REWRITE_TAC[SING_SUBSET] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[IN_SING; FORALL_UNWIND_THM2];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (rat:A^2^2->orbv_ak^2^2) hk SUBSET
    IMAGE rat (group_carrier(general_linear_group k))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC IMAGE_SUBSET THEN MATCH_MP_TAC SUBGROUP_OF_IMP_SUBSET THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (rat:A^2^2->orbv_ak^2^2) hk subgroup_of G`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `general_linear_group (k:A ring):(A^2^2)group` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC ABELIAN_LEFT_INVARIANT_IMP_RIGHT_INVARIANT THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[abelian_group; CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                   CONJUNCT2 SUBGROUP_GENERATED];
      UNDISCH_TAC
       `haar_measure
         (subgroup_generated G
           (group_centralizer G {rat (c:A^2^2):orbv_ak^2^2}))
         (subtopology
           (general_linear_topology (adele_ring k) (adele_topology k))
           (group_centralizer G {rat c})) nu1` THEN
      SIMP_TAC[haar_measure]];
    ASM_REWRITE_TAC[];
    UNDISCH_TAC
     `group_centralizer G {rat (c:A^2^2):orbv_ak^2^2} =
      {x | x IN group_carrier G /\
           group_mul G x (rat c) = group_mul G (rat c) x}` THEN
    DISCH_THEN SUBST1_TAC THEN
    UNDISCH_TAC
     `hk = {q:A^2^2 | q IN group_carrier(general_linear_group k) /\
                      group_mul (general_linear_group k) q c =
                      group_mul (general_linear_group k) c q}` THEN
    DISCH_THEN(fun th -> GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [th])
    THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `q:A^2^2` THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o AP_TERM `rat:A^2^2->orbv_ak^2^2`) THEN
    ASM_SIMP_TAC[];
    MATCH_MP_TAC COUNTABLE_SUBSET THEN
    EXISTS_TAC
     `IMAGE (rat:A^2^2->orbv_ak^2^2)
            (group_carrier(general_linear_group k))` THEN
    ASM_SIMP_TAC[COUNTABLE_IMAGE; COUNTABLE_GL2_NUMBER_FIELD];
    EXISTS_TAC `v:orbv_ak^2^2->bool` THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    MATCH_MP_TAC(SET_RULE
     `!(v:A->bool) t s a. v INTER t = {a} /\ s SUBSET t /\ a IN s
                         ==> v INTER s = {a}`) THEN
    EXISTS_TAC
     `IMAGE (rat:A^2^2->orbv_ak^2^2)
            (group_carrier(general_linear_group k))` THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC IN_SUBGROUP_ID THEN FIRST_ASSUM ACCEPT_TAC];
    REWRITE_TAC[FORALL_IN_IMAGE] THEN X_GEN_TAC `q:A^2^2` THEN DISCH_TAC THEN
    EXPAND_TAC "rat" THEN MATCH_MP_TAC IDELE_NORM_DET_GLOBAL_POINTS THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(q:A^2^2) IN hk` THEN
    MP_TAC(ISPECL [`general_linear_group (k:A ring):(A^2^2)group`;
                   `hk:A^2^2->bool`] SUBGROUP_OF_IMP_SUBSET) THEN
    ASM_REWRITE_TAC[] THEN SET_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The idele norm of the determinant on GL2 of the adeles: multiplicative;   *)
(* every value is taken by a scalar matrix.                                  *)
(* ------------------------------------------------------------------------- *)

let ORBV_IDELE_NORM_DET_FACTS = prove
 (`!k:A ring.
     number_field k
     ==> (!x y:orbv_ak^2^2.
            x IN group_carrier(general_linear_group(adele_ring k)) /\
            y IN group_carrier(general_linear_group(adele_ring k))
            ==> idele_norm k (ring_matrix_det (adele_ring k)
                  (group_mul (general_linear_group(adele_ring k)) x y)) =
                idele_norm k (ring_matrix_det (adele_ring k) x) *
                idele_norm k (ring_matrix_det (adele_ring k) y)) /\
         (!x:orbv_ak^2^2.
            x IN group_carrier(general_linear_group(adele_ring k))
            ==> ?w. ring_unit (adele_ring k) w /\
                    idele_norm k (ring_matrix_det (adele_ring k)
                      (ring_matrix_scalar (adele_ring k) w:orbv_ak^2^2)) =
                    idele_norm k (ring_matrix_det (adele_ring k) x))`,
  GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[RING_MATRIX_DET_MUL; IDELE_NORM_MUL];
    X_GEN_TAC `x:orbv_ak^2^2` THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN STRIP_TAC THEN
    ABBREV_TAC
     `r = idele_norm (k:A ring)
            (ring_matrix_det (adele_ring k) (x:orbv_ak^2^2))` THEN
    SUBGOAL_THEN `&0 < r` ASSUME_TAC THENL
     [EXPAND_TAC "r" THEN MATCH_MP_TAC IDELE_NORM_POS THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `sqrt r`] EXISTS_IDELE_NORM_EQ_AND_SND_EQ_ONE)
      THEN
    ASM_SIMP_TAC[SQRT_POS_LT] THEN MATCH_MP_TAC MONO_EXISTS THEN
    X_GEN_TAC `w:orbv_ak` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[IDELE_NORM_RING_MATRIX_DET_SCALAR] THEN
    MATCH_MP_TAC SQRT_POW_2 THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]]);;

(* ------------------------------------------------------------------------- *)
(* The band of the centralizer: for every x the trace of a fundamental       *)
(* domain dt of gam on {y | y x in the slab} has the measure (finite or not) *)
(* of its trace on the band alpha <= |det t| <= beta.                        *)
(* ------------------------------------------------------------------------- *)

let ORBV_LOWER_BAND = prove
 (`!(k:A ring) (c:A^2^2) nu1 alpha beta dt x.
     number_field k /\ c IN gl2_elliptic_cell k /\
     haar_measure
      (subgroup_generated (general_linear_group(adele_ring k))
        (group_centralizer (general_linear_group(adele_ring k))
          {ring_matrix_map (adele_map k) c:orbv_ak^2^2}))
      (subtopology (general_linear_topology (adele_ring k) (adele_topology k))
        (group_centralizer (general_linear_group(adele_ring k))
          {ring_matrix_map (adele_map k) c:orbv_ak^2^2})) nu1 /\
     fundamental_domain
      (IMAGE (ring_matrix_map (adele_map k))
             (group_centralizer (general_linear_group k) {c}))
      (group_mul (general_linear_group(adele_ring k))) nu1 dt /\
     x IN group_carrier(general_linear_group(adele_ring k))
     ==> (dt INTER
          {y | y IN group_centralizer (general_linear_group(adele_ring k))
                      {ring_matrix_map (adele_map k) c:orbv_ak^2^2} /\
               group_mul (general_linear_group(adele_ring k)) y x IN
               det_norm_slab k alpha beta} IN measure_finite nu1 <=>
          dt INTER
          {t | t IN group_centralizer (general_linear_group(adele_ring k))
                      {ring_matrix_map (adele_map k) c:orbv_ak^2^2} /\
               alpha <= idele_norm k (ring_matrix_det (adele_ring k) t) /\
               idele_norm k (ring_matrix_det (adele_ring k) t) <= beta} IN
          measure_finite nu1) /\
         measure_value nu1
          (dt INTER
           {y | y IN group_centralizer (general_linear_group(adele_ring k))
                       {ring_matrix_map (adele_map k) c:orbv_ak^2^2} /\
                group_mul (general_linear_group(adele_ring k)) y x IN
                det_norm_slab k alpha beta}) =
         measure_value nu1
          (dt INTER
           {t | t IN group_centralizer (general_linear_group(adele_ring k))
                       {ring_matrix_map (adele_map k) c:orbv_ak^2^2} /\
                alpha <= idele_norm k (ring_matrix_det (adele_ring k) t) /\
                idele_norm k (ring_matrix_det (adele_ring k) t) <= beta})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `k:A ring` ORBV_ADELE_GL2_FACTS) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `c:A^2^2`] ORBV_ELLIPTIC_ADELIC_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`;
                 `ring_matrix_map (adele_map (k:A ring))
                   (c:A^2^2):orbv_ak^2^2`]
    ORBV_CENTRALIZER_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `c:A^2^2`; `nu1:(orbv_ak^2^2)measure_space`]
    ORBV_LOWER_GROUP_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC `k:A ring` ORBV_IDELE_NORM_DET_FACTS) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  ABBREV_TAC
   `ca:orbv_ak^2^2 = ring_matrix_map (adele_map (k:A ring)) (c:A^2^2)` THEN
  ABBREV_TAC
   `gam = IMAGE (ring_matrix_map (adele_map (k:A ring)):A^2^2->orbv_ak^2^2)
                (group_centralizer (general_linear_group k) {c})` THEN
  ABBREV_TAC
   `G = general_linear_group(adele_ring (k:A ring)):(orbv_ak^2^2)group` THEN
  ABBREV_TAC
   `top = general_linear_topology (adele_ring (k:A ring)) (adele_topology k)
          :(orbv_ak^2^2)topology` THEN
  ABBREV_TAC `hs = group_centralizer G {ca:orbv_ak^2^2}` THEN
  ABBREV_TAC
   `nm = \gx:orbv_ak^2^2. idele_norm (k:A ring)
                           (ring_matrix_det (adele_ring k) gx)` THEN
  SUBGOAL_THEN `(hs:orbv_ak^2^2->bool) SUBSET group_carrier G` ASSUME_TAC THENL
   [MATCH_MP_TAC SUBGROUP_OF_IMP_SUBSET THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `topspace top = group_carrier (G:(orbv_ak^2^2)group)`
  ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["top"; "G"] THEN
    REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{y:orbv_ak^2^2 | y IN hs /\ group_mul G y x IN det_norm_slab k alpha beta}
     =
    {y | y IN hs /\ alpha <= nm(group_mul G y x) /\
         nm(group_mul G y x) <= beta}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; det_norm_slab] THEN
    X_GEN_TAC `y:orbv_ak^2^2` THEN
    ASM_CASES_TAC `(y:orbv_ak^2^2) IN hs` THEN ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "nm" THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `group_mul G (y:orbv_ak^2^2) x IN group_carrier G`
     (fun th -> REWRITE_TAC[th]) THEN
    MATCH_MP_TAC GROUP_MUL THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(y:orbv_ak^2^2) IN hs` THEN
    UNDISCH_TAC `(hs:orbv_ak^2^2->bool) SUBSET group_carrier G` THEN
    SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!gx:orbv_ak^2^2. idele_norm (k:A ring) (ring_matrix_det (adele_ring k) gx)
     =
                    nm gx`
   (fun th -> REWRITE_TAC[th]) THENL
   [EXPAND_TAC "nm" THEN REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC FUNDAMENTAL_DOMAIN_BAND_TRANSLATE THEN
  EXISTS_TAC `gam:orbv_ak^2^2->bool` THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [UNDISCH_TAC
     `haar_measure (subgroup_generated G (hs:orbv_ak^2^2->bool))
                   (subtopology top hs) nu1` THEN
    SIMP_TAC[haar_measure];
    EXPAND_TAC "nm" THEN REWRITE_TAC[] THEN ASM_REWRITE_TAC[];
    EXPAND_TAC "nm" THEN REWRITE_TAC[] THEN ASM_REWRITE_TAC[];
    SUBGOAL_THEN
     `!s:orbv_ak^2^2->bool.
        borel_in (subtopology top hs) s ==> s IN measure_sets nu1`
    MATCH_MP_TAC THENL
     [UNDISCH_TAC
       `haar_measure (subgroup_generated G (hs:orbv_ak^2^2->bool))
                     (subtopology top hs) nu1` THEN
      REWRITE_TAC[haar_measure; radon_measure] THEN SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `{y:orbv_ak^2^2 | y IN hs /\ alpha <= nm y /\ nm y <= beta} =
      {gx | gx IN topspace top /\ nm gx IN real_interval[alpha,beta]} INTER hs`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM; IN_REAL_INTERVAL] THEN
      X_GEN_TAC `y:orbv_ak^2^2` THEN
      ASM_CASES_TAC `(y:orbv_ak^2^2) IN hs` THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `(y:orbv_ak^2^2) IN group_carrier G`
       (fun th -> REWRITE_TAC[th]) THEN
      UNDISCH_TAC `(y:orbv_ak^2^2) IN hs` THEN
      UNDISCH_TAC `(hs:orbv_ak^2^2->bool) SUBSET group_carrier G` THEN
      SET_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC BOREL_IN_INTER_SUBTOPOLOGY THEN
    MATCH_MP_TAC CLOSED_IMP_BOREL_IN THEN
    MATCH_MP_TAC CLOSED_IN_CONTINUOUS_MAP_PREIMAGE THEN
    EXISTS_TAC `euclideanreal` THEN
    REWRITE_TAC[GSYM REAL_CLOSED_IN; REAL_CLOSED_REAL_INTERVAL] THEN
    MP_TAC(ISPEC `k:A ring` CONTINUOUS_MAP_IDELE_NORM_DET) THEN
    ASM_REWRITE_TAC[];
    FIRST_X_ASSUM(MP_TAC o SPEC `x:orbv_ak^2^2` o check
     (fun th -> can (find_term ((=) `ring_matrix_scalar:
        (orbv_ak)ring->orbv_ak->orbv_ak^2^2`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `w:orbv_ak` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `ring_matrix_scalar (adele_ring (k:A ring)) w:orbv_ak^2^2` THEN
    CONJ_TAC THENL
     [ALL_TAC; EXPAND_TAC "nm" THEN REWRITE_TAC[] THEN ASM_REWRITE_TAC[]] THEN
    EXPAND_TAC "hs" THEN
    MP_TAC(ISPECL [`G:(orbv_ak^2^2)group`; `{ca:orbv_ak^2^2}`]
      GROUP_CENTRALIZER) THEN
    ASM_REWRITE_TAC[SING_SUBSET] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[IN_ELIM_THM; IN_SING; FORALL_UNWIND_THM2] THEN
    SUBGOAL_THEN `(w:orbv_ak) IN ring_carrier(adele_ring (k:A ring))`
    ASSUME_TAC THENL [ASM_SIMP_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
    UNDISCH_TAC `(ca:orbv_ak^2^2) IN group_carrier G` THEN
    EXPAND_TAC "G" THEN
    REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_SCALAR] THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_MATRIX_SCALAR_CENTRAL THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* A continuous complex function that vanishes outside a compact set is      *)
(* bounded.                                                                  *)
(* ------------------------------------------------------------------------- *)

let CONTINUOUS_MAP_COMPACT_SUPPORT_NORM_BOUND = prove
 (`!(top:A topology) (f:A->complex) cs.
        continuous_map (top,euclidean) f /\ compact_in top cs /\
        (!x. ~(x IN cs) ==> f x = Cx(&0))
        ==> ?b. !x. norm(f x) <= b`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`top:A topology`; `euclidean:(complex)topology`;
                 `f:A->complex`; `cs:A->bool`] IMAGE_COMPACT_IN) THEN
  ASM_REWRITE_TAC[COMPACT_IN_EUCLIDEAN] THEN
  DISCH_THEN(MP_TAC o MATCH_MP COMPACT_IMP_BOUNDED) THEN
  REWRITE_TAC[bounded; FORALL_IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_TAC `b:real`) THEN EXISTS_TAC `max b (&0)` THEN
  X_GEN_TAC `x:A` THEN ASM_CASES_TAC `(x:A) IN cs` THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `x:A`) THEN ASM_REWRITE_TAC[] THEN
    REAL_ARITH_TAC;
    ASM_SIMP_TAC[COMPLEX_NORM_CX] THEN REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The kernel (x,z) |-> f(x^-1 d (z x)) of the lower side is continuous on   *)
(* GL2 of the adeles times the ideles.                                       *)
(* ------------------------------------------------------------------------- *)

let ORBV_LOWER_KERNEL_CONTINUOUS = prove
 (`!(k:A ring) (d:orbv_ak^2^2) (f:orbv_ak^2^2->complex).
      number_field k /\
      d IN group_carrier(general_linear_group(adele_ring k)) /\
      continuous_map
       (general_linear_topology (adele_ring k) (adele_topology k),euclidean) f
      ==> continuous_map
           (prod_topology
             (general_linear_topology (adele_ring k) (adele_topology k))
             (idele_topology k),euclidean)
           (\p. f(ring_matrix_mul (adele_ring k)
                   (ring_matrix_mul (adele_ring k)
                      (ring_matrix_inv (adele_ring k) (FST p)) d)
                   (ring_matrix_mul (adele_ring k)
                      (ring_matrix_scalar (adele_ring k) (SND p)) (FST p))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `k:A ring` ORBV_ADELE_GL2_FACTS) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring`
    (INST_TYPE [`:2`,`:N`] ORBV_CONTINUOUS_MAP_IDELE_RING_MATRIX_SCALAR)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC
   `G = general_linear_group(adele_ring (k:A ring)):(orbv_ak^2^2)group` THEN
  ABBREV_TAC
   `top = general_linear_topology (adele_ring (k:A ring)) (adele_topology k)
          :(orbv_ak^2^2)topology` THEN
  SUBGOAL_THEN `topspace top = group_carrier (G:(orbv_ak^2^2)group)`
  ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["top"; "G"] THEN
    REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\p:orbv_ak^2^2#orbv_ak.
       (f:orbv_ak^2^2->complex)
        (ring_matrix_mul (adele_ring k)
           (ring_matrix_mul (adele_ring k)
              (ring_matrix_inv (adele_ring k) (FST p)) d)
           (ring_matrix_mul (adele_ring k)
              (ring_matrix_scalar (adele_ring k) (SND p)) (FST p)))) =
    f o (\p. group_mul G (group_mul G (group_inv G (FST p)) d)
                         (group_mul G
                            (ring_matrix_scalar (adele_ring k) (SND p))
                            (FST p)))`
  SUBST1_TAC THENL
   [EXPAND_TAC "G" THEN REWRITE_TAC[o_DEF; GENERAL_LINEAR_GROUP];
    ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
  EXISTS_TAC `top:(orbv_ak^2^2)topology` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_MAP_GROUP_INV THEN
      ASM_REWRITE_TAC[ETA_AX; CONTINUOUS_MAP_FST];
      ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST]];
    MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
    ASM_REWRITE_TAC[ETA_AX; CONTINUOUS_MAP_FST] THEN
    SUBGOAL_THEN
     `(\p:orbv_ak^2^2#orbv_ak.
         ring_matrix_scalar (adele_ring (k:A ring)) (SND p):orbv_ak^2^2) =
      ring_matrix_scalar (adele_ring k) o SND`
    SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC `idele_topology (k:A ring)` THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_SND]]);;

(* ------------------------------------------------------------------------- *)
(* The argument x^-1 d (z x) of the lower term: it is x^-1 ((z d) x), the    *)
(* argument of the orbital integral at the scaled element, and it does not   *)
(* change when x is multiplied on the left by an element of the centralizer  *)
(* of d.                                                                     *)
(* ------------------------------------------------------------------------- *)

let ORBV_KERNEL_IDENTITIES = prove
 (`!(k:A ring) (d:orbv_ak^2^2) x z.
     number_field k /\
     d IN group_carrier(general_linear_group(adele_ring k)) /\
     x IN group_carrier(general_linear_group(adele_ring k)) /\
     ring_unit (adele_ring k) z
     ==> ring_matrix_mul (adele_ring k)
           (ring_matrix_mul (adele_ring k)
              (ring_matrix_inv (adele_ring k) x) d)
           (ring_matrix_mul (adele_ring k)
              (ring_matrix_scalar (adele_ring k) z) x) =
         group_mul (general_linear_group(adele_ring k))
           (group_inv (general_linear_group(adele_ring k)) x)
           (group_mul (general_linear_group(adele_ring k))
              (ring_matrix_mul (adele_ring k)
                 (ring_matrix_scalar (adele_ring k) z) d) x) /\
         (!y. y IN group_centralizer (general_linear_group(adele_ring k)) {d}
              ==> ring_matrix_mul (adele_ring k)
                    (ring_matrix_mul (adele_ring k)
                       (ring_matrix_inv (adele_ring k)
                          (group_mul (general_linear_group(adele_ring k)) y x))
                       d)
                    (ring_matrix_mul (adele_ring k)
                       (ring_matrix_scalar (adele_ring k) z)
                       (group_mul (general_linear_group(adele_ring k)) y x)) =
                  ring_matrix_mul (adele_ring k)
                    (ring_matrix_mul (adele_ring k)
                       (ring_matrix_inv (adele_ring k) x) d)
                    (ring_matrix_mul (adele_ring k)
                       (ring_matrix_scalar (adele_ring k) z) x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(ring_matrix_mul (adele_ring (k:A ring))
     :orbv_ak^2^2->orbv_ak^2^2->orbv_ak^2^2) =
    group_mul (general_linear_group(adele_ring k)) /\
    (ring_matrix_inv (adele_ring (k:A ring)):orbv_ak^2^2->orbv_ak^2^2) =
    group_inv (general_linear_group(adele_ring k))`
  STRIP_ASSUME_TAC THENL [REWRITE_TAC[GENERAL_LINEAR_GROUP]; ALL_TAC] THEN
  SUBGOAL_THEN `(z:orbv_ak) IN ring_carrier(adele_ring (k:A ring))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(ring_matrix_scalar (adele_ring (k:A ring)) z:orbv_ak^2^2) IN
    group_carrier(general_linear_group(adele_ring k)) /\
    (!y:orbv_ak^2^2.
        y IN group_carrier(general_linear_group(adele_ring k))
        ==> ring_matrix_mul (adele_ring k)
              (ring_matrix_scalar (adele_ring k) z) y =
            ring_matrix_mul (adele_ring k) y
              (ring_matrix_scalar (adele_ring k) z))`
  MP_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_SCALAR] THEN
      FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
      REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_MATRIX_SCALAR_CENTRAL THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `G = general_linear_group(adele_ring (k:A ring)):(orbv_ak^2^2)group` THEN
  ABBREV_TAC
   `s:orbv_ak^2^2 = ring_matrix_scalar (adele_ring (k:A ring)) z` THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`G:(orbv_ak^2^2)group`; `x:orbv_ak^2^2`; `d:orbv_ak^2^2`;
                 `s:orbv_ak^2^2`] GROUP_CONJUGATE_CENTRAL_SHIFT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "e1") (LABEL_TAC "e2")) THEN
  CONJ_TAC THENL [USE_THEN "e1" ACCEPT_TAC; ALL_TAC] THEN
  X_GEN_TAC `y:orbv_ak^2^2` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(y:orbv_ak^2^2) IN group_carrier G /\ group_mul G y d = group_mul G d y`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(y:orbv_ak^2^2) IN group_centralizer G {d}` THEN
    MP_TAC(ISPECL [`G:(orbv_ak^2^2)group`; `{d:orbv_ak^2^2}`]
      GROUP_CENTRALIZER) THEN
    ASM_REWRITE_TAC[SING_SUBSET] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[IN_ELIM_THM; IN_SING; FORALL_UNWIND_THM2];
    ALL_TAC] THEN
  SUBGOAL_THEN `group_mul G (y:orbv_ak^2^2) x IN group_carrier G`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GROUP_MUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`G:(orbv_ak^2^2)group`; `group_mul G y x:orbv_ak^2^2`;
                 `d:orbv_ak^2^2`; `s:orbv_ak^2^2`]
    GROUP_CONJUGATE_CENTRAL_SHIFT) THEN
  ORBV_WITHOUT ["e1"; "e2"] (ASM_REWRITE_TAC[]) THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  USE_THEN "e2" SUBST1_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC GROUP_CONJUGATE_CENTRALIZER_TRANSLATE THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The weight of the lower side: one continuous function wt with compact     *)
(* support that is a section function for f at z c for EVERY central unit z, *)
(* and a compact set of ideles outside which the kernel vanishes.            *)
(* ------------------------------------------------------------------------- *)

let ORBV_LOWER_WEIGHT = prove
 (`!(k:A ring) (c:A^2^2) (f:orbv_ak^2^2->complex) nu1.
     number_field k /\ c IN gl2_elliptic_cell k /\
     continuous_map
      (general_linear_topology (adele_ring k) (adele_topology k),euclidean) f
        /\
     (?cs. compact_in (general_linear_topology (adele_ring k)
                         (adele_topology k)) cs /\
           !x. ~(x IN cs) ==> f x = Cx(&0)) /\
     haar_measure
      (subgroup_generated (general_linear_group(adele_ring k))
        (group_centralizer (general_linear_group(adele_ring k))
          {ring_matrix_map (adele_map k) c:orbv_ak^2^2}))
      (subtopology (general_linear_topology (adele_ring k) (adele_topology k))
        (group_centralizer (general_linear_group(adele_ring k))
          {ring_matrix_map (adele_map k) c:orbv_ak^2^2})) nu1
     ==> ?wt cz kw.
           continuous_map
            (general_linear_topology (adele_ring k) (adele_topology k),
             euclideanreal) wt /\
           (!x. &0 <= wt x) /\
           compact_in (general_linear_topology (adele_ring k)
                         (adele_topology k)) kw /\
           (!x. ~(x IN kw) ==> wt x = &0) /\
           compact_in (idele_topology k) cz /\
           (!x z. x IN group_carrier(general_linear_group(adele_ring k)) /\
                  ring_unit (adele_ring k) z /\
                  ~(f(ring_matrix_mul (adele_ring k)
                        (ring_matrix_mul (adele_ring k)
                           (ring_matrix_inv (adele_ring k) x)
                           (ring_matrix_map (adele_map k) c))
                        (ring_matrix_mul (adele_ring k)
                           (ring_matrix_scalar (adele_ring k) z) x)) =
                    Cx(&0))
                  ==> z IN cz /\
                      measure_real_integral nu1
                       (\t. wt(group_mul (general_linear_group(adele_ring k))
                                         t x)) = &1) /\
           (!z. ring_unit (adele_ring k) z
                ==> section_fn_on (general_linear_group(adele_ring k))
                      (general_linear_topology (adele_ring k)
                                               (adele_topology k))
                      (ring_matrix_mul (adele_ring k)
                         (ring_matrix_scalar (adele_ring k) z)
                         (ring_matrix_map (adele_map k) c))
                      nu1 f wt)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (l,th) -> LABEL_TAC l th)
     (zip ["nf"; "cell"; "fc"; "fsup"; "hnu1"] (CONJUNCTS th))) THEN
  MP_TAC(ISPECL [`k:A ring`; `c:A^2^2`; `f:orbv_ak^2^2->complex`]
    ORBV_LOWER_SUPPORT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `cz:orbv_ak->bool`
   (X_CHOOSE_THEN `dx:orbv_ak^2^2->bool`
     (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "supp"))))) THEN
  MP_TAC(SPEC `k:A ring` ORBV_ADELE_GL2_FACTS) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `c:A^2^2`] ORBV_ELLIPTIC_ADELIC_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`;
                 `ring_matrix_map (adele_map (k:A ring))
                   (c:A^2^2):orbv_ak^2^2`]
    ORBV_CENTRALIZER_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `c:A^2^2`; `nu1:(orbv_ak^2^2)measure_space`]
    ORBV_LOWER_GROUP_FACTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  ABBREV_TAC
   `ca:orbv_ak^2^2 = ring_matrix_map (adele_map (k:A ring)) (c:A^2^2)` THEN
  ABBREV_TAC
   `G = general_linear_group(adele_ring (k:A ring)):(orbv_ak^2^2)group` THEN
  ABBREV_TAC
   `top = general_linear_topology (adele_ring (k:A ring)) (adele_topology k)
          :(orbv_ak^2^2)topology` THEN
  ABBREV_TAC `hs = group_centralizer G {ca:orbv_ak^2^2}` THEN
  MP_TAC(ISPECL
   [`G:(orbv_ak^2^2)group`; `top:(orbv_ak^2^2)topology`;
    `hs:orbv_ak^2^2->bool`; `nu1:(orbv_ak^2^2)measure_space`;
    `dx:orbv_ak^2^2->bool`]
    EXISTS_CONTINUOUS_COMPACT_SUPPORT_INTEGRAL_COMP_MUL_EQ_ONE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `wt:orbv_ak^2^2->real`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
     (X_CHOOSE_THEN `kw:orbv_ak^2^2->bool` STRIP_ASSUME_TAC)
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "one"))))) THEN
  MAP_EVERY EXISTS_TAC
   [`wt:orbv_ak^2^2->real`; `cz:orbv_ak->bool`; `kw:orbv_ak^2^2->bool`] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!x z. x IN group_carrier G /\ ring_unit (adele_ring (k:A ring)) z /\
          ~((f:orbv_ak^2^2->complex)
             (ring_matrix_mul (adele_ring k)
                (ring_matrix_mul (adele_ring k)
                   (ring_matrix_inv (adele_ring k) x) ca)
                (ring_matrix_mul (adele_ring k)
                   (ring_matrix_scalar (adele_ring k) z) x)) = Cx(&0))
          ==> z IN cz /\
              measure_real_integral nu1
                (\t:orbv_ak^2^2. wt(group_mul G t x)) = &1`
  (LABEL_TAC "main") THENL
   [MAP_EVERY X_GEN_TAC [`x:orbv_ak^2^2`; `z:orbv_ak`] THEN DISCH_TAC THEN
    USE_THEN "supp" (MP_TAC o SPECL [`x:orbv_ak^2^2`; `z:orbv_ak`]) THEN
    ORBV_WITHOUT ["supp"]
     (ASM_REWRITE_TAC[]) THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `t:orbv_ak^2^2` (X_CHOOSE_THEN `y:orbv_ak^2^2`
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
         SUBST1_TAC))))) THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "one" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `z:orbv_ak` THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[section_fn_on] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_IMP_BOREL_MEASURABLE_MAP THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC CLOSED_COMPACT_IN THEN EXISTS_TAC `kw:orbv_ak^2^2->bool` THEN
    ASM_REWRITE_TAC[CLOSED_IN_CLOSURE_OF] THEN
    MATCH_MP_TAC CLOSURE_OF_MINIMAL THEN
    ASM_SIMP_TAC[COMPACT_IN_IMP_CLOSED_IN] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    UNDISCH_TAC
     `!x:orbv_ak^2^2. ~(x IN kw) ==> (wt:orbv_ak^2^2->real) x = &0` THEN
    MESON_TAC[];
    X_GEN_TAC `x:orbv_ak^2^2` THEN REWRITE_TAC[COMPLEX_VEC_0] THEN
    STRIP_TAC THEN
    USE_THEN "main" (MP_TAC o SPECL [`x:orbv_ak^2^2`; `z:orbv_ak`]) THEN
    ORBV_WITHOUT ["main"]
     (ASM_REWRITE_TAC[]) THEN
    MP_TAC(ISPECL [`k:A ring`; `ca:orbv_ak^2^2`; `x:orbv_ak^2^2`; `z:orbv_ak`]
      ORBV_KERNEL_IDENTITIES) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The facts about a Haar measure of a second countable group that the       *)
(* integration lemmas ask for.                                               *)
(* ------------------------------------------------------------------------- *)

let HAAR_MEASURE_BASIC_FACTS = prove
 (`!(G:A group) top m.
        haar_measure G top m /\ second_countable top
        ==> measure_carrier m = topspace top /\
            topspace top = group_carrier G /\
            measure_carrier m = group_carrier G /\
            (!s. borel_in top s ==> s IN measure_sets m) /\
            (!c. compact_in top c ==> c IN measure_finite m) /\
            sigma_finite_measure m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `top:A topology`; `m:A measure_space`]
    HAAR_MEASURE_SIGMA_FINITE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  UNDISCH_TAC `haar_measure (G:A group) top m` THEN
  REWRITE_TAC[haar_measure; radon_measure; left_invariant_measure] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN ASM_MESON_TAC[]);;

let MEASURE_REAL_INTEGRAL_EQ_1_IMP_INTEGRABLE = prove
 (`!(m:A measure_space) f.
        measure_real_integral m f = &1 ==> measure_real_integrable m f`,
  REPEAT GEN_TAC THEN REWRITE_TAC[measure_real_integral] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC);;

let MEASURE_MEASURABLE_CONTINUOUS_REAL = prove
 (`!(top:A topology) m (w:A->real).
        measure_carrier m = topspace top /\
        (!s. borel_in top s ==> s IN measure_sets m) /\
        continuous_map (top,euclideanreal) w
        ==> measure_measurable m (lift o w)`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[MEASURE_MEASURABLE_REAL] THEN
  X_GEN_TAC `t:real` THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  MATCH_MP_TAC OPEN_IMP_BOREL_IN THEN
  MP_TAC(ISPECL [`w:A->real`; `top:A topology`; `euclideanreal`;
                 `{r:real | r > t}`] OPEN_IN_CONTINUOUS_MAP_PREIMAGE) THEN
  ASM_REWRITE_TAC[GSYM REAL_OPEN_IN; REAL_OPEN_HALFSPACE_GT;
                  REWRITE_RULE[real_gt] REAL_OPEN_HALFSPACE_GT; IN_ELIM_THM;
                  real_gt]);;

(* ------------------------------------------------------------------------- *)
(* Integrals over a restricted measure only see the values on the set.       *)
(* ------------------------------------------------------------------------- *)

let MEASURE_INTEGRAL_RESTRICT_EQ_ON = prove
 (`!(m:A measure_space) s (f:A->real^N) f2.
        s IN measure_sets m /\ (!x. x IN s ==> f x = f2 x)
        ==> measure_integral (restrict_measure m s) f =
            measure_integral (restrict_measure m s) f2`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC MEASURE_INTEGRAL_EQ_ON_IMP THEN
  ASM_SIMP_TAC[RESTRICT_MEASURE]);;

let MEASURE_INTEGRAL_RESTRICT_ZERO_ON = prove
 (`!(m:A measure_space) s (f:A->real^N).
        s IN measure_sets m /\ (!x. x IN s ==> f x = vec 0)
        ==> measure_integral (restrict_measure m s) f = vec 0`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`restrict_measure (m:A measure_space) s`; `f:A->real^N`]
    MEASURE_INTEGRAL_ZERO_ON) THEN
  ASM_SIMP_TAC[RESTRICT_MEASURE]);;

(* ------------------------------------------------------------------------- *)
(* The parameter side of the lower formula. For a weight wt as in ORBV_      *)
(* LOWER_WEIGHT there is a function psi on GL2 of the adeles that is the     *)
(* central integral INT over u of chi(z) f(x^-1 c (z x)) dz at the points of *)
(* the group, is measurable, and whose integral against wt is the integral   *)
(* over u of chi(z) times the integral of wt(x) f(x^-1 (z c) x) dx (Fubini). *)
(* ------------------------------------------------------------------------- *)

let ORBV_LOWER_PARAM = prove
 (`!(k:A ring) nuz u chi (f:orbv_ak^2^2->complex) (c:A^2^2)
    (wt:orbv_ak^2^2->real) cz kw.
     number_field k /\
     haar_measure (unit_group(adele_ring k)) (idele_topology k) nuz /\
     open_in (idele_topology k) u /\
     continuous_map (idele_topology k,euclidean) chi /\
     continuous_map
      (general_linear_topology (adele_ring k) (adele_topology k),euclidean) f
        /\
     (?cs. compact_in (general_linear_topology (adele_ring k)
                         (adele_topology k)) cs /\
           !x. ~(x IN cs) ==> f x = Cx(&0)) /\
     c IN gl2_elliptic_cell k /\
     continuous_map
      (general_linear_topology (adele_ring k) (adele_topology k),
       euclideanreal) wt /\
     compact_in (general_linear_topology (adele_ring k) (adele_topology k))
                kw /\
     (!x. ~(x IN kw) ==> wt x = &0) /\
     compact_in (idele_topology k) cz /\
     (!x z. x IN group_carrier(general_linear_group(adele_ring k)) /\
            ring_unit (adele_ring k) z /\
            ~(f(ring_matrix_mul (adele_ring k)
                  (ring_matrix_mul (adele_ring k)
                     (ring_matrix_inv (adele_ring k) x)
                     (ring_matrix_map (adele_map k) c))
                  (ring_matrix_mul (adele_ring k)
                     (ring_matrix_scalar (adele_ring k) z) x)) = Cx(&0))
            ==> z IN cz)
     ==> ?psi.
           (!x. x IN group_carrier(general_linear_group(adele_ring k))
                ==> psi x =
                    measure_integral (restrict_measure nuz u)
                     (\z. chi z *
                          f(ring_matrix_mul (adele_ring k)
                             (ring_matrix_mul (adele_ring k)
                                (ring_matrix_inv (adele_ring k) x)
                                (ring_matrix_map (adele_map k) c))
                             (ring_matrix_mul (adele_ring k)
                                (ring_matrix_scalar (adele_ring k) z) x)))) /\
           (!x. x IN group_carrier(general_linear_group(adele_ring k)) /\
                ~(psi x = Cx(&0))
                ==> ?z. ring_unit (adele_ring k) z /\
                        ~(f(ring_matrix_mul (adele_ring k)
                              (ring_matrix_mul (adele_ring k)
                                 (ring_matrix_inv (adele_ring k) x)
                                 (ring_matrix_map (adele_map k) c))
                              (ring_matrix_mul (adele_ring k)
                                 (ring_matrix_scalar (adele_ring k) z) x)) =
                          Cx(&0))) /\
           measure_measurable
            (@m. haar_measure (general_linear_group(adele_ring k))
                   (general_linear_topology (adele_ring k) (adele_topology k))
                   m) psi /\
           measure_integrable
            (@m. haar_measure (general_linear_group(adele_ring k))
                   (general_linear_topology (adele_ring k) (adele_topology k))
                   m) (\x. psi x * Cx(wt x)) /\
           measure_integral
            (@m. haar_measure (general_linear_group(adele_ring k))
                   (general_linear_topology (adele_ring k) (adele_topology k))
                   m) (\x. psi x * Cx(wt x)) =
           measure_integral (restrict_measure nuz u)
            (\z. chi z *
                 measure_integral
                  (@m. haar_measure (general_linear_group(adele_ring k))
                         (general_linear_topology (adele_ring k)
                                                  (adele_topology k)) m)
                  (\x. wt x %
                       f(group_mul (general_linear_group(adele_ring k))
                           (group_inv (general_linear_group(adele_ring k)) x)
                           (group_mul (general_linear_group(adele_ring k))
                              (ring_matrix_mul (adele_ring k)
                                 (ring_matrix_scalar (adele_ring k) z)
                                 (ring_matrix_map (adele_map k) c)) x))))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (l,th) -> LABEL_TAC l th)
     (zip ["nf"; "hnuz"; "uop"; "chic"; "fc"; "fsup"; "cell"; "wc"; "kwc";
           "wk"; "czc"; "zs"]
          (CONJUNCTS th))) THEN
  MP_TAC(SPEC `k:A ring` ORBV_ADELE_GL2_FACTS) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `c:A^2^2`] ORBV_ELLIPTIC_ADELIC_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` SECOND_COUNTABLE_IDELE_TOPOLOGY) THEN
  MP_TAC(ISPEC `k:A ring` HAUSDORFF_SPACE_IDELE_TOPOLOGY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!z:orbv_ak. z IN topspace(idele_topology (k:A ring)) <=>
                ring_unit (adele_ring k) z`
  (LABEL_TAC "units") THENL
   [ASM_SIMP_TAC[TOPSPACE_IDELE_TOPOLOGY; IN_ELIM_THM]; ALL_TAC] THEN
  ABBREV_TAC
   `ca:orbv_ak^2^2 = ring_matrix_map (adele_map (k:A ring)) (c:A^2^2)` THEN
  ABBREV_TAC
   `G = general_linear_group(adele_ring (k:A ring)):(orbv_ak^2^2)group` THEN
  ABBREV_TAC
   `top = general_linear_topology (adele_ring (k:A ring)) (adele_topology k)
          :(orbv_ak^2^2)topology` THEN
  ABBREV_TAC
   `mk = (@m:(orbv_ak^2^2)measure_space. haar_measure G top m)` THEN
  SUBGOAL_THEN
   `!x:orbv_ak^2^2. x IN topspace top <=> x IN group_carrier G`
  (LABEL_TAC "gcar") THENL
   [MAP_EVERY EXPAND_TAC ["top"; "G"] THEN
    REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:(orbv_ak^2^2)group`; `top:(orbv_ak^2^2)topology`;
                 `mk:(orbv_ak^2^2)measure_space`] HAAR_MEASURE_BASIC_FACTS)
                   THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> let l = CONJUNCTS th in
     MAP_EVERY ASSUME_TAC [el 0 l; el 3 l; el 4 l; el 5 l]) THEN
  MP_TAC(ISPECL [`unit_group(adele_ring (k:A ring))`;
                 `idele_topology (k:A ring)`; `nuz:(orbv_ak)measure_space`]
    HAAR_MEASURE_BASIC_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> let l = CONJUNCTS th in
     MAP_EVERY ASSUME_TAC [el 0 l; el 3 l; el 4 l; el 5 l]) THEN
  USE_THEN "fsup" (X_CHOOSE_THEN `cs:orbv_ak^2^2->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`top:(orbv_ak^2^2)topology`; `f:orbv_ak^2^2->complex`;
                 `cs:orbv_ak^2^2->bool`]
    CONTINUOUS_MAP_COMPACT_SUPPORT_NORM_BOUND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `bf:real`) THEN
  MP_TAC(ISPECL [`top:(orbv_ak^2^2)topology`; `\x:orbv_ak^2^2. Cx(wt x)`;
                 `kw:orbv_ak^2^2->bool`]
    CONTINUOUS_MAP_COMPACT_SUPPORT_NORM_BOUND) THEN
  ASM_SIMP_TAC[CONTINUOUS_MAP_CX; COMPLEX_NORM_CX] THEN
  DISCH_THEN(X_CHOOSE_TAC `bw:real`) THEN
  MP_TAC(ISPECL [`idele_topology (k:A ring)`; `euclidean:(complex)topology`;
                 `chi:orbv_ak->complex`; `cz:orbv_ak->bool`]
    IMAGE_COMPACT_IN) THEN
  ASM_REWRITE_TAC[COMPACT_IN_EUCLIDEAN] THEN
  DISCH_THEN(MP_TAC o MATCH_MP COMPACT_IMP_BOUNDED) THEN
  REWRITE_TAC[bounded; FORALL_IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_TAC `bc:real`) THEN
  ABBREV_TAC
   `chi1 = \z:orbv_ak. (chi:orbv_ak->complex) z *
                       (if z IN u INTER cz then Cx(&1) else Cx(&0))` THEN
  ABBREV_TAC
   `ph = \p:orbv_ak^2^2#orbv_ak.
           (f:orbv_ak^2^2->complex)
            (ring_matrix_mul (adele_ring (k:A ring))
               (ring_matrix_mul (adele_ring k)
                  (ring_matrix_inv (adele_ring k) (FST p)) ca)
               (ring_matrix_mul (adele_ring k)
                  (ring_matrix_scalar (adele_ring k) (SND p)) (FST p)))` THEN
  SUBGOAL_THEN
   `borel_measurable_map (idele_topology (k:A ring),euclidean)
                         (chi1:orbv_ak->complex)`
  (LABEL_TAC "c1") THENL
   [EXPAND_TAC "chi1" THEN
    MATCH_MP_TAC BOREL_MEASURABLE_MAP_COMPLEX_MUL THEN CONJ_TAC THENL
     [REWRITE_TAC[ETA_AX] THEN
      MATCH_MP_TAC CONTINUOUS_IMP_BOREL_MEASURABLE_MAP THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC BOREL_MEASURABLE_MAP_COND_CONST THEN
      MATCH_MP_TAC BOREL_IN_INTER THEN
      ASM_SIMP_TAC[OPEN_IMP_BOREL_IN] THEN
      MATCH_MP_TAC CLOSED_IMP_BOREL_IN THEN
      MATCH_MP_TAC COMPACT_IN_IMP_CLOSED_IN THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z:orbv_ak. norm((chi1:orbv_ak->complex) z) <= max bc (&0)`
  (LABEL_TAC "c2") THENL
   [X_GEN_TAC `z:orbv_ak` THEN EXPAND_TAC "chi1" THEN REWRITE_TAC[IN_INTER]
     THEN
    COND_CASES_TAC THEN
    REWRITE_TAC[COMPLEX_MUL_RID; COMPLEX_MUL_RZERO; COMPLEX_NORM_0] THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `z:orbv_ak` o check
       (fun th -> can (find_term ((=) `bc:real`)) (concl th))) THEN
      ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `continuous_map (prod_topology top (idele_topology (k:A ring)),euclidean)
                   (ph:orbv_ak^2^2#orbv_ak->complex)`
  (LABEL_TAC "p1") THENL
   [EXPAND_TAC "ph" THEN
    MP_TAC(ISPECL [`k:A ring`; `ca:orbv_ak^2^2`; `f:orbv_ak^2^2->complex`]
      ORBV_LOWER_KERNEL_CONTINUOUS) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x z. norm((ph:orbv_ak^2^2#orbv_ak->complex)(x,z)) <= bf) /\
    (!x z. x IN group_carrier G /\ ring_unit (adele_ring (k:A ring)) z /\
           ~(z IN cz)
           ==> (ph:orbv_ak^2^2#orbv_ak->complex)(x,z) = Cx(&0))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "ph" THEN ASM_REWRITE_TAC[] THEN
    REPEAT GEN_TAC THEN ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN
    REWRITE_TAC[DE_MORGAN_THM] THEN DISCH_TAC THEN
    ASM_CASES_TAC `(x:orbv_ak^2^2) IN group_carrier G` THEN
    ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `ring_unit (adele_ring (k:A ring)) (z:orbv_ak)` THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "zs" MATCH_MP_TAC THEN EXISTS_TAC `x:orbv_ak^2^2` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `borel_measurable_map (top,euclidean) (\x:orbv_ak^2^2. Cx(wt x))`
  (LABEL_TAC "wb") THENL
   [MATCH_MP_TAC CONTINUOUS_IMP_BOREL_MEASURABLE_MAP THEN
    MATCH_MP_TAC CONTINUOUS_MAP_CX THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`top:(orbv_ak^2^2)topology`; `idele_topology (k:A ring)`;
    `mk:(orbv_ak^2^2)measure_space`; `nuz:(orbv_ak)measure_space`;
    `chi1:orbv_ak->complex`; `ph:orbv_ak^2^2#orbv_ak->complex`;
    `cz:orbv_ak->bool`; `max bc (&0)`; `bf:real`]
    MEASURE_MEASURABLE_PARAMETER_INTEGRAL) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(LABEL_TAC "pmeas") THEN
  MP_TAC(ISPECL
   [`top:(orbv_ak^2^2)topology`; `idele_topology (k:A ring)`;
    `mk:(orbv_ak^2^2)measure_space`; `nuz:(orbv_ak)measure_space`;
    `chi1:orbv_ak->complex`; `ph:orbv_ak^2^2#orbv_ak->complex`;
    `wt:orbv_ak^2^2->real`; `cz:orbv_ak->bool`; `kw:orbv_ak^2^2->bool`;
    `max bc (&0)`; `bf:real`; `bw:real`]
    MEASURE_INTEGRAL_PARAMETER_FUBINI) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "fint")
   (CONJUNCTS_THEN2 (LABEL_TAC "zint") (LABEL_TAC "fub"))) THEN
  SUBGOAL_THEN `(u:orbv_ak->bool) IN measure_sets nuz` ASSUME_TAC THENL
   [ASM_SIMP_TAC[OPEN_IMP_BOREL_IN]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!z (w:complex).
        (~(z IN cz) ==> w = Cx(&0))
        ==> (chi1:orbv_ak->complex) z * w =
            (if z IN u then chi z * w else vec 0)`
  (LABEL_TAC "pw") THENL
   [REPEAT GEN_TAC THEN ASM_CASES_TAC `(z:orbv_ak) IN cz` THEN
    ASM_REWRITE_TAC[] THENL
     [EXPAND_TAC "chi1" THEN REWRITE_TAC[IN_INTER] THEN ASM_REWRITE_TAC[] THEN
      COND_CASES_TAC THEN
      REWRITE_TAC[COMPLEX_MUL_RID; COMPLEX_MUL_RZERO; COMPLEX_MUL_LZERO;
                  COMPLEX_VEC_0];
      DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[COMPLEX_MUL_RZERO; COMPLEX_VEC_0; COND_ID]];
    ALL_TAC] THEN
  EXISTS_TAC
   `\x:orbv_ak^2^2. measure_integral nuz
      (\z:orbv_ak. (chi1:orbv_ak->complex) z *
                   (ph:orbv_ak^2^2#orbv_ak->complex)(x,z))` THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!x z. (f:orbv_ak^2^2->complex)
           (ring_matrix_mul (adele_ring (k:A ring))
              (ring_matrix_mul (adele_ring k)
                 (ring_matrix_inv (adele_ring k) x) ca)
              (ring_matrix_mul (adele_ring k)
                 (ring_matrix_scalar (adele_ring k) z) x)) =
          (ph:orbv_ak^2^2#orbv_ak->complex)(x,z)`
   (fun th -> REWRITE_TAC[th]) THENL
   [EXPAND_TAC "ph" THEN REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `x:orbv_ak^2^2` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[MEASURE_INTEGRAL_RESTRICT_INDICATOR] THEN
    MATCH_MP_TAC MEASURE_INTEGRAL_EQ_ON_IMP THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `z:orbv_ak` THEN DISCH_TAC THEN
    USE_THEN "pw" MATCH_MP_TAC THEN DISCH_TAC THEN ASM_SIMP_TAC[];
    X_GEN_TAC `x:orbv_ak^2^2` THEN
    ONCE_REWRITE_TAC[TAUT `a /\ ~b ==> c <=> a /\ ~c ==> b`] THEN
    REWRITE_TAC[NOT_EXISTS_THM; TAUT `~(p /\ ~q) <=> p ==> q`] THEN
    STRIP_TAC THEN
    MATCH_MP_TAC(SMT[MEASURE_INTEGRAL_ZERO_ON; COMPLEX_VEC_0]
     `(!z:orbv_ak. z IN measure_carrier mm ==> fq z = Cx(&0))
      ==> measure_integral mm fq = Cx(&0)`) THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `z:orbv_ak` THEN DISCH_TAC THEN
    ORBV_WITHOUT ["pw"]
     (ASM_SIMP_TAC[COMPLEX_MUL_RZERO; COMPLEX_VEC_0; COND_ID]);
    USE_THEN "fub" SUBST1_TAC THEN
    ASM_SIMP_TAC[MEASURE_INTEGRAL_RESTRICT_INDICATOR] THEN
    MATCH_MP_TAC MEASURE_INTEGRAL_EQ_ON_IMP THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `z:orbv_ak` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `measure_integral mk
       (\x:orbv_ak^2^2.
          wt x %
          (f:orbv_ak^2^2->complex)
           (group_mul G (group_inv G x)
              (group_mul G
                 (ring_matrix_mul (adele_ring (k:A ring))
                    (ring_matrix_scalar (adele_ring k) z) ca) x))) =
      measure_integral mk
       (\x. (ph:orbv_ak^2^2#orbv_ak->complex)(x,z) * Cx(wt x))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC MEASURE_INTEGRAL_EQ_ON_IMP THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `x:orbv_ak^2^2` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `ca:orbv_ak^2^2`; `x:orbv_ak^2^2`;
                     `z:orbv_ak`] ORBV_KERNEL_IDENTITIES) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1) THEN
      EXPAND_TAC "ph" THEN REWRITE_TAC[COMPLEX_CMUL] THEN
      MATCH_ACCEPT_TAC COMPLEX_MUL_SYM;
      ALL_TAC] THEN
    USE_THEN "pw" MATCH_MP_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC(SMT[MEASURE_INTEGRAL_ZERO_ON; COMPLEX_VEC_0]
     `(!x:orbv_ak^2^2. x IN measure_carrier mm ==> fq x = Cx(&0))
      ==> measure_integral mm fq = Cx(&0)`) THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:orbv_ak^2^2` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[COMPLEX_MUL_LZERO]]);;

(* ------------------------------------------------------------------------- *)
(* THE LOWER FORMULA. The term of the class of an elliptic c over a          *)
(* fundamental domain dc of gam in the slab is the measure of the band of a  *)
(* fundamental domain dt of gam in the centralizer times the integral over u *)
(* of chi(z) times the orbital integral of f at z c (for the weight wt, a    *)
(* section function at z c for every central unit z). Convention form: if    *)
(* the band is not of finite measure, both sides are 0.                      *)
(* ------------------------------------------------------------------------- *)

let ORBV_LOWER = prove
 (`!(k:A ring) alpha beta nuz u chi (f:orbv_ak^2^2->complex) (c:A^2^2) dc nu1.
     number_field k /\
     haar_measure (unit_group(adele_ring k)) (idele_topology k) nuz /\
     open_in (idele_topology k) u /\
     continuous_map (idele_topology k,euclidean) chi /\
     continuous_map
      (general_linear_topology (adele_ring k) (adele_topology k),euclidean) f
        /\
     (?cs. compact_in (general_linear_topology (adele_ring k)
                         (adele_topology k)) cs /\
           !x. ~(x IN cs) ==> f x = Cx(&0)) /\
     c IN gl2_elliptic_cell k /\
     dc SUBSET det_norm_slab k alpha beta /\
     fundamental_domain
      (IMAGE (ring_matrix_map (adele_map k))
             (group_centralizer (general_linear_group k) {c}))
      (\a x. ring_matrix_mul (adele_ring k) a x)
      (restrict_measure
        (@m. haar_measure (general_linear_group(adele_ring k))
               (general_linear_topology (adele_ring k) (adele_topology k)) m)
        (det_norm_slab k alpha beta)) dc /\
     haar_measure
      (subgroup_generated (general_linear_group(adele_ring k))
        (group_centralizer (general_linear_group(adele_ring k))
          {ring_matrix_map (adele_map k) c:orbv_ak^2^2}))
      (subtopology (general_linear_topology (adele_ring k) (adele_topology k))
        (group_centralizer (general_linear_group(adele_ring k))
          {ring_matrix_map (adele_map k) c:orbv_ak^2^2})) nu1
     ==> ?dt wt.
           fundamental_domain
            (IMAGE (ring_matrix_map (adele_map k))
                   (group_centralizer (general_linear_group k) {c}))
            (group_mul (general_linear_group(adele_ring k))) nu1 dt /\
           (!z. ring_unit (adele_ring k) z
                ==> section_fn_on (general_linear_group(adele_ring k))
                      (general_linear_topology (adele_ring k)
                                               (adele_topology k))
                      (ring_matrix_mul (adele_ring k)
                         (ring_matrix_scalar (adele_ring k) z)
                         (ring_matrix_map (adele_map k) c))
                      nu1 f wt) /\
           continuous_map
            (general_linear_topology (adele_ring k) (adele_topology k),
             euclideanreal) wt /\
           (?kw. compact_in (general_linear_topology (adele_ring k)
                               (adele_topology k)) kw /\
                 !x. ~(x IN kw) ==> wt x = &0) /\
           measure_integral
            (restrict_measure
              (@m. haar_measure (general_linear_group(adele_ring k))
                     (general_linear_topology (adele_ring k)
                                              (adele_topology k)) m) dc)
            (\x. measure_integral (restrict_measure nuz u)
                  (\z. chi z *
                       f(ring_matrix_mul (adele_ring k)
                          (ring_matrix_mul (adele_ring k)
                             (group_inv (general_linear_group(adele_ring k)) x)
                             (ring_matrix_map (adele_map k) c))
                          (ring_matrix_mul (adele_ring k)
                             (ring_matrix_scalar (adele_ring k) z) x)))) =
           Cx(measure_value nu1
               (dt INTER
                {t | t IN group_centralizer (general_linear_group(adele_ring
                  k))
                            {ring_matrix_map (adele_map k) c:orbv_ak^2^2} /\
                     alpha <= idele_norm k (ring_matrix_det (adele_ring k) t)
                       /\
                     idele_norm k (ring_matrix_det (adele_ring k) t) <=
                       beta})) *
           measure_integral (restrict_measure nuz u)
            (\z. chi z *
                 measure_integral
                  (@m. haar_measure (general_linear_group(adele_ring k))
                         (general_linear_topology (adele_ring k)
                                                  (adele_topology k)) m)
                  (\x. wt x %
                       f(group_mul (general_linear_group(adele_ring k))
                           (group_inv (general_linear_group(adele_ring k)) x)
                           (group_mul (general_linear_group(adele_ring k))
                              (ring_matrix_mul (adele_ring k)
                                 (ring_matrix_scalar (adele_ring k) z)
                                 (ring_matrix_map (adele_map k) c)) x))))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (l,th) -> LABEL_TAC l th)
     (zip ["nf"; "hnuz"; "uop"; "chic"; "fc"; "fsup"; "cell"; "dcs"; "fdc";
           "hnu1"]
          (CONJUNCTS th))) THEN
  MP_TAC(SPEC `k:A ring` ORBV_ADELE_GL2_FACTS) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `c:A^2^2`] ORBV_ELLIPTIC_ADELIC_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`;
                 `ring_matrix_map (adele_map (k:A ring))
                   (c:A^2^2):orbv_ak^2^2`]
    ORBV_CENTRALIZER_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `c:A^2^2`; `nu1:(orbv_ak^2^2)measure_space`]
    ORBV_LOWER_GROUP_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(SPEC `k:A ring` ORBV_IDELE_NORM_DET_FACTS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`k:A ring`; `c:A^2^2`; `f:orbv_ak^2^2->complex`;
                 `nu1:(orbv_ak^2^2)measure_space`] ORBV_LOWER_WEIGHT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `wt:orbv_ak^2^2->real`
   (X_CHOOSE_THEN `cz:orbv_ak->bool`
     (X_CHOOSE_THEN `kw:orbv_ak^2^2->bool` (fun th ->
        MAP_EVERY (fun (l,th) -> LABEL_TAC l th)
         (zip ["wc"; "wpos"; "kwc"; "wk"; "czc"; "wone"; "wsec"]
              (CONJUNCTS th)))))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `nuz:(orbv_ak)measure_space`; `u:orbv_ak->bool`;
    `chi:orbv_ak->complex`; `f:orbv_ak^2^2->complex`; `c:A^2^2`;
    `wt:orbv_ak^2^2->real`; `cz:orbv_ak->bool`; `kw:orbv_ak^2^2->bool`]
    ORBV_LOWER_PARAM) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "wone" (MP_TAC o SPECL [`x:orbv_ak^2^2`; `z:orbv_ak`]) THEN
    ORBV_WITHOUT ["wone"]
     (ASM_REWRITE_TAC[]) THEN SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `psi:orbv_ak^2^2->complex` (fun th ->
     MAP_EVERY (fun (l,th) -> LABEL_TAC l th)
      (zip ["psieq"; "psinz"; "psim"; "psiint"; "psifub"]
           (CONJUNCTS th)))) THEN
  MP_TAC(ISPECL [`k:A ring`; `alpha:real`; `beta:real`;
                 `(@m:(orbv_ak^2^2)measure_space.
                     haar_measure (general_linear_group(adele_ring (k:A ring)))
                       (general_linear_topology (adele_ring k)
                                                (adele_topology k)) m)`]
    DET_NORM_SLAB_HAAR_MEASURABLE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "slm") THEN
  ABBREV_TAC
   `ca:orbv_ak^2^2 = ring_matrix_map (adele_map (k:A ring)) (c:A^2^2)` THEN
  ABBREV_TAC
   `gam = IMAGE (ring_matrix_map (adele_map (k:A ring)):A^2^2->orbv_ak^2^2)
                (group_centralizer (general_linear_group k) {c})` THEN
  ABBREV_TAC
   `G = general_linear_group(adele_ring (k:A ring)):(orbv_ak^2^2)group` THEN
  ABBREV_TAC
   `top = general_linear_topology (adele_ring (k:A ring)) (adele_topology k)
          :(orbv_ak^2^2)topology` THEN
  ABBREV_TAC
   `mk = (@m:(orbv_ak^2^2)measure_space. haar_measure G top m)` THEN
  ABBREV_TAC `hs = group_centralizer G {ca:orbv_ak^2^2}` THEN
  ABBREV_TAC `sl = det_norm_slab (k:A ring) alpha beta` THEN
  MP_TAC(ISPECL [`G:(orbv_ak^2^2)group`; `top:(orbv_ak^2^2)topology`;
                 `hs:orbv_ak^2^2->bool`; `nu1:(orbv_ak^2^2)measure_space`;
                 `gam:orbv_ak^2^2->bool`]
    FUNDAMENTAL_DOMAIN_EXACT_SUBGROUP_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `dt:orbv_ak^2^2->bool` (LABEL_TAC "fdt")) THEN
  MAP_EVERY EXISTS_TAC [`dt:orbv_ak^2^2->bool`; `wt:orbv_ak^2^2->real`] THEN
  ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [EXISTS_TAC `kw:orbv_ak^2^2->bool` THEN
    CONJ_TAC THENL [USE_THEN "kwc" ACCEPT_TAC; USE_THEN "wk" ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `fundamental_domain gam (group_mul G) (restrict_measure mk sl)
                       (dc:orbv_ak^2^2->bool)`
   (LABEL_TAC "fds") THENL
   [USE_THEN "fdc" MP_TAC THEN EXPAND_TAC "G" THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP; ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN `(hs:orbv_ak^2^2->bool) SUBSET group_carrier G` ASSUME_TAC THENL
   [MATCH_MP_TAC SUBGROUP_OF_IMP_SUBSET THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(gam:orbv_ak^2^2->bool) SUBSET group_carrier G` ASSUME_TAC
    THENL
   [MATCH_MP_TAC SUBGROUP_OF_IMP_SUBSET THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!x:orbv_ak^2^2. x IN sl ==> x IN group_carrier G`
   (LABEL_TAC "slcar") THENL
   [EXPAND_TAC "sl" THEN REWRITE_TAC[det_norm_slab; IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z x:orbv_ak^2^2. z IN gam /\ x IN sl ==> group_mul G z x IN sl`
   (LABEL_TAC "slinv") THENL
   [EXPAND_TAC "sl" THEN REWRITE_TAC[det_norm_slab; IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `(z:orbv_ak^2^2) IN group_carrier G` ASSUME_TAC THENL
     [UNDISCH_TAC `(z:orbv_ak^2^2) IN gam` THEN
      UNDISCH_TAC `(gam:orbv_ak^2^2->bool) SUBSET group_carrier G` THEN
      SET_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_MUL; REAL_MUL_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z:orbv_ak. z IN u ==> ring_unit (adele_ring (k:A ring)) z`
   (LABEL_TAC "uunit") THENL
   [USE_THEN "uop" (MP_TAC o MATCH_MP OPEN_IN_SUBSET) THEN
    ORBV_WITHOUT ["uop"]
     (ASM_SIMP_TAC[TOPSPACE_IDELE_TOPOLOGY; SUBSET; IN_ELIM_THM]);
    ALL_TAC] THEN
  SUBGOAL_THEN `(u:orbv_ak->bool) IN measure_sets nuz` (LABEL_TAC "um") THENL
   [SUBGOAL_THEN
     `!s:orbv_ak->bool.
        borel_in (idele_topology (k:A ring)) s ==> s IN measure_sets nuz`
    MATCH_MP_TAC THENL
     [USE_THEN "hnuz" MP_TAC THEN
      REWRITE_TAC[haar_measure; radon_measure] THEN SIMP_TAC[];
      MATCH_MP_TAC OPEN_IMP_BOREL_IN THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(dc:orbv_ak^2^2->bool) IN measure_sets mk`
   (LABEL_TAC "dcm") THENL
   [USE_THEN "fds"
     (MP_TAC o CONJUNCT1 o REWRITE_RULE[fundamental_domain]) THEN
    MP_TAC(ISPECL [`mk:(orbv_ak^2^2)measure_space`; `sl:orbv_ak^2^2->bool`]
      RESTRICT_MEASURE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th; IN_ELIM_THM]) THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y x:orbv_ak^2^2.
        y IN hs /\ x IN group_carrier G
        ==> (psi:orbv_ak^2^2->complex)(group_mul G y x) = psi x`
   (LABEL_TAC "finv") THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(y:orbv_ak^2^2) IN group_carrier G` ASSUME_TAC THENL
     [UNDISCH_TAC `(y:orbv_ak^2^2) IN hs` THEN
      UNDISCH_TAC `(hs:orbv_ak^2^2->bool) SUBSET group_carrier G` THEN
      SET_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `group_mul G (y:orbv_ak^2^2) x IN group_carrier G`
    ASSUME_TAC THENL
     [MATCH_MP_TAC GROUP_MUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "psieq" (fun th ->
      MP_TAC(SPEC `group_mul G (y:orbv_ak^2^2) x` th) THEN
      MP_TAC(SPEC `x:orbv_ak^2^2` th)) THEN
    ORBV_WITHOUT ["psieq"]
     (ASM_REWRITE_TAC[]) THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
    MATCH_MP_TAC MEASURE_INTEGRAL_RESTRICT_EQ_ON THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `z:orbv_ak` THEN DISCH_TAC THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN
    SUBGOAL_THEN `ring_unit (adele_ring (k:A ring)) (z:orbv_ak)`
    ASSUME_TAC THENL
     [USE_THEN "uunit" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `ca:orbv_ak^2^2`; `x:orbv_ak^2^2`; `z:orbv_ak`]
      ORBV_KERNEL_IDENTITIES) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `y:orbv_ak^2^2` o CONJUNCT2) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:orbv_ak^2^2.
        x IN group_carrier G
        ==> ((dt:orbv_ak^2^2->bool) INTER
             {y | y IN hs /\ group_mul G y x IN sl} IN measure_finite nu1 <=>
             dt INTER
             {t | t IN hs /\
                  alpha <= idele_norm (k:A ring)
                             (ring_matrix_det (adele_ring k) t) /\
                  idele_norm k (ring_matrix_det (adele_ring k) t) <= beta} IN
             measure_finite nu1) /\
            measure_value nu1
             (dt INTER {y | y IN hs /\ group_mul G y x IN sl}) =
            measure_value nu1
             (dt INTER
              {t | t IN hs /\
                   alpha <= idele_norm k (ring_matrix_det (adele_ring k) t) /\
                   idele_norm k (ring_matrix_det (adele_ring k) t) <= beta})`
   (LABEL_TAC "band") THENL
   [X_GEN_TAC `x:orbv_ak^2^2` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `c:A^2^2`; `nu1:(orbv_ak^2^2)measure_space`; `alpha:real`;
      `beta:real`; `dt:orbv_ak^2^2->bool`; `x:orbv_ak^2^2`]
      ORBV_LOWER_BAND) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `measure_measurable mk (lift o (wt:orbv_ak^2^2->real))`
   (LABEL_TAC "wmeas") THENL
   [MATCH_MP_TAC MEASURE_MEASURABLE_CONTINUOUS_REAL THEN
    EXISTS_TAC `top:(orbv_ak^2^2)topology` THEN
    MP_TAC(ISPECL [`G:(orbv_ak^2^2)group`; `top:(orbv_ak^2^2)topology`;
                   `mk:(orbv_ak^2^2)measure_space`]
      HAAR_MEASURE_BASIC_FACTS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:orbv_ak^2^2.
        x IN group_carrier G /\ ~((psi:orbv_ak^2^2->complex) x = Cx(&0))
        ==> measure_real_integrable nu1 (\y. wt(group_mul G y x)) /\
            measure_real_integral nu1 (\y. wt(group_mul G y x)) = &1`
   (LABEL_TAC "wone2") THENL
   [X_GEN_TAC `x:orbv_ak^2^2` THEN STRIP_TAC THEN
    MATCH_MP_TAC(MESON[MEASURE_REAL_INTEGRAL_EQ_1_IMP_INTEGRABLE]
     `measure_real_integral (m:A measure_space) fq = &1
      ==> measure_real_integrable m fq /\
          measure_real_integral m fq = &1`) THEN
    USE_THEN "psinz" (MP_TAC o SPEC `x:orbv_ak^2^2`) THEN
    ORBV_WITHOUT ["psinz"]
     (ASM_REWRITE_TAC[]) THEN
    DISCH_THEN(X_CHOOSE_THEN `z:orbv_ak` STRIP_ASSUME_TAC) THEN
    USE_THEN "wone" (MP_TAC o SPECL [`x:orbv_ak^2^2`; `z:orbv_ak`]) THEN
    ORBV_WITHOUT ["wone"]
     (ASM_REWRITE_TAC[]) THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_real_integrable mk
     (\x:orbv_ak^2^2. norm((psi:orbv_ak^2^2->complex) x) * wt x)`
   (LABEL_TAC "fwint") THENL
   [MP_TAC(ISPECL [`mk:(orbv_ak^2^2)measure_space`;
                   `\x:orbv_ak^2^2. (psi:orbv_ak^2^2->complex) x * Cx(wt x)`]
      MEASURE_INTEGRABLE_IMP_NORM_INTEGRABLE) THEN
    ASM_REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2) THEN
    MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN ABS_TAC THEN AP_TERM_TAC THEN
    ASM_REWRITE_TAC[REAL_ABS_REFL];
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC
   `measure_integral (restrict_measure mk (dc:orbv_ak^2^2->bool))
                     (psi:orbv_ak^2^2->complex)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC MEASURE_INTEGRAL_RESTRICT_EQ_ON THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `x:orbv_ak^2^2` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(x:orbv_ak^2^2) IN group_carrier G` ASSUME_TAC THENL
     [USE_THEN "slcar" MATCH_MP_TAC THEN
      UNDISCH_TAC `(x:orbv_ak^2^2) IN dc` THEN
      USE_THEN "dcs" MP_TAC THEN SET_TAC[];
      ALL_TAC] THEN
    USE_THEN "psieq" (MP_TAC o SPEC `x:orbv_ak^2^2`) THEN
    ORBV_WITHOUT ["psieq"]
     (ASM_REWRITE_TAC[]) THEN DISCH_THEN SUBST1_TAC THEN
    EXPAND_TAC "G" THEN REWRITE_TAC[GENERAL_LINEAR_GROUP];
    MP_TAC(ISPECL
     [`G:(orbv_ak^2^2)group`; `top:(orbv_ak^2^2)topology`;
      `mk:(orbv_ak^2^2)measure_space`; `hs:orbv_ak^2^2->bool`;
      `nu1:(orbv_ak^2^2)measure_space`; `gam:orbv_ak^2^2->bool`;
      `sl:orbv_ak^2^2->bool`; `dc:orbv_ak^2^2->bool`; `dt:orbv_ak^2^2->bool`;
      `psi:orbv_ak^2^2->complex`; `wt:orbv_ak^2^2->real`;
      `(dt:orbv_ak^2^2->bool) INTER
       {t | t IN hs /\
            alpha <= idele_norm (k:A ring)
                       (ring_matrix_det (adele_ring k) t) /\
            idele_norm k (ring_matrix_det (adele_ring k) t) <= beta} IN
       measure_finite nu1`;
      `measure_value nu1
        ((dt:orbv_ak^2^2->bool) INTER
         {t | t IN hs /\
              alpha <= idele_norm (k:A ring)
                         (ring_matrix_det (adele_ring k) t) /\
              idele_norm k (ring_matrix_det (adele_ring k) t) <= beta})`]
      HAAR_QUOTIENT_INTEGRAL_FUNDAMENTAL_DOMAIN_BAND) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The centralizer does not change when the element is multiplied by a       *)
(* central element (GROUP_CENTRALIZER_CENTRAL_MUL of FLT/cbd_orb_good.ml),   *)
(* for GL2 of the adeles and a scalar matrix.                                *)
(* ------------------------------------------------------------------------- *)

let ORBV_CENTRALIZER_SCALAR = prove
 (`!(k:A ring) (d:orbv_ak^2^2) z.
        d IN group_carrier(general_linear_group(adele_ring k)) /\
        ring_unit (adele_ring k) z
        ==> group_centralizer (general_linear_group(adele_ring k))
              {ring_matrix_mul (adele_ring k)
                 (ring_matrix_scalar (adele_ring k) z) d} =
            group_centralizer (general_linear_group(adele_ring k)) {d}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`general_linear_group(adele_ring (k:A ring)):(orbv_ak^2^2)group`;
    `ring_matrix_scalar (adele_ring (k:A ring)) z:orbv_ak^2^2`;
    `d:orbv_ak^2^2`] GROUP_CENTRALIZER_CENTRAL_MUL) THEN
  ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_SCALAR] THEN
  REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
  DISCH_THEN MATCH_MP_TAC THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC RING_MATRIX_SCALAR_CENTRAL THEN
  ASM_SIMP_TAC[RING_UNIT_IN_CARRIER]);;

(* ------------------------------------------------------------------------- *)
(* ORB_CLASS_VANISH: the term of the class of an elliptic c that is not a    *)
(* norm vanishes. From ORBV_LOWER with u = the norm ideles: the inner        *)
(* orbital integrals vanish by ORB_ADELIC_VANISH (FLT/cbd_orb_adelic.ml);    *)
(* the measure of the centralizer is that of                                 *)
(* ADELE_GL2_CENTRALIZER_HAAR_EXISTS (FLT/cbd_orb_torus.ml).                 *)
(* ------------------------------------------------------------------------- *)

let ORB_CLASS_VANISH = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) alpha beta s0 nuz omega xil s1 ph
   f chi0 (c:A^2^2) dc.
   cbd_cyclic_extension (k,l) h sg /\ cbd_measure_data k alpha beta s0 nuz
     omega /\
   hecke_character l xil /\
   FINITE s1 /\
   (!p. p IN s1 ==> prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})) /\
   (!p q. prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
          ~(p IN s1) /\ q IN prime_fibre (k,l) h p
          ==> ramification_index (ring_of_integers k,ring_of_integers l) h q =
            1) /\
   are_matching_at (k,l) h sg s1 ph f /\
   continuous_map (general_linear_topology (adele_ring k) (adele_topology
     k),euclidean) (f) /\
   (?c. compact_in (general_linear_topology (adele_ring k) (adele_topology k))
     c /\
        !x. ~(x IN c) ==> (f) x = Cx(&0)) /\
   chi0 IN cbd_norm_characters (k,l) h xil /\
   c IN gl2_elliptic_cell k /\
   ~(?d. d IN group_carrier(general_linear_group l:(B^2^2)group) /\
     is_norm_rep (k,l) h sg c d) /\
   dc SUBSET det_norm_slab k alpha beta /\
   fundamental_domain (IMAGE (ring_matrix_map (adele_map k))
     (group_centralizer (general_linear_group k:(A^2^2)group) {c})) (\a x.
     ring_matrix_mul (adele_ring k) a x)
     (restrict_measure (@m. haar_measure (general_linear_group(adele_ring k))
          (general_linear_topology (adele_ring k) (adele_topology k)) m)
            (det_norm_slab k alpha beta)) (dc)
   ==> measure_integral (restrict_measure (@m. haar_measure
     (general_linear_group(adele_ring k))
          (general_linear_topology (adele_ring k) (adele_topology k)) m) (dc))
     (\x. measure_integral (restrict_measure nuz (IMAGE (idelic_norm (k,l) h)
       {y | ring_unit (adele_ring l) y}))
            (\z. chi0 z * f(ring_matrix_mul (adele_ring k)
              (ring_matrix_mul (adele_ring k) (group_inv
                (general_linear_group(adele_ring k):(orbv_ak^2^2)group) x)
                (ring_matrix_map (adele_map k) (c):(orbv_ak^2^2)))
              (ring_matrix_mul (adele_ring k) (ring_matrix_scalar (adele_ring
                k) (z)) (x))))) = Cx(&0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (l,th) -> LABEL_TAC l th)
     (zip ["cyc"; "md"; "hxil"; "s1f"; "s1p"; "s1r"; "match"; "fc"; "fsup";
           "chi0"; "cell"; "nonorm"; "dcs"; "fdc"]
          (CONJUNCTS th))) THEN
  USE_THEN "cyc" (fun th ->
    let l = CONJUNCTS(REWRITE_RULE[cbd_cyclic_extension] th) in
    MAP_EVERY ASSUME_TAC [el 0 l; el 1 l; el 2 l; el 3 l]) THEN
  USE_THEN "md" (fun th ->
    LABEL_TAC "hnuz" (el 1 (CONJUNCTS(REWRITE_RULE[cbd_measure_data] th))))
      THEN
  SUBGOAL_THEN
   `continuous_map (idele_topology (k:A ring),euclidean)
                   (chi0:orbv_ak->complex)`
   (LABEL_TAC "chic") THENL
   [USE_THEN "chi0" MP_TAC THEN
    REWRITE_TAC[cbd_norm_characters; IN_ELIM_THM; hecke_character] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `u = IMAGE (idelic_norm (k:A ring,l:B ring) h)
              {y | ring_unit (adele_ring l) y}` THEN
  SUBGOAL_THEN `open_in (idele_topology (k:A ring)) (u:orbv_ak->bool)`
   (LABEL_TAC "uop") THENL
   [EXPAND_TAC "u" THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
      IDELIC_NORM_IMAGE_OPEN) THEN
    ASM_REWRITE_TAC[UNIT_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z:orbv_ak. z IN u ==> ring_unit (adele_ring (k:A ring)) z`
   (LABEL_TAC "uunit") THENL
   [USE_THEN "uop" (MP_TAC o MATCH_MP OPEN_IN_SUBSET) THEN
    ORBV_WITHOUT ["uop"]
     (ASM_SIMP_TAC[TOPSPACE_IDELE_TOPOLOGY; SUBSET; IN_ELIM_THM]);
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `c:A^2^2`] ORBV_ELLIPTIC_ADELIC_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2) THEN
  MP_TAC(ISPECL [`k:A ring`; `c:A^2^2`] ADELE_GL2_CENTRALIZER_HAAR_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `nu1:(orbv_ak^2^2)measure_space`
   (LABEL_TAC "hnu1")) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; `nuz:(orbv_ak)measure_space`;
    `u:orbv_ak->bool`; `chi0:orbv_ak->complex`; `f:orbv_ak^2^2->complex`;
    `c:A^2^2`; `dc:orbv_ak^2^2->bool`; `nu1:(orbv_ak^2^2)measure_space`]
    ORBV_LOWER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `dt:orbv_ak^2^2->bool`
   (X_CHOOSE_THEN `wt:orbv_ak^2^2->real`
     (CONJUNCTS_THEN2 (K ALL_TAC)
       (CONJUNCTS_THEN2 (LABEL_TAC "wsec")
         (CONJUNCTS_THEN2 (K ALL_TAC)
           (CONJUNCTS_THEN2 (K ALL_TAC) SUBST1_TAC)))))) THEN
  REWRITE_TAC[COMPLEX_ENTIRE] THEN DISJ2_TAC THEN
  REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN
  MATCH_MP_TAC MEASURE_INTEGRAL_RESTRICT_ZERO_ON THEN CONJ_TAC THENL
   [SUBGOAL_THEN
     `!s:orbv_ak->bool.
        borel_in (idele_topology (k:A ring)) s ==> s IN measure_sets nuz`
    MATCH_MP_TAC THENL
     [USE_THEN "hnuz" MP_TAC THEN
      REWRITE_TAC[haar_measure; radon_measure] THEN SIMP_TAC[];
      MATCH_MP_TAC OPEN_IMP_BOREL_IN THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  X_GEN_TAC `z:orbv_ak` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  REWRITE_TAC[COMPLEX_VEC_0; COMPLEX_ENTIRE] THEN DISJ2_TAC THEN
  SUBGOAL_THEN `ring_unit (adele_ring (k:A ring)) (z:orbv_ak)`
  ASSUME_TAC THENL
   [USE_THEN "uunit" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `ring_matrix_map (adele_map (k:A ring)) (c:A^2^2):orbv_ak^2^2`;
    `z:orbv_ak`] ORBV_CENTRALIZER_SCALAR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "ceq") THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `s1:(A->bool)->bool`;
    `ph:orbv_al^2^2->complex`; `f:orbv_ak^2^2->complex`; `c:A^2^2`;
    `z:orbv_ak`; `nu1:(orbv_ak^2^2)measure_space`;
    `measure_integral
      (@m. haar_measure (general_linear_group(adele_ring (k:A ring)))
             (general_linear_topology (adele_ring k) (adele_topology k)) m)
      (\x:orbv_ak^2^2.
          wt x %
          (f:orbv_ak^2^2->complex)
           (group_mul (general_linear_group(adele_ring k))
              (group_inv (general_linear_group(adele_ring k)) x)
              (group_mul (general_linear_group(adele_ring k))
                 (ring_matrix_mul (adele_ring k)
                    (ring_matrix_scalar (adele_ring k) z)
                    (ring_matrix_map (adele_map k) c)) x)))`]
    ORB_ADELIC_VANISH) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[is_orbital_integral_on] THEN
  EXISTS_TAC `wt:orbv_ak^2^2->real` THEN REWRITE_TAC[] THEN
  USE_THEN "wsec" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* PART 5. Fundamental domains in a product, bands of a fundamental          *)
(* domain under a multiplicative norm. (The integrals of an invariant        *)
(* function over two fundamental domains:                                    *)
(* FUNDAMENTAL_DOMAIN_REAL_INTEGRAL_EQ_GEN and                               *)
(* FUNDAMENTAL_DOMAIN_INTEGRAL_EQ of FLT/fundomain_unfold.ml.)               *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Fundamental domains in a product.                                         *)
(* The first lemma is a COPY, with its proof, of                             *)
(* RESTRICT_MEASURE_PUSHFORWARD_EQ_SELF of FLT/convslabhaar.ml, which        *)
(* is not in the closure of the needs lines of this file.                    *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The projected measure nu (the pushforward along p of m restricted to      *)

let FUNDAMENTAL_DOMAIN_OF_EXACT = prove
 (`!(h:B->bool) (act:B->A->A) (m:A measure_space) (s:A->bool).
        s IN measure_sets m /\
        (!x. x IN measure_carrier m ==> ?z. z IN h /\ act z x IN s) /\
        (!z w x y. z IN h /\ w IN h /\ x IN s /\ y IN s /\ act z x = act w y
                   ==> z = w)
        ==> fundamental_domain h act m s`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[fundamental_domain] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC MEASURE_AE_TRIVIAL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`z:B`; `w:B`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `IMAGE ((act:B->A->A) z) s INTER IMAGE (act w) s = {}`
   (fun th -> REWRITE_TAC[th; MEASURE_NULL_EMPTY]) THEN
  REWRITE_TAC[EXTENSION; IN_INTER; IN_IMAGE; NOT_IN_EMPTY] THEN
  ASM_MESON_TAC[]);;

let PROD_MEASURE_NULL_CARRIER_CROSS = prove
 (`!(m1:A measure_space) (m2:B measure_space) (e:B->bool).
        sigma_finite_measure m1 /\ measure_null m2 e
        ==> measure_null (prod_measure m1 m2) (measure_carrier m1 CROSS e)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (MP_TAC o GEN_REWRITE_RULE I [SIGMA_FINITE_MEASURE_INCREASING])
   (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [measure_null])) THEN
  DISCH_THEN(X_CHOOSE_THEN `a:num->A->bool` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN
  SUBGOAL_THEN
   `UNIONS {(a:num->A->bool) i | i IN (:num)} CROSS (e:B->bool) =
    UNIONS {a i CROSS e | i IN (:num)}`
  SUBST1_TAC THENL
   [REWRITE_TAC[UNIONS_GSPEC; EXTENSION; FORALL_PAIR_THM; IN_CROSS;
                IN_ELIM_THM; IN_UNIV] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC MEASURE_NULL_COUNTABLE_UNIONS THEN X_GEN_TAC `i:num` THEN
  REWRITE_TAC[measure_null] THEN
  MP_TAC(ISPECL [`m1:A measure_space`; `m2:B measure_space`;
                 `(a:num->A->bool) i`; `e:B->bool`]
    PROD_MEASURE_RECTANGLE) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[REAL_MUL_RZERO]);;

(* The product of two measure preserving bijections preserves the product    *)
(* measure.                                                                  *)

let ORBV_PROD_MEASURE_PUSHFORWARD_BIJ_BOTH = prove
 (`!(m1:A measure_space) (m2:B measure_space) (f1:A->A) (g1:A->A)
    (f2:B->B) (g2:B->B).
        sigma_finite_measure m1 /\ sigma_finite_measure m2 /\
        (!x. x IN measure_carrier m1
             ==> f1 x IN measure_carrier m1 /\ g1(f1 x) = x) /\
        (!x. x IN measure_carrier m1
             ==> g1 x IN measure_carrier m1 /\ f1(g1 x) = x) /\
        pushforward_measure f1 (measure_carrier m1) m1 = m1 /\
        (!y. y IN measure_carrier m2
             ==> f2 y IN measure_carrier m2 /\ g2(f2 y) = y) /\
        (!y. y IN measure_carrier m2
             ==> g2 y IN measure_carrier m2 /\ f2(g2 y) = y) /\
        pushforward_measure f2 (measure_carrier m2) m2 = m2
        ==> pushforward_measure (\z. f1(FST z),f2(SND z))
              (measure_carrier m1 CROSS measure_carrier m2)
              (prod_measure m1 m2) =
            prod_measure m1 m2`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`m1:A measure_space`; `m1:A measure_space`;
                 `m2:B measure_space`; `f1:A->A`; `g1:A->A`]
    PROD_MEASURE_PUSHFORWARD_BIJ) THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`m1:A measure_space`; `m2:B measure_space`;
                 `m2:B measure_space`; `f2:B->B`; `g2:B->B`]
    PROD_MEASURE_PUSHFORWARD_BIJ_SND) THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`\z:A#B. (f1:A->A)(FST z),SND z`; `\z:A#B. FST z,(f2:B->B)(SND z)`;
    `\z:A#B. (f1:A->A)(FST z),(f2:B->B)(SND z)`;
    `measure_carrier (m1:A measure_space) CROSS
     measure_carrier (m2:B measure_space)`;
    `measure_carrier (m1:A measure_space) CROSS
     measure_carrier (m2:B measure_space)`;
    `prod_measure (m1:A measure_space) (m2:B measure_space)`]
    PUSHFORWARD_MEASURE_COMPOSE) THEN
  ASM_REWRITE_TAC[PROD_MEASURE_CARRIER; FORALL_PAIR_THM; IN_CROSS] THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  REFL_TAC);;

(* A subgroup gp of a product group whose second projection is injective:    *)
(* (the whole first group) x (a fundamental domain of the second projection) *)
(* is a fundamental domain of gp for the product measure.                    *)

let FUNDAMENTAL_DOMAIN_PROD_CARRIER_CROSS = prove
 (`!(G1:A group) (G2:B group) (m1:A measure_space) (m2:B measure_space)
    gp d2.
        sigma_finite_measure m1 /\ sigma_finite_measure m2 /\
        measure_carrier m1 = group_carrier G1 /\
        gp SUBSET group_carrier G1 CROSS group_carrier G2 /\
        (!p q. p IN gp /\ q IN gp /\ SND p = SND q ==> p = q) /\
        fundamental_domain (IMAGE SND gp) (group_mul G2) m2 d2
        ==> fundamental_domain gp (group_mul (prod_group G1 G2))
              (prod_measure m1 m2) (group_carrier G1 CROSS d2)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (l,th) -> LABEL_TAC l th)
     (zip ["sf1"; "sf2"; "c1"; "gps"; "inj"; "fd"] (CONJUNCTS th))) THEN
  USE_THEN "fd" (fun th ->
    MAP_EVERY (fun (l,th) -> LABEL_TAC l th)
     (zip ["dm"; "dae"; "dnull"]
          (CONJUNCTS(REWRITE_RULE[fundamental_domain] th)))) THEN
  SUBGOAL_THEN
   `!u v. (u:A,v:B) IN gp ==> u IN group_carrier G1 /\ v IN group_carrier G2`
   (LABEL_TAC "gpc") THENL
   [USE_THEN "gps" MP_TAC THEN
    REWRITE_TAC[SUBSET; FORALL_PAIR_THM; IN_CROSS];
    ALL_TAC] THEN
  REWRITE_TAC[fundamental_domain] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC PROD_RECTANGLE_SETS_SIGMA THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "c1" (SUBST1_TAC o SYM) THEN REWRITE_TAC[MEASURE_SETS_CARRIER];
    USE_THEN "dae" (MP_TAC o REWRITE_RULE[measure_ae]) THEN
    DISCH_THEN(X_CHOOSE_THEN `e:B->bool`
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "cov"))) THEN
    REWRITE_TAC[measure_ae] THEN
    EXISTS_TAC `measure_carrier (m1:A measure_space) CROSS (e:B->bool)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC PROD_MEASURE_NULL_CARRIER_CROSS THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[PROD_MEASURE_CARRIER; FORALL_PAIR_THM; IN_CROSS] THEN
    MAP_EVERY X_GEN_TAC [`x:A`; `y:B`] THEN
    ASM_CASES_TAC `(x:A) IN measure_carrier m1` THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    USE_THEN "cov" (MP_TAC o SPEC `y:B`) THEN
    ORBV_WITHOUT ["cov"]
     (ASM_REWRITE_TAC[EXISTS_IN_IMAGE]) THEN
    REWRITE_TAC[EXISTS_PAIR_THM; PROD_GROUP; IN_CROSS] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `u:A` THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `v:B` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC GROUP_MUL THEN
    USE_THEN "gpc" (MP_TAC o SPECL [`u:A`; `v:B`]) THEN
    UNDISCH_TAC `(x:A) IN measure_carrier m1` THEN
    ORBV_WITHOUT ["gpc"] (ASM_REWRITE_TAC[]) THEN SIMP_TAC[];
    REWRITE_TAC[FORALL_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC [`u:A`; `v:B`; `u':A`; `v':B`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(v:B = v')` ASSUME_TAC THENL
     [DISCH_TAC THEN
      USE_THEN "inj" (MP_TAC o SPECL [`(u:A,v:B)`; `(u':A,v':B)`]) THEN
      ORBV_WITHOUT ["inj"]
     (ASM_REWRITE_TAC[]);
      ALL_TAC] THEN
    USE_THEN "dnull" (MP_TAC o SPECL [`v:B`; `v':B`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[IN_IMAGE] THEN CONJ_TAC THENL
       [EXISTS_TAC `(u:A,v:B)` THEN ASM_REWRITE_TAC[];
        EXISTS_TAC `(u':A,v':B)` THEN ASM_REWRITE_TAC[]];
      DISCH_TAC] THEN
    MATCH_MP_TAC MEASURE_NULL_SUBSET THEN
    EXISTS_TAC
     `measure_carrier (m1:A measure_space) CROSS
      (IMAGE (group_mul G2 (v:B)) d2 INTER IMAGE (group_mul G2 v') d2)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC PROD_MEASURE_NULL_CARRIER_CROSS THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[SUBSET; FORALL_PAIR_THM; IN_INTER; IN_IMAGE; EXISTS_PAIR_THM;
                IN_CROSS; PROD_GROUP; PAIR_EQ] THEN
    MAP_EVERY X_GEN_TAC [`a:A`; `b:B`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `x1:A` (X_CHOOSE_THEN `y1:B` STRIP_ASSUME_TAC))
     (X_CHOOSE_THEN `x2:A` (X_CHOOSE_THEN `y2:B` STRIP_ASSUME_TAC))) THEN
    REPEAT CONJ_TAC THENL
     [UNDISCH_TAC `a:A = group_mul G1 u x1` THEN DISCH_THEN SUBST1_TAC THEN
      USE_THEN "c1" SUBST1_TAC THEN MATCH_MP_TAC GROUP_MUL THEN
      USE_THEN "gpc" (MP_TAC o SPECL [`u:A`; `v:B`]) THEN
      ORBV_WITHOUT ["gpc"]
     (ASM_REWRITE_TAC[]) THEN SIMP_TAC[];
      EXISTS_TAC `y1:B` THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      EXISTS_TAC `y2:B` THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC]]);;

(* A subgroup gp of a product group; om an exact domain of its first         *)
(* projection, d2 an exact domain, in a stable set sl of the second group,   *)
(* of the elements of gp whose first component is the identity: every point  *)
(* of (first group) x sl has a translate in om x d2, and the translates of   *)
(* om x d2 by different elements of gp are disjoint.                         *)

let PROD_GROUP_EXACT_DOMAIN_CROSS = prove
 (`!(G1:A group) (G2:B group) gp om sl d2.
        gp subgroup_of prod_group G1 G2 /\
        om SUBSET group_carrier G1 /\
        (!z. z IN group_carrier G1
             ==> ?u v. (u,v) IN gp /\ group_mul G1 u z IN om) /\
        (!u v z. (u,v) IN gp /\ z IN om /\ group_mul G1 u z IN om
                 ==> u = group_id G1) /\
        sl SUBSET group_carrier G2 /\ d2 SUBSET sl /\
        (!u v x. (u,v) IN gp /\ x IN sl ==> group_mul G2 v x IN sl) /\
        (!x. x IN sl
             ==> ?v. (group_id G1,v) IN gp /\ group_mul G2 v x IN d2) /\
        (!v x. (group_id G1,v) IN gp /\ x IN d2 /\ group_mul G2 v x IN d2
               ==> v = group_id G2)
        ==> (!q. q IN group_carrier G1 CROSS sl
                 ==> ?p. p IN gp /\
                         group_mul (prod_group G1 G2) p q IN om CROSS d2) /\
            (!p p' q q'.
                 p IN gp /\ p' IN gp /\ q IN om CROSS d2 /\
                 q' IN om CROSS d2 /\
                 group_mul (prod_group G1 G2) p q =
                 group_mul (prod_group G1 G2) p' q'
                 ==> p = p')`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (l,th) -> LABEL_TAC l th)
     (zip ["sub"; "omc"; "e1"; "u1"; "slc"; "dds"; "stab"; "e2"; "u2"]
          (CONJUNCTS th))) THEN
  SUBGOAL_THEN
   `!u v. (u:A,v:B) IN gp ==> u IN group_carrier G1 /\ v IN group_carrier G2`
   (LABEL_TAC "gpc") THENL
   [USE_THEN "sub" (MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
    REWRITE_TAC[SUBSET; FORALL_PAIR_THM; PROD_GROUP; IN_CROSS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u v u' v'. (u:A,v:B) IN gp /\ (u',v') IN gp
                ==> (group_mul G1 u u',group_mul G2 v v') IN gp /\
                    (group_inv G1 u,group_inv G2 v) IN gp`
   (LABEL_TAC "gpm") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`prod_group (G1:A group) (G2:B group)`; `gp:A#B->bool`;
                   `(u:A,v:B)`; `(u':A,v':B)`] IN_SUBGROUP_MUL) THEN
    MP_TAC(ISPECL [`prod_group (G1:A group) (G2:B group)`; `gp:A#B->bool`;
                   `(u:A,v:B)`] IN_SUBGROUP_INV) THEN
    ASM_REWRITE_TAC[PROD_GROUP] THEN SIMP_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS] THEN
    MAP_EVERY X_GEN_TAC [`z:A`; `x:B`] THEN STRIP_TAC THEN
    USE_THEN "e1" (MP_TAC o SPEC `z:A`) THEN ORBV_WITHOUT ["e1"]
     (ASM_REWRITE_TAC[]) THEN
    DISCH_THEN(X_CHOOSE_THEN `u:A` (X_CHOOSE_THEN `v:B` STRIP_ASSUME_TAC)) THEN
    USE_THEN "e2" (MP_TAC o SPEC `group_mul G2 (v:B) x`) THEN ANTS_TAC THENL
     [USE_THEN "stab" MATCH_MP_TAC THEN EXISTS_TAC `u:A` THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `v2:B` STRIP_ASSUME_TAC)] THEN
    EXISTS_TAC `(group_mul G1 (group_id G1) (u:A),group_mul G2 (v2:B) v)` THEN
    CONJ_TAC THENL
     [USE_THEN "gpm" (MP_TAC o SPECL
       [`group_id (G1:A group)`; `v2:B`; `u:A`; `v:B`]) THEN
      ORBV_WITHOUT ["gpm"]
     (ASM_REWRITE_TAC[]) THEN SIMP_TAC[];
      ALL_TAC] THEN
    USE_THEN "gpc" (fun th ->
      MP_TAC(SPECL [`u:A`; `v:B`] th) THEN
      MP_TAC(SPECL [`group_id (G1:A group)`; `v2:B`] th)) THEN
    ORBV_WITHOUT ["gpc"]
     (ASM_REWRITE_TAC[]) THEN REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(x:B) IN group_carrier G2` ASSUME_TAC THENL
     [UNDISCH_TAC `(x:B) IN sl` THEN USE_THEN "slc" MP_TAC THEN SET_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[PROD_GROUP; IN_CROSS] THEN
    ASM_SIMP_TAC[GROUP_MUL_LID; GSYM GROUP_MUL_ASSOC; GROUP_MUL];
    ALL_TAC] THEN
  REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; PROD_GROUP; PAIR_EQ] THEN
  MAP_EVERY X_GEN_TAC
   [`u:A`; `v:B`; `u':A`; `v':B`; `z:A`; `x:B`; `z':A`; `x':B`] THEN
  STRIP_TAC THEN
  USE_THEN "gpc" (fun th ->
    MP_TAC(SPECL [`u:A`; `v:B`] th) THEN
    MP_TAC(SPECL [`u':A`; `v':B`] th)) THEN
  ORBV_WITHOUT ["gpc"]
     (ASM_REWRITE_TAC[]) THEN
  DISCH_THEN STRIP_ASSUME_TAC THEN DISCH_THEN STRIP_ASSUME_TAC THEN
  SUBGOAL_THEN
   `(z:A) IN group_carrier G1 /\ z' IN group_carrier G1 /\
    (x:B) IN group_carrier G2 /\ x' IN group_carrier G2`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`(z:A) IN om`; `(z':A) IN om`; `(x:B) IN d2`; `(x':B) IN d2`] THEN
    USE_THEN "omc" MP_TAC THEN USE_THEN "slc" MP_TAC THEN
    USE_THEN "dds" MP_TAC THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `u:A = group_mul G1 u' (group_mul G1 (group_inv G1 u') u) /\
    v:B = group_mul G2 v' (group_mul G2 (group_inv G2 v') v)`
   (CONJUNCTS_THEN2 (LABEL_TAC "eu") (LABEL_TAC "ev")) THENL
   [ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV; GROUP_MUL_LID];
    ALL_TAC] THEN
  USE_THEN "gpm" (MP_TAC o SPECL [`u':A`; `v':B`; `u:A`; `v:B`]) THEN
  ORBV_WITHOUT ["gpm"]
     (ASM_REWRITE_TAC[]) THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  USE_THEN "gpm" (MP_TAC o SPECL
   [`group_inv G1 (u':A)`; `group_inv G2 (v':B)`; `u:A`; `v:B`]) THEN
  ORBV_WITHOUT ["gpm"]
     (ASM_REWRITE_TAC[]) THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN `group_mul G1 (group_inv G1 u') (u:A) = group_id G1`
  ASSUME_TAC THENL
   [USE_THEN "u1" MATCH_MP_TAC THEN
    MAP_EVERY EXISTS_TAC [`group_mul G2 (group_inv G2 v') (v:B)`; `z:A`] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `group_mul G1 (group_mul G1 (group_inv G1 u') u) (z:A) = z'`
     (fun th -> ASM_REWRITE_TAC[th]) THEN
    ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV] THEN
    ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV; GROUP_MUL_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN `group_mul G2 (group_inv G2 v') (v:B) = group_id G2`
  ASSUME_TAC THENL
   [USE_THEN "u2" MATCH_MP_TAC THEN EXISTS_TAC `x:B` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [UNDISCH_TAC
       `(group_mul G1 (group_inv G1 u') (u:A),
         group_mul G2 (group_inv G2 v') (v:B)) IN gp` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `group_mul G2 (group_mul G2 (group_inv G2 v') v) (x:B) = x'`
     (fun th -> ASM_REWRITE_TAC[th]) THEN
    ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV] THEN
    ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV; GROUP_MUL_LID];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [USE_THEN "eu" SUBST1_TAC THEN ASM_SIMP_TAC[GROUP_MUL_RID];
    USE_THEN "ev" SUBST1_TAC THEN ASM_SIMP_TAC[GROUP_MUL_RID]]);;

(* ------------------------------------------------------------------------- *)
(* An additive monotone function on the nonnegative reals is linear; a band  *)
(* function M a b (0 < a <= b) that is invariant under scaling, additive     *)
(* and monotone, with M b b = 0, is a multiple of log(b / a).                *)
(* ------------------------------------------------------------------------- *)

let REAL_ADDITIVE_MONOTONE_IMP_LINEAR = prove
 (`!f:real->real.
        (!s t. &0 <= s /\ &0 <= t ==> f(s + t) = f s + f t) /\
        (!s t. &0 <= s /\ s <= t ==> f s <= f t)
        ==> !s. &0 <= s ==> f s = s * f(&1)`,
  GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "add") (LABEL_TAC "mono")) THEN
  SUBGOAL_THEN `(f:real->real)(&0) = &0` (LABEL_TAC "f0") THENL
   [USE_THEN "add" (MP_TAC o SPECL [`&0`; `&0`]) THEN
    REWRITE_TAC[REAL_LE_REFL; REAL_ADD_LID] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!n s. &0 <= s ==> (f:real->real)(&n * s) = &n * f s`
   (LABEL_TAC "mul") THENL
   [INDUCT_TAC THEN X_GEN_TAC `s:real` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[REAL_MUL_LZERO; GSYM REAL_OF_NUM_SUC] THEN
    REWRITE_TAC[REAL_ARITH `(n + &1) * s = n * s + s`] THEN
    SUBGOAL_THEN `&0 <= &n * s` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[REAL_POS]; ALL_TAC] THEN
    USE_THEN "add" (MP_TAC o SPECL [`&n * s`; `s:real`]) THEN
    ORBV_WITHOUT ["add"]
     (ASM_SIMP_TAC[]);
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= (f:real->real)(&1)` (LABEL_TAC "f1") THENL
   [USE_THEN "mono" (MP_TAC o SPECL [`&0`; `&1`]) THEN
    ORBV_WITHOUT ["mono"]
     (ASM_REWRITE_TAC[REAL_LE_REFL; REAL_POS]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. ~(n = 0) ==> (f:real->real)(inv(&n)) = f(&1) / &n`
   (LABEL_TAC "inv") THENL
   [X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    USE_THEN "mul" (MP_TAC o SPECL [`n:num`; `inv(&n)`]) THEN
    ORBV_WITHOUT ["mul"]
     (ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_POS; REAL_MUL_RINV; REAL_OF_NUM_EQ])
       THEN
    UNDISCH_TAC `~(n = 0)` THEN REWRITE_TAC[GSYM REAL_OF_NUM_EQ] THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  X_GEN_TAC `s:real` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!n. ~(n = 0) ==> abs((f:real->real) s - s * f(&1)) <= f(&1) / &n`
   (LABEL_TAC "bd") THENL
   [X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `&0 < &n` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[REAL_OF_NUM_LT; LT_NZ]; ALL_TAC] THEN
    MP_TAC(SPEC `&n * s` FLOOR_POS) THEN
    ASM_SIMP_TAC[REAL_LE_MUL; REAL_LT_IMP_LE] THEN
    DISCH_THEN(X_CHOOSE_TAC `p:num`) THEN
    MP_TAC(SPEC `&n * s` FLOOR) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(f:real->real)(&p * inv(&n)) = &p * (f(&1) / &n) /\
      f(&(p + 1) * inv(&n)) = &(p + 1) * (f(&1) / &n)`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_POS]; ALL_TAC] THEN
    SUBGOAL_THEN `&p * inv(&n) <= s /\ s <= &(p + 1) * inv(&n)`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[GSYM real_div; GSYM REAL_OF_NUM_ADD] THEN
      ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_LE_RDIV_EQ] THEN
      UNDISCH_TAC `&p <= &n * s` THEN UNDISCH_TAC `&n * s < &p + &1` THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    USE_THEN "mono" (fun th ->
      MP_TAC(SPECL [`s:real`; `&(p + 1) * inv(&n)`] th) THEN
      MP_TAC(SPECL [`&p * inv(&n)`; `s:real`] th)) THEN
    ORBV_WITHOUT ["mono"]
     (ASM_SIMP_TAC[REAL_LE_MUL; REAL_LE_INV_EQ; REAL_POS]) THEN
    MP_TAC(ISPECL [`&p * inv(&n)`; `s:real`; `(f:real->real)(&1)`]
      REAL_LE_RMUL) THEN
    MP_TAC(ISPECL [`s:real`; `&(p + 1) * inv(&n)`; `(f:real->real)(&1)`]
      REAL_LE_RMUL) THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[real_div; GSYM REAL_OF_NUM_ADD] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `~(&0 < abs(x - y)) ==> x = y`) THEN DISCH_TAC THEN
  MP_TAC(SPEC `abs((f:real->real) s - s * f(&1))` REAL_ARCH) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `n:num` o SPEC `(f:real->real)(&1)`) THEN
  ASM_CASES_TAC `n = 0` THENL
   [UNDISCH_TAC `(f:real->real)(&1) < &n * abs(f s - s * f(&1))` THEN
    ASM_REWRITE_TAC[REAL_MUL_LZERO] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REMOVE_THEN "bd" (MP_TAC o SPEC `n:num`) THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `&0 < &n` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_OF_NUM_LT; LT_NZ]; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN ASM_REAL_ARITH_TAC);;

let REAL_BAND_FUNCTION_LOG = prove
 (`!M:real->real->real.
        (!a b c. &0 < c /\ &0 < a /\ a <= b ==> M (c * a) (c * b) = M a b) /\
        (!a b c. &0 < a /\ a <= b /\ b <= c
                 ==> M a c = M a b + M b c - M b b) /\
        (!a b a' b'. &0 < a /\ a <= a' /\ a' <= b' /\ b' <= b
                     ==> M a' b' <= M a b) /\
        (!b. &0 < b ==> M b b = &0)
        ==> !a b. &0 < a /\ a <= b
                  ==> M a b = M (&1) (exp(&1)) * log(b / a)`,
  GEN_TAC THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (l,th) -> LABEL_TAC l th)
     (zip ["scale"; "add"; "mono"; "null"] (CONJUNCTS th))) THEN
  MP_TAC(SPEC `\s. (M:real->real->real) (&1) (exp s)`
    REAL_ADDITIVE_MONOTONE_IMP_LINEAR) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`s:real`; `t:real`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `&1 <= exp s /\ &1 <= exp t /\ &0 < exp s`
      STRIP_ASSUME_TAC THENL
       [REWRITE_TAC[REAL_EXP_POS_LT] THEN CONJ_TAC THEN
        ONCE_REWRITE_TAC[GSYM REAL_EXP_0] THEN
        ASM_REWRITE_TAC[REAL_EXP_MONO_LE];
        ALL_TAC] THEN
      USE_THEN "add" (MP_TAC o SPECL [`&1`; `exp s`; `exp(s + t)`]) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[REAL_LT_01; REAL_EXP_MONO_LE] THEN
        UNDISCH_TAC `&0 <= t` THEN REAL_ARITH_TAC;
        DISCH_THEN SUBST1_TAC] THEN
      USE_THEN "null" (MP_TAC o SPEC `exp s`) THEN ORBV_WITHOUT ["null"]
     (ASM_REWRITE_TAC[]) THEN
      DISCH_THEN SUBST1_TAC THEN
      USE_THEN "scale" (MP_TAC o SPECL [`&1`; `exp t`; `exp s`]) THEN
      ORBV_WITHOUT ["scale"]
     (ASM_REWRITE_TAC[REAL_LT_01; REAL_MUL_RID; REAL_EXP_ADD]) THEN
      DISCH_THEN SUBST1_TAC THEN REAL_ARITH_TAC;
      MAP_EVERY X_GEN_TAC [`s:real`; `t:real`] THEN STRIP_TAC THEN
      USE_THEN "mono" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[REAL_LT_01; REAL_LE_REFL; REAL_EXP_MONO_LE] THEN
      ONCE_REWRITE_TAC[GSYM REAL_EXP_0] THEN
      ASM_REWRITE_TAC[REAL_EXP_MONO_LE]];
    DISCH_THEN(LABEL_TAC "lin")] THEN
  MAP_EVERY X_GEN_TAC [`a:real`; `b:real`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < b /\ &1 <= b / a /\ &0 < b / a` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_RDIV_EQ; REAL_LT_DIV; REAL_MUL_LID] THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  USE_THEN "scale" (MP_TAC o SPECL [`&1`; `b / a`; `a:real`]) THEN
  ORBV_WITHOUT ["scale"]
     (ASM_SIMP_TAC[REAL_LT_01; REAL_MUL_RID; REAL_DIV_LMUL; REAL_LT_IMP_NZ])
       THEN
  DISCH_THEN SUBST1_TAC THEN
  USE_THEN "lin" (MP_TAC o SPEC `log(b / a)`) THEN
  ORBV_WITHOUT ["lin"]
     (ASM_SIMP_TAC[EXP_LOG; LOG_POS]) THEN
  DISCH_THEN SUBST1_TAC THEN REAL_ARITH_TAC);;

(* ========================================================================= *)
(* PART 6. The upper side: GL2 of the adeles of l, the action of sg, the     *)
(* twisted centralizer of a rational d, the upper unfolding.                 *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The action of an element sg of the Galois group on the adeles of l and on *)
(* GL2 of the adeles (ADELE_GALOIS_ACTION of the tree in the forms used).    *)
(* ------------------------------------------------------------------------- *)

let ORBV_UPPER_SIGMA_FACTS = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B).
     number_field l /\ sg IN group_carrier(galois_group (k,l) h)
     ==> ring_homomorphism (adele_ring l,adele_ring l)
           (adele_transport (l,l) sg) /\
         group_homomorphism
           (general_linear_group(adele_ring l):(orbv_al^2^2)group,
            general_linear_group(adele_ring l))
           (ring_matrix_map (adele_transport (l,l) sg)) /\
         continuous_map
           (general_linear_topology (adele_ring l) (adele_topology l)
            :(orbv_al^2^2)topology,
            general_linear_topology (adele_ring l) (adele_topology l))
           (ring_matrix_map (adele_transport (l,l) sg)) /\
         (!x. x IN ring_carrier l
              ==> adele_transport (l,l) sg (adele_map l x) =
                  adele_map l (sg x)) /\
         (!x:B^2^2.
              ring_matrix l x
              ==> ring_matrix_map (adele_transport (l,l) sg)
                    (ring_matrix_map (adele_map l) x) =
                  (ring_matrix_map (adele_map l) (ring_matrix_map sg x)
                   :orbv_al^2^2)) /\
         (!z. ring_matrix_map (adele_transport (l,l) sg)
                (ring_matrix_scalar (adele_ring l) z:orbv_al^2^2) =
              ring_matrix_scalar (adele_ring l)
                (adele_transport (l,l) sg z))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] ADELE_GALOIS_ACTION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `sg:B->B` o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[ring_automorphism] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism (adele_ring l,adele_ring l)
      (adele_transport (l:B ring,l) sg)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_ISOMORPHISM_IMP_HOMOMORPHISM THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`l:B ring`; `sg:B->B`] CONTINUOUS_SIGMA_ADELIC_ACT) THEN
    SUBGOAL_THEN
     `sigma_adelic_act (l:B ring) sg =
      ring_matrix_map (adele_transport (l,l) sg)`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; sigma_adelic_act]; ALL_TAC] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `(sg:B->B) IN group_carrier (galois_group (k:A ring,l) h)` THEN
    SIMP_TAC[IN_GALOIS_GROUP];
    X_GEN_TAC `x:B^2^2` THEN REWRITE_TAC[ring_matrix] THEN DISCH_TAC THEN
    SIMP_TAC[CART_EQ; ring_matrix_map; LAMBDA_BETA] THEN ASM_SIMP_TAC[];
    X_GEN_TAC `z:orbv_al` THEN MATCH_MP_TAC RING_MATRIX_MAP_SCALAR THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The twisted centralizer of an element da of GL2 of the adeles of l (the   *)
(* constant sigma_centralizer of the tree: {t | t da sg(t)^-1 = da}): a      *)
(* closed subgroup, the same for w da, w a central unit.                     *)
(* ------------------------------------------------------------------------- *)

let ORBV_UPPER_TORUS_FACTS = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) (da:orbv_al^2^2).
     number_field l /\ sg IN group_carrier(galois_group (k,l) h) /\
     da IN group_carrier(general_linear_group(adele_ring l))
     ==> sigma_centralizer (general_linear_group(adele_ring l))
           (ring_matrix_map (adele_transport (l,l) sg)) da
         subgroup_of general_linear_group(adele_ring l) /\
         closed_in (general_linear_topology (adele_ring l) (adele_topology l))
           (sigma_centralizer (general_linear_group(adele_ring l))
              (ring_matrix_map (adele_transport (l,l) sg)) da) /\
         (!w. ring_unit (adele_ring l) w
              ==> sigma_centralizer (general_linear_group(adele_ring l))
                    (ring_matrix_map (adele_transport (l,l) sg))
                    (ring_matrix_mul (adele_ring l)
                       (ring_matrix_scalar (adele_ring l) w) da) =
                  sigma_centralizer (general_linear_group(adele_ring l))
                    (ring_matrix_map (adele_transport (l,l) sg)) da)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `l:B ring` ORBV_ADELE_GL2_FACTS) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`]
    ORBV_UPPER_SIGMA_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC
   `G = general_linear_group(adele_ring (l:B ring)):(orbv_al^2^2)group` THEN
  ABBREV_TAC
   `top = general_linear_topology (adele_ring (l:B ring)) (adele_topology l)
          :(orbv_al^2^2)topology` THEN
  ABBREV_TAC
   `asg = ring_matrix_map (adele_transport (l:B ring,l) sg)
          :orbv_al^2^2->orbv_al^2^2` THEN
  MP_TAC(ISPECL [`G:(orbv_al^2^2)group`; `top:(orbv_al^2^2)topology`;
                 `asg:orbv_al^2^2->orbv_al^2^2`; `da:orbv_al^2^2`]
    TWISTED_CENTRALIZER_SUBGROUP_CLOSED) THEN
  ASM_REWRITE_TAC[GSYM sigma_centralizer] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  X_GEN_TAC `w:orbv_al` THEN DISCH_TAC THEN
  REWRITE_TAC[sigma_centralizer] THEN
  SUBGOAL_THEN
   `ring_matrix_mul (adele_ring (l:B ring))
      (ring_matrix_scalar (adele_ring l) w) (da:orbv_al^2^2) =
    group_mul G (ring_matrix_scalar (adele_ring l) w) da`
  SUBST1_TAC THENL
   [EXPAND_TAC "G" THEN REWRITE_TAC[GENERAL_LINEAR_GROUP]; ALL_TAC] THEN
  MATCH_MP_TAC GROUP_TWISTED_CENTRALIZER_CENTRAL_LMUL THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [EXPAND_TAC "G" THEN REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_SCALAR] THEN
    ASM_REWRITE_TAC[];
    UNDISCH_TAC
     `group_homomorphism (G:(orbv_al^2^2)group,G)
        (asg:orbv_al^2^2->orbv_al^2^2)` THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    SIMP_TAC[];
    EXPAND_TAC "G" THEN REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_MATRIX_SCALAR_CENTRAL THEN
    ASM_SIMP_TAC[RING_UNIT_IN_CARRIER]]);;

(* ------------------------------------------------------------------------- *)
(* The image in GL2 of the adeles of a subgroup of GL2 of a number field: a  *)
(* countable discrete subgroup on which the idele norm of the determinant is *)
(* 1. (The general form of ORBV_LOWER_GROUP_FACTS.)                          *)
(* ------------------------------------------------------------------------- *)

let ORBV_RATIONAL_SUBGROUP_FACTS = prove
 (`!(k:A ring) (hk:A^2^2->bool).
     number_field k /\ hk subgroup_of general_linear_group k
     ==> group_homomorphism
           (general_linear_group k,
            general_linear_group(adele_ring k):(orbv_ak^2^2)group)
           (ring_matrix_map (adele_map k)) /\
         IMAGE (ring_matrix_map (adele_map k)) hk
         subgroup_of general_linear_group(adele_ring k) /\
         COUNTABLE (IMAGE (ring_matrix_map (adele_map k):A^2^2->orbv_ak^2^2)
                          hk) /\
         (?v. open_in (general_linear_topology (adele_ring k)
                         (adele_topology k)) v /\
              v INTER IMAGE (ring_matrix_map (adele_map k):A^2^2->orbv_ak^2^2)
                        hk =
              {group_id(general_linear_group(adele_ring k))}) /\
         (!z. z IN IMAGE (ring_matrix_map (adele_map k):A^2^2->orbv_ak^2^2) hk
              ==> idele_norm k (ring_matrix_det (adele_ring k) z) = &1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `k:A ring` ORBV_ADELE_GL2_FACTS) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` ORBV_GLOBAL_POINTS_DISCRETE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:orbv_ak^2^2->bool` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC
   `rat = ring_matrix_map (adele_map (k:A ring)):A^2^2->orbv_ak^2^2` THEN
  ABBREV_TAC
   `G = general_linear_group(adele_ring (k:A ring)):(orbv_ak^2^2)group` THEN
  SUBGOAL_THEN
   `group_homomorphism (general_linear_group k,G:(orbv_ak^2^2)group)
                       (rat:A^2^2->orbv_ak^2^2)`
  ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["rat"; "G"] THEN
    MATCH_MP_TAC GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (rat:A^2^2->orbv_ak^2^2) hk SUBSET
    IMAGE rat (group_carrier(general_linear_group k))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC IMAGE_SUBSET THEN MATCH_MP_TAC SUBGROUP_OF_IMP_SUBSET THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (rat:A^2^2->orbv_ak^2^2) hk subgroup_of G`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `general_linear_group (k:A ring):(A^2^2)group` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC COUNTABLE_SUBSET THEN
    EXISTS_TAC
     `IMAGE (rat:A^2^2->orbv_ak^2^2)
            (group_carrier(general_linear_group k))` THEN
    ASM_SIMP_TAC[COUNTABLE_IMAGE; COUNTABLE_GL2_NUMBER_FIELD];
    EXISTS_TAC `v:orbv_ak^2^2->bool` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(SET_RULE
     `!(v:A->bool) t s a. v INTER t = {a} /\ s SUBSET t /\ a IN s
                         ==> v INTER s = {a}`) THEN
    EXISTS_TAC
     `IMAGE (rat:A^2^2->orbv_ak^2^2)
            (group_carrier(general_linear_group k))` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC IN_SUBGROUP_ID THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[FORALL_IN_IMAGE] THEN X_GEN_TAC `q:A^2^2` THEN DISCH_TAC THEN
    EXPAND_TAC "rat" THEN MATCH_MP_TAC IDELE_NORM_DET_GLOBAL_POINTS THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(q:A^2^2) IN hk` THEN
    MP_TAC(ISPECL [`general_linear_group (k:A ring):(A^2^2)group`;
                   `hk:A^2^2->bool`] SUBGROUP_OF_IMP_SUBSET) THEN
    ASM_REWRITE_TAC[] THEN SET_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The twisted centralizer in a group is a subgroup.                         *)
(* ------------------------------------------------------------------------- *)

let GROUP_SIGMA_CENTRALIZER_SUBGROUP = prove
 (`!(G:A group) (s:A->A) (d:A).
     group_homomorphism(G,G) s /\ d IN group_carrier G
     ==> sigma_centralizer G s d subgroup_of G`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN STRIP_TAC THEN
  REWRITE_TAC[subgroup_of; sigma_centralizer; SUBSET; IN_ELIM_THM] THEN
  CONJ_TAC THENL [SIMP_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[GROUP_ID; GROUP_MUL_LID; GROUP_INV_ID; GROUP_MUL_RID];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `x:A` THEN STRIP_TAC THEN ASM_SIMP_TAC[GROUP_INV] THEN
    SUBGOAL_THEN `(s:A->A) x IN group_carrier G` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    UNDISCH_TAC
     `group_mul G (group_mul G x d) (group_inv G ((s:A->A) x)) = d` THEN
    GROUP_TAC;
    MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[GROUP_MUL] THEN
    SUBGOAL_THEN
     `(s:A->A) x IN group_carrier G /\ s y IN group_carrier G`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `group_mul G
        (group_mul G x
           (group_mul G (group_mul G y d) (group_inv G ((s:A->A) y))))
        (group_inv G (s x))` THEN
    CONJ_TAC THENL [GROUP_TAC; ASM_REWRITE_TAC[]]]);;

(* ========================================================================= *)
(* PART 7. The folding of the upper term: from a domain of (scalars of l)    *)
(* times (rational twisted centralizer) to an exact domain of the principal  *)
(* ideles of norm 1 times a domain of the rational twisted centralizer.      *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The general statement. m1 and m2 left invariant sigma finite measures on  *)
(* groups G1 and G2, gp a countable subgroup of the product whose second     *)
(* projection is injective, dl a fundamental domain of that projection, om   *)
(* an exact domain of the first projection, d2 an exact domain of the        *)
(* elements (1,v) of gp; f measurable and gp-invariant on the product, with  *)
(* f integrable over om x d2. Then the iterated integral over dl (outer) of  *)
(* f is the iterated integral over om (outer) and d2 (inner).                *)
(* ------------------------------------------------------------------------- *)

let PROD_FUNDAMENTAL_DOMAIN_FOLD = prove
 (`!(G1:A group) (G2:B group) (m1:A measure_space) (m2:B measure_space)
    gp dl om d2 (f:A#B->real^N).
     sigma_finite_measure m1 /\ sigma_finite_measure m2 /\
     left_invariant_measure G1 m1 /\ left_invariant_measure G2 m2 /\
     gp subgroup_of prod_group G1 G2 /\ COUNTABLE gp /\
     (!p q. p IN gp /\ q IN gp /\ SND p = SND q ==> p = q) /\
     fundamental_domain (IMAGE SND gp) (group_mul G2) m2 dl /\
     om IN measure_sets m1 /\
     (!z. z IN group_carrier G1
          ==> ?u v. (u,v) IN gp /\ group_mul G1 u z IN om) /\
     (!u v z. (u,v) IN gp /\ z IN om /\ group_mul G1 u z IN om
              ==> u = group_id G1) /\
     d2 IN measure_sets m2 /\
     (!x. x IN group_carrier G2
          ==> ?v. (group_id G1,v) IN gp /\ group_mul G2 v x IN d2) /\
     (!v x. (group_id G1,v) IN gp /\ x IN d2 /\ group_mul G2 v x IN d2
            ==> v = group_id G2) /\
     measure_measurable (prod_measure m1 m2) f /\
     (!p q. p IN gp /\ q IN group_carrier G1 CROSS group_carrier G2
            ==> f(group_mul (prod_group G1 G2) p q) = f q) /\
     measure_integrable (prod_measure m1 m2)
       (\q. if q IN om CROSS d2 then f q else vec 0)
     ==> measure_integral m2
           (\x. if x IN dl then measure_integral m1 (\z. f(z,x)) else vec 0) =
         measure_integral m1
           (\z. if z IN om
                then measure_integral m2
                       (\x. if x IN d2 then f(z,x) else vec 0)
                else vec 0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (l,th) -> LABEL_TAC l th)
     (zip ["sf1"; "sf2"; "li1"; "li2"; "sub"; "cnt"; "inj"; "fdl"; "omm";
           "e1"; "u1"; "ddm"; "e2"; "u2"; "fm"; "finv"; "fint"]
          (CONJUNCTS th))) THEN
  ABBREV_TAC `P = prod_group (G1:A group) (G2:B group)` THEN
  ABBREV_TAC `mP = prod_measure (m1:A measure_space) (m2:B measure_space)` THEN
  SUBGOAL_THEN
   `measure_carrier (m1:A measure_space) = group_carrier G1 /\
    measure_carrier (m2:B measure_space) = group_carrier G2`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "li1" MP_TAC THEN USE_THEN "li2" MP_TAC THEN
    REWRITE_TAC[left_invariant_measure] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_carrier (mP:(A#B)measure_space) =
    group_carrier G1 CROSS group_carrier G2 /\
    group_carrier (P:(A#B)group) = group_carrier G1 CROSS group_carrier G2`
   (CONJUNCTS_THEN2 (LABEL_TAC "cP") (LABEL_TAC "cP2")) THENL
   [MAP_EVERY EXPAND_TAC ["mP"; "P"] THEN
    REWRITE_TAC[PROD_MEASURE_CARRIER; PROD_GROUP] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u v. (u:A,v:B) IN gp ==> u IN group_carrier G1 /\ v IN group_carrier G2`
   (LABEL_TAC "gpc") THENL
   [USE_THEN "sub" (MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
    USE_THEN "cP2" SUBST1_TAC THEN
    REWRITE_TAC[SUBSET; FORALL_PAIR_THM; IN_CROSS];
    ALL_TAC] THEN
  ABBREV_TAC `H = subgroup_generated (P:(A#B)group) gp` THEN
  SUBGOAL_THEN `group_carrier (H:(A#B)group) = gp` (LABEL_TAC "cH") THENL
   [EXPAND_TAC "H" THEN MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_SUBGROUP THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_action (H:(A#B)group)
      (group_carrier (G1:A group) CROSS group_carrier (G2:B group))
      (group_mul P)`
   (LABEL_TAC "act") THENL
   [USE_THEN "cP2" (SUBST1_TAC o SYM) THEN EXPAND_TAC "H" THEN
    REWRITE_TAC[GROUP_ACTION_SUBGROUP_TRANSLATION];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. p IN gp
        ==> pushforward_measure (group_mul (P:(A#B)group) p)
              (group_carrier (G1:A group) CROSS group_carrier (G2:B group))
              (mP:(A#B)measure_space) = mP`
   (LABEL_TAC "pres") THENL
   [REWRITE_TAC[FORALL_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC [`u:A`; `v:B`] THEN DISCH_TAC THEN
    USE_THEN "gpc" (MP_TAC o SPECL [`u:A`; `v:B`]) THEN
    ORBV_WITHOUT ["gpc"]
     (ASM_REWRITE_TAC[]) THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `group_mul (P:(A#B)group) (u,v) =
      (\q. group_mul G1 u (FST q),group_mul G2 v (SND q))`
    SUBST1_TAC THENL
     [EXPAND_TAC "P" THEN
      REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM; PROD_GROUP];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `group_carrier (G1:A group) CROSS group_carrier (G2:B group) =
      measure_carrier (m1:A measure_space) CROSS
      measure_carrier (m2:B measure_space)`
    SUBST1_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    EXPAND_TAC "mP" THEN
    MATCH_MP_TAC ORBV_PROD_MEASURE_PUSHFORWARD_BIJ_BOTH THEN
    MAP_EVERY EXISTS_TAC
     [`group_mul G1 (group_inv G1 (u:A))`;
      `group_mul G2 (group_inv G2 (v:B))`] THEN
    USE_THEN "li1" (MP_TAC o SPEC `u:A` o CONJUNCT2 o
      REWRITE_RULE[left_invariant_measure]) THEN
    USE_THEN "li2" (MP_TAC o SPEC `v:B` o CONJUNCT2 o
      REWRITE_RULE[left_invariant_measure]) THEN
    ORBV_WITHOUT ["li1"; "li2"]
     (ASM_REWRITE_TAC[ETA_AX]) THEN
    REPEAT(DISCH_THEN(fun th -> REWRITE_TAC[th])) THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GROUP_MUL_ASSOC; GROUP_MUL_LINV;
                 GROUP_MUL_RINV; GROUP_MUL_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `fundamental_domain gp (group_mul (P:(A#B)group))
      (mP:(A#B)measure_space) (group_carrier G1 CROSS dl)`
   (LABEL_TAC "fd1") THENL
   [MAP_EVERY EXPAND_TAC ["P"; "mP"] THEN
    MATCH_MP_TAC FUNDAMENTAL_DOMAIN_PROD_CARRIER_CROSS THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "sub" (MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
    USE_THEN "cP2" SUBST1_TAC THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `fundamental_domain gp (group_mul (P:(A#B)group))
      (mP:(A#B)measure_space) (om CROSS d2)`
   (LABEL_TAC "fd2") THENL
   [MATCH_MP_TAC FUNDAMENTAL_DOMAIN_OF_EXACT THEN
    MP_TAC(ISPECL
     [`G1:A group`; `G2:B group`; `gp:A#B->bool`; `om:A->bool`;
      `group_carrier (G2:B group)`; `d2:B->bool`]
      PROD_GROUP_EXACT_DOMAIN_CROSS) THEN
    ASM_REWRITE_TAC[SUBSET_REFL] THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [USE_THEN "omm" (MP_TAC o MATCH_MP MEASURE_SETS_SUBSET_CARRIER) THEN
        ORBV_WITHOUT ["omm"]
     (ASM_REWRITE_TAC[]);
        USE_THEN "ddm" (MP_TAC o MATCH_MP MEASURE_SETS_SUBSET_CARRIER) THEN
        ORBV_WITHOUT ["ddm"]
     (ASM_REWRITE_TAC[]);
        REPEAT STRIP_TAC THEN MATCH_MP_TAC GROUP_MUL THEN
        ASM_REWRITE_TAC[] THEN
        USE_THEN "gpc" (MP_TAC o SPECL [`u:A`; `v:B`]) THEN
        ORBV_WITHOUT ["gpc"]
     (ASM_REWRITE_TAC[]) THEN SIMP_TAC[]];
      STRIP_TAC] THEN
    REPEAT CONJ_TAC THENL
     [EXPAND_TAC "mP" THEN MATCH_MP_TAC PROD_RECTANGLE_SETS_SIGMA THEN
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`H:(A#B)group`; `group_mul (P:(A#B)group)`; `mP:(A#B)measure_space`;
    `group_carrier (G1:A group) CROSS (dl:B->bool)`;
    `(om:A->bool) CROSS (d2:B->bool)`; `f:A#B->real^N`]
    FUNDAMENTAL_DOMAIN_INTEGRAL_EQ) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `measure_integrable mP
      (\q:A#B. if q IN group_carrier G1 CROSS dl
               then (f:A#B->real^N) q else vec 0) /\
    measure_integral mP
      (\q. if q IN group_carrier G1 CROSS dl then f q else vec 0) =
    measure_integral mP (\q. if q IN om CROSS d2 then f q else vec 0)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`mP:(A#B)measure_space`;
      `group_carrier (G1:A group) CROSS (dl:B->bool)`; `f:A#B->real^N`]
      MEASURE_INTEGRAL_RESTRICT_INDICATOR) THEN
    MP_TAC(ISPECL
     [`mP:(A#B)measure_space`; `(om:A->bool) CROSS (d2:B->bool)`;
      `f:A#B->real^N`] MEASURE_INTEGRAL_RESTRICT_INDICATOR) THEN
    USE_THEN "fd1" (fun th ->
      REWRITE_TAC[CONJUNCT1(REWRITE_RULE[fundamental_domain] th)]) THEN
    USE_THEN "fd2" (fun th ->
      REWRITE_TAC[CONJUNCT1(REWRITE_RULE[fundamental_domain] th)]) THEN
    ASM_REWRITE_TAC[] THEN SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\x:B. if x IN dl
           then measure_integral m1 (\z:A. (f:A#B->real^N)(z,x)) else vec 0) =
    (\y. measure_integral m1
          (\x. if x IN group_carrier G1 /\ y IN dl then f(x,y) else vec 0))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `y:B` THEN
    ASM_CASES_TAC `(y:B) IN dl` THEN
    ASM_REWRITE_TAC[MEASURE_INTEGRAL_0] THEN
    MATCH_MP_TAC MEASURE_INTEGRAL_EQ_ON_IMP THEN ASM_REWRITE_TAC[] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\z:A. if z IN om
           then measure_integral m2
                  (\x:B. if x IN d2 then (f:A#B->real^N)(z,x) else vec 0)
           else vec 0) =
    (\x. measure_integral m2
          (\y. if x IN om /\ y IN d2 then f(x,y) else vec 0))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:A` THEN
    ASM_CASES_TAC `(x:A) IN om` THEN ASM_REWRITE_TAC[MEASURE_INTEGRAL_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`m1:A measure_space`; `m2:B measure_space`;
    `\q:A#B. if q IN group_carrier G1 CROSS dl
             then (f:A#B->real^N) q else vec 0`]
    PROD_FUBINI_VECTOR_SWAP) THEN
  MP_TAC(ISPECL
   [`m1:A measure_space`; `m2:B measure_space`;
    `\q:A#B. if q IN om CROSS d2 then (f:A#B->real^N) q else vec 0`]
    PROD_FUBINI_VECTOR) THEN
  ASM_REWRITE_TAC[IN_CROSS] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT2 o CONJUNCT2) THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT2 o CONJUNCT2) THEN REFL_TAC);;

(* ------------------------------------------------------------------------- *)
(* A helper for the proofs below (no theorem): an assumption whose           *)
(* conclusion is an equation that must not act as a rewrite rule (a          *)
(* commutation, a defining relation) is kept in the form ~ ~(l = r) and      *)
(* opened where it is used (REWRITE_RULE[] opens it).                        *)
(* ------------------------------------------------------------------------- *)

let ORBV_HIDE_EQ =
  let pth = TAUT `p ==> ~ ~ p` in
  let rec hide th =
    let tm = concl th in
    if is_forall tm then
      let v = fst(dest_forall tm) in
      let v' = variant (thm_frees th) v in
      GEN v' (hide (SPEC v' th))
    else if is_imp tm then
      let a = fst(dest_imp tm) in DISCH a (hide (UNDISCH th))
    else MP (INST [tm,`p:bool`] pth) th in
  hide;;

(* ------------------------------------------------------------------------- *)
(* The group of the folding, abstractly. G1 and G2 groups, s an endomorphism *)
(* of G2, sc a homomorphism of G1 into the centre of G2, d in G2, w0 and g0  *)
(* subgroups: the pairs (w,y) of w0 x g0 with y d = sc(w) d s(y) are a       *)
(* subgroup of the product.                                                  *)
(* ------------------------------------------------------------------------- *)

let GROUP_SIGMA_GRAPH_SUBGROUP = prove
 (`!(G1:A group) (G2:B group) (s:B->B) (sc:A->B) (d:B) w0 g0.
     group_homomorphism (G2,G2) s /\ group_homomorphism (G1,G2) sc /\
     (!w x. w IN group_carrier G1 /\ x IN group_carrier G2
            ==> group_mul G2 (sc w) x = group_mul G2 x (sc w)) /\
     d IN group_carrier G2 /\ w0 subgroup_of G1 /\ g0 subgroup_of G2
     ==> {(w,y) | w IN w0 /\ y IN g0 /\
                  group_mul G2 y d =
                  group_mul G2 (group_mul G2 (sc w) d) (s y)}
         subgroup_of prod_group G1 G2`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS th in
    MAP_EVERY (fun (n,th) -> LABEL_TAC n th)
     (zip ["hs"; "hsc"; "cen"; "dc"; "w0"; "g0"]
          [el 0 l; el 1 l; ORBV_HIDE_EQ(el 2 l); el 3 l; el 4 l; el 5 l])) THEN
  USE_THEN "hs" (fun th ->
    MAP_EVERY (fun (l,th) -> LABEL_TAC l th)
     (zip ["sim"; "s1"; "sinv"; "smul"]
       (CONJUNCTS(REWRITE_RULE[group_homomorphism; SUBSET; FORALL_IN_IMAGE]
                    th)))) THEN
  USE_THEN "hsc" (fun th ->
    MAP_EVERY (fun (l,th) -> LABEL_TAC l th)
     (zip ["cim"; "c1"; "cinv"; "cmul"]
       (CONJUNCTS(REWRITE_RULE[group_homomorphism; SUBSET; FORALL_IN_IMAGE]
                    th)))) THEN
  SUBGOAL_THEN
   `(w0:A->bool) SUBSET group_carrier G1 /\
    (g0:B->bool) SUBSET group_carrier G2`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET]; ALL_TAC] THEN
  REWRITE_TAC[subgroup_of; SUBSET; FORALL_PAIR_THM; IN_ELIM_PAIR_THM;
              PROD_GROUP; IN_CROSS] THEN
  REPEAT CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`w:A`; `y:B`] THEN STRIP_TAC THEN CONJ_TAC THENL
     [UNDISCH_TAC `(w:A) IN w0` THEN
      UNDISCH_TAC `(w0:A->bool) SUBSET group_carrier G1` THEN SET_TAC[];
      UNDISCH_TAC `(y:B) IN g0` THEN
      UNDISCH_TAC `(g0:B->bool) SUBSET group_carrier G2` THEN SET_TAC[]];
    MATCH_MP_TAC IN_SUBGROUP_ID THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC IN_SUBGROUP_ID THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[GROUP_MUL_LID; GROUP_MUL_RID; GROUP_ID];
    MAP_EVERY X_GEN_TAC [`w:A`; `y:B`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "rel" o ORBV_HIDE_EQ))) THEN
    SUBGOAL_THEN `(w:A) IN group_carrier G1 /\ (y:B) IN group_carrier G2`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `(w:A) IN w0` THEN UNDISCH_TAC `(y:B) IN g0` THEN
      UNDISCH_TAC `(w0:A->bool) SUBSET group_carrier G1` THEN
      UNDISCH_TAC `(g0:B->bool) SUBSET group_carrier G2` THEN SET_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(sc:A->B) w IN group_carrier G2 /\ (s:B->B) y IN group_carrier G2`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC IN_SUBGROUP_INV THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC IN_SUBGROUP_INV THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC(ISPEC `G2:B group` GROUP_MUL_LCANCEL_IMP) THEN
    EXISTS_TAC `group_mul G2 ((sc:A->B) w) y` THEN
    REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[GROUP_MUL];
      ASM_SIMP_TAC[GROUP_MUL; GROUP_INV];
      ASM_SIMP_TAC[GROUP_MUL; GROUP_INV];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `group_mul G2 (group_mul G2 ((sc:A->B) w) y)
        (group_mul G2 (group_inv G2 y) d) = group_mul G2 (sc w) d /\
      group_mul G2 (group_mul G2 (sc w) y)
        (group_mul G2 (group_mul G2 (group_inv G2 (sc w)) d)
                      (group_inv G2 ((s:B->B) y))) =
      group_mul G2 (group_mul G2 y d) (group_inv G2 (s y))`
     (CONJUNCTS_THEN SUBST1_TAC) THENL
     [CONJ_TAC THENL
       [GROUP_TAC;
        USE_THEN "cen" (MP_TAC o SPECL [`w:A`; `y:B`]) THEN
        ORBV_WITHOUT ["cen"]
     (ASM_REWRITE_TAC[]) THEN DISCH_THEN SUBST1_TAC THEN GROUP_TAC];
      USE_THEN "rel" (SUBST1_TAC o REWRITE_RULE[]) THEN GROUP_TAC];
    MAP_EVERY X_GEN_TAC [`w:A`; `y:B`; `w':A`; `y':B`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "rel" o ORBV_HIDE_EQ)))
     (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "rel'" o ORBV_HIDE_EQ)))) THEN
    SUBGOAL_THEN
     `(w:A) IN group_carrier G1 /\ (y:B) IN group_carrier G2 /\
      (w':A) IN group_carrier G1 /\ (y':B) IN group_carrier G2`
    STRIP_ASSUME_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`(w:A) IN w0`; `(y:B) IN g0`; `(w':A) IN w0`; `(y':B) IN g0`] THEN
      UNDISCH_TAC `(w0:A->bool) SUBSET group_carrier G1` THEN
      UNDISCH_TAC `(g0:B->bool) SUBSET group_carrier G2` THEN SET_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(sc:A->B) w IN group_carrier G2 /\ (s:B->B) y IN group_carrier G2 /\
      sc w' IN group_carrier G2 /\ s y' IN group_carrier G2`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC IN_SUBGROUP_MUL THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC IN_SUBGROUP_MUL THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    TRANS_TAC EQ_TRANS
     `group_mul G2 (y:B)
        (group_mul G2 (group_mul G2 ((sc:A->B) w') d) ((s:B->B) y'))` THEN
    CONJ_TAC THENL
     [USE_THEN "rel'" (SUBST1_TAC o SYM o REWRITE_RULE[]) THEN GROUP_TAC;
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `group_mul G2 ((sc:A->B) w')
        (group_mul G2 (group_mul G2 (y:B) d) ((s:B->B) y'))` THEN
    CONJ_TAC THENL
     [SUBGOAL_THEN
       `group_mul G2 (y:B)
          (group_mul G2 (group_mul G2 ((sc:A->B) w') d) ((s:B->B) y')) =
        group_mul G2 (group_mul G2 y (sc w'))
          (group_mul G2 d (s y')) /\
        group_mul G2 (sc w')
          (group_mul G2 (group_mul G2 y d) (s y')) =
        group_mul G2 (group_mul G2 (sc w') y)
          (group_mul G2 d (s y'))`
       (CONJUNCTS_THEN SUBST1_TAC) THENL
       [CONJ_TAC THEN GROUP_TAC; ALL_TAC] THEN
      USE_THEN "cen" (MP_TAC o SPECL [`w':A`; `y:B`]) THEN
      ORBV_WITHOUT ["cen"]
     (ASM_REWRITE_TAC[]) THEN DISCH_THEN SUBST1_TAC THEN REFL_TAC;
      ALL_TAC] THEN
    USE_THEN "rel" (SUBST1_TAC o REWRITE_RULE[]) THEN
    USE_THEN "cen" (MP_TAC o SPECL [`w:A`; `(sc:A->B) w'`]) THEN
    ORBV_WITHOUT ["cen"]
     (ASM_REWRITE_TAC[]) THEN DISCH_THEN SUBST1_TAC THEN GROUP_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The scalar matrices of sg(w), w an idele of l: a homomorphism of the      *)
(* ideles into the centre of GL2 of the adeles of l, injective.              *)
(* ------------------------------------------------------------------------- *)

let ORBV_UPPER_SCALAR_FACTS = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B).
     number_field l /\ sg IN group_carrier(galois_group (k,l) h)
     ==> group_homomorphism
           (unit_group(adele_ring l),
            general_linear_group(adele_ring l):(orbv_al^2^2)group)
           (\w. ring_matrix_scalar (adele_ring l)
                  (adele_transport (l,l) sg w)) /\
         (!w (x:orbv_al^2^2).
              ring_unit (adele_ring l) w /\
              x IN group_carrier(general_linear_group(adele_ring l))
              ==> group_mul (general_linear_group(adele_ring l))
                    (ring_matrix_scalar (adele_ring l)
                       (adele_transport (l,l) sg w)) x =
                  group_mul (general_linear_group(adele_ring l)) x
                    (ring_matrix_scalar (adele_ring l)
                       (adele_transport (l,l) sg w))) /\
         (!w w'. ring_unit (adele_ring l) w /\ ring_unit (adele_ring l) w' /\
                 (ring_matrix_scalar (adele_ring l)
                    (adele_transport (l,l) sg w):orbv_al^2^2) =
                 ring_matrix_scalar (adele_ring l)
                    (adele_transport (l,l) sg w')
                 ==> w = w') /\
         (!w. ring_unit (adele_ring l) w
              ==> ring_unit (adele_ring l) (adele_transport (l,l) sg w))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] ADELE_GALOIS_ACTION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `sg:B->B` o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  REWRITE_TAC[ring_automorphism; RING_ISOMORPHISM] THEN
  ABBREV_TAC `tr = adele_transport (l:B ring,l) sg` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "hom")
   (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "inj" o ORBV_HIDE_EQ))) THEN
  SUBGOAL_THEN
   `!w:orbv_al. ring_unit (adele_ring (l:B ring)) w
                ==> ring_unit (adele_ring l) (tr w) /\
                    w IN ring_carrier(adele_ring l) /\
                    tr w IN ring_carrier(adele_ring l)`
   (LABEL_TAC "un") THENL
   [GEN_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC(TAUT `a /\ b /\ (a ==> c) ==> a /\ b /\ c`) THEN
    ASM_SIMP_TAC[RING_UNIT_IN_CARRIER] THEN
    MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `adele_ring (l:B ring)` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE; UNIT_GROUP;
                IN_ELIM_THM; GENERAL_LINEAR_GROUP] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `w:orbv_al` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`adele_ring (l:B ring)`; `(tr:orbv_al->orbv_al) w`]
        (INST_TYPE [`:2`,`:N`] RING_MATRIX_SCALAR_GENERAL_LINEAR_GROUP)) THEN
      ASM_SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM];
      MAP_EVERY X_GEN_TAC [`w:orbv_al`; `w':orbv_al`] THEN STRIP_TAC THEN
      USE_THEN "hom" (MP_TAC o SPECL [`w:orbv_al`; `w':orbv_al`] o
        CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o REWRITE_RULE[RING_HOMOMORPHISM])
      THEN ORBV_WITHOUT ["hom"]
     (ASM_SIMP_TAC[]) THEN DISCH_THEN SUBST1_TAC THEN
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_MATRIX_SCALAR_MUL THEN
      ASM_SIMP_TAC[]];
    REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC RING_MATRIX_SCALAR_CENTRAL THEN ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`w:orbv_al`; `w':orbv_al`] THEN STRIP_TAC THEN
    USE_THEN "inj" (MATCH_MP_TAC o REWRITE_RULE[]) THEN ORBV_WITHOUT ["inj"]
     (ASM_SIMP_TAC[]) THEN
    FIRST_X_ASSUM(MP_TAC o AP_TERM `\m:orbv_al^2^2. m$1$1`) THEN
    SIMP_TAC[RING_MATRIX_SCALAR_COMPONENT; DIMINDEX_2; ARITH];
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The relation of the folding group for rational elements: for c in l* and  *)
(* x in GL2(l), the adelic relation x d = S(sg c) d sg(x) holds iff the      *)
(* rational one does (the embedding of GL2(l) is an injective homomorphism   *)
(* that commutes with sg).                                                   *)
(* ------------------------------------------------------------------------- *)

let ORBV_UPPER_RATIONAL_TRANSFER = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) (d:B^2^2) c x.
     number_field l /\ sg IN group_carrier(galois_group (k,l) h) /\
     d IN group_carrier(general_linear_group l) /\ ring_unit l c /\
     x IN group_carrier(general_linear_group l)
     ==> (group_mul (general_linear_group(adele_ring l))
            (ring_matrix_map (adele_map l) x)
            (ring_matrix_map (adele_map l) d:orbv_al^2^2) =
          group_mul (general_linear_group(adele_ring l))
            (group_mul (general_linear_group(adele_ring l))
               (ring_matrix_scalar (adele_ring l)
                  (adele_transport (l,l) sg (adele_map l c)))
               (ring_matrix_map (adele_map l) d))
            (ring_matrix_map (adele_transport (l,l) sg)
               (ring_matrix_map (adele_map l) x)) <=>
          group_mul (general_linear_group l) x d =
          group_mul (general_linear_group l)
            (group_mul (general_linear_group l)
               (ring_matrix_scalar l (sg c)) d)
            (ring_matrix_map sg x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `l:B ring` ORBV_ADELE_GL2_FACTS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> let cs = CONJUNCTS th in
     MAP_EVERY ASSUME_TAC [el 5 cs; el 6 cs]) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`]
    ORBV_UPPER_SIGMA_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> let cs = CONJUNCTS th in
     MAP_EVERY ASSUME_TAC [el 3 cs; el 4 cs]) THEN
  SUBGOAL_THEN `ring_homomorphism (l:B ring,l) sg` ASSUME_TAC THENL
   [UNDISCH_TAC `(sg:B->B) IN group_carrier(galois_group (k:A ring,l) h)` THEN
    REWRITE_TAC[IN_GALOIS_GROUP; ring_automorphism] THEN
    SIMP_TAC[RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_unit l ((sg:B->B) c) /\ c IN ring_carrier l /\
    sg c IN ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `a /\ b /\ (a ==> c) ==> a /\ b /\ c`) THEN
    ASM_SIMP_TAC[RING_UNIT_IN_CARRIER] THEN
    MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `l:B ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `rat = ring_matrix_map (adele_map (l:B ring)):B^2^2->orbv_al^2^2` THEN
  ABBREV_TAC
   `G = general_linear_group(adele_ring (l:B ring)):(orbv_al^2^2)group` THEN
  ABBREV_TAC `gl0 = general_linear_group (l:B ring):(B^2^2)group` THEN
  SUBGOAL_THEN
   `group_homomorphism (gl0:(B^2^2)group,G:(orbv_al^2^2)group) rat /\
    group_homomorphism (gl0,gl0) (ring_matrix_map (sg:B->B))`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["rat"; "G"; "gl0"] THEN CONJ_TAC THEN
    MATCH_MP_TAC GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!p q:B^2^2. p IN group_carrier gl0 /\ q IN group_carrier gl0
                 ==> group_mul G (rat p) (rat q):orbv_al^2^2 =
                     rat(group_mul gl0 p q)) /\
    (!p:B^2^2. p IN group_carrier gl0
               ==> ring_matrix_map (sg:B->B) p IN group_carrier gl0)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `group_homomorphism (gl0:(B^2^2)group,G:(orbv_al^2^2)group) rat` THEN
    UNDISCH_TAC
     `group_homomorphism (gl0:(B^2^2)group,gl0)
                         (ring_matrix_map (sg:B->B))` THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_scalar l ((sg:B->B) c):B^2^2 IN group_carrier gl0`
  ASSUME_TAC THENL
   [EXPAND_TAC "gl0" THEN
    MATCH_MP_TAC RING_MATRIX_SCALAR_GENERAL_LINEAR_GROUP THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_scalar (adele_ring l)
      (adele_transport (l,l) sg (adele_map (l:B ring) c)):orbv_al^2^2 =
    rat (ring_matrix_scalar l ((sg:B->B) c):B^2^2)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[] THEN EXPAND_TAC "rat" THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC RING_MATRIX_MAP_SCALAR THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_map (adele_transport (l:B ring,l) sg)
      ((rat:B^2^2->orbv_al^2^2) x) = rat (ring_matrix_map sg x)`
  SUBST1_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN
    UNDISCH_TAC `(x:B^2^2) IN group_carrier gl0` THEN EXPAND_TAC "gl0" THEN
    SIMP_TAC[IN_GENERAL_LINEAR_GROUP];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_MUL] THEN EQ_TAC THENL
   [DISCH_TAC THEN
    MATCH_MP_TAC(ISPECL
     [`l:B ring`; `adele_ring (l:B ring)`; `adele_map (l:B ring)`]
     RING_MATRIX_MAP_INJECTIVE) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `group_mul gl0 (x:B^2^2) d IN group_carrier gl0 /\
      group_mul gl0 (group_mul gl0 (ring_matrix_scalar l ((sg:B->B) c)) d)
                    (ring_matrix_map sg x) IN group_carrier gl0`
    MP_TAC THENL
     [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
    EXPAND_TAC "gl0" THEN SIMP_TAC[IN_GENERAL_LINEAR_GROUP];
    DISCH_THEN SUBST1_TAC THEN REFL_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The rational group of the upper domain: (scalar matrices of the units of  *)
(* l) times (rational twisted centralizer tl of d) is a subgroup of GL2(l).  *)
(* ------------------------------------------------------------------------- *)

let ORBV_UPPER_RATIONAL_GROUP = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) (d:B^2^2).
     number_field l /\ sg IN group_carrier(galois_group (k,l) h) /\
     d IN group_carrier(general_linear_group l)
     ==> group_homomorphism (general_linear_group l,general_linear_group l)
           (ring_matrix_map sg:B^2^2->B^2^2) /\
         sigma_centralizer (general_linear_group l) (ring_matrix_map sg) d
         subgroup_of general_linear_group l /\
         {x | ?b t. ring_unit l b /\
                    t IN sigma_centralizer (general_linear_group l)
                           (ring_matrix_map sg) d /\
                    x = ring_matrix_mul l (ring_matrix_scalar l b) t}
         subgroup_of general_linear_group l /\
         sigma_centralizer (general_linear_group l) (ring_matrix_map sg) d
         SUBSET
         {x | ?b t. ring_unit l b /\
                    t IN sigma_centralizer (general_linear_group l)
                           (ring_matrix_map sg) d /\
                    x = ring_matrix_mul l (ring_matrix_scalar l b) t}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism (l:B ring,l) sg` ASSUME_TAC THENL
   [UNDISCH_TAC `(sg:B->B) IN group_carrier(galois_group (k:A ring,l) h)` THEN
    REWRITE_TAC[IN_GALOIS_GROUP; ring_automorphism] THEN
    SIMP_TAC[RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  ABBREV_TAC `gl0 = general_linear_group (l:B ring):(B^2^2)group` THEN
  SUBGOAL_THEN
   `group_homomorphism (gl0:(B^2^2)group,gl0) (ring_matrix_map (sg:B->B))`
  ASSUME_TAC THENL
   [EXPAND_TAC "gl0" THEN
    MATCH_MP_TAC GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `tl = sigma_centralizer (gl0:(B^2^2)group) (ring_matrix_map (sg:B->B)) d`
  THEN
  SUBGOAL_THEN `(tl:B^2^2->bool) subgroup_of gl0` ASSUME_TAC THENL
   [EXPAND_TAC "tl" THEN MATCH_MP_TAC GROUP_SIGMA_CENTRALIZER_SUBGROUP THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `zl = IMAGE (ring_matrix_scalar (l:B ring):B->B^2^2) {b | ring_unit l b}`
  THEN
  SUBGOAL_THEN
   `(!z x:B^2^2. z IN zl /\ x IN group_carrier gl0
                 ==> z IN group_carrier gl0 /\
                     group_mul gl0 z x = group_mul gl0 x z)`
   (LABEL_TAC "zcen" o ORBV_HIDE_EQ) THENL
   [EXPAND_TAC "zl" THEN
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE;
                IN_ELIM_THM] THEN
    X_GEN_TAC `b:B` THEN DISCH_TAC THEN X_GEN_TAC `x:B^2^2` THEN
    EXPAND_TAC "gl0" THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`l:B ring`; `b:B`]
      (INST_TYPE [`:2`,`:N`] RING_MATRIX_SCALAR_GENERAL_LINEAR_GROUP)) THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    MATCH_MP_TAC RING_MATRIX_SCALAR_CENTRAL THEN
    ASM_SIMP_TAC[RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN `(zl:B^2^2->bool) subgroup_of gl0` ASSUME_TAC THENL
   [REWRITE_TAC[subgroup_of] THEN EXPAND_TAC "zl" THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; IMP_CONJ;
                RIGHT_FORALL_IMP_THM] THEN
    EXPAND_TAC "gl0" THEN REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN
    REPEAT CONJ_TAC THENL
     [X_GEN_TAC `b:B` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`l:B ring`; `b:B`]
        (INST_TYPE [`:2`,`:N`] RING_MATRIX_SCALAR_GENERAL_LINEAR_GROUP)) THEN
      ASM_REWRITE_TAC[GENERAL_LINEAR_GROUP];
      REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN EXISTS_TAC `ring_1 l:B` THEN
      REWRITE_TAC[RING_MATRIX_SCALAR_1; RING_UNIT_1];
      X_GEN_TAC `b:B` THEN DISCH_TAC THEN
      REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
      EXISTS_TAC `ring_inv l b:B` THEN
      ASM_SIMP_TAC[ORBV_RING_MATRIX_SCALAR_INV; RING_UNIT_INV];
      X_GEN_TAC `b:B` THEN DISCH_TAC THEN X_GEN_TAC `b':B` THEN DISCH_TAC THEN
      REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
      EXISTS_TAC `ring_mul l b b':B` THEN
      ASM_SIMP_TAC[RING_MATRIX_SCALAR_MUL; RING_UNIT_IN_CARRIER;
                   RING_UNIT_MUL]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{x:B^2^2 | ?b t. ring_unit l b /\ t IN tl /\
                     x = ring_matrix_mul l (ring_matrix_scalar l b) t} =
    group_setmul gl0 zl tl`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_GROUP_SETMUL; IN_ELIM_THM] THEN
    EXPAND_TAC "zl" THEN REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
    EXPAND_TAC "gl0" THEN REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[SUBGROUP_SETMUL_EQ] THEN
    REWRITE_TAC[EXTENSION; IN_GROUP_SETMUL] THEN
    X_GEN_TAC `q:B^2^2` THEN
    SUBGOAL_THEN `(tl:B^2^2->bool) SUBSET group_carrier gl0` MP_TAC THENL
     [ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET]; ALL_TAC] THEN
    USE_THEN "zcen" (MP_TAC o REWRITE_RULE[]) THEN
    REWRITE_TAC[SUBSET] THEN MESON_TAC[];
    REWRITE_TAC[SUBSET; IN_GROUP_SETMUL] THEN X_GEN_TAC `t:B^2^2` THEN
    DISCH_TAC THEN
    MAP_EVERY EXISTS_TAC [`group_id gl0:B^2^2`; `t:B^2^2`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC IN_SUBGROUP_ID THEN ASM_REWRITE_TAC[];
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC GROUP_MUL_LID THEN
      UNDISCH_TAC `(t:B^2^2) IN tl` THEN
      MP_TAC(ISPECL [`gl0:(B^2^2)group`; `tl:B^2^2->bool`]
        SUBGROUP_OF_IMP_SUBSET) THEN
      ASM_REWRITE_TAC[] THEN SET_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* A group identity for the relation of the folding group: if ssb commutes   *)
(* with d, sa ssb = sb and t d = d u, then (sb t) d = (sa d) (ssb u).        *)
(* ------------------------------------------------------------------------- *)

let GROUP_CENTRAL_TWIST_RELATION = prove
 (`!(G:A group) sa sb ssb t d u.
     sa IN group_carrier G /\ sb IN group_carrier G /\
     ssb IN group_carrier G /\ t IN group_carrier G /\
     d IN group_carrier G /\ u IN group_carrier G /\
     group_mul G d ssb = group_mul G ssb d /\
     group_mul G sa ssb = sb /\
     group_mul G t d = group_mul G d u
     ==> group_mul G (group_mul G sb t) d =
         group_mul G (group_mul G sa d) (group_mul G ssb u)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC [el 0 cs; el 1 cs; el 2 cs; el 3 cs; el 4 cs; el 5 cs]
    THEN
    MAP_EVERY (fun (n,th) -> LABEL_TAC n (ORBV_HIDE_EQ th))
     (zip ["cm"; "ml"; "tw"] [el 6 cs; el 7 cs; el 8 cs])) THEN
  TRANS_TAC EQ_TRANS
   `group_mul G sa (group_mul G (group_mul G d ssb) u):A` THEN
  CONJ_TAC THENL [ALL_TAC; GROUP_TAC] THEN
  USE_THEN "cm" (SUBST1_TAC o REWRITE_RULE[]) THEN
  TRANS_TAC EQ_TRANS
   `group_mul G (group_mul G sa ssb) (group_mul G d u):A` THEN
  CONJ_TAC THENL [ALL_TAC; GROUP_TAC] THEN
  USE_THEN "ml" (SUBST1_TAC o REWRITE_RULE[]) THEN
  USE_THEN "tw" (SUBST1_TAC o SYM o REWRITE_RULE[]) THEN
  GROUP_TAC);;

(* ------------------------------------------------------------------------- *)
(* The relation of the group of the folding at the rational level: for b, c  *)
(* units of l with sg(c) sg(b) = b and t in the twisted centralizer of d,    *)
(* x = b t satisfies x d = (sg(c) d) sg(x).                                  *)
(* ------------------------------------------------------------------------- *)

let ORBV_UPPER_RATIONAL_RELATION = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) (d:B^2^2) b c t.
     number_field l /\ sg IN group_carrier(galois_group (k,l) h) /\
     d IN group_carrier(general_linear_group l) /\
     ring_unit l b /\ ring_unit l c /\
     ring_mul l (sg c) (sg b) = b /\
     t IN sigma_centralizer (general_linear_group l) (ring_matrix_map sg) d
     ==> group_mul (general_linear_group l)
           (ring_matrix_mul l (ring_matrix_scalar l b) t) d =
         group_mul (general_linear_group l)
           (group_mul (general_linear_group l)
              (ring_matrix_scalar l (sg c)) d)
           (ring_matrix_map sg
              (ring_matrix_mul l (ring_matrix_scalar l b) t))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism (l,l) (sg:B->B)` ASSUME_TAC THENL
   [UNDISCH_TAC
     `(sg:B->B) IN group_carrier(galois_group (k:A ring,l) h)` THEN
    REWRITE_TAC[IN_GALOIS_GROUP; ring_automorphism] THEN
    SIMP_TAC[RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_unit l ((sg:B->B) b) /\ ring_unit l (sg c)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `l:B ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_matrix l (d:B^2^2)` ASSUME_TAC THENL
   [UNDISCH_TAC `(d:B^2^2) IN group_carrier(general_linear_group l)` THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `d:B^2^2`]
    ORBV_UPPER_RATIONAL_GROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN STRIP_TAC THEN
  UNDISCH_TAC
   `(t:B^2^2) IN
    sigma_centralizer (general_linear_group l) (ring_matrix_map (sg:B->B)) d`
  THEN REWRITE_TAC[sigma_centralizer; IN_ELIM_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(ring_matrix_mul (l:B ring):B^2^2->B^2^2->B^2^2) =
    group_mul (general_linear_group l)`
  ASSUME_TAC THENL [REWRITE_TAC[GENERAL_LINEAR_GROUP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(ring_matrix_scalar l (b:B):B^2^2) IN
    group_carrier(general_linear_group l) /\
    (ring_matrix_scalar l ((sg:B->B) b):B^2^2) IN
    group_carrier(general_linear_group l) /\
    (ring_matrix_scalar l ((sg:B->B) c):B^2^2) IN
    group_carrier(general_linear_group l)`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_SCALAR]; ALL_TAC] THEN
  ABBREV_TAC `gl0 = general_linear_group (l:B ring):(B^2^2)group` THEN
  SUBGOAL_THEN `ring_matrix_map (sg:B->B) (t:B^2^2) IN group_carrier gl0`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_matrix_map (sg:B->B)
      (group_mul gl0 (ring_matrix_scalar l b) (t:B^2^2)) =
    group_mul gl0 (ring_matrix_scalar l (sg b)) (ring_matrix_map sg t)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC RING_MATRIX_MAP_SCALAR THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC GROUP_CENTRAL_TWIST_RELATION THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`l:B ring`; `(sg:B->B) b`; `d:B^2^2`]
      RING_MATRIX_SCALAR_CENTRAL) THEN
    ASM_SIMP_TAC[RING_UNIT_IN_CARRIER];
    MP_TAC(PART_MATCH (lhand o rand) RING_MATRIX_SCALAR_MUL
     `ring_matrix_mul l (ring_matrix_scalar l ((sg:B->B) c):B^2^2)
                        (ring_matrix_scalar l (sg b))`) THEN
    ASM_SIMP_TAC[RING_UNIT_IN_CARRIER] THEN ASM_REWRITE_TAC[];
    UNDISCH_TAC
     `group_mul gl0 (group_mul gl0 (t:B^2^2) d)
        (group_inv gl0 (ring_matrix_map (sg:B->B) t)) = d` THEN
    GROUP_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The group GP of the folding, concretely. tl = the rational twisted        *)
(* centralizer of d, gb = the image in GL2 of the adeles of (the scalar      *)
(* matrices of the units of l) times tl (the group of the upper domain), gp  *)
(* = the pairs (w,gq) of a principal idele w and gq in gb with gq dA =       *)
(* S(sg w) dA sg(gq) (dA the image of d, S the scalar matrix). The three     *)
(* sets are variables with their definitions as hypotheses.                  *)
(* ------------------------------------------------------------------------- *)

let ORBV_UPPER_GP_FACTS = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) (d:B^2^2) tl gb gp.
     number_field l /\ sg IN group_carrier(galois_group (k,l) h) /\
     d IN group_carrier(general_linear_group l) /\
     tl = sigma_centralizer (general_linear_group l) (ring_matrix_map sg) d /\
     gb = IMAGE (ring_matrix_map (adele_map l):B^2^2->orbv_al^2^2)
            {x | ?b t. ring_unit l b /\ t IN tl /\
                       x = ring_matrix_mul l (ring_matrix_scalar l b) t} /\
     gp = {(w,gq) | w IN principal_ideles l /\ gq IN gb /\
                   group_mul (general_linear_group(adele_ring l)) gq
                     (ring_matrix_map (adele_map l) d) =
                   group_mul (general_linear_group(adele_ring l))
                     (group_mul (general_linear_group(adele_ring l))
                        (ring_matrix_scalar (adele_ring l)
                           (adele_transport (l,l) sg w))
                        (ring_matrix_map (adele_map l) d))
                     (ring_matrix_map (adele_transport (l,l) sg) gq)}
     ==> gb subgroup_of general_linear_group(adele_ring l) /\
         COUNTABLE gb /\
         (?v. open_in (general_linear_topology (adele_ring l)
                         (adele_topology l)) v /\
              v INTER gb = {group_id(general_linear_group(adele_ring l))}) /\
         (!z. z IN gb
              ==> idele_norm l (ring_matrix_det (adele_ring l) z) = &1) /\
         gp subgroup_of
         prod_group (unit_group(adele_ring l))
                    (general_linear_group(adele_ring l)) /\
         COUNTABLE gp /\
         (!p q. p IN gp /\ q IN gp /\ SND p = SND q ==> p = q) /\
         IMAGE SND gp = gb /\
         {v | (ring_1(adele_ring l),v) IN gp} =
         IMAGE (ring_matrix_map (adele_map l)) tl`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    MAP_EVERY (fun (n,th) -> LABEL_TAC n th)
     (zip ["nf"; "sgg"; "dg"; "tldef"; "gbdef"; "gpdef"]
          [el 0 cs; el 1 cs; el 2 cs; ORBV_HIDE_EQ(el 3 cs);
           ORBV_HIDE_EQ(el 4 cs); ORBV_HIDE_EQ(el 5 cs)])) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `d:B^2^2`]
    ORBV_UPPER_RATIONAL_GROUP) THEN
  ASM_REWRITE_TAC[] THEN
  USE_THEN "tldef" (fun th -> REWRITE_TAC[GSYM(REWRITE_RULE[] th)]) THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (n,th) -> LABEL_TAC n th)
     (zip ["smh"; "tls"; "bts"; "tlbt"] (CONJUNCTS th))) THEN
  MP_TAC(ISPECL
   [`l:B ring`;
    `{x:B^2^2 | ?b t. ring_unit l b /\ t IN tl /\
                      x = ring_matrix_mul l (ring_matrix_scalar l b) t}`]
    ORBV_RATIONAL_SUBGROUP_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  USE_THEN "gbdef" (fun th -> REWRITE_TAC[GSYM(REWRITE_RULE[] th)]) THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (n,th) -> LABEL_TAC n th)
     (zip ["rath"; "gbs"; "gbc"; "gbd"; "gbn"] (CONJUNCTS th))) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`]
    ORBV_UPPER_SIGMA_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> let cs = CONJUNCTS th in
     MAP_EVERY (fun (n,th) -> LABEL_TAC n th)
      (zip ["trh"; "asgh"] [el 0 cs; el 1 cs])) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`]
    ORBV_UPPER_SCALAR_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> let cs = CONJUNCTS th in
     MAP_EVERY (fun (n,th) -> LABEL_TAC n th)
      (zip ["sch"; "scc"; "sci"; "scu"]
           [el 0 cs; ORBV_HIDE_EQ(el 1 cs); ORBV_HIDE_EQ(el 2 cs);
            el 3 cs])) THEN
  MP_TAC(ISPEC `l:B ring` PRINCIPAL_IDELES_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "pis") THEN
  ABBREV_TAC
   `G = general_linear_group(adele_ring (l:B ring)):(orbv_al^2^2)group` THEN
  ABBREV_TAC
   `rat = ring_matrix_map (adele_map (l:B ring)):B^2^2->orbv_al^2^2` THEN
  ABBREV_TAC
   `asg = ring_matrix_map (adele_transport (l:B ring,l) sg)
          :orbv_al^2^2->orbv_al^2^2` THEN
  ABBREV_TAC `gl0 = general_linear_group (l:B ring):(B^2^2)group` THEN
  SUBGOAL_THEN
   `(!q:B^2^2. q IN group_carrier gl0
               ==> (rat q:orbv_al^2^2) IN group_carrier G) /\
    (!y:orbv_al^2^2. y IN group_carrier G ==> asg y IN group_carrier G)`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "rath" MP_TAC THEN USE_THEN "asgh" MP_TAC THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(rat:B^2^2->orbv_al^2^2) d IN group_carrier G`
   (LABEL_TAC "dA") THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(gb:orbv_al^2^2->bool) SUBSET group_carrier G /\
    principal_ideles (l:B ring) SUBSET {w | ring_unit (adele_ring l) w}`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC SUBGROUP_OF_IMP_SUBSET THEN ASM_REWRITE_TAC[];
      USE_THEN "pis" (MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
      REWRITE_TAC[UNIT_GROUP]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(gp:orbv_al#orbv_al^2^2->bool) subgroup_of
    prod_group (unit_group(adele_ring (l:B ring))) G`
   (LABEL_TAC "gps") THENL
   [USE_THEN "gpdef" (SUBST1_TAC o REWRITE_RULE[]) THEN
    MP_TAC(BETA_RULE(ISPECL
     [`unit_group(adele_ring (l:B ring))`; `G:(orbv_al^2^2)group`;
      `asg:orbv_al^2^2->orbv_al^2^2`;
      `\w:orbv_al. ring_matrix_scalar (adele_ring (l:B ring))
                     (adele_transport (l,l) sg w):orbv_al^2^2`;
      `(rat:B^2^2->orbv_al^2^2) d`; `principal_ideles (l:B ring)`;
      `gb:orbv_al^2^2->bool`] GROUP_SIGMA_GRAPH_SUBGROUP)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN
    USE_THEN "scc" (ACCEPT_TAC o REWRITE_RULE[]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w:orbv_al. w IN principal_ideles (l:B ring)
                ==> ring_unit (adele_ring l) w /\
                    (ring_matrix_scalar (adele_ring l)
                       (adele_transport (l,l) sg w):orbv_al^2^2) IN
                    group_carrier G`
   (LABEL_TAC "piu") THENL
   [GEN_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
     [UNDISCH_TAC `(w:orbv_al) IN principal_ideles (l:B ring)` THEN
      UNDISCH_TAC
       `principal_ideles (l:B ring) SUBSET
        {w | ring_unit (adele_ring l) w}` THEN
      SET_TAC[];
      DISCH_TAC THEN USE_THEN "sch" MP_TAC THEN
      REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE; UNIT_GROUP;
                  IN_ELIM_THM] THEN
      DISCH_THEN(MP_TAC o SPEC `w:orbv_al` o CONJUNCT1) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(sg:B->B) permutes ring_carrier l /\ ring_isomorphism (l,l) sg /\
    ring_homomorphism (l,l) sg`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "sgg" MP_TAC THEN
    REWRITE_TAC[IN_GALOIS_GROUP; ring_automorphism] THEN
    SIMP_TAC[RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:B^2^2. x IN group_carrier gl0
       ==> (group_mul G (rat x) (rat d) =
            group_mul G
              (group_mul G
                 (ring_matrix_scalar (adele_ring l)
                    (adele_transport (l,l) sg (ring_1 (adele_ring l))))
                 ((rat:B^2^2->orbv_al^2^2) d))
              (asg (rat x)) <=>
            x IN tl)`
   (LABEL_TAC "ker") THENL
   [X_GEN_TAC `x:B^2^2` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_1 (adele_ring (l:B ring)) = adele_map l (ring_1 l)`
    SUBST1_TAC THENL
     [MP_TAC(ISPEC `l:B ring` RING_MONOMORPHISM_ADELE_MAP) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
      REWRITE_TAC[RING_HOMOMORPHISM] THEN SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `d:B^2^2`;
                   `ring_1 (l:B ring)`; `x:B^2^2`]
      ORBV_UPPER_RATIONAL_TRANSFER) THEN
    ASM_REWRITE_TAC[RING_UNIT_1] THEN
    DISCH_THEN(fun th -> GEN_REWRITE_TAC LAND_CONV [th]) THEN
    USE_THEN "tldef" (SUBST1_TAC o REWRITE_RULE[]) THEN
    REWRITE_TAC[sigma_centralizer; IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `ring_matrix_scalar l ((sg:B->B) (ring_1 l)):B^2^2 = group_id gl0`
    SUBST1_TAC THENL
     [UNDISCH_TAC `ring_homomorphism (l:B ring,l) sg` THEN
      REWRITE_TAC[RING_HOMOMORPHISM] THEN
      DISCH_THEN(SUBST1_TAC o CONJUNCT1 o CONJUNCT2) THEN
      EXPAND_TAC "gl0" THEN
      REWRITE_TAC[RING_MATRIX_SCALAR_1; GENERAL_LINEAR_GROUP];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_matrix_map (sg:B->B) (x:B^2^2) IN group_carrier gl0`
    ASSUME_TAC THENL
     [USE_THEN "smh" MP_TAC THEN
      REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_MUL_LID] THEN GROUP_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC COUNTABLE_SUBSET THEN
    EXISTS_TAC
     `principal_ideles (l:B ring) CROSS (gb:orbv_al^2^2->bool)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC COUNTABLE_CROSS THEN
      ASM_SIMP_TAC[COUNTABLE_PRINCIPAL_IDELES];
      USE_THEN "gpdef" (SUBST1_TAC o REWRITE_RULE[]) THEN
      REWRITE_TAC[SUBSET; FORALL_PAIR_THM; IN_ELIM_PAIR_THM; IN_CROSS] THEN
      SIMP_TAC[]];
    USE_THEN "gpdef" (SUBST1_TAC o REWRITE_RULE[]) THEN
    GEN_REWRITE_TAC I [FORALL_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC [`w:orbv_al`; `gq:orbv_al^2^2`] THEN
    GEN_REWRITE_TAC I [FORALL_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC [`w':orbv_al`; `gq':orbv_al^2^2`] THEN
    REWRITE_TAC[IN_ELIM_PAIR_THM; PAIR_EQ] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "r1" o ORBV_HIDE_EQ)))
     (CONJUNCTS_THEN2
       (CONJUNCTS_THEN2 ASSUME_TAC
         (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "r2" o ORBV_HIDE_EQ)))
       (SUBST_ALL_TAC o SYM))) THEN
    REWRITE_TAC[] THEN
    USE_THEN "piu" (fun th ->
      MP_TAC(SPEC `w:orbv_al` th) THEN MP_TAC(SPEC `w':orbv_al` th)) THEN
    ORBV_WITHOUT ["piu"]
     (ASM_REWRITE_TAC[]) THEN REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `(gq:orbv_al^2^2) IN group_carrier G /\ asg gq IN group_carrier G`
    STRIP_ASSUME_TAC THENL
     [MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
       [UNDISCH_TAC `(gq:orbv_al^2^2) IN gb` THEN
        UNDISCH_TAC `(gb:orbv_al^2^2->bool) SUBSET group_carrier G` THEN
        SET_TAC[];
        ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    USE_THEN "sci" (MATCH_MP_TAC o REWRITE_RULE[]) THEN
    ORBV_WITHOUT ["sci"]
     (ASM_REWRITE_TAC[]) THEN
    USE_THEN "r1" (MP_TAC o REWRITE_RULE[]) THEN
    USE_THEN "r2" (SUBST1_TAC o REWRITE_RULE[]) THEN
    USE_THEN "dA" MP_TAC THEN
    SPEC_TAC(`(rat:B^2^2->orbv_al^2^2) d`,`dA:orbv_al^2^2`) THEN
    GEN_TAC THEN DISCH_TAC THEN GROUP_TAC;
    MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [USE_THEN "gpdef" (SUBST1_TAC o REWRITE_RULE[]) THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; FORALL_PAIR_THM;
                  IN_ELIM_PAIR_THM] THEN
      SIMP_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[SUBSET; IN_IMAGE] THEN
    X_GEN_TAC `gq:orbv_al^2^2` THEN
    DISCH_THEN(fun th -> ASSUME_TAC th THEN MP_TAC th) THEN
    USE_THEN "gbdef" (fun th ->
      GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [REWRITE_RULE[] th]) THEN
    REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:B^2^2` (CONJUNCTS_THEN2
      (LABEL_TAC "gx" o ORBV_HIDE_EQ)
      (X_CHOOSE_THEN `b:B` (X_CHOOSE_THEN `t:B^2^2`
        (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
          (LABEL_TAC "xbt" o ORBV_HIDE_EQ))))))) THEN
    SUBGOAL_THEN `?b0:B. b0 IN ring_carrier l /\ (sg:B->B) b0 = b`
     (X_CHOOSE_THEN `b0:B` STRIP_ASSUME_TAC) THENL
     [MP_TAC(ISPECL [`sg:B->B`; `ring_carrier (l:B ring)`]
        PERMUTES_SURJECTIVE) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `b:B`) THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `b0:B` THEN DISCH_TAC THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`sg:B->B`; `ring_carrier (l:B ring)`; `b0:B`]
        PERMUTES_IN_IMAGE) THEN
      ASM_SIMP_TAC[RING_UNIT_IN_CARRIER];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_unit l (b0:B)` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`l:B ring`; `l:B ring`; `sg:B->B`; `b0:B`]
        RING_UNIT_ISOMORPHIC_IMAGE_EQ) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ABBREV_TAC `c0:B = ring_mul l b0 (ring_inv l b)` THEN
    SUBGOAL_THEN
     `ring_unit l (c0:B) /\ ring_unit l ((sg:B->B) b) /\
      ring_unit l (sg c0) /\
      ring_mul l (sg c0) (sg b) = b`
    STRIP_ASSUME_TAC THENL
     [MATCH_MP_TAC(TAUT
       `a /\ b /\ (a /\ b ==> c /\ d) ==> a /\ b /\ c /\ d`) THEN
      REPEAT CONJ_TAC THENL
       [EXPAND_TAC "c0" THEN ASM_SIMP_TAC[RING_UNIT_MUL; RING_UNIT_INV];
        MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN
        EXISTS_TAC `l:B ring` THEN ASM_REWRITE_TAC[];
        STRIP_TAC THEN CONJ_TAC THENL
         [MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN
          EXISTS_TAC `l:B ring` THEN ASM_REWRITE_TAC[];
          ALL_TAC] THEN
        EXPAND_TAC "c0" THEN
        MP_TAC(ISPECL [`l:B ring`; `l:B ring`; `sg:B->B`]
          RING_HOMOMORPHISM_INV) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `b:B`) THEN
        ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
        UNDISCH_TAC `ring_homomorphism (l:B ring,l) sg` THEN
        REWRITE_TAC[RING_HOMOMORPHISM] THEN
        DISCH_THEN(MP_TAC o SPECL [`b0:B`; `ring_inv l b:B`] o
          CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
        ASM_SIMP_TAC[RING_INV; RING_UNIT_IN_CARRIER] THEN
        DISCH_THEN SUBST1_TAC THEN
        ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_INV; RING_UNIT_IN_CARRIER;
                     RING_MUL_LINV; RING_MUL_RID]];
      ALL_TAC] THEN
    EXISTS_TAC `(adele_map (l:B ring) c0,(gq:orbv_al^2^2))` THEN
    REWRITE_TAC[] THEN
    USE_THEN "gpdef" (SUBST1_TAC o REWRITE_RULE[]) THEN
    REWRITE_TAC[IN_ELIM_PAIR_THM] THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[principal_ideles; IN_IMAGE; IN_ELIM_THM] THEN
      EXISTS_TAC `c0:B` THEN ASM_REWRITE_TAC[];
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    USE_THEN "gx" (SUBST1_TAC o REWRITE_RULE[]) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `d:B^2^2`;
                   `c0:B`; `x:B^2^2`] ORBV_UPPER_RATIONAL_TRANSFER) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [USE_THEN "bts" (MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
      MAP_EVERY EXISTS_TAC [`b:B`; `t:B^2^2`] THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "xbt" (ACCEPT_TAC o REWRITE_RULE[]);
      DISCH_THEN(fun th -> GEN_REWRITE_TAC I [th])] THEN
    USE_THEN "xbt" (SUBST1_TAC o REWRITE_RULE[]) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `d:B^2^2`;
                   `b:B`; `c0:B`; `t:B^2^2`] ORBV_UPPER_RATIONAL_RELATION) THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "tldef" (fun th -> REWRITE_TAC[GSYM(REWRITE_RULE[] th)]) THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_IMAGE] THEN
    X_GEN_TAC `v:orbv_al^2^2` THEN
    USE_THEN "gpdef" (SUBST1_TAC o REWRITE_RULE[]) THEN
    REWRITE_TAC[IN_ELIM_PAIR_THM] THEN
    SUBGOAL_THEN `ring_1 (adele_ring (l:B ring)) IN principal_ideles l`
    ASSUME_TAC THENL
     [USE_THEN "pis" (MP_TAC o MATCH_MP IN_SUBGROUP_ID) THEN
      REWRITE_TAC[UNIT_GROUP];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN EQ_TAC THENL
     [DISCH_THEN(CONJUNCTS_THEN2 MP_TAC (LABEL_TAC "rel" o ORBV_HIDE_EQ)) THEN
      USE_THEN "gbdef" (fun th ->
        GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [REWRITE_RULE[] th]) THEN
      REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
      DISCH_THEN(X_CHOOSE_THEN `x:B^2^2` (CONJUNCTS_THEN2
        (LABEL_TAC "vx" o ORBV_HIDE_EQ) (LABEL_TAC "xin"))) THEN
      EXISTS_TAC `x:B^2^2` THEN
      CONJ_TAC THENL
       [USE_THEN "vx" (ACCEPT_TAC o REWRITE_RULE[]); ALL_TAC] THEN
      SUBGOAL_THEN `(x:B^2^2) IN group_carrier gl0` ASSUME_TAC THENL
       [USE_THEN "bts" (MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
        REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
        USE_THEN "xin" ACCEPT_TAC;
        ALL_TAC] THEN
      USE_THEN "ker" (MP_TAC o SPEC `x:B^2^2`) THEN
      ORBV_WITHOUT ["ker"] (ASM_REWRITE_TAC[]) THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      USE_THEN "rel" (MP_TAC o REWRITE_RULE[]) THEN
      USE_THEN "vx" (SUBST1_TAC o REWRITE_RULE[]) THEN
      DISCH_THEN ACCEPT_TAC;
      DISCH_THEN(X_CHOOSE_THEN `t:B^2^2` (CONJUNCTS_THEN2
        SUBST1_TAC ASSUME_TAC)) THEN
      SUBGOAL_THEN `(t:B^2^2) IN group_carrier gl0` ASSUME_TAC THENL
       [USE_THEN "tls" (MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
        REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
        FIRST_ASSUM ACCEPT_TAC;
        ALL_TAC] THEN
      CONJ_TAC THENL
       [USE_THEN "gbdef" (SUBST1_TAC o REWRITE_RULE[]) THEN
        MATCH_MP_TAC FUN_IN_IMAGE THEN
        USE_THEN "tlbt" MP_TAC THEN REWRITE_TAC[SUBSET] THEN
        DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        USE_THEN "ker" (MP_TAC o SPEC `t:B^2^2`) THEN
        ORBV_WITHOUT ["ker"] (ASM_REWRITE_TAC[])]]]);;
(* ========================================================================= *)
(* PART 8. The upper side proper.                                            *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* An exact Borel fundamental domain of a discrete subgroup of a locally     *)
(* compact second countable group that meets the saturation of every compact *)
(* set in a relatively compact set. The three lemmas below are the local     *)
(* lemmas of EXACT_FUNDAMENTAL_DOMAIN_DISCRETE_SUBGROUP (FLT/                *)
(* exactfundomain.ml), copied with the variable V renamed v0 (they are not   *)
(* visible outside that theorem); the theorem after them repeats its         *)
(* construction with cosets of a neighbourhood inside a compact set.         *)
(* ------------------------------------------------------------------------- *)

let ORBV_EXFD_SEPARATING_NBHD,ORBV_EXFD_COUNTABLE_RIGHT_COSET_COVER,
    ORBV_EXFD_EXISTS_UNIQUE_OF_SEPARATING_COVER =
  let EXFD_SEPARATING_NBHD = prove
   (`!(G:A group) (top:A topology) (h:A->bool) v0.
          topological_group G top /\ h subgroup_of G /\
          open_in top v0 /\ v0 INTER h = {group_id G}
          ==> ?W. open_in top W /\ group_id G IN W /\
                  !x y. x IN W /\ y IN W /\
                        group_mul G y (group_inv G x) IN h
                        ==> x = y`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `continuous_map (prod_topology top top,top)
                    (\z. group_mul G (SND z) (group_inv G (FST z)):A)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
      ASM_REWRITE_TAC[CONTINUOUS_MAP_SND] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_GROUP_INV THEN
      ASM_REWRITE_TAC[CONTINUOUS_MAP_FST];
      ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o SPEC `v0:A->bool` o
      MATCH_MP (REWRITE_RULE[IMP_CONJ] OPEN_IN_CONTINUOUS_MAP_PREIMAGE)) THEN
    ASM_REWRITE_TAC[OPEN_IN_PROD_TOPOLOGY_ALT] THEN
    DISCH_THEN(MP_TAC o SPECL [`group_id G:A`; `group_id G:A`]) THEN
    SUBGOAL_THEN `topspace top = group_carrier (G:A group)` ASSUME_TAC THENL
     [ASM_MESON_TAC[topological_group]; ALL_TAC] THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; TOPSPACE_PROD_TOPOLOGY; IN_CROSS; GROUP_ID]
      THEN
    ASM_SIMP_TAC[GROUP_INV_ID; GROUP_MUL_LID; GROUP_ID] THEN
    ANTS_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`u:A->bool`; `v:A->bool`] THEN STRIP_TAC THEN
    EXISTS_TAC `u INTER v:A->bool` THEN ASM_SIMP_TAC[OPEN_IN_INTER; IN_INTER]
      THEN
    MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(x:A) IN group_carrier G /\ y IN group_carrier G`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[OPEN_IN_SUBSET; SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN `group_mul G y (group_inv G x) = group_id G:A` ASSUME_TAC
      THENL
     [SUBGOAL_THEN `group_mul G y (group_inv G x) IN (v0:A->bool)` MP_TAC THENL
       [UNDISCH_TAC `u CROSS v SUBSET
          {z | z IN group_carrier G CROSS group_carrier G /\
               group_mul G (SND z) (group_inv G (FST z)) IN (v0:A->bool)}` THEN
        REWRITE_TAC[SUBSET; FORALL_PAIR_THM; IN_CROSS; IN_ELIM_THM] THEN
        ASM_MESON_TAC[];
        ASM SET_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN `y = group_mul G (group_mul G y (group_inv G x)) x:A`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV;
                   GROUP_MUL_RID];
      ASM_SIMP_TAC[GROUP_MUL_LID]]) in
  let EXFD_COUNTABLE_RIGHT_COSET_COVER = prove
   (`!(G:A group) (top:A topology) v0.
          topological_group G top /\ second_countable top /\
          open_in top v0 /\ group_id G IN v0
          ==> ?U:num->A->bool.
                UNIONS (IMAGE U (:num)) = group_carrier G /\
                !n. ?c. c IN group_carrier G /\ U n = right_coset G v0 c`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `topspace top = group_carrier (G:A group)` ASSUME_TAC THENL
     [MP_TAC(ASSUME `topological_group (G:A group) top`) THEN
      REWRITE_TAC[topological_group] THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(v0:A->bool) SUBSET group_carrier G` ASSUME_TAC THENL
     [MP_TAC(MATCH_MP OPEN_IN_SUBSET (ASSUME `open_in (top:A topology) v0`))
       THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPEC `top:A topology` SECOND_COUNTABLE_IMP_LINDELOF_SPACE) THEN
    ASM_REWRITE_TAC[lindelof_space] THEN
    DISCH_THEN(MP_TAC o SPEC
      `IMAGE (\a. right_coset G v0 a) (group_carrier (G:A group))`) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [REWRITE_TAC[FORALL_IN_IMAGE] THEN X_GEN_TAC `a:A` THEN DISCH_TAC THEN
        MP_TAC(ISPECL [`G:A group`; `top:A topology`; `a:A`; `v0:A->bool`]
          OPEN_IN_TOPOLOGICAL_GROUP_TRANSLATES) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC THEN ASM_REWRITE_TAC[]];
        ASM_REWRITE_TAC[] THEN
        REWRITE_TAC[EXTENSION; UNIONS_IMAGE; IN_ELIM_THM; RIGHT_COSET_AS_IMAGE;
                    IN_IMAGE] THEN
        X_GEN_TAC `y:A` THEN EQ_TAC THENL
         [STRIP_TAC THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC GROUP_MUL THEN
          ASM_SIMP_TAC[REWRITE_RULE[SUBSET]
            (ASSUME `(v0:A->bool) SUBSET group_carrier G`)];
          DISCH_TAC THEN EXISTS_TAC `y:A` THEN ASM_REWRITE_TAC[] THEN
          EXISTS_TAC `group_id G:A` THEN ASM_SIMP_TAC[GROUP_MUL_LID]]];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `W:(A->bool)->bool` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPEC `W:(A->bool)->bool` COUNTABLE_AS_IMAGE) THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      UNDISCH_TAC `UNIONS W = group_carrier (G:A group)` THEN
      ASM_REWRITE_TAC[UNIONS_0] THEN DISCH_THEN(MP_TAC o SYM) THEN
      REWRITE_TAC[EXTENSION; NOT_IN_EMPTY] THEN
      DISCH_THEN(MP_TAC o SPEC `group_id G:A`) THEN REWRITE_TAC[GROUP_ID];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `U:num->A->bool` SUBST_ALL_TAC) THEN
    EXISTS_TAC `U:num->A->bool` THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `n:num` THEN
    MP_TAC(ASSUME `IMAGE (U:num->A->bool) (:num) SUBSET
                   IMAGE (\a. right_coset G v0 a) (group_carrier G)`) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_UNIV; IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o SPEC `n:num`) THEN MESON_TAC[]) in
  let EXFD_EXISTS_UNIQUE_OF_SEPARATING_COVER =
    let EXFD_SUBGROUP_MUL = prove
     (`!G h x y:A. h subgroup_of G /\ x IN h /\ y IN h ==> group_mul G x y IN
       h`,
      SIMP_TAC[subgroup_of]) in
    let EXFD_RDIV = prove
     (`!G h a b:A. h subgroup_of G /\ a IN h /\ b IN h
                   ==> group_mul G b (group_inv G a) IN h`,
      REPEAT STRIP_TAC THEN MATCH_MP_TAC EXFD_SUBGROUP_MUL THEN
      ASM_SIMP_TAC[IN_SUBGROUP_INV]) in
    let EXFD_REARR = prove
     (`!G x a b:A. x IN group_carrier G /\ a IN group_carrier G /\
                   b IN group_carrier G
                   ==> group_mul G b x =
                       group_mul G (group_mul G b (group_inv G a))
                                   (group_mul G a x)`,
      REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL] THEN
      AP_TERM_TAC THEN
      ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV; GROUP_MUL_LID])
        in
    let EXFD_RINV_CANCEL = prove
     (`!G x a b:A. x IN group_carrier G /\ a IN group_carrier G /\
                   b IN group_carrier G
                   ==> group_mul G (group_mul G b x)
                                   (group_inv G (group_mul G a x)) =
                       group_mul G b (group_inv G a)`,
      REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[GROUP_INV_MUL; GROUP_INV; GROUP_MUL; GSYM GROUP_MUL_ASSOC]
        THEN
      AP_TERM_TAC THEN
      ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV; GROUP_MUL_LID])
        in
    prove
     (`!(G:A group) (h:A->bool) (U:num->A->bool) x.
          h subgroup_of G /\ UNIONS (IMAGE U (:num)) = group_carrier G /\
          (!n a b. a IN U n /\ b IN U n /\ group_mul G b (group_inv G a) IN h
                   ==> a = b) /\
          x IN group_carrier G
          ==> ?!gq. gq IN h /\
                   group_mul G gq x IN
                   {y | ?n. y IN U n /\
                            !k. k < n ==> !u w. u IN U k /\ w IN h
                                                ==> ~(y = group_mul G w u)}`,
      REPEAT GEN_TAC THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 (LABEL_TAC "sep") ASSUME_TAC))) THEN
      SUBGOAL_THEN `(h:A->bool) SUBSET group_carrier G` ASSUME_TAC THENL
       [ASM_MESON_TAC[SUBGROUP_OF_IMP_SUBSET]; ALL_TAC] THEN
      SUBGOAL_THEN `!n. (U:num->A->bool) n SUBSET group_carrier G` ASSUME_TAC
        THENL
       [FIRST_X_ASSUM(fun th -> if is_eq(concl th) then
          REWRITE_TAC[SYM th] else failwith "") THEN
        REWRITE_TAC[SUBSET; IN_UNIONS; IN_IMAGE; IN_UNIV] THEN MESON_TAC[];
        ALL_TAC] THEN
      REWRITE_TAC[EXISTS_UNIQUE_THM; IN_ELIM_THM] THEN CONJ_TAC THENL
       [SUBGOAL_THEN `?n z. z IN h /\ group_mul G z x IN (U:num->A->bool) n`
        MP_TAC THENL
         [SUBGOAL_THEN `(x:A) IN UNIONS (IMAGE U (:num))` MP_TAC THENL
           [ASM_REWRITE_TAC[]; REWRITE_TAC[UNIONS_IMAGE; IN_ELIM_THM; IN_UNIV]]
             THEN
          DISCH_THEN(X_CHOOSE_TAC `n:num`) THEN
          MAP_EVERY EXISTS_TAC [`n:num`; `group_id G:A`] THEN
          ASM_SIMP_TAC[GROUP_MUL_LID] THEN ASM_MESON_TAC[subgroup_of];
          ALL_TAC] THEN
        GEN_REWRITE_TAC LAND_CONV [num_WOP] THEN
        DISCH_THEN(X_CHOOSE_THEN `n:num` (CONJUNCTS_THEN2
          (X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC) ASSUME_TAC)) THEN
        EXISTS_TAC `z:A` THEN ASM_REWRITE_TAC[] THEN
        EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[] THEN
        X_GEN_TAC `k:num` THEN DISCH_TAC THEN
        MAP_EVERY X_GEN_TAC [`u:A`; `w:A`] THEN STRIP_TAC THEN DISCH_TAC THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `k:num` o check (is_forall o concl)) THEN
        ASM_REWRITE_TAC[] THEN
        EXISTS_TAC `group_mul G (group_inv G w) z:A` THEN
        SUBGOAL_THEN `(z:A) IN group_carrier G /\ w IN group_carrier G /\
                      u IN group_carrier G` STRIP_ASSUME_TAC THENL
         [ASM SET_TAC[]; ALL_TAC] THEN
        CONJ_TAC THENL
         [ASM_SIMP_TAC[IN_SUBGROUP_INV; EXFD_SUBGROUP_MUL]; ALL_TAC] THEN
        ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV] THEN
        ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV;
                     GROUP_MUL_LID];
        ALL_TAC] THEN
      MAP_EVERY X_GEN_TAC [`z1:A`; `z2:A`] THEN
      DISCH_THEN(CONJUNCTS_THEN2
       (CONJUNCTS_THEN2 ASSUME_TAC
         (X_CHOOSE_THEN `n1:num` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC
           "m1"))))
       (CONJUNCTS_THEN2 ASSUME_TAC
         (X_CHOOSE_THEN `n2:num` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC
           "m2")))))
           THEN
      SUBGOAL_THEN `(z1:A) IN group_carrier G /\ z2 IN group_carrier G`
      STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `n1:num = n2` SUBST_ALL_TAC THENL
       [MATCH_MP_TAC(ARITH_RULE `~(m < n) /\ ~(n < m) ==> m:num = n`) THEN
        CONJ_TAC THEN DISCH_TAC THENL
         [REMOVE_THEN "m2" (MP_TAC o SPECL [`group_mul G z1 x:A`;
             `group_mul G z2 (group_inv G z1):A`] o
             (fun th -> MP (SPEC `n1:num` th) (ASSUME `n1:num < n2`))) THEN
          MP_TAC(ISPECL [`G:A group`; `x:A`; `z1:A`; `z2:A`] EXFD_REARR) THEN
          MP_TAC(ISPECL [`G:A group`; `h:A->bool`; `z1:A`; `z2:A`] EXFD_RDIV)
            THEN
          ASM_REWRITE_TAC[] THEN CONV_TAC TAUT;
          REMOVE_THEN "m1" (MP_TAC o SPECL [`group_mul G z2 x:A`;
             `group_mul G z1 (group_inv G z2):A`] o
             (fun th -> MP (SPEC `n2:num` th) (ASSUME `n2:num < n1`))) THEN
          MP_TAC(ISPECL [`G:A group`; `x:A`; `z2:A`; `z1:A`] EXFD_REARR) THEN
          MP_TAC(ISPECL [`G:A group`; `h:A->bool`; `z2:A`; `z1:A`] EXFD_RDIV)
            THEN
          ASM_REWRITE_TAC[] THEN CONV_TAC TAUT];
        ALL_TAC] THEN
      SUBGOAL_THEN `group_mul G z1 x = group_mul G z2 (x:A)` MP_TAC THENL
       [USE_THEN "sep" MATCH_MP_TAC THEN EXISTS_TAC `n2:num` THEN
        ASM_REWRITE_TAC[] THEN
        MP_TAC(ISPECL [`G:A group`; `x:A`; `z1:A`; `z2:A`] EXFD_RINV_CANCEL)
          THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
        MATCH_MP_TAC EXFD_RDIV THEN ASM_REWRITE_TAC[];
        MP_TAC(ISPECL [`G:A group`; `z1:A`; `z2:A`; `x:A`] GROUP_MUL_RCANCEL)
          THEN
        ASM_REWRITE_TAC[] THEN CONV_TAC TAUT]) in
  EXFD_SEPARATING_NBHD,EXFD_COUNTABLE_RIGHT_COSET_COVER,
  EXFD_EXISTS_UNIQUE_OF_SEPARATING_COVER;;

let EXACT_FUNDAMENTAL_DOMAIN_DISCRETE_SUBGROUP_COMPACT = prove
 (`!(G:A group) (top:A topology) (h:A->bool).
        topological_group G top /\ second_countable top /\
        locally_compact_space top /\ h subgroup_of G /\
        (?v0. open_in top v0 /\ v0 INTER h = {group_id G})
        ==> ?D. borel_in top D /\
                (!x. x IN group_carrier G
                     ==> ?!y. y IN h /\ group_mul G y x IN D) /\
                (!c. compact_in top c
                     ==> ?c'. compact_in top c' /\
                              !y x. y IN h /\ x IN c /\ group_mul G y x IN D
                                    ==> group_mul G y x IN c')`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "lc") (CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `v0:A->bool` STRIP_ASSUME_TAC))))) THEN
  SUBGOAL_THEN `topspace top = group_carrier (G:A group)` ASSUME_TAC THENL
   [UNDISCH_TAC `topological_group (G:A group) top` THEN
    REWRITE_TAC[topological_group] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `top:A topology`; `h:A->bool`; `v0:A->bool`]
    ORBV_EXFD_SEPARATING_NBHD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `N0:A->bool` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "sep0")))) THEN
  USE_THEN "lc" (MP_TAC o SPEC `group_id G:A` o
    REWRITE_RULE[locally_compact_space]) THEN
  ASM_REWRITE_TAC[GROUP_ID] THEN
  DISCH_THEN(X_CHOOSE_THEN `u0:A->bool` (X_CHOOSE_THEN `kc:A->bool`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `open_in top (N0 INTER u0:A->bool) /\ group_id G IN N0 INTER u0 /\
    N0 INTER u0 SUBSET kc /\
    (!x y. x IN N0 INTER u0 /\ y IN N0 INTER u0 /\
           group_mul G y (group_inv G x) IN h
           ==> x = y)`
  MP_TAC THENL
   [ASM_SIMP_TAC[OPEN_IN_INTER; IN_INTER] THEN CONJ_TAC THENL
     [UNDISCH_TAC `(u0:A->bool) SUBSET kc` THEN SET_TAC[]; ALL_TAC] THEN
    REPEAT STRIP_TAC THEN USE_THEN "sep0" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `N = N0 INTER u0:A->bool` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "sep")))) THEN
  MP_TAC(ISPECL [`G:A group`; `top:A topology`; `N:A->bool`]
    ORBV_EXFD_COUNTABLE_RIGHT_COSET_COVER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `U:num->A->bool`
    (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  REWRITE_TAC[SKOLEM_THM; FORALL_AND_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `cn:num->A`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ucos" o ORBV_HIDE_EQ))) THEN
  SUBGOAL_THEN `(h:A->bool) SUBSET group_carrier G` ASSUME_TAC THENL
   [MATCH_MP_TAC SUBGROUP_OF_IMP_SUBSET THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(N:A->bool) SUBSET group_carrier G` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`top:A topology`; `N:A->bool`] OPEN_IN_SUBSET) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!n. open_in top ((U:num->A->bool) n)` ASSUME_TAC THENL
   [GEN_TAC THEN
    USE_THEN "ucos" (fun th -> REWRITE_TAC[REWRITE_RULE[] th]) THEN
    MP_TAC(ISPECL [`G:A group`; `top:A topology`; `(cn:num->A) n`;
                   `N:A->bool`] OPEN_IN_TOPOLOGICAL_GROUP_TRANSLATES) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n a b. a IN (U:num->A->bool) n /\ b IN U n /\
            group_mul G b (group_inv G a) IN h ==> a = b`
  ASSUME_TAC THENL
   [X_GEN_TAC `n:num` THEN
    USE_THEN "ucos" (fun th -> REWRITE_TAC[REWRITE_RULE[] th]) THEN
    REWRITE_TAC[RIGHT_COSET_AS_IMAGE; IN_IMAGE] THEN
    MAP_EVERY X_GEN_TAC [`a:A`; `b:A`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `x1:A` (CONJUNCTS_THEN2 (LABEL_TAC "ea") ASSUME_TAC))
     (CONJUNCTS_THEN2
       (X_CHOOSE_THEN `x2:A` (CONJUNCTS_THEN2 (LABEL_TAC "eb") ASSUME_TAC))
       MP_TAC)) THEN
    REMOVE_THEN "ea" SUBST1_TAC THEN REMOVE_THEN "eb" SUBST1_TAC THEN
    SUBGOAL_THEN `(x1:A) IN group_carrier G /\ x2 IN group_carrier G`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `(N:A->bool) SUBSET group_carrier G` THEN
      REWRITE_TAC[SUBSET] THEN
      DISCH_THEN(fun th -> CONJ_TAC THEN MATCH_MP_TAC th) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `group_mul G (group_mul G x2 ((cn:num->A) n))
                  (group_inv G (group_mul G x1 (cn n))) =
      group_mul G x2 (group_inv G x1)`
    SUBST1_TAC THENL [GROUP_TAC; ALL_TAC] THEN
    DISCH_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    USE_THEN "sep" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC
   `{y:A | ?n. y IN (U:num->A->bool) n /\
               !k. k < n ==> !u w. u IN U k /\ w IN h
                                   ==> ~(y = group_mul G w u)}` THEN
  REPEAT CONJ_TAC THENL
   [SUBGOAL_THEN
     `{y:A | ?n. y IN (U:num->A->bool) n /\
                 !k. k < n ==> !u w. u IN U k /\ w IN h
                                     ==> ~(y = group_mul G w u)} =
      UNIONS {U n DIFF
              UNIONS {left_coset G w ((U:num->A->bool) k) | k < n /\ w IN h}
              | n IN (:num)}`
    SUBST1_TAC THENL
     [REWRITE_TAC[UNIONS_GSPEC; IN_UNIV] THEN
      REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_DIFF; LEFT_COSET_AS_IMAGE;
                  IN_IMAGE] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC BOREL_IN_UNIONS THEN
    REWRITE_TAC[SIMPLE_IMAGE; FORALL_IN_IMAGE; IN_UNIV] THEN
    SIMP_TAC[COUNTABLE_IMAGE; NUM_COUNTABLE] THEN X_GEN_TAC `n:num` THEN
    MATCH_MP_TAC BOREL_IN_DIFF THEN CONJ_TAC THEN
    MATCH_MP_TAC OPEN_IMP_BOREL_IN THENL
     [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC OPEN_IN_UNIONS THEN REWRITE_TAC[FORALL_IN_GSPEC] THEN
    MAP_EVERY X_GEN_TAC [`w:A`; `k:num`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`G:A group`; `top:A topology`; `w:A`;
                   `(U:num->A->bool) k`]
      OPEN_IN_TOPOLOGICAL_GROUP_TRANSLATES) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [UNDISCH_TAC `(h:A->bool) SUBSET group_carrier G` THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      SIMP_TAC[]];
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    MATCH_MP_TAC ORBV_EXFD_EXISTS_UNIQUE_OF_SEPARATING_COVER THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `c:A->bool` THEN DISCH_TAC THEN
  MP_TAC(SPEC `IMAGE (U:num->A->bool) (:num)`
    (CONJUNCT2(REWRITE_RULE[compact_in]
      (ASSUME `compact_in top (c:A->bool)`)))) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FORALL_IN_IMAGE; IN_UNIV] THEN
    MP_TAC(ISPECL [`top:A topology`; `c:A->bool`]
      COMPACT_IN_SUBSET_TOPSPACE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `fv:(A->bool)->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))) THEN
  MP_TAC(ISPECL [`U:num->A->bool`; `(:num)`; `fv:(A->bool)->bool`]
    FINITE_SUBSET_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `s1:num->bool` STRIP_ASSUME_TAC) THEN
  UNDISCH_THEN `fv = IMAGE (U:num->A->bool) s1` SUBST_ALL_TAC THEN
  MP_TAC(GEN_REWRITE_RULE I [num_FINITE]
    (ASSUME `FINITE (s1:num->bool)`)) THEN
  DISCH_THEN(X_CHOOSE_TAC `m:num`) THEN
  EXISTS_TAC
   `UNIONS (IMAGE (\n. group_setmul G kc {(cn:num->A) n}) {n | n <= m})` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC COMPACT_IN_UNIONS THEN
    SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG_LE; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC COMPACT_IN_GROUP_SETMUL THEN
    ASM_REWRITE_TAC[COMPACT_IN_SING];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`y:A`; `x:A`] THEN REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `n:num`
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "least"))))) THEN
  SUBGOAL_THEN `?j. j IN s1 /\ (x:A) IN (U:num->A->bool) j`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(c:A->bool) SUBSET UNIONS (IMAGE (U:num->A->bool) s1)` THEN
    REWRITE_TAC[SUBSET; IN_UNIONS; EXISTS_IN_IMAGE] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(n:num) <= j` ASSUME_TAC THENL
   [MATCH_MP_TAC(ARITH_RULE `~(j:num < n) ==> n <= j`) THEN DISCH_TAC THEN
    REMOVE_THEN "least" (MP_TAC o SPECL [`x:A`; `y:A`] o
      C MP (ASSUME `j:num < n`) o SPEC `j:num`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[IN_UNIONS; EXISTS_IN_IMAGE; IN_ELIM_THM] THEN
  EXISTS_TAC `n:num` THEN CONJ_TAC THENL
   [TRANS_TAC LE_TRANS `j:num` THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  UNDISCH_TAC `group_mul G y x IN (U:num->A->bool) n` THEN
  USE_THEN "ucos" (fun th -> REWRITE_TAC[REWRITE_RULE[] th]) THEN
  REWRITE_TAC[RIGHT_COSET_AS_IMAGE; IN_IMAGE; group_setmul; IN_ELIM_THM;
              IN_SING] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`z:A`; `(cn:num->A) n`] THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `(z:A) IN N` THEN UNDISCH_TAC `(N:A->bool) SUBSET kc` THEN
  SET_TAC[]);;
(* ------------------------------------------------------------------------- *)
(* Elements of the group gp of the folding: for units b, c of l with         *)
(* sg(c) sg(b) = b and t in the rational twisted centralizer, the pair of    *)
(* the principal idele of c and the image of b t is in gp.                   *)
(* ------------------------------------------------------------------------- *)

let ORBV_UPPER_GP_MEMBER = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) (d:B^2^2) tl gb gp b c t.
     number_field l /\ sg IN group_carrier(galois_group (k,l) h) /\
     d IN group_carrier(general_linear_group l) /\
     tl = sigma_centralizer (general_linear_group l) (ring_matrix_map sg) d /\
     gb = IMAGE (ring_matrix_map (adele_map l):B^2^2->orbv_al^2^2)
            {x | ?b t. ring_unit l b /\ t IN tl /\
                       x = ring_matrix_mul l (ring_matrix_scalar l b) t} /\
     gp = {(w,gq) | w IN principal_ideles l /\ gq IN gb /\
                   group_mul (general_linear_group(adele_ring l)) gq
                     (ring_matrix_map (adele_map l) d) =
                   group_mul (general_linear_group(adele_ring l))
                     (group_mul (general_linear_group(adele_ring l))
                        (ring_matrix_scalar (adele_ring l)
                           (adele_transport (l,l) sg w))
                        (ring_matrix_map (adele_map l) d))
                     (ring_matrix_map (adele_transport (l,l) sg) gq)} /\
     ring_unit l b /\ ring_unit l c /\
     ring_mul l (sg c) (sg b) = b /\ t IN tl
     ==> (adele_map l c,
          ring_matrix_map (adele_map l)
            (ring_matrix_mul l (ring_matrix_scalar l b) t)) IN gp`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    MAP_EVERY (fun (n,th) -> LABEL_TAC n th)
     (zip ["nf"; "sgg"; "dg"; "tldef"; "gbdef"; "gpdef"; "ub"; "uc"; "rel";
           "tin"]
          [el 0 cs; el 1 cs; el 2 cs; ORBV_HIDE_EQ(el 3 cs);
           ORBV_HIDE_EQ(el 4 cs); ORBV_HIDE_EQ(el 5 cs); el 6 cs; el 7 cs;
           ORBV_HIDE_EQ(el 8 cs); el 9 cs])) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `d:B^2^2`]
    ORBV_UPPER_RATIONAL_GROUP) THEN
  ASM_REWRITE_TAC[] THEN
  USE_THEN "tldef" (fun th -> REWRITE_TAC[GSYM(REWRITE_RULE[] th)]) THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (n,th) -> LABEL_TAC n th)
     (zip ["smh"; "tls"; "bts"; "tlbt"] (CONJUNCTS th))) THEN
  ABBREV_TAC `x:B^2^2 = ring_matrix_mul l (ring_matrix_scalar l b) t` THEN
  SUBGOAL_THEN `(x:B^2^2) IN group_carrier(general_linear_group l)`
  ASSUME_TAC THENL
   [USE_THEN "bts" (MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
    MAP_EVERY EXISTS_TAC [`b:B`; `t:B^2^2`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "gpdef" (SUBST1_TAC o REWRITE_RULE[]) THEN
  REWRITE_TAC[IN_ELIM_PAIR_THM] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[principal_ideles; IN_IMAGE; IN_ELIM_THM] THEN
    EXISTS_TAC `c:B` THEN ASM_REWRITE_TAC[];
    USE_THEN "gbdef" (SUBST1_TAC o REWRITE_RULE[]) THEN
    MATCH_MP_TAC FUN_IN_IMAGE THEN REWRITE_TAC[IN_ELIM_THM] THEN
    MAP_EVERY EXISTS_TAC [`b:B`; `t:B^2^2`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `d:B^2^2`;
                 `c:B`; `x:B^2^2`] ORBV_UPPER_RATIONAL_TRANSFER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> GEN_REWRITE_TAC I [th]) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `d:B^2^2`;
                 `b:B`; `c:B`; `t:B^2^2`] ORBV_UPPER_RATIONAL_RELATION) THEN
  USE_THEN "rel" (fun th -> REWRITE_TAC[REWRITE_RULE[] th]) THEN
  ASM_REWRITE_TAC[] THEN
  USE_THEN "tldef" (fun th -> REWRITE_TAC[GSYM(REWRITE_RULE[] th)]) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Every principal idele of a unit c of l with norm 1 over k is a first      *)
(* component of gp (Hilbert 90 in the form HILBERT_90_CYCLIC_NORM_EQ).       *)
(* ------------------------------------------------------------------------- *)

let ORBV_UPPER_GP_NORM_ONE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) (d:B^2^2) tl gb gp c.
     cbd_cyclic_extension (k,l) h sg /\
     d IN group_carrier(general_linear_group l) /\
     tl = sigma_centralizer (general_linear_group l) (ring_matrix_map sg) d /\
     gb = IMAGE (ring_matrix_map (adele_map l):B^2^2->orbv_al^2^2)
            {x | ?b t. ring_unit l b /\ t IN tl /\
                       x = ring_matrix_mul l (ring_matrix_scalar l b) t} /\
     gp = {(w,gq) | w IN principal_ideles l /\ gq IN gb /\
                   group_mul (general_linear_group(adele_ring l)) gq
                     (ring_matrix_map (adele_map l) d) =
                   group_mul (general_linear_group(adele_ring l))
                     (group_mul (general_linear_group(adele_ring l))
                        (ring_matrix_scalar (adele_ring l)
                           (adele_transport (l,l) sg w))
                        (ring_matrix_map (adele_map l) d))
                     (ring_matrix_map (adele_transport (l,l) sg) gq)} /\
     ring_unit l c /\ algebra_norm (k,l) h c = ring_1 k
     ==> adele_map l c IN IMAGE FST gp`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cbd_cyclic_extension] THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    MAP_EVERY (fun (n,th) -> LABEL_TAC n th)
     (zip ["nfk"; "nf"; "hom"; "gal"; "pr"; "sgg"; "gen"; "dg"; "tldef";
           "gbdef"; "gpdef"; "uc"; "nc"]
          [el 0 cs; el 1 cs; el 2 cs; el 3 cs; el 4 cs; el 5 cs; el 6 cs;
           el 7 cs; ORBV_HIDE_EQ(el 8 cs); ORBV_HIDE_EQ(el 9 cs);
           ORBV_HIDE_EQ(el 10 cs); el 11 cs; el 12 cs])) THEN
  SUBGOAL_THEN `field (k:A ring) /\ field (l:B ring)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] NUMBER_FIELD_TOWER_LAW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN `ring_homomorphism (l,l) (sg:B->B)` ASSUME_TAC THENL
   [USE_THEN "sgg" MP_TAC THEN
    REWRITE_TAC[IN_GALOIS_GROUP; ring_automorphism] THEN
    SIMP_TAC[RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `c:B`] FIELD_UNIT) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `algebra_norm (k,l) (h:A->B) (ring_1 l) = ring_1 k`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `ring_1 (l:B ring)`;
                   `ring_1 (l:B ring)`] ALGEBRA_NORM_DIV_EQ_1) THEN
    ASM_SIMP_TAC[RING_1; FIELD_NONTRIVIAL; RING_DIV_1];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `sg:B->B`; `c:B`;
                 `ring_1 (l:B ring)`] HILBERT_90_CYCLIC_NORM_EQ) THEN
  ASM_SIMP_TAC[RING_1; FIELD_NONTRIVIAL] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:B` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `ring_unit l (x:B)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_UNIT]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_unit l ((sg:B->B) x)` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN EXISTS_TAC `l:B ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul l ((sg:B->B) c) (sg (sg x)) = sg x` ASSUME_TAC THENL
   [UNDISCH_TAC `ring_homomorphism (l:B ring,l) sg` THEN
    REWRITE_TAC[RING_HOMOMORPHISM] THEN
    DISCH_THEN(MP_TAC o SPECL [`c:B`; `(sg:B->B) x`] o
      CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_UNIT_IN_CARRIER]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    AP_TERM_TAC THEN
    MP_TAC(ISPECL [`l:B ring`; `x:B`] RING_MUL_RID) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `d:B^2^2`]
    ORBV_UPPER_RATIONAL_GROUP) THEN
  ASM_REWRITE_TAC[] THEN
  USE_THEN "tldef" (fun th -> REWRITE_TAC[GSYM(REWRITE_RULE[] th)]) THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP IN_SUBGROUP_ID o CONJUNCT1 o CONJUNCT2) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `d:B^2^2`;
    `tl:B^2^2->bool`; `gb:orbv_al^2^2->bool`;
    `gp:orbv_al#orbv_al^2^2->bool`; `(sg:B->B) x`; `c:B`;
    `group_id (general_linear_group (l:B ring)):B^2^2`]
    ORBV_UPPER_GP_MEMBER) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [USE_THEN "tldef" (ACCEPT_TAC o REWRITE_RULE[]);
      USE_THEN "gbdef" (ACCEPT_TAC o REWRITE_RULE[]);
      USE_THEN "gpdef" (ACCEPT_TAC o REWRITE_RULE[])];
    DISCH_TAC] THEN
  REWRITE_TAC[IN_IMAGE] THEN
  EXISTS_TAC
   `(adele_map (l:B ring) c,
     (ring_matrix_map (adele_map l)
       (ring_matrix_mul l (ring_matrix_scalar l ((sg:B->B) x))
          (group_id (general_linear_group l))):orbv_al^2^2))` THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A cancellation rule for two units of a commutative ring.                  *)
(* ------------------------------------------------------------------------- *)

let RING_UNIT_CANCEL_PAIR = prove
 (`!r (a:A) b z.
        ring_unit r a /\ ring_unit r b /\ z IN ring_carrier r
        ==> ring_mul r (ring_mul r b (ring_inv r a))
                       (ring_mul r (ring_inv r b) (ring_mul r a z)) = z`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(prove
   (`!r (a:A) ai b bi z.
        a IN ring_carrier r /\ ai IN ring_carrier r /\ b IN ring_carrier r /\
        bi IN ring_carrier r /\ z IN ring_carrier r /\
        ring_mul r a ai = ring_1 r /\ ring_mul r b bi = ring_1 r
        ==> ring_mul r (ring_mul r b ai) (ring_mul r bi (ring_mul r a z)) = z`,
    RING_TAC)) THEN
  ASM_SIMP_TAC[RING_UNIT_IN_CARRIER; RING_INV; RING_MUL_RINV]);;

(* ------------------------------------------------------------------------- *)
(* The kernel of the idelic norm is covered by the principal ideles of the   *)
(* units of norm 1 times one compact set.                                    *)
(* ------------------------------------------------------------------------- *)

let ORBV_IDELIC_NORM_KERNEL_COVER = prove
 (`!(k:A ring) (l:B ring) (h:A->B).
     number_field k /\ number_field l /\ ring_homomorphism (k,l) h
     ==> ?c0. compact_in (idele_topology l) c0 /\
              !z. ring_unit (adele_ring l) z /\
                  idelic_norm (k,l) h z = ring_1 (adele_ring k)
                  ==> ?c v. ring_unit l c /\
                            algebra_norm (k,l) h c = ring_1 k /\
                            v IN c0 /\
                            z = ring_mul (adele_ring l) (adele_map l c) v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field (k:A ring) /\ field (l:B ring)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] NUMBER_FIELD_TOWER_LAW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    IDELIC_NORM_UNIT_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (n,th) -> LABEL_TAC n th)
     (zip ["nu"; "n1"; "ninv"; "nmul"] (CONJUNCTS th))) THEN
  SUBGOAL_THEN `ring_homomorphism (l,adele_ring l) (adele_map (l:B ring))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_MONOMORPHISM_IMP_HOMOMORPHISM THEN
    MATCH_MP_TAC RING_MONOMORPHISM_ADELE_MAP THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `adele_map k (ring_1 (k:A ring)) = ring_1 (adele_ring k)`
  ASSUME_TAC THENL
   [MP_TAC(ISPEC `k:A ring` RING_MONOMORPHISM_ADELE_MAP) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
    REWRITE_TAC[RING_HOMOMORPHISM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPEC `l:B ring` NORM_ONE_IDELE_COMPACT_COVER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `wc:orbv_al->bool` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "wsub") (LABEL_TAC "wcov")))) THEN
  SUBGOAL_THEN
   `compact_in (idele_topology k)
      (IMAGE (idelic_norm (k,l) (h:A->B)) (wc:orbv_al->bool))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC IMAGE_COMPACT_IN THEN
    EXISTS_TAC `idele_topology (l:B ring)` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
      CONTINUOUS_MAP_IDELIC_NORM) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `IMAGE (idelic_norm (k,l) (h:A->B)) (wc:orbv_al->bool)`]
    IDELE_MAP_FINITE_IN_COMPACT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC
   `ysel = \a:A. @y:B. ring_unit l y /\ algebra_norm (k,l) (h:A->B) y = a`
  THEN
  ABBREV_TAC
   `fa = {a:A | (ring_unit k a /\
                 adele_map k a IN
                 IMAGE (idelic_norm (k,l) (h:A->B)) (wc:orbv_al->bool)) /\
                ?y:B. ring_unit l y /\ algebra_norm (k,l) h y = a}` THEN
  SUBGOAL_THEN
   `FINITE (fa:A->bool) /\
    !a. a IN fa
        ==> ring_unit l ((ysel:A->B) a) /\
            algebra_norm (k,l) (h:A->B) (ysel a) = a`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC
       `{x:A | ring_unit k x /\
               adele_map k x IN
               IMAGE (idelic_norm (k,l) (h:A->B)) (wc:orbv_al->bool)}` THEN
      CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      EXPAND_TAC "fa" THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN SIMP_TAC[];
      EXPAND_TAC "fa" THEN REWRITE_TAC[IN_ELIM_THM] THEN GEN_TAC THEN
      DISCH_THEN(MP_TAC o SELECT_RULE o CONJUNCT2) THEN
      EXPAND_TAC "ysel" THEN REWRITE_TAC[]];
    ALL_TAC] THEN
  EXISTS_TAC
   `group_setmul (unit_group(adele_ring (l:B ring)))
      (IMAGE (\a:A. ring_inv (adele_ring l) (adele_map l ((ysel:A->B) a)))
             fa)
      (wc:orbv_al->bool)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC COMPACT_IN_GROUP_SETMUL THEN
    ASM_SIMP_TAC[TOPOLOGICAL_GROUP_IDELES] THEN
    MATCH_MP_TAC FINITE_IMP_COMPACT_IN THEN ASM_SIMP_TAC[FINITE_IMAGE] THEN
    ASM_SIMP_TAC[TOPSPACE_IDELE_TOPOLOGY; SUBSET; FORALL_IN_IMAGE;
                 IN_ELIM_THM] THEN
    X_GEN_TAC `a:A` THEN DISCH_TAC THEN
    MATCH_MP_TAC RING_UNIT_INV THEN MATCH_MP_TAC RING_UNIT_ADELE_MAP THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `z:orbv_al` THEN STRIP_TAC THEN
  SUBGOAL_THEN `idele_norm l (z:orbv_al) = &1` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `z:orbv_al`]
      IDELE_NORM_IDELIC_NORM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`k:A ring`; `ring_1 (k:A ring)`] IDELE_NORM_ADELE_MAP) THEN
    ASM_SIMP_TAC[RING_1; FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  USE_THEN "wcov" (MP_TAC o SPEC `z:orbv_al`) THEN
  ORBV_WITHOUT ["wcov"] (ASM_REWRITE_TAC[]) THEN
  DISCH_THEN(X_CHOOSE_THEN `y:B` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `a:A = algebra_norm (k,l) (h:A->B) y` THEN
  SUBGOAL_THEN
   `ring_unit (adele_ring l) (adele_map l (y:B)) /\ ring_unit k (a:A) /\
    y IN ring_carrier l /\ ~(y = ring_0 l)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_UNIT_ADELE_MAP; RING_UNIT_IN_CARRIER] THEN
    CONJ_TAC THENL
     [EXPAND_TAC "a" THEN MATCH_MP_TAC ALGEBRA_NORM_UNIT_IMP THEN
      CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      MP_TAC(ISPECL [`l:B ring`; `y:B`] FIELD_UNIT) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(a:A) IN fa` ASSUME_TAC THENL
   [EXPAND_TAC "fa" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    CONJ_TAC THENL
     [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      REWRITE_TAC[IN_IMAGE] THEN
      EXISTS_TAC `ring_mul (adele_ring l) (adele_map l (y:B)) z` THEN
      CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM ACCEPT_TAC] THEN
      USE_THEN "nmul" (MP_TAC o SPECL [`adele_map l (y:B)`; `z:orbv_al`]) THEN
      ANTS_TAC THENL
       [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `y:B`]
        IDELIC_NORM_ADELE_MAP) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC]
      THEN
      UNDISCH_TAC
       `idelic_norm (k,l) (h:A->B) (z:orbv_al) = ring_1 (adele_ring k)` THEN
      DISCH_THEN SUBST1_TAC THEN
      UNDISCH_TAC `algebra_norm (k,l) (h:A->B) y = a` THEN
      DISCH_THEN SUBST1_TAC THEN
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_MUL_RID THEN
      MATCH_MP_TAC RING_UNIT_IN_CARRIER THEN
      MATCH_MP_TAC RING_UNIT_ADELE_MAP THEN
      CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      EXISTS_TAC `y:B` THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `a:A` o check (is_forall o concl)) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  ABBREV_TAC `y':B = (ysel:A->B) a` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_unit (adele_ring l) (adele_map l (y':B)) /\
    y' IN ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_UNIT_ADELE_MAP; RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`ring_div l (y':B) y`;
    `ring_mul (adele_ring l) (ring_inv (adele_ring l) (adele_map l (y':B)))
              (ring_mul (adele_ring l) (adele_map l (y:B)) z)`] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[ring_div] THEN MATCH_MP_TAC RING_UNIT_MUL THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    MATCH_MP_TAC RING_UNIT_INV THEN FIRST_ASSUM ACCEPT_TAC;
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `y':B`; `y:B`]
      ALGEBRA_NORM_DIV_EQ_1) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[group_setmul; IN_ELIM_THM; UNIT_GROUP] THEN
    MAP_EVERY EXISTS_TAC
     [`ring_inv (adele_ring l) (adele_map l (y':B))`;
      `ring_mul (adele_ring l) (adele_map l (y:B)) z`] THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `a:A` THEN
      CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM ACCEPT_TAC] THEN
      UNDISCH_TAC `(ysel:A->B) a = y'` THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]);
      FIRST_ASSUM ACCEPT_TAC;
      REFL_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `adele_map l (ring_div l (y':B) y) =
    ring_mul (adele_ring l) (adele_map l y')
             (ring_inv (adele_ring l) (adele_map l y))`
  SUBST1_TAC THENL
   [REWRITE_TAC[ring_div] THEN
    MP_TAC(ISPECL [`l:B ring`; `adele_ring (l:B ring)`; `adele_map (l:B ring)`]
      RING_HOMOMORPHISM_INV) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `y:B`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    UNDISCH_TAC `ring_homomorphism (l,adele_ring l) (adele_map (l:B ring))`
    THEN REWRITE_TAC[RING_HOMOMORPHISM] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    MATCH_MP_TAC RING_INV THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_UNIT_CANCEL_PAIR THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC RING_UNIT_IN_CARRIER THEN FIRST_ASSUM ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The preimage of a compact set under the idelic norm of a Galois extension *)
(* is covered by the kernel of the norm times one compact set (the norm is   *)
(* an open map onto its open image).                                         *)
(* ------------------------------------------------------------------------- *)

let ORBV_IDELIC_NORM_PREIMAGE_COVER = prove
 (`!(k:A ring) (l:B ring) (h:A->B) k1.
     number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
     galois_extension (k,l) h /\ compact_in (idele_topology k) k1
     ==> ?k2. compact_in (idele_topology l) k2 /\
              !z. ring_unit (adele_ring l) z /\ idelic_norm (k,l) h z IN k1
                  ==> ?u v. ring_unit (adele_ring l) u /\
                            idelic_norm (k,l) h u = ring_1 (adele_ring k) /\
                            v IN k2 /\
                            z = ring_mul (adele_ring l) u v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    IDELIC_NORM_UNIT_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (n,th) -> LABEL_TAC n th)
     (zip ["nu"; "n1"; "ninv"; "nmul"] (CONJUNCTS th))) THEN
  SUBGOAL_THEN
   `IMAGE (idelic_norm (k,l) (h:A->B)) (topspace (idele_topology l)) =
    IMAGE (idelic_norm (k,l) h) (group_carrier (unit_group (adele_ring l)))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[TOPSPACE_IDELE_TOPOLOGY; UNIT_GROUP]; ALL_TAC] THEN
  ABBREV_TAC
   `ni = IMAGE (idelic_norm (k,l) (h:A->B))
               (group_carrier (unit_group (adele_ring l)))` THEN
  SUBGOAL_THEN `open_in (idele_topology k) (ni:orbv_ak->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "ni" THEN MATCH_MP_TAC IDELIC_NORM_IMAGE_OPEN THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(ni:orbv_ak->bool) subgroup_of unit_group (adele_ring k)`
  ASSUME_TAC THENL
   [EXPAND_TAC "ni" THEN MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `unit_group (adele_ring (l:B ring))` THEN
    REWRITE_TAC[CARRIER_SUBGROUP_OF] THEN
    MATCH_MP_TAC GROUP_HOMOMORPHISM_IDELIC_NORM THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `closed_in (idele_topology k) (ni:orbv_ak->bool)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CLOSED_IN_OPEN_SUBGROUP THEN
    EXISTS_TAC `unit_group (adele_ring (k:A ring))` THEN
    ASM_SIMP_TAC[TOPOLOGICAL_GROUP_IDELES];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`idele_topology (l:B ring)`;
    `subtopology (idele_topology (k:A ring)) ni`;
    `idelic_norm (k,l) (h:A->B)`; `k1 INTER ni:orbv_ak->bool`]
    COMPACT_IN_OPEN_MAP_LIFT) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[LOCALLY_COMPACT_SPACE_IDELE_TOPOLOGY] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC OPEN_MAP_INTO_SUBTOPOLOGY THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC IDELIC_NORM_OPEN_MAP_GALOIS THEN
        REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        ASM_REWRITE_TAC[SUBSET_REFL]];
      ASM_REWRITE_TAC[TOPSPACE_SUBTOPOLOGY] THEN
      MP_TAC(ISPECL [`idele_topology (k:A ring)`; `ni:orbv_ak->bool`]
        OPEN_IN_SUBSET) THEN
      ASM_REWRITE_TAC[] THEN SET_TAC[];
      REWRITE_TAC[COMPACT_IN_SUBTOPOLOGY; INTER_SUBSET] THEN
      MATCH_MP_TAC COMPACT_INTER_CLOSED_IN THEN
      CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `k2:orbv_al->bool` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "lift")) THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  X_GEN_TAC `z:orbv_al` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `?v:orbv_al. v IN k2 /\
                idelic_norm (k,l) (h:A->B) v = idelic_norm (k,l) h z`
   (X_CHOOSE_THEN `v:orbv_al` STRIP_ASSUME_TAC) THENL
   [USE_THEN "lift" MP_TAC THEN REWRITE_TAC[SUBSET; IN_IMAGE; IN_INTER] THEN
    DISCH_THEN(MP_TAC o SPEC `idelic_norm (k,l) (h:A->B) z`) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      EXPAND_TAC "ni" THEN REWRITE_TAC[IN_IMAGE; UNIT_GROUP; IN_ELIM_THM] THEN
      EXISTS_TAC `z:orbv_al` THEN CONJ_TAC THENL
       [REFL_TAC; FIRST_ASSUM ACCEPT_TAC];
      MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN
      DISCH_THEN(CONJUNCTS_THEN2 (ASSUME_TAC o SYM) ASSUME_TAC) THEN
      CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_unit (adele_ring l) (v:orbv_al)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`idele_topology (l:B ring)`; `k2:orbv_al->bool`]
      COMPACT_IN_SUBSET_TOPSPACE) THEN
    ASM_SIMP_TAC[TOPSPACE_IDELE_TOPOLOGY; SUBSET; IN_ELIM_THM];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`ring_mul (adele_ring l) (z:orbv_al) (ring_inv (adele_ring l) v)`;
    `v:orbv_al`] THEN
  SUBGOAL_THEN `ring_unit (adele_ring l) (ring_inv (adele_ring l) (v:orbv_al))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_UNIT_INV THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC RING_UNIT_MUL THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    USE_THEN "nmul" (MP_TAC o SPECL
     [`z:orbv_al`; `ring_inv (adele_ring l) (v:orbv_al)`]) THEN
    ANTS_TAC THENL
     [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "ninv" (MP_TAC o SPEC `v:orbv_al`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    UNDISCH_TAC
     `idelic_norm (k,l) (h:A->B) (v:orbv_al) = idelic_norm (k,l) h z` THEN
    DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC RING_MUL_RINV THEN
    USE_THEN "nu" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC(prove
     (`!r (z:A) v vi.
          z IN ring_carrier r /\ v IN ring_carrier r /\
          vi IN ring_carrier r /\ ring_mul r v vi = ring_1 r
          ==> z = ring_mul r (ring_mul r z vi) v`,
      RING_TAC)) THEN
    ASM_SIMP_TAC[RING_UNIT_IN_CARRIER; RING_MUL_RINV]]);;
(* ------------------------------------------------------------------------- *)
(* The determinant of a twisted conjugate x^-1 ((w d) f(x)) in GL2 (w a      *)
(* scalar unit, f a ring endomorphism applied entrywise).                    *)
(* ------------------------------------------------------------------------- *)

let RING_MATRIX_DET_TWISTED_CONJUGATE_2 = prove
 (`!(r:A ring) (f:A->A) (x:A^2^2) d w.
        ring_homomorphism (r,r) f /\
        x IN group_carrier(general_linear_group r) /\
        d IN group_carrier(general_linear_group r) /\ ring_unit r w
        ==> ring_matrix_det r
              (ring_matrix_mul r (ring_matrix_inv r x)
                (ring_matrix_mul r
                   (ring_matrix_mul r (ring_matrix_scalar r w) d)
                   (ring_matrix_map f x))) =
            ring_mul r (ring_inv r (ring_matrix_det r x))
              (ring_mul r
                 (ring_mul r (ring_mul r w w) (ring_matrix_det r d))
                 (f (ring_matrix_det r x)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_GENERAL_LINEAR_GROUP] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(w:A) IN ring_carrier r` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_matrix r (ring_matrix_map (f:A->A) (x:A^2^2))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_MATRIX_MAP THEN EXISTS_TAC `r:A ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MATRIX_DET_MUL; RING_MATRIX_MUL; RING_MATRIX_INV;
               RING_MATRIX_SCALAR; RING_MATRIX_DET_INV;
               RING_MATRIX_DET_SCALAR; DIMINDEX_2; RING_POW_2] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC RING_MATRIX_DET_MAP THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The idelic norm of the determinant of the twisted conjugate               *)
(* x^-1 ((w dA) sg(x)) in GL2 of the adeles of l is N(det dA) N(w)^2.        *)
(* ------------------------------------------------------------------------- *)

let ORBV_UPPER_DET_NORM = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) (x:orbv_al^2^2) da w.
     number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
     galois_extension (k,l) h /\ sg IN group_carrier(galois_group (k,l) h) /\
     x IN group_carrier(general_linear_group(adele_ring l)) /\
     da IN group_carrier(general_linear_group(adele_ring l)) /\
     ring_unit (adele_ring l) w
     ==> idelic_norm (k,l) h
           (ring_matrix_det (adele_ring l)
              (group_mul (general_linear_group(adele_ring l))
                 (group_inv (general_linear_group(adele_ring l)) x)
                 (group_mul (general_linear_group(adele_ring l))
                    (ring_matrix_mul (adele_ring l)
                       (ring_matrix_scalar (adele_ring l) w) da)
                    (ring_matrix_map (adele_transport (l,l) sg) x)))) =
         ring_mul (adele_ring k)
           (idelic_norm (k,l) h (ring_matrix_det (adele_ring l) da))
           (ring_mul (adele_ring k) (idelic_norm (k,l) h w)
                                    (idelic_norm (k,l) h w))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    IDELIC_NORM_UNIT_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (n,th) -> LABEL_TAC n th)
     (zip ["nu"; "n1"; "ninv"; "nmul"] (CONJUNCTS th))) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`]
    ORBV_UPPER_SIGMA_FACTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  REWRITE_TAC[CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP)] THEN
  MP_TAC(ISPECL
   [`adele_ring (l:B ring)`; `adele_transport (l:B ring,l) sg`;
    `x:orbv_al^2^2`; `da:orbv_al^2^2`; `w:orbv_al`]
    RING_MATRIX_DET_TWISTED_CONJUGATE_2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `ring_unit (adele_ring l)
      (ring_matrix_det (adele_ring (l:B ring)) (x:orbv_al^2^2)) /\
    ring_unit (adele_ring l)
      (ring_matrix_det (adele_ring (l:B ring)) (da:orbv_al^2^2))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `(x:orbv_al^2^2) IN group_carrier(general_linear_group(adele_ring l))`
    THEN UNDISCH_TAC
     `(da:orbv_al^2^2) IN group_carrier(general_linear_group(adele_ring l))`
    THEN REWRITE_TAC[IN_GENERAL_LINEAR_GROUP] THEN SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `dx = ring_matrix_det (adele_ring (l:B ring)) (x:orbv_al^2^2)` THEN
  ABBREV_TAC
   `dq = ring_matrix_det (adele_ring (l:B ring)) (da:orbv_al^2^2)` THEN
  SUBGOAL_THEN
   `ring_unit (adele_ring l) (adele_transport (l:B ring,l) sg dx) /\
    ring_unit (adele_ring l) (ring_inv (adele_ring l) (dx:orbv_al)) /\
    ring_unit (adele_ring l) (ring_mul (adele_ring l) (w:orbv_al) w)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN
      EXISTS_TAC `adele_ring (l:B ring)` THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC RING_UNIT_INV THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC RING_UNIT_MUL THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `dx:orbv_al`]
    IDELIC_NORM_GALOIS_CONJUGATE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[RING_UNIT_MUL] THEN
  MATCH_MP_TAC(prove
   (`!r (a:A) ai b w.
        a IN ring_carrier r /\ ai IN ring_carrier r /\ b IN ring_carrier r /\
        w IN ring_carrier r /\ ring_mul r a ai = ring_1 r
        ==> ring_mul r ai (ring_mul r (ring_mul r (ring_mul r w w) b) a) =
            ring_mul r b (ring_mul r w w)`,
    RING_TAC)) THEN
  ASM_SIMP_TAC[RING_UNIT_IN_CARRIER; RING_INV; RING_MUL_RINV]);;

(* ------------------------------------------------------------------------- *)
(* The support in the central variable, upper side: when the twisted         *)
(* conjugate x^-1 ((w dA) sg(x)) lies in a compact set, the idelic norm of w *)
(* lies in a compact set of ideles of k (determinant, idelic norm, COMPACT_  *)
(* IN_IDELE_SQUARE_PREIMAGE).                                                *)
(* ------------------------------------------------------------------------- *)

let ORBV_UPPER_SUPPORT_NORM = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) (da:orbv_al^2^2) cs.
     number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
     galois_extension (k,l) h /\ sg IN group_carrier(galois_group (k,l) h) /\
     da IN group_carrier(general_linear_group(adele_ring l)) /\
     compact_in (general_linear_topology (adele_ring l) (adele_topology l)) cs
     ==> ?k1. compact_in (idele_topology k) k1 /\
              !x w. x IN group_carrier(general_linear_group(adele_ring l)) /\
                    ring_unit (adele_ring l) w /\
                    group_mul (general_linear_group(adele_ring l))
                      (group_inv (general_linear_group(adele_ring l)) x)
                      (group_mul (general_linear_group(adele_ring l))
                         (ring_matrix_mul (adele_ring l)
                            (ring_matrix_scalar (adele_ring l) w) da)
                         (ring_matrix_map (adele_transport (l,l) sg) x)) IN cs
                    ==> idelic_norm (k,l) h w IN k1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    IDELIC_NORM_UNIT_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (n,th) -> LABEL_TAC n th)
     (zip ["nu"; "n1"; "ninv"; "nmul"] (CONJUNCTS th))) THEN
  ABBREV_TAC
   `dn = idelic_norm (k,l) (h:A->B)
           (ring_matrix_det (adele_ring l) (da:orbv_al^2^2))` THEN
  SUBGOAL_THEN `ring_unit (adele_ring (k:A ring)) (dn:orbv_ak)`
  ASSUME_TAC THENL
   [EXPAND_TAC "dn" THEN USE_THEN "nu" MATCH_MP_TAC THEN
    UNDISCH_TAC
     `(da:orbv_al^2^2) IN group_carrier(general_linear_group(adele_ring l))`
    THEN REWRITE_TAC[IN_GENERAL_LINEAR_GROUP] THEN SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `d1 = IMAGE (idelic_norm (k,l) (h:A->B))
               (IMAGE (ring_matrix_det (adele_ring l))
                      (cs:orbv_al^2^2->bool))` THEN
  ABBREV_TAC
   `d2 = IMAGE (\u:orbv_ak. ring_mul (adele_ring (k:A ring))
                              (ring_inv (adele_ring k) dn) u) d1` THEN
  SUBGOAL_THEN `compact_in (idele_topology (k:A ring)) (d1:orbv_ak->bool)`
  ASSUME_TAC THENL
   [EXPAND_TAC "d1" THEN MATCH_MP_TAC IMAGE_COMPACT_IN THEN
    EXISTS_TAC `idele_topology (l:B ring)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC IMAGE_COMPACT_IN THEN
      EXISTS_TAC
       `general_linear_topology (adele_ring (l:B ring)) (adele_topology l)
        :(orbv_al^2^2)topology` THEN
      CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      MATCH_MP_TAC ORBV_CONTINUOUS_MAP_RING_MATRIX_DET_IDELE THEN
      FIRST_ASSUM ACCEPT_TAC;
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
        CONTINUOUS_MAP_IDELIC_NORM) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `compact_in (idele_topology (k:A ring)) (d2:orbv_ak->bool)`
  ASSUME_TAC THENL
   [EXPAND_TAC "d2" THEN MATCH_MP_TAC IMAGE_COMPACT_IN THEN
    EXISTS_TAC `idele_topology (k:A ring)` THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`unit_group(adele_ring (k:A ring))`; `idele_topology (k:A ring)`;
      `idele_topology (k:A ring)`;
      `\u:orbv_ak. ring_inv (adele_ring (k:A ring)) (dn:orbv_ak)`;
      `\u:orbv_ak. u`] CONTINUOUS_MAP_GROUP_MUL) THEN
    ASM_SIMP_TAC[TOPOLOGICAL_GROUP_IDELES; TOPSPACE_IDELE_TOPOLOGY;
                 UNIT_GROUP; CONTINUOUS_MAP_ID; CONTINUOUS_MAP_CONST;
                 IN_ELIM_THM] THEN
    DISCH_THEN MATCH_MP_TAC THEN DISJ2_TAC THEN
    MATCH_MP_TAC RING_UNIT_INV THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  EXISTS_TAC
   `{u:orbv_ak | ring_unit (adele_ring (k:A ring)) u /\
                 group_pow (unit_group(adele_ring k)) u 2 IN d2}` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC COMPACT_IN_IDELE_SQUARE_PREIMAGE THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:orbv_al^2^2`; `w:orbv_al`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_unit (adele_ring k) (idelic_norm (k,l) (h:A->B) (w:orbv_al))`
  ASSUME_TAC THENL
   [USE_THEN "nu" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_pow (unit_group(adele_ring (k:A ring)))
      (idelic_norm (k,l) (h:A->B) (w:orbv_al)) 2 =
    ring_mul (adele_ring k) (idelic_norm (k,l) h w) (idelic_norm (k,l) h w)`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`unit_group(adele_ring (k:A ring))`;
                   `idelic_norm (k,l) (h:A->B) (w:orbv_al)`] GROUP_POW_2) THEN
    ASM_REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  EXPAND_TAC "d2" THEN REWRITE_TAC[IN_IMAGE] THEN
  EXISTS_TAC
   `ring_mul (adele_ring k) (dn:orbv_ak)
      (ring_mul (adele_ring k) (idelic_norm (k,l) (h:A->B) w)
                               (idelic_norm (k,l) h w))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC(prove
     (`!r (a:A) ai z.
          a IN ring_carrier r /\ ai IN ring_carrier r /\
          z IN ring_carrier r /\ ring_mul r a ai = ring_1 r
          ==> ring_mul r z z = ring_mul r ai (ring_mul r a (ring_mul r z z))`,
      RING_TAC)) THEN
    ASM_SIMP_TAC[RING_UNIT_IN_CARRIER; RING_INV; RING_MUL_RINV];
    ALL_TAC] THEN
  EXPAND_TAC "d1" THEN REWRITE_TAC[IN_IMAGE] THEN
  EXISTS_TAC
   `ring_matrix_det (adele_ring l)
     (group_mul (general_linear_group(adele_ring l))
        (group_inv (general_linear_group(adele_ring l)) (x:orbv_al^2^2))
        (group_mul (general_linear_group(adele_ring l))
           (ring_matrix_mul (adele_ring l)
              (ring_matrix_scalar (adele_ring l) w) da)
           (ring_matrix_map (adele_transport (l:B ring,l) sg) x)))` THEN
  CONJ_TAC THENL
   [EXPAND_TAC "dn" THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC ORBV_UPPER_DET_NORM THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC(MESON[]
     `!(f:P->Q) a s. a IN s ==> ?y. f a = f y /\ y IN s`) THEN
    FIRST_ASSUM ACCEPT_TAC]);;
(* ========================================================================= *)
(* PART 9. The idele norm of a base-changed idele; the bands of the two      *)
(* tori.                                                                     *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The idele norm of a power.                                                *)
(* ------------------------------------------------------------------------- *)

let IDELE_NORM_RING_POW = prove
 (`!(k:A ring) u m.
        number_field k /\ ring_unit (adele_ring k) u
        ==> idele_norm k (ring_pow (adele_ring k) u m) =
            idele_norm k u pow m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN SPEC_TAC(`m:num`,`m:num`) THEN
  INDUCT_TAC THEN
  ASM_SIMP_TAC[ring_pow; real_pow; IDELE_NORM_RING_1; IDELE_NORM_MUL;
               RING_UNIT_POW]);;

(* ------------------------------------------------------------------------- *)
(* Powers in the group of the positive reals are real powers.                *)
(* ------------------------------------------------------------------------- *)

let ORBV_GROUP_POW_REAL_POS = prove
 (`!x n. group_pow (subgroup_generated (unit_group real_ring) {t | &0 < t})
                   x n = x pow n`,
  GEN_TAC THEN INDUCT_TAC THEN
  ASM_REWRITE_TAC[group_pow; real_pow; CONJUNCT2 SUBGROUP_GENERATED;
                  UNIT_GROUP; REAL_RING_CLAUSES]);;

(* ------------------------------------------------------------------------- *)
(* The idele norm of the base change of an idelic norm: |j(N y)| = |y|^n     *)
(* (IDELE_GALOIS_NORM: j(N y) is the product of the conjugates of y).        *)
(* ------------------------------------------------------------------------- *)

let IDELE_NORM_BASECHANGE_IDELIC_NORM = prove
 (`!(k:A ring) (l:B ring) (h:A->B) y.
     number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
     galois_extension (k,l) h /\ ring_unit (adele_ring l) y
     ==> idele_norm l (adele_transport (k,l) h (idelic_norm (k,l) h y)) =
         idele_norm l y pow (extension_degree (k,l) h)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `y:orbv_al`]
    IDELE_GALOIS_NORM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[group_module_norm] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] NUMBER_FIELD_TOWER_LAW) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  ABBREV_TAC
   `rp = subgroup_generated (unit_group real_ring) {t | &0 < t}` THEN
  ABBREV_TAC `gal = group_carrier (galois_group (k,l) (h:A->B))` THEN
  SUBGOAL_THEN
   `abelian_group (rp:real group) /\ FINITE (gal:(B->B)->bool) /\
    CARD gal = extension_degree (k,l) (h:A->B) /\
    group_homomorphism (unit_group (adele_ring (l:B ring)),rp) (idele_norm l)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["rp"; "gal"] THEN
    SIMP_TAC[ABELIAN_SUBGROUP_GENERATED; ABELIAN_UNIT_GROUP] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_GALOIS_GROUP THEN FIRST_ASSUM ACCEPT_TAC;
      MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`]
        GALOIS_EXTENSION_EQ_CARD) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC GROUP_HOMOMORPHISM_IDELE_NORM THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`unit_group (adele_ring (l:B ring))`; `rp:real group`;
    `idele_norm (l:B ring)`; `gal:(B->B)->bool`;
    `\f:B->B. adele_transport (l,l) f (y:orbv_al)`]
    GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ABELIAN_UNIT_GROUP] THEN CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `gal:(B->B)->bool` THEN
      CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN SIMP_TAC[];
      X_GEN_TAC `f:B->B` THEN EXPAND_TAC "gal" THEN DISCH_TAC THEN
      REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `f:B->B`]
        ORBV_UPPER_SCALAR_FACTS) THEN
      ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
      FIRST_ASSUM ACCEPT_TAC];
    DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
  TRANS_TAC EQ_TRANS
   `group_sum (rp:real group) (gal:(B->B)->bool)
      (\f. group_pow rp (idele_norm l (y:orbv_al)) 1)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `f:B->B` THEN
    EXPAND_TAC "gal" THEN DISCH_TAC THEN EXPAND_TAC "rp" THEN
    REWRITE_TAC[o_THM; ORBV_GROUP_POW_REAL_POS; REAL_POW_1] THEN
    MATCH_MP_TAC IDELE_NORM_GALOIS_INVARIANT THEN REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      UNDISCH_TAC
       `(f:B->B) IN group_carrier (galois_group (k:A ring,l) h)` THEN
      REWRITE_TAC[IN_GALOIS_GROUP; ring_automorphism] THEN SIMP_TAC[];
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL
   [`rp:real group`; `idele_norm l (y:orbv_al)`; `\f:B->B. 1`;
    `gal:(B->B)->bool`] ABELIAN_GROUP_SUM_POW_NSUM)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `group_homomorphism (unit_group (adele_ring (l:B ring)),rp)
                         (idele_norm l)` THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE; UNIT_GROUP;
                IN_ELIM_THM] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
  ASM_SIMP_TAC[NSUM_CONST; MULT_CLAUSES] THEN
  EXPAND_TAC "rp" THEN REWRITE_TAC[ORBV_GROUP_POW_REAL_POS]);;

(* ------------------------------------------------------------------------- *)
(* The idele norm of a base-changed idele: |j(u)|_l = |u|_k^n for a Galois   *)
(* extension of degree n (u^n is a norm: IDELIC_NORM_POW_EXTENSION_DEGREE).  *)
(* (The quadratic case is IDELE_NORM_BASECHANGE_QUADRATIC of quadideles.ml.) *)
(* ------------------------------------------------------------------------- *)

let IDELE_NORM_BASECHANGE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) u.
     number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
     galois_extension (k,l) h /\ ring_unit (adele_ring k) u
     ==> idele_norm l (adele_transport (k,l) h u) =
         idele_norm k u pow (extension_degree (k,l) h)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] NUMBER_FIELD_TOWER_LAW) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN `~(extension_degree (k,l) (h:A->B) = 0)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`]
      GALOIS_EXTENSION_EQ_CARD) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[CARD_EQ_0; FINITE_GALOIS_GROUP; GROUP_CARRIER_NONEMPTY];
    ALL_TAC] THEN
  ABBREV_TAC `n = extension_degree (k,l) (h:A->B)` THEN
  SUBGOAL_THEN
   `ring_homomorphism (adele_ring k,adele_ring l)
                      (adele_transport (k,l) (h:A->B))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_MONOMORPHISM_IMP_HOMOMORPHISM THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] ADELE_BASECHANGE) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_unit (adele_ring l) (adele_transport (k,l) (h:A->B) u)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `adele_ring (k:A ring)` THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `u:orbv_ak`]
    IDELIC_NORM_POW_EXTENSION_DEGREE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:orbv_al` (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "nx" o ORBV_HIDE_EQ))) THEN
  MATCH_MP_TAC REAL_POW_EQ THEN EXISTS_TAC `n:num` THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE; IDELE_NORM_POS; REAL_POW_LE] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:orbv_al`]
    IDELE_NORM_BASECHANGE_IDELIC_NORM) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:orbv_al`]
    IDELE_NORM_IDELIC_NORM) THEN
  ASM_REWRITE_TAC[] THEN
  USE_THEN "nx" (fun th -> REWRITE_TAC[REWRITE_RULE[] th]) THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`adele_ring (k:A ring)`; `adele_ring (l:B ring)`;
                 `adele_transport (k,l) (h:A->B)`] RING_HOMOMORPHISM_POW) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`u:orbv_ak`; `n:num`]) THEN
  ASM_SIMP_TAC[RING_UNIT_IN_CARRIER] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[IDELE_NORM_RING_POW]);;
(* ------------------------------------------------------------------------- *)
(* The norm relation of is_norm_rep carried to the adeles: for y with        *)
(* h(c) = y^-1 N(d) y in GL2(l), the images in GL2 of the adeles satisfy     *)
(* j(cA) = yA^-1 N(dA) yA, j the base change of the adeles of k to those of  *)
(* l (SIGMA_NORM_POW_HOM, ADELE_BASECHANGE).                                 *)
(* ------------------------------------------------------------------------- *)

let ORBV_UPPER_NORM_REP_ADELIC = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) (c:A^2^2) (d:B^2^2).
     cbd_cyclic_extension (k,l) h sg /\
     c IN gl2_elliptic_cell k /\ d IN group_carrier(general_linear_group l) /\
     is_norm_rep (k,l) h sg c d
     ==> ?y. y IN group_carrier(general_linear_group l) /\
             ring_matrix_map h c =
             group_mul (general_linear_group l)
               (group_inv (general_linear_group l) y)
               (group_mul (general_linear_group l)
                  (sigma_norm_pow (general_linear_group l)
                     (ring_matrix_map sg) (extension_degree (k,l) h) d) y) /\
             ring_matrix_map (adele_transport (k,l) h)
               (ring_matrix_map (adele_map k) c:orbv_ak^2^2) =
             group_mul (general_linear_group(adele_ring l))
               (group_inv (general_linear_group(adele_ring l))
                  (ring_matrix_map (adele_map l) y:orbv_al^2^2))
               (group_mul (general_linear_group(adele_ring l))
                  (sigma_norm_pow (general_linear_group(adele_ring l))
                     (ring_matrix_map (adele_transport (l,l) sg))
                     (extension_degree (k,l) h)
                     (ring_matrix_map (adele_map l) d))
                  (ring_matrix_map (adele_map l) y))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cbd_cyclic_extension; is_norm_rep] THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `p:B^2^2` (CONJUNCTS_THEN2 ASSUME_TAC
       (LABEL_TAC "rel" o ORBV_HIDE_EQ)))))) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `d:B^2^2`]
    ORBV_UPPER_RATIONAL_GROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`]
    ORBV_UPPER_SIGMA_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> LABEL_TAC "ratsg" (el 4 (CONJUNCTS th))) THEN
  SUBGOAL_THEN
   `group_homomorphism
      (general_linear_group l,
       general_linear_group(adele_ring l):(orbv_al^2^2)group)
      (ring_matrix_map (adele_map (l:B ring)))`
   (LABEL_TAC "rath") THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP THEN
    MATCH_MP_TAC RING_MONOMORPHISM_IMP_HOMOMORPHISM THEN
    MATCH_MP_TAC RING_MONOMORPHISM_ADELE_MAP THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  ABBREV_TAC
   `nd:B^2^2 = sigma_norm_pow (general_linear_group l)
                 (ring_matrix_map (sg:B->B))
                 (extension_degree (k,l) (h:A->B)) d` THEN
  SUBGOAL_THEN `(nd:B^2^2) IN group_carrier(general_linear_group l)`
  ASSUME_TAC THENL
   [EXPAND_TAC "nd" THEN MATCH_MP_TAC SIGMA_NORM_POW_IN_CARRIER THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_map (h:A->B) (c:A^2^2) =
    group_mul (general_linear_group l)
      (group_inv (general_linear_group l) p)
      (group_mul (general_linear_group l) nd p)`
   (LABEL_TAC "rat" o ORBV_HIDE_EQ) THENL
   [USE_THEN "rel" (SUBST1_TAC o SYM o REWRITE_RULE[]) THEN
    REWRITE_TAC[GSYM(CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP)))]
    THEN GROUP_TAC;
    ALL_TAC] THEN
  EXISTS_TAC `p:B^2^2` THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [USE_THEN "rat" (ACCEPT_TAC o REWRITE_RULE[]); ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_map (adele_transport (k,l) (h:A->B))
      (ring_matrix_map (adele_map k) (c:A^2^2):orbv_ak^2^2) =
    (ring_matrix_map (adele_map l) (ring_matrix_map h c):orbv_al^2^2)`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] ADELE_BASECHANGE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2) THEN
    MP_TAC(ISPECL [`k:A ring`; `c:A^2^2`] ORBV_ELLIPTIC_ADELIC_FACTS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    REWRITE_TAC[IN_GENERAL_LINEAR_GROUP; ring_matrix] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    SIMP_TAC[CART_EQ; ring_matrix_map; LAMBDA_BETA] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  USE_THEN "rat" (SUBST1_TAC o REWRITE_RULE[]) THEN
  SUBGOAL_THEN
   `sigma_norm_pow (general_linear_group(adele_ring l))
      (ring_matrix_map (adele_transport (l,l) sg))
      (extension_degree (k,l) (h:A->B))
      (ring_matrix_map (adele_map l) d) =
    (ring_matrix_map (adele_map l) (nd:B^2^2):orbv_al^2^2)`
  SUBST1_TAC THENL
   [EXPAND_TAC "nd" THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC SIGMA_NORM_POW_HOM THEN REPEAT CONJ_TAC THENL
     [USE_THEN "rath" ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `y:B^2^2` THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN
      USE_THEN "ratsg" MATCH_MP_TAC THEN
      UNDISCH_TAC `(y:B^2^2) IN group_carrier(general_linear_group l)` THEN
      SIMP_TAC[IN_GENERAL_LINEAR_GROUP];
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  USE_THEN "rath" MP_TAC THEN
  REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]);;

(* ------------------------------------------------------------------------- *)
(* The adelic twisted centralizer of dA: its conjugate by yA is the image of *)
(* the centralizer of cA under the base change j                             *)
(* (ORB_TWISTED_CENTRALIZER_ADELE), hence it is abelian.                     *)
(* ------------------------------------------------------------------------- *)

let ORBV_UPPER_TORUS_ABELIAN = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) (c:A^2^2) (d:B^2^2) (y:B^2^2).
     cbd_cyclic_extension (k,l) h sg /\
     c IN gl2_elliptic_cell k /\ d IN group_carrier(general_linear_group l) /\
     y IN group_carrier(general_linear_group l) /\
     ring_matrix_map (adele_transport (k,l) h)
       (ring_matrix_map (adele_map k) c:orbv_ak^2^2) =
     group_mul (general_linear_group(adele_ring l))
       (group_inv (general_linear_group(adele_ring l))
          (ring_matrix_map (adele_map l) y:orbv_al^2^2))
       (group_mul (general_linear_group(adele_ring l))
          (sigma_norm_pow (general_linear_group(adele_ring l))
             (ring_matrix_map (adele_transport (l,l) sg))
             (extension_degree (k,l) h)
             (ring_matrix_map (adele_map l) d))
          (ring_matrix_map (adele_map l) y))
     ==> IMAGE (\t. group_mul (general_linear_group(adele_ring l))
                      (group_inv (general_linear_group(adele_ring l))
                         (ring_matrix_map (adele_map l) y:orbv_al^2^2))
                      (group_mul (general_linear_group(adele_ring l)) t
                         (ring_matrix_map (adele_map l) y)))
               (sigma_centralizer (general_linear_group(adele_ring l))
                  (ring_matrix_map (adele_transport (l,l) sg))
                  (ring_matrix_map (adele_map l) d)) =
         IMAGE (ring_matrix_map (adele_transport (k,l) h))
               (group_centralizer (general_linear_group(adele_ring k))
                  {ring_matrix_map (adele_map k) c:orbv_ak^2^2}) /\
         (!t1 t2. t1 IN sigma_centralizer (general_linear_group(adele_ring l))
                          (ring_matrix_map (adele_transport (l,l) sg))
                          (ring_matrix_map (adele_map l) d:orbv_al^2^2) /\
                  t2 IN sigma_centralizer (general_linear_group(adele_ring l))
                          (ring_matrix_map (adele_transport (l,l) sg))
                          (ring_matrix_map (adele_map l) d)
                  ==> group_mul (general_linear_group(adele_ring l)) t1 t2 =
                      group_mul (general_linear_group(adele_ring l)) t2 t1)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cbd_cyclic_extension] THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "rel" o ORBV_HIDE_EQ))))) THEN
  MP_TAC(ISPECL [`k:A ring`; `c:A^2^2`] ORBV_ELLIPTIC_ADELIC_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_homomorphism
      (general_linear_group l,
       general_linear_group(adele_ring l):(orbv_al^2^2)group)
      (ring_matrix_map (adele_map (l:B ring)))`
  MP_TAC THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP THEN
    MATCH_MP_TAC RING_MONOMORPHISM_IMP_HOMOMORPHISM THEN
    MATCH_MP_TAC RING_MONOMORPHISM_ADELE_MAP THEN FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(LABEL_TAC "ratc" o CONJUNCT1)] THEN
  ABBREV_TAC
   `ca:orbv_ak^2^2 = ring_matrix_map (adele_map (k:A ring)) (c:A^2^2)` THEN
  ABBREV_TAC
   `da:orbv_al^2^2 = ring_matrix_map (adele_map (l:B ring)) (d:B^2^2)` THEN
  ABBREV_TAC
   `ya:orbv_al^2^2 = ring_matrix_map (adele_map (l:B ring)) (y:B^2^2)` THEN
  SUBGOAL_THEN
   `(da:orbv_al^2^2) IN group_carrier(general_linear_group(adele_ring l)) /\
    (ya:orbv_al^2^2) IN group_carrier(general_linear_group(adele_ring l))`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["da"; "ya"] THEN CONJ_TAC THEN
    USE_THEN "ratc" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `ca:orbv_ak^2^2`;
    `da:orbv_al^2^2`; `ya:orbv_al^2^2`] ORB_TWISTED_CENTRALIZER_ADELE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[gl2_regular_semisimple] THEN
    USE_THEN "rel" (ACCEPT_TAC o REWRITE_RULE[]);
    REWRITE_TAC[GSYM sigma_centralizer; ETA_AX] THEN
    DISCH_THEN(LABEL_TAC "img")] THEN
  CONJ_TAC THENL [USE_THEN "img" ACCEPT_TAC; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`t1:orbv_al^2^2`; `t2:orbv_al^2^2`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_homomorphism
      (general_linear_group(adele_ring k):(orbv_ak^2^2)group,
       general_linear_group(adele_ring l):(orbv_al^2^2)group)
      (ring_matrix_map (adele_transport (k,l) (h:A->B)))`
  MP_TAC THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP THEN
    MATCH_MP_TAC RING_MONOMORPHISM_IMP_HOMOMORPHISM THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] ADELE_BASECHANGE) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(LABEL_TAC "jm" o CONJUNCT2 o CONJUNCT2 o CONJUNCT2)] THEN
  MP_TAC(ISPECL [`k:A ring`; `ca:orbv_ak^2^2`] ORBV_CENTRALIZER_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (LABEL_TAC "csub" o MATCH_MP SUBGROUP_OF_IMP_SUBSET)
   (LABEL_TAC "cab" o CONJUNCT2)) THEN
  SUBGOAL_THEN
   `(t1:orbv_al^2^2) IN group_carrier(general_linear_group(adele_ring l)) /\
    (t2:orbv_al^2^2) IN group_carrier(general_linear_group(adele_ring l))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `(t1:orbv_al^2^2) IN
      sigma_centralizer (general_linear_group(adele_ring l))
        (ring_matrix_map (adele_transport (l:B ring,l) sg)) da` THEN
    UNDISCH_TAC
     `(t2:orbv_al^2^2) IN
      sigma_centralizer (general_linear_group(adele_ring l))
        (ring_matrix_map (adele_transport (l:B ring,l) sg)) da` THEN
    REWRITE_TAC[sigma_centralizer; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?a1 a2:orbv_ak^2^2.
        a1 IN group_centralizer (general_linear_group(adele_ring k)) {ca} /\
        a2 IN group_centralizer (general_linear_group(adele_ring k)) {ca} /\
        group_mul (general_linear_group(adele_ring l))
          (group_inv (general_linear_group(adele_ring l)) ya)
          (group_mul (general_linear_group(adele_ring l)) t1 ya) =
        ring_matrix_map (adele_transport (k,l) (h:A->B)) a1 /\
        group_mul (general_linear_group(adele_ring l))
          (group_inv (general_linear_group(adele_ring l)) ya)
          (group_mul (general_linear_group(adele_ring l)) t2 ya) =
        ring_matrix_map (adele_transport (k,l) h) a2`
   (X_CHOOSE_THEN `a1:orbv_ak^2^2` (X_CHOOSE_THEN `a2:orbv_ak^2^2`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 (LABEL_TAC "e1" o ORBV_HIDE_EQ)
                        (LABEL_TAC "e2" o ORBV_HIDE_EQ)))))) THENL
   [USE_THEN "img" (MP_TAC o MATCH_MP (SET_RULE
     `!(f:P->Q) (gq:R->Q) s t.
        IMAGE f s = IMAGE gq t ==> !x. x IN s ==> ?a. a IN t /\ f x = gq a`))
    THEN DISCH_THEN(fun th ->
      MP_TAC(SPEC `t1:orbv_al^2^2` th) THEN
      MP_TAC(SPEC `t2:orbv_al^2^2` th)) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(a1:orbv_ak^2^2) IN group_carrier(general_linear_group(adele_ring k)) /\
    (a2:orbv_ak^2^2) IN group_carrier(general_linear_group(adele_ring k))`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "csub" MP_TAC THEN REWRITE_TAC[SUBSET] THEN
    DISCH_THEN(fun th -> CONJ_TAC THEN MATCH_MP_TAC th) THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  USE_THEN "cab" (MP_TAC o SPECL [`a1:orbv_ak^2^2`; `a2:orbv_ak^2^2`]) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o AP_TERM
   `ring_matrix_map (adele_transport (k,l) (h:A->B))
    :orbv_ak^2^2->orbv_al^2^2`) THEN
  USE_THEN "jm" (fun th -> ASM_SIMP_TAC[th]) THEN
  USE_THEN "e1" (SUBST1_TAC o SYM o REWRITE_RULE[]) THEN
  USE_THEN "e2" (SUBST1_TAC o SYM o REWRITE_RULE[]) THEN
  GROUP_TAC);;
(* ------------------------------------------------------------------------- *)
(* A central factor s leaves a twisted conjugate x^-1 ((s d) ax) up to the   *)
(* factor s.                                                                 *)
(* ------------------------------------------------------------------------- *)

let GROUP_CENTRAL_TWISTED_CONJUGATE = prove
 (`!(G:A group) s d x ax.
        s IN group_carrier G /\ d IN group_carrier G /\
        x IN group_carrier G /\ ax IN group_carrier G /\
        (!y. y IN group_carrier G ==> group_mul G s y = group_mul G y s)
        ==> group_mul G (group_inv G x) (group_mul G d ax) =
            group_mul G (group_inv G s)
              (group_mul G (group_inv G x)
                 (group_mul G (group_mul G s d) ax))`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `group_mul G (group_inv G s)
      (group_mul G (group_mul G s (group_inv G x)) (group_mul G d ax)):A` THEN
  CONJ_TAC THENL [GROUP_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `group_inv G x:A`) THEN
  ASM_SIMP_TAC[GROUP_INV] THEN DISCH_THEN SUBST1_TAC THEN GROUP_TAC);;

(* ------------------------------------------------------------------------- *)
(* Compactness modulo the adelic twisted centralizer T' of dA, uniformly for *)
(* z in a compact set cz of ideles: ORB_TWISTED_COMPACT at w = 1 for the     *)
(* compact set S(sg cz)^-1 cs.                                               *)
(* ------------------------------------------------------------------------- *)

let ORBV_UPPER_COMPACT_UNIFORM = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) (c:A^2^2) (d:B^2^2) cz cs.
     cbd_cyclic_extension (k,l) h sg /\ real_infinite_places l = {} /\
     cbd_arch_kind (k,l) h /\
     c IN gl2_elliptic_cell k /\ d IN group_carrier(general_linear_group l) /\
     is_norm_rep (k,l) h sg c d /\
     compact_in (idele_topology l) cz /\
     compact_in (general_linear_topology (adele_ring l) (adele_topology l)) cs
     ==> ?ds. compact_in
               (general_linear_topology (adele_ring l) (adele_topology l)) ds
                 /\
              !x z. x IN group_carrier(general_linear_group(adele_ring l)) /\
                    z IN cz /\
                    group_mul (general_linear_group(adele_ring l))
                      (group_inv (general_linear_group(adele_ring l)) x)
                      (group_mul (general_linear_group(adele_ring l))
                         (ring_matrix_mul (adele_ring l)
                            (ring_matrix_scalar (adele_ring l)
                               (adele_transport (l,l) sg z))
                            (ring_matrix_map (adele_map l) d:orbv_al^2^2))
                         (ring_matrix_map (adele_transport (l,l) sg) x)) IN cs
                    ==> ?t y. t IN sigma_centralizer
                                    (general_linear_group(adele_ring l))
                                    (ring_matrix_map (adele_transport (l,l)
                                      sg))
                                    (ring_matrix_map (adele_map l) d) /\
                              y IN ds /\
                              x = group_mul (general_linear_group(adele_ring
                                l))
                                            t y`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (n,th) -> LABEL_TAC n th)
     (zip ["cyc"; "nr"; "ak"; "cell"; "dg"; "nrep"; "czc"; "csc"]
          (CONJUNCTS th))) THEN
  USE_THEN "cyc" (STRIP_ASSUME_TAC o REWRITE_RULE[cbd_cyclic_extension]) THEN
  MP_TAC(ISPEC `l:B ring` ORBV_ADELE_GL2_FACTS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> ASSUME_TAC(CONJUNCT1 th)) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`]
    ORBV_UPPER_SIGMA_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> let cs = CONJUNCTS th in
     MAP_EVERY (fun (n,th) -> LABEL_TAC n th)
      (zip ["asgh"; "asgc"; "scal"] [el 1 cs; el 2 cs; el 5 cs])) THEN
  MP_TAC(ISPEC `l:B ring`
    (INST_TYPE [`:2`,`:N`] ORBV_CONTINUOUS_MAP_IDELE_RING_MATRIX_SCALAR)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "sc") THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`]
    ORBV_UPPER_SCALAR_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> let cs = CONJUNCTS th in
     MAP_EVERY (fun (n,th) -> LABEL_TAC n th)
      (zip ["scc"; "scu"] [ORBV_HIDE_EQ(el 1 cs); el 3 cs])) THEN
  ABBREV_TAC
   `G = general_linear_group(adele_ring (l:B ring)):(orbv_al^2^2)group` THEN
  ABBREV_TAC
   `top = general_linear_topology (adele_ring (l:B ring)) (adele_topology l)
          :(orbv_al^2^2)topology` THEN
  ABBREV_TAC
   `asg = ring_matrix_map (adele_transport (l:B ring,l) sg)
          :orbv_al^2^2->orbv_al^2^2` THEN
  ABBREV_TAC
   `es1 = IMAGE (\z:orbv_al. group_inv G
                  ((asg:orbv_al^2^2->orbv_al^2^2)
                     (ring_matrix_scalar (adele_ring (l:B ring)) z))) cz` THEN
  SUBGOAL_THEN `compact_in top (es1:orbv_al^2^2->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "es1" THEN MATCH_MP_TAC IMAGE_COMPACT_IN THEN
    EXISTS_TAC `idele_topology (l:B ring)` THEN
    CONJ_TAC THENL [USE_THEN "czc" ACCEPT_TAC; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_GROUP_INV THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`idele_topology (l:B ring)`; `top:(orbv_al^2^2)topology`;
      `top:(orbv_al^2^2)topology`;
      `ring_matrix_scalar (adele_ring (l:B ring)):orbv_al->orbv_al^2^2`;
      `asg:orbv_al^2^2->orbv_al^2^2`] CONTINUOUS_MAP_COMPOSE) THEN
    ASM_REWRITE_TAC[o_DEF];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`G:(orbv_al^2^2)group`; `top:(orbv_al^2^2)topology`;
    `es1:orbv_al^2^2->bool`; `cs:orbv_al^2^2->bool`]
    COMPACT_IN_GROUP_SETMUL) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `c:A^2^2`; `d:B^2^2`;
    `ring_1 (adele_ring (l:B ring))`;
    `group_setmul G (es1:orbv_al^2^2->bool) cs`] ORB_TWISTED_COMPACT) THEN
  ASM_REWRITE_TAC[RING_UNIT_1] THEN
  SUBGOAL_THEN
   `group_homomorphism (general_linear_group l,G:(orbv_al^2^2)group)
      (ring_matrix_map (adele_map (l:B ring)))`
  MP_TAC THENL
   [EXPAND_TAC "G" THEN
    MATCH_MP_TAC GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP THEN
    MATCH_MP_TAC RING_MONOMORPHISM_IMP_HOMOMORPHISM THEN
    MATCH_MP_TAC RING_MONOMORPHISM_ADELE_MAP THEN FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o SPEC `d:B^2^2` o CONJUNCT1) THEN
    ANTS_TAC THENL
     [USE_THEN "dg" ACCEPT_TAC; DISCH_THEN(LABEL_TAC "dA")]] THEN
  ABBREV_TAC
   `da:orbv_al^2^2 = ring_matrix_map (adele_map (l:B ring)) (d:B^2^2)` THEN
  SUBGOAL_THEN
   `ring_matrix_mul (adele_ring l)
      (ring_matrix_scalar (adele_ring l) (ring_1 (adele_ring (l:B ring))))
      (da:orbv_al^2^2) = da`
  SUBST1_TAC THENL
   [REWRITE_TAC[RING_MATRIX_SCALAR_1] THEN
    MP_TAC(ISPECL [`G:(orbv_al^2^2)group`; `da:orbv_al^2^2`]
      GROUP_MUL_LID) THEN
    ANTS_TAC THENL [USE_THEN "dA" ACCEPT_TAC; ALL_TAC] THEN
    EXPAND_TAC "G" THEN REWRITE_TAC[GENERAL_LINEAR_GROUP];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM sigma_centralizer; ETA_AX] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `ds:orbv_al^2^2->bool` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "dsp")) THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:orbv_al^2^2`; `z:orbv_al`] THEN STRIP_TAC THEN
  USE_THEN "dsp" MATCH_MP_TAC THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `ring_unit (adele_ring (l:B ring)) (z:orbv_al)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`idele_topology (l:B ring)`; `cz:orbv_al->bool`]
      COMPACT_IN_SUBSET_TOPSPACE) THEN
    ASM_SIMP_TAC[TOPSPACE_IDELE_TOPOLOGY; SUBSET; IN_ELIM_THM] THEN
    DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[group_setmul; IN_ELIM_THM] THEN
  MAP_EVERY EXISTS_TAC
   [`group_inv G ((asg:orbv_al^2^2->orbv_al^2^2)
       (ring_matrix_scalar (adele_ring (l:B ring)) z))`;
    `group_mul G (group_inv G x)
       (group_mul G
          (ring_matrix_mul (adele_ring l)
             (ring_matrix_scalar (adele_ring l)
                (adele_transport (l:B ring,l) sg z)) da)
          ((asg:orbv_al^2^2->orbv_al^2^2) x))`] THEN
  REPEAT CONJ_TAC THENL
   [EXPAND_TAC "es1" THEN REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC `z:orbv_al` THEN REWRITE_TAC[] THEN FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  USE_THEN "scal" (fun th -> REWRITE_TAC[th]) THEN
  SUBGOAL_THEN
   `(ring_matrix_mul (adele_ring (l:B ring))
     :orbv_al^2^2->orbv_al^2^2->orbv_al^2^2) = group_mul G`
  SUBST1_TAC THENL
   [EXPAND_TAC "G" THEN REWRITE_TAC[GENERAL_LINEAR_GROUP]; ALL_TAC] THEN
  MATCH_MP_TAC GROUP_CENTRAL_TWISTED_CONJUGATE THEN REPEAT CONJ_TAC THENL
   [EXPAND_TAC "G" THEN REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_SCALAR] THEN
    USE_THEN "scu" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    USE_THEN "dA" ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    USE_THEN "asgh" MP_TAC THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN FIRST_ASSUM ACCEPT_TAC;
    X_GEN_TAC `y:orbv_al^2^2` THEN DISCH_TAC THEN
    USE_THEN "scc" (MATCH_MP_TAC o REWRITE_RULE[]) THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The upper weight: a Haar measure nu2 of the adelic twisted centralizer T' *)
(* is right invariant (T' is abelian), and for a compact set cz of ideles    *)
(* one continuous weight with compact support has unit integrals over T'     *)
(* at all x whose twisted conjugate at sg(z), z in cz, lies in cs.           *)
(* ------------------------------------------------------------------------- *)

let ORBV_UPPER_WEIGHT = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) (c:A^2^2) (d:B^2^2) cz cs nu2.
     cbd_cyclic_extension (k,l) h sg /\ real_infinite_places l = {} /\
     cbd_arch_kind (k,l) h /\
     c IN gl2_elliptic_cell k /\ d IN group_carrier(general_linear_group l) /\
     is_norm_rep (k,l) h sg c d /\
     compact_in (idele_topology l) cz /\
     compact_in (general_linear_topology (adele_ring l) (adele_topology l)) cs
       /\
     haar_measure
      (subgroup_generated (general_linear_group(adele_ring l))
        (sigma_centralizer (general_linear_group(adele_ring l))
           (ring_matrix_map (adele_transport (l,l) sg))
           (ring_matrix_map (adele_map l) d:orbv_al^2^2)))
      (subtopology (general_linear_topology (adele_ring l) (adele_topology l))
        (sigma_centralizer (general_linear_group(adele_ring l))
           (ring_matrix_map (adele_transport (l,l) sg))
           (ring_matrix_map (adele_map l) d))) nu2
     ==> right_invariant_measure
          (subgroup_generated (general_linear_group(adele_ring l))
            (sigma_centralizer (general_linear_group(adele_ring l))
               (ring_matrix_map (adele_transport (l,l) sg))
               (ring_matrix_map (adele_map l) d:orbv_al^2^2))) nu2 /\
         ?wt. continuous_map
               (general_linear_topology (adele_ring l) (adele_topology l),
                euclideanreal) wt /\
              (?kw. compact_in (general_linear_topology (adele_ring l)
                                  (adele_topology l)) kw /\
                    !x. ~(x IN kw) ==> wt x = &0) /\
              (!x. &0 <= wt x) /\
              !x z. x IN group_carrier(general_linear_group(adele_ring l)) /\
                    z IN cz /\
                    group_mul (general_linear_group(adele_ring l))
                      (group_inv (general_linear_group(adele_ring l)) x)
                      (group_mul (general_linear_group(adele_ring l))
                         (ring_matrix_mul (adele_ring l)
                            (ring_matrix_scalar (adele_ring l)
                               (adele_transport (l,l) sg z))
                            (ring_matrix_map (adele_map l) d))
                         (ring_matrix_map (adele_transport (l,l) sg) x)) IN cs
                    ==> measure_real_integral nu2
                         (\t. wt(group_mul (general_linear_group(adele_ring l))
                                           t x)) = &1`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (n,th) -> LABEL_TAC n th)
     (zip ["cyc"; "nr"; "ak"; "cell"; "dg"; "nrep"; "czc"; "csc"; "hnu"]
          (CONJUNCTS th))) THEN
  USE_THEN "cyc" (STRIP_ASSUME_TAC o REWRITE_RULE[cbd_cyclic_extension]) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `c:A^2^2`;
                 `d:B^2^2`] ORBV_UPPER_NORM_REP_ADELIC) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:B^2^2` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "arel" o ORBV_HIDE_EQ)))) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `c:A^2^2`;
                 `d:B^2^2`; `y:B^2^2`] ORBV_UPPER_TORUS_ABELIAN) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN
    (FIRST_ASSUM ACCEPT_TAC ORELSE
     USE_THEN "arel" (ACCEPT_TAC o REWRITE_RULE[]));
    DISCH_THEN(LABEL_TAC "ab" o CONJUNCT2)] THEN
  MP_TAC(ISPEC `l:B ring` ORBV_ADELE_GL2_FACTS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> let cs = CONJUNCTS th in
     MAP_EVERY ASSUME_TAC [el 0 cs; el 1 cs; el 2 cs]) THEN
  SUBGOAL_THEN
   `(ring_matrix_map (adele_map l) (d:B^2^2):orbv_al^2^2) IN
    group_carrier(general_linear_group(adele_ring l))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `group_homomorphism
        (general_linear_group l,
         general_linear_group(adele_ring l):(orbv_al^2^2)group)
        (ring_matrix_map (adele_map (l:B ring)))`
    MP_TAC THENL
     [MATCH_MP_TAC GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP THEN
      MATCH_MP_TAC RING_MONOMORPHISM_IMP_HOMOMORPHISM THEN
      MATCH_MP_TAC RING_MONOMORPHISM_ADELE_MAP THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN USE_THEN "dg" ACCEPT_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`;
    `ring_matrix_map (adele_map l) (d:B^2^2):orbv_al^2^2`]
    ORBV_UPPER_TORUS_FACTS) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th -> let cs = CONJUNCTS th in
     MAP_EVERY ASSUME_TAC [el 0 cs; el 1 cs]) THEN
  ABBREV_TAC
   `G = general_linear_group(adele_ring (l:B ring)):(orbv_al^2^2)group` THEN
  ABBREV_TAC
   `top = general_linear_topology (adele_ring (l:B ring)) (adele_topology l)
          :(orbv_al^2^2)topology` THEN
  ABBREV_TAC
   `ts = sigma_centralizer G
           (ring_matrix_map (adele_transport (l:B ring,l) sg))
           (ring_matrix_map (adele_map l) (d:B^2^2):orbv_al^2^2)` THEN
  SUBGOAL_THEN
   `right_invariant_measure
      (subgroup_generated G (ts:orbv_al^2^2->bool)) nu2`
  ASSUME_TAC THENL
   [MATCH_MP_TAC ABELIAN_LEFT_INVARIANT_IMP_RIGHT_INVARIANT THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[abelian_group; CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                   CONJUNCT2 SUBGROUP_GENERATED] THEN
      USE_THEN "ab" ACCEPT_TAC;
      USE_THEN "hnu" MP_TAC THEN SIMP_TAC[haar_measure]];
    ALL_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `c:A^2^2`; `d:B^2^2`;
    `cz:orbv_al->bool`; `cs:orbv_al^2^2->bool`]
    ORBV_UPPER_COMPACT_UNIFORM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `ds:orbv_al^2^2->bool`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "dsp"))) THEN
  MP_TAC(ISPECL
   [`G:(orbv_al^2^2)group`; `top:(orbv_al^2^2)topology`;
    `ts:orbv_al^2^2->bool`; `nu2:(orbv_al^2^2)measure_space`;
    `ds:orbv_al^2^2->bool`]
    EXISTS_CONTINUOUS_COMPACT_SUPPORT_INTEGRAL_COMP_MUL_EQ_ONE) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `wt:orbv_al^2^2->real` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "one")))) THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:orbv_al^2^2`; `z:orbv_al`] THEN DISCH_TAC THEN
  USE_THEN "dsp" (MP_TAC o SPECL [`x:orbv_al^2^2`; `z:orbv_al`]) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:orbv_al^2^2` (X_CHOOSE_THEN `y1:orbv_al^2^2`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)))) THEN
  USE_THEN "one" MATCH_MP_TAC THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;
(* ------------------------------------------------------------------------- *)
(* Units b, c of l with sg(c) sg(b) = b: c has norm 1 over k (HILBERT_90_    *)
(* CYCLIC_NORM_EQ, the direction from the element to the norm).              *)
(* ------------------------------------------------------------------------- *)

let ORBV_NORM_ONE_OF_RELATION = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) b c.
     cbd_cyclic_extension (k,l) h sg /\ ring_unit l b /\ ring_unit l c /\
     ring_mul l (sg c) (sg b) = b
     ==> algebra_norm (k,l) h c = ring_1 k`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cbd_cyclic_extension] THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "rel" o ORBV_HIDE_EQ)))) THEN
  SUBGOAL_THEN `field (k:A ring) /\ field (l:B ring)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] NUMBER_FIELD_TOWER_LAW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `(sg:B->B) permutes ring_carrier l /\ ring_homomorphism (l,l) sg`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(sg:B->B) IN group_carrier(galois_group (k:A ring,l) h)` THEN
    REWRITE_TAC[IN_GALOIS_GROUP; ring_automorphism] THEN
    SIMP_TAC[RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(b:B) IN ring_carrier l /\ c IN ring_carrier l /\
    ring_unit l (ring_mul l c b)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_UNIT_IN_CARRIER; RING_UNIT_MUL]; ALL_TAC] THEN
  ABBREV_TAC `b0:B = ring_mul l c b` THEN
  SUBGOAL_THEN `(sg:B->B) b0 = b` ASSUME_TAC THENL
   [EXPAND_TAC "b0" THEN
    UNDISCH_TAC `ring_homomorphism (l:B ring,l) sg` THEN
    REWRITE_TAC[RING_HOMOMORPHISM] THEN
    DISCH_THEN(MP_TAC o SPECL [`c:B`; `b:B`] o
      CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
    ANTS_TAC THENL
     [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "rel" (ACCEPT_TAC o REWRITE_RULE[]);
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `b0:B`] FIELD_UNIT) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `sg:B->B`; `c:B`;
                 `ring_1 (l:B ring)`] HILBERT_90_CYCLIC_NORM_EQ) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_1; FIELD_NONTRIVIAL] THEN
    MP_TAC(ISPECL [`l:B ring`; `c:B`] FIELD_UNIT) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> (p <=> q) ==> r`) THEN CONJ_TAC THENL
   [EXISTS_TAC `b0:B` THEN ASM_SIMP_TAC[RING_MUL_RID];
    ASM_SIMP_TAC[ALGEBRA_NORM_1] THEN DISCH_THEN(ACCEPT_TAC o SYM)]);;

(* ------------------------------------------------------------------------- *)
(* The converse of ORBV_UPPER_RATIONAL_RELATION: the rational relation for   *)
(* x = b t gives sg(c) sg(b) = b.                                            *)
(* ------------------------------------------------------------------------- *)

let ORBV_UPPER_RATIONAL_RELATION_CONVERSE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) (d:B^2^2) b c t.
     number_field l /\ sg IN group_carrier(galois_group (k,l) h) /\
     d IN group_carrier(general_linear_group l) /\
     ring_unit l b /\ ring_unit l c /\
     t IN sigma_centralizer (general_linear_group l) (ring_matrix_map sg) d /\
     group_mul (general_linear_group l)
       (ring_matrix_mul l (ring_matrix_scalar l b) t) d =
     group_mul (general_linear_group l)
       (group_mul (general_linear_group l)
          (ring_matrix_scalar l (sg c)) d)
       (ring_matrix_map sg
          (ring_matrix_mul l (ring_matrix_scalar l b) t))
     ==> ring_mul l (sg c) (sg b) = b`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> let cs = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (butlast cs) THEN
    LABEL_TAC "eq" (ORBV_HIDE_EQ(last cs))) THEN
  SUBGOAL_THEN `ring_homomorphism (l,l) (sg:B->B)` ASSUME_TAC THENL
   [UNDISCH_TAC
     `(sg:B->B) IN group_carrier(galois_group (k:A ring,l) h)` THEN
    REWRITE_TAC[IN_GALOIS_GROUP; ring_automorphism] THEN
    SIMP_TAC[RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_unit l ((sg:B->B) b) /\ ring_unit l (sg c)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `l:B ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_matrix l (d:B^2^2)` ASSUME_TAC THENL
   [UNDISCH_TAC `(d:B^2^2) IN group_carrier(general_linear_group l)` THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `d:B^2^2`]
    ORBV_UPPER_RATIONAL_GROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN STRIP_TAC THEN
  UNDISCH_TAC
   `(t:B^2^2) IN
    sigma_centralizer (general_linear_group l) (ring_matrix_map (sg:B->B)) d`
  THEN REWRITE_TAC[sigma_centralizer; IN_ELIM_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(ring_matrix_mul (l:B ring):B^2^2->B^2^2->B^2^2) =
    group_mul (general_linear_group l)`
  ASSUME_TAC THENL [REWRITE_TAC[GENERAL_LINEAR_GROUP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(ring_matrix_scalar l (b:B):B^2^2) IN
    group_carrier(general_linear_group l) /\
    (ring_matrix_scalar l ((sg:B->B) b):B^2^2) IN
    group_carrier(general_linear_group l) /\
    (ring_matrix_scalar l ((sg:B->B) c):B^2^2) IN
    group_carrier(general_linear_group l)`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_SCALAR]; ALL_TAC] THEN
  ABBREV_TAC `gl0 = general_linear_group (l:B ring):(B^2^2)group` THEN
  SUBGOAL_THEN `ring_matrix_map (sg:B->B) (t:B^2^2) IN group_carrier gl0`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_matrix_map (sg:B->B)
      (group_mul gl0 (ring_matrix_scalar l b) (t:B^2^2)) =
    group_mul gl0 (ring_matrix_scalar l (sg b)) (ring_matrix_map sg t)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC RING_MATRIX_MAP_SCALAR THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`gl0:(B^2^2)group`; `ring_matrix_scalar l ((sg:B->B) c):B^2^2`;
    `group_mul gl0 (ring_matrix_scalar l ((sg:B->B) c))
                   (ring_matrix_scalar l (sg b)):B^2^2`;
    `ring_matrix_scalar l ((sg:B->B) b):B^2^2`; `t:B^2^2`; `d:B^2^2`;
    `ring_matrix_map (sg:B->B) (t:B^2^2)`]
    GROUP_CENTRAL_TWIST_RELATION) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[GROUP_MUL] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`l:B ring`; `(sg:B->B) b`; `d:B^2^2`]
        RING_MATRIX_SCALAR_CENTRAL) THEN
      ASM_SIMP_TAC[RING_UNIT_IN_CARRIER];
      UNDISCH_TAC
       `group_mul gl0 (group_mul gl0 (t:B^2^2) d)
          (group_inv gl0 (ring_matrix_map (sg:B->B) t)) = d` THEN
      GROUP_TAC];
    DISCH_THEN(ASSUME_TAC o SYM)] THEN
  USE_THEN "eq" (MP_TAC o REWRITE_RULE[]) THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `group_mul gl0 (ring_matrix_scalar l ((sg:B->B) c))
                  (ring_matrix_scalar l (sg b)):B^2^2 =
    ring_matrix_scalar l (ring_mul l (sg c) (sg b))`
  SUBST1_TAC THENL
   [MP_TAC(PART_MATCH (lhand o rand) RING_MATRIX_SCALAR_MUL
     `ring_matrix_mul l (ring_matrix_scalar l ((sg:B->B) c):B^2^2)
                        (ring_matrix_scalar l (sg b))`) THEN
    ASM_SIMP_TAC[RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(ring_matrix_scalar l (ring_mul l ((sg:B->B) c) (sg b)):B^2^2) IN
    group_carrier gl0`
  ASSUME_TAC THENL
   [EXPAND_TAC "gl0" THEN REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_SCALAR] THEN
    MATCH_MP_TAC RING_UNIT_MUL THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_MUL_RCANCEL; GROUP_MUL] THEN
  DISCH_THEN(MP_TAC o AP_TERM `\mm:B^2^2. mm$1$1`) THEN
  SIMP_TAC[RING_MATRIX_SCALAR_COMPONENT; DIMINDEX_2; ARITH] THEN
  DISCH_THEN(ACCEPT_TAC o SYM));;

(* ------------------------------------------------------------------------- *)
(* The first components of gp are exactly the principal ideles of the units  *)
(* of l of norm 1 over k (a group that does not depend on d).                *)
(* ------------------------------------------------------------------------- *)

let ORBV_UPPER_GP_FST = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) (d:B^2^2) tl gb gp.
     cbd_cyclic_extension (k,l) h sg /\
     d IN group_carrier(general_linear_group l) /\
     tl = sigma_centralizer (general_linear_group l) (ring_matrix_map sg) d /\
     gb = IMAGE (ring_matrix_map (adele_map l):B^2^2->orbv_al^2^2)
            {x | ?b t. ring_unit l b /\ t IN tl /\
                       x = ring_matrix_mul l (ring_matrix_scalar l b) t} /\
     gp = {(w,gq) | w IN principal_ideles l /\ gq IN gb /\
                   group_mul (general_linear_group(adele_ring l)) gq
                     (ring_matrix_map (adele_map l) d) =
                   group_mul (general_linear_group(adele_ring l))
                     (group_mul (general_linear_group(adele_ring l))
                        (ring_matrix_scalar (adele_ring l)
                           (adele_transport (l,l) sg w))
                        (ring_matrix_map (adele_map l) d))
                     (ring_matrix_map (adele_transport (l,l) sg) gq)}
     ==> IMAGE FST gp =
         IMAGE (adele_map l)
               {c | ring_unit l c /\ algebra_norm (k,l) h c = ring_1 k}`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    MAP_EVERY (fun (n,th) -> LABEL_TAC n th)
     (zip ["cyc"; "dg"; "tldef"; "gbdef"; "gpdef"]
          [el 0 cs; el 1 cs; ORBV_HIDE_EQ(el 2 cs); ORBV_HIDE_EQ(el 3 cs);
           ORBV_HIDE_EQ(el 4 cs)])) THEN
  USE_THEN "cyc" (STRIP_ASSUME_TAC o REWRITE_RULE[cbd_cyclic_extension]) THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `c:B` THEN STRIP_TAC THEN
    MATCH_MP_TAC ORBV_UPPER_GP_NORM_ONE THEN
    MAP_EVERY EXISTS_TAC
     [`k:A ring`; `h:A->B`; `sg:B->B`; `d:B^2^2`; `tl:B^2^2->bool`;
      `gb:orbv_al^2^2->bool`] THEN
    REPEAT CONJ_TAC THENL
     [USE_THEN "cyc" ACCEPT_TAC;
      USE_THEN "dg" ACCEPT_TAC;
      USE_THEN "tldef" (ACCEPT_TAC o REWRITE_RULE[]);
      USE_THEN "gbdef" (ACCEPT_TAC o REWRITE_RULE[]);
      USE_THEN "gpdef" (ACCEPT_TAC o REWRITE_RULE[]);
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC]] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
  GEN_REWRITE_TAC I [FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`w:orbv_al`; `gq:orbv_al^2^2`] THEN
  USE_THEN "gpdef" (SUBST1_TAC o REWRITE_RULE[]) THEN
  REWRITE_TAC[IN_ELIM_PAIR_THM; principal_ideles; IN_IMAGE; IN_ELIM_THM] THEN
  USE_THEN "gbdef" (SUBST1_TAC o REWRITE_RULE[]) THEN
  REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `c:B` (CONJUNCTS_THEN2 (LABEL_TAC "wc") ASSUME_TAC))
   (CONJUNCTS_THEN2
     (X_CHOOSE_THEN `x:B^2^2` (CONJUNCTS_THEN2 (LABEL_TAC "gx")
       (X_CHOOSE_THEN `b:B` (X_CHOOSE_THEN `t:B^2^2`
         (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
           (LABEL_TAC "xbt" o ORBV_HIDE_EQ)))))))
     (LABEL_TAC "rel" o ORBV_HIDE_EQ))) THEN
  REMOVE_THEN "wc" SUBST_ALL_TAC THEN REMOVE_THEN "gx" SUBST_ALL_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `d:B^2^2`]
    ORBV_UPPER_RATIONAL_GROUP) THEN
  ASM_REWRITE_TAC[] THEN
  USE_THEN "tldef" (fun th -> REWRITE_TAC[GSYM(REWRITE_RULE[] th)]) THEN
  DISCH_THEN(LABEL_TAC "bts" o el 2 o CONJUNCTS) THEN
  EXISTS_TAC `c:B` THEN REWRITE_TAC[] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MATCH_MP_TAC ORBV_NORM_ONE_OF_RELATION THEN
  MAP_EVERY EXISTS_TAC [`sg:B->B`; `b:B`] THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "cyc" ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MATCH_MP_TAC ORBV_UPPER_RATIONAL_RELATION_CONVERSE THEN
  MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`; `d:B^2^2`; `t:B^2^2`] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    USE_THEN "dg" ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    USE_THEN "tldef" (fun th -> REWRITE_TAC[GSYM(REWRITE_RULE[] th)]) THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  USE_THEN "xbt" (fun th -> REWRITE_TAC[GSYM(REWRITE_RULE[] th)]) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `d:B^2^2`;
                 `c:B`; `x:B^2^2`] ORBV_UPPER_RATIONAL_TRANSFER) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "dg" ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "bts" (MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
      MAP_EVERY EXISTS_TAC [`b:B`; `t:B^2^2`] THEN
      REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
        USE_THEN "xbt" (ACCEPT_TAC o REWRITE_RULE[])]];
    DISCH_THEN(fun th -> GEN_REWRITE_TAC I [GSYM th]) THEN
    USE_THEN "rel" (ACCEPT_TAC o REWRITE_RULE[])]);;
(* ------------------------------------------------------------------------- *)
(* A rule: in a theorem !.. v1 .. vn. (.. /\ v1 = t1 /\ .. /\ vn = tn) ==> c *)
(* the variables that are defined by an equation of the hypothesis are       *)
(* replaced by their definitions.                                            *)
(* ------------------------------------------------------------------------- *)

let ORBV_ELIM_DEFS th =
  let avs,_ = strip_forall(concl th) in
  let rec go th =
    let ant,_ = dest_imp(concl th) in
    match filter (fun c -> is_eq c && is_var(lhs c) && mem (lhs c) avs &&
                           not(vfree_in (lhs c) (rhs c))) (conjuncts ant) with
      [] -> th
    | eq::_ -> go (INST [rhs eq,lhs eq] th) in
  let th1 = REWRITE_RULE[] (go (SPEC_ALL th)) in
  GENL (filter (fun v -> vfree_in v (concl th1)) avs) th1;;

let ORBV_UPPER_GP_FACTS_D = ORBV_ELIM_DEFS ORBV_UPPER_GP_FACTS;;
let ORBV_UPPER_GP_FST_D = ORBV_ELIM_DEFS ORBV_UPPER_GP_FST;;

(* ------------------------------------------------------------------------- *)
(* The principal ideles of the units of l of norm 1 over k form a subgroup   *)
(* of the ideles (they are the first components of gp for d = 1).            *)
(* ------------------------------------------------------------------------- *)

let ORBV_NORM_ONE_PRINCIPAL_SUBGROUP = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B).
     cbd_cyclic_extension (k,l) h sg
     ==> IMAGE (adele_map l)
               {c | ring_unit l c /\ algebra_norm (k,l) h c = ring_1 k}
         subgroup_of unit_group (adele_ring l)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[cbd_cyclic_extension]) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`;
    `group_id (general_linear_group (l:B ring)):B^2^2`]
    ORBV_UPPER_GP_FST_D) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[GROUP_ID]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
  EXISTS_TAC
   `prod_group (unit_group(adele_ring (l:B ring)))
               (general_linear_group(adele_ring l):(orbv_al^2^2)group)` THEN
  REWRITE_TAC[GROUP_HOMOMORPHISM_FST] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`;
    `group_id (general_linear_group (l:B ring)):B^2^2`]
    ORBV_UPPER_GP_FACTS_D) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[GROUP_ID];
    DISCH_THEN(ACCEPT_TAC o el 4 o CONJUNCTS)]);;

(* ------------------------------------------------------------------------- *)
(* One domain om in the ideles of l for all classes: Borel, exact for the    *)
(* principal ideles of the units of norm 1, and for every d and every        *)
(* compact cs the z in om for which a twisted conjugate x^-1 ((sg(z) dA)     *)
(* sg(x)) lies in cs lie in a compact set (8a, the support in the norm, the  *)
(* two covers).                                                              *)
(* ------------------------------------------------------------------------- *)

let ORBV_UPPER_DOMAIN_P1 = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B).
     cbd_cyclic_extension (k,l) h sg
     ==> ?om. borel_in (idele_topology l) om /\
              (!z. ring_unit (adele_ring l) z
                   ==> ?c. ring_unit l c /\
                           algebra_norm (k,l) h c = ring_1 k /\
                           ring_mul (adele_ring l) (adele_map l c) z IN om) /\
              (!c z. ring_unit l c /\ algebra_norm (k,l) h c = ring_1 k /\
                     z IN om /\
                     ring_mul (adele_ring l) (adele_map l c) z IN om
                     ==> adele_map l c = ring_1 (adele_ring l)) /\
              (!x. x IN group_carrier(unit_group(adele_ring l))
                   ==> ?!y. y IN IMAGE (adele_map l)
                                   {c | ring_unit l c /\
                                        algebra_norm (k,l) h c = ring_1 k} /\
                            group_mul (unit_group(adele_ring l)) y x IN om) /\
              (!(d:B^2^2) cs.
                    d IN group_carrier(general_linear_group l) /\
                    compact_in (general_linear_topology (adele_ring l)
                                  (adele_topology l)) cs
                    ==> ?cz. compact_in (idele_topology l) cz /\
                             !x z.
                               x IN group_carrier
                                     (general_linear_group(adele_ring l)) /\
                               z IN om /\
                               group_mul (general_linear_group(adele_ring l))
                                (group_inv (general_linear_group(adele_ring l))
                                           x)
                                (group_mul (general_linear_group(adele_ring l))
                                  (ring_matrix_mul (adele_ring l)
                                    (ring_matrix_scalar (adele_ring l)
                                       (adele_transport (l,l) sg z))
                                    (ring_matrix_map (adele_map l) d
                                     :orbv_al^2^2))
                                  (ring_matrix_map (adele_transport (l,l) sg)
                                                   x)) IN cs
                               ==> z IN cz)`,
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "cyc") THEN
  USE_THEN "cyc" (STRIP_ASSUME_TAC o REWRITE_RULE[cbd_cyclic_extension]) THEN
  USE_THEN "cyc" (ASSUME_TAC o MATCH_MP ORBV_NORM_ONE_PRINCIPAL_SUBGROUP) THEN
  ABBREV_TAC
   `p1 = IMAGE (adele_map (l:B ring))
               {c | ring_unit l c /\
                    algebra_norm (k,l) (h:A->B) c = ring_1 k}` THEN
  SUBGOAL_THEN
   `(!c:B. ring_unit l c /\ algebra_norm (k,l) (h:A->B) c = ring_1 k
           ==> adele_map l c IN p1) /\
    (!w:orbv_al. w IN p1
                 ==> ?c. ring_unit l c /\
                         algebra_norm (k,l) (h:A->B) c = ring_1 k /\
                         w = adele_map l c) /\
    (p1:orbv_al->bool) SUBSET principal_ideles l`
   (CONJUNCTS_THEN2 (LABEL_TAC "p1i") (CONJUNCTS_THEN2 (LABEL_TAC "p1e")
      ASSUME_TAC)) THENL
   [EXPAND_TAC "p1" THEN
    REWRITE_TAC[principal_ideles; SUBSET; IN_IMAGE; IN_ELIM_THM] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_1 (adele_ring (l:B ring)) IN p1` (LABEL_TAC "g1") THENL
   [MP_TAC(ISPECL [`unit_group(adele_ring (l:B ring))`; `p1:orbv_al->bool`]
      IN_SUBGROUP_ID) THEN
    ASM_REWRITE_TAC[UNIT_GROUP];
    ALL_TAC] THEN
  MP_TAC(ISPEC `l:B ring` PRINCIPAL_IDELES_OPEN_INTER_SING) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `v0:orbv_al->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`unit_group(adele_ring (l:B ring))`; `idele_topology (l:B ring)`;
    `p1:orbv_al->bool`]
    EXACT_FUNDAMENTAL_DOMAIN_DISCRETE_SUBGROUP_COMPACT) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[TOPOLOGICAL_GROUP_IDELES; SECOND_COUNTABLE_IDELE_TOPOLOGY;
                 LOCALLY_COMPACT_SPACE_IDELE_TOPOLOGY] THEN
    EXISTS_TAC `v0:orbv_al->bool` THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[UNIT_GROUP] THEN USE_THEN "g1" MP_TAC THEN
    UNDISCH_TAC
     `v0 INTER principal_ideles (l:B ring) = {ring_1 (adele_ring l)}` THEN
    UNDISCH_TAC `(p1:orbv_al->bool) SUBSET principal_ideles (l:B ring)` THEN
    SET_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `om:orbv_al->bool` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "ex") (LABEL_TAC "cpt")))) THEN
  EXISTS_TAC `om:orbv_al->bool` THEN
  SUBGOAL_THEN `!z:orbv_al. z IN om ==> ring_unit (adele_ring (l:B ring)) z`
   (LABEL_TAC "omu") THENL
   [MP_TAC(ISPECL [`idele_topology (l:B ring)`; `om:orbv_al->bool`]
      BOREL_IN_SUBSET_TOPSPACE) THEN
    ASM_SIMP_TAC[TOPSPACE_IDELE_TOPOLOGY; SUBSET; IN_ELIM_THM];
    ALL_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `z:orbv_al` THEN DISCH_TAC THEN
    USE_THEN "ex" (MP_TAC o SPEC `z:orbv_al`) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[EXISTS_UNIQUE_THM; UNIT_GROUP] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    DISCH_THEN(X_CHOOSE_THEN `y:orbv_al`
      (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
    USE_THEN "p1e" (MP_TAC o SPEC `y:orbv_al`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `c:B` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      SUBST_ALL_TAC)) THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`c:B`; `z:orbv_al`] THEN STRIP_TAC THEN
    USE_THEN "ex" (MP_TAC o SPEC `z:orbv_al`) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN USE_THEN "omu" MATCH_MP_TAC
       THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[EXISTS_UNIQUE_THM; UNIT_GROUP] THEN
    DISCH_THEN(MP_TAC o SPECL
     [`adele_map (l:B ring) c`; `ring_1 (adele_ring (l:B ring))`] o
     CONJUNCT2) THEN
    ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
    SUBGOAL_THEN
     `ring_mul (adele_ring l) (ring_1 (adele_ring l)) (z:orbv_al) = z`
    SUBST1_TAC THENL
     [MATCH_MP_TAC RING_MUL_LID THEN MATCH_MP_TAC RING_UNIT_IN_CARRIER THEN
      USE_THEN "omu" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [USE_THEN "p1i" MATCH_MP_TAC THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "g1" ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  CONJ_TAC THENL [USE_THEN "ex" ACCEPT_TAC; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`d:B^2^2`; `cs:orbv_al^2^2->bool`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_matrix_map (adele_map (l:B ring)) (d:B^2^2) IN
    group_carrier(general_linear_group(adele_ring l):(orbv_al^2^2)group)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `group_homomorphism
        (general_linear_group l,
         general_linear_group(adele_ring l):(orbv_al^2^2)group)
        (ring_matrix_map (adele_map (l:B ring)))`
    MP_TAC THENL
     [MATCH_MP_TAC GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP THEN
      MATCH_MP_TAC RING_MONOMORPHISM_IMP_HOMOMORPHISM THEN
      MATCH_MP_TAC RING_MONOMORPHISM_ADELE_MAP THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`;
    `ring_matrix_map (adele_map (l:B ring)) (d:B^2^2):orbv_al^2^2`;
    `cs:orbv_al^2^2->bool`] ORBV_UPPER_SUPPORT_NORM) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `k1:orbv_ak->bool`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "sup"))) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `k1:orbv_ak->bool`]
    ORBV_IDELIC_NORM_PREIMAGE_COVER) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `k2:orbv_al->bool`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "pre"))) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    ORBV_IDELIC_NORM_KERNEL_COVER) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c0:orbv_al->bool`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ker"))) THEN
  SUBGOAL_THEN
   `(!y:orbv_al. y IN c0 ==> ring_unit (adele_ring (l:B ring)) y) /\
    (!y:orbv_al. y IN k2 ==> ring_unit (adele_ring (l:B ring)) y)`
   (CONJUNCTS_THEN2 (LABEL_TAC "c0u") (LABEL_TAC "k2u")) THENL
   [MP_TAC(ISPECL [`idele_topology (l:B ring)`; `c0:orbv_al->bool`]
      COMPACT_IN_SUBSET_TOPSPACE) THEN
    MP_TAC(ISPECL [`idele_topology (l:B ring)`; `k2:orbv_al->bool`]
      COMPACT_IN_SUBSET_TOPSPACE) THEN
    ASM_SIMP_TAC[TOPSPACE_IDELE_TOPOLOGY; SUBSET; IN_ELIM_THM];
    ALL_TAC] THEN
  USE_THEN "cpt" (MP_TAC o SPEC
   `group_setmul (unit_group(adele_ring (l:B ring)))
                 (c0:orbv_al->bool) (k2:orbv_al->bool)`) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC COMPACT_IN_GROUP_SETMUL THEN
    ASM_SIMP_TAC[TOPOLOGICAL_GROUP_IDELES];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `cz:orbv_al->bool` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "czp")) THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:orbv_al^2^2`; `z:orbv_al`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_unit (adele_ring (l:B ring)) (z:orbv_al)` ASSUME_TAC THENL
   [USE_THEN "omu" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_unit (adele_ring l) (adele_transport (l:B ring,l) sg z)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`]
      ORBV_UPPER_SCALAR_FACTS) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  USE_THEN "sup" (MP_TAC o SPECL
   [`x:orbv_al^2^2`; `adele_transport (l:B ring,l) sg z`]) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `z:orbv_al`]
    IDELIC_NORM_GALOIS_CONJUGATE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
  DISCH_TAC THEN
  USE_THEN "pre" (MP_TAC o SPEC `z:orbv_al`) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:orbv_al` (X_CHOOSE_THEN `v:orbv_al`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "zuv" o ORBV_HIDE_EQ)))))) THEN
  USE_THEN "ker" (MP_TAC o SPEC `u:orbv_al`) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:B` (X_CHOOSE_THEN `v1:orbv_al`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "uc" o ORBV_HIDE_EQ)))))) THEN
  USE_THEN "p1i" (MP_TAC o SPEC `c:B`) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  USE_THEN "czp" (MP_TAC o SPECL
   [`adele_map (l:B ring) c`; `ring_mul (adele_ring l) (v1:orbv_al) v`]) THEN
  REWRITE_TAC[UNIT_GROUP] THEN
  SUBGOAL_THEN
   `ring_mul (adele_ring l) (adele_map l (c:B))
             (ring_mul (adele_ring l) v1 v) = (z:orbv_al)`
  SUBST1_TAC THENL
   [USE_THEN "zuv" (SUBST1_TAC o REWRITE_RULE[]) THEN
    USE_THEN "uc" (SUBST1_TAC o REWRITE_RULE[]) THEN
    MATCH_MP_TAC RING_MUL_ASSOC THEN REPEAT CONJ_TAC THEN
    MATCH_MP_TAC RING_UNIT_IN_CARRIER THENL
     [MATCH_MP_TAC RING_UNIT_ADELE_MAP THEN
      CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "c0u" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "k2u" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[group_setmul; IN_ELIM_THM; UNIT_GROUP] THEN
    MAP_EVERY EXISTS_TAC [`v1:orbv_al`; `v:orbv_al`] THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC; REFL_TAC];
    FIRST_ASSUM ACCEPT_TAC]);;
(* ------------------------------------------------------------------------- *)
(* Under the hypotheses of HAAR_QUOTIENT_INTEGRAL_FUNDAMENTAL_DOMAIN_BAND,   *)
(* when the band has finite measure the function is absolutely integrable    *)
(* over the cut domain. (The proof is the first part of the proof of that    *)
(* theorem, up to the integrability of the norm of the cut-off function.)    *)
(* ------------------------------------------------------------------------- *)

let HAAR_QUOTIENT_INTEGRABLE_FUNDAMENTAL_DOMAIN_BAND = prove
 (`!(G:A group) top m hs mh gam (sl:A->bool) s t (f:A->complex) (wt:A->real)
    fin b.
        haar_measure G top m /\ second_countable top /\
        hs subgroup_of G /\ closed_in top hs /\
        haar_measure (subgroup_generated G hs) (subtopology top hs) mh /\
        right_invariant_measure (subgroup_generated G hs) mh /\
        gam subgroup_of G /\ gam SUBSET hs /\ COUNTABLE gam /\
        (?v. open_in top v /\ v INTER gam = {group_id G}) /\
        sl IN measure_sets m /\
        (!z x. z IN gam /\ x IN sl ==> group_mul G z x IN sl) /\
        s SUBSET sl /\
        fundamental_domain gam (group_mul G) (restrict_measure m sl) s /\
        fundamental_domain gam (group_mul G) mh t /\
        measure_measurable m f /\
        (!y x. y IN hs /\ x IN group_carrier G
               ==> f(group_mul G y x) = f x) /\
        (!x. x IN group_carrier G
             ==> (t INTER {y | y IN hs /\ group_mul G y x IN sl} IN
                  measure_finite mh <=> fin) /\
                 measure_value mh
                   (t INTER {y | y IN hs /\ group_mul G y x IN sl}) = b) /\
        measure_measurable m (lift o wt) /\
        (!x. x IN group_carrier G ==> &0 <= wt x) /\
        (!x. x IN group_carrier G /\ ~(f x = Cx(&0))
             ==> measure_real_integrable mh (\y. wt(group_mul G y x)) /\
                 measure_real_integral mh (\y. wt(group_mul G y x)) = &1) /\
        measure_real_integrable m (\x. norm(f x) * wt x)
        ==> fin
            ==> measure_real_integrable (restrict_measure m s)
                  (\x. norm(f x))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (l,th) -> LABEL_TAC l th)
     (zip ["haar"; "sc"; "hsub"; "hcl"; "hmh"; "rinv"; "gsub"; "ginh";
           "gcount"; "disc"; "slm"; "slinv"; "ssub"; "fds"; "fdt"; "fmeas";
           "finv"; "band"; "wmeas"; "wpos"; "wone"; "fwint"]
          (CONJUNCTS th))) THEN
  ABBREV_TAC `qm = haar_quotient_measure (G:A group) top m hs mh` THEN
  ABBREV_TAC
   `fs = \x:A. (f:A->complex) x * Cx(if x IN sl then &1 else &0)` THEN
  SUBGOAL_THEN
   `measure_carrier (m:A measure_space) = group_carrier (G:A group)`
  (LABEL_TAC "cm") THENL
   [USE_THEN "haar" MP_TAC THEN
    REWRITE_TAC[haar_measure; left_invariant_measure] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `measure_carrier (mh:A measure_space) = hs`
  (LABEL_TAC "cmh") THENL
   [USE_THEN "hmh" MP_TAC THEN
    REWRITE_TAC[haar_measure; left_invariant_measure] THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(hs:A->bool) SUBSET group_carrier G /\ gam SUBSET group_carrier G`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC SUBGROUP_OF_IMP_SUBSET THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(t:A->bool) IN measure_sets mh` (LABEL_TAC "tm") THENL
   [USE_THEN "fdt" MP_TAC THEN SIMP_TAC[fundamental_domain]; ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `gam:A->bool`; `sl:A->bool`]
    SUBGROUP_STABLE_SET_IFF) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "inv2") THEN
  (* the extension of the domain *)
  MP_TAC(ISPECL [`G:A group`; `top:A topology`; `m:A measure_space`;
                 `gam:A->bool`; `sl:A->bool`; `s:A->bool`]
    FUNDAMENTAL_DOMAIN_EXTEND_INVARIANT_SUBSET) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `s0:A->bool`
   (CONJUNCTS_THEN2 (LABEL_TAC "fd0") (LABEL_TAC "s0s"))) THEN
  SUBGOAL_THEN `(s0:A->bool) IN measure_sets m /\ s IN measure_sets m`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [USE_THEN "fd0" MP_TAC THEN SIMP_TAC[fundamental_domain];
      USE_THEN "fds" MP_TAC THEN
      ORBV_WITHOUT ["fds"]
     (ASM_SIMP_TAC[fundamental_domain; RESTRICT_MEASURE; IN_ELIM_THM])];
    ALL_TAC] THEN
  (* the cut-off function *)
  SUBGOAL_THEN `measure_measurable m (fs:A->complex)` (LABEL_TAC "fsm") THENL
   [EXPAND_TAC "fs" THEN MATCH_MP_TAC MEASURE_MEASURABLE_COMPLEX_MUL_CX THEN
    ASM_SIMP_TAC[MEASURE_MEASURABLE_REAL_INDICATOR];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y x:A. y IN gam /\ x IN group_carrier G
            ==> (fs:A->complex)(group_mul G y x) = fs x`
  (LABEL_TAC "fsinv") THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "fs" THEN REWRITE_TAC[] THEN
    USE_THEN "inv2" (MP_TAC o SPECL [`y:A`; `x:A`]) THEN
    USE_THEN "finv" (MP_TAC o SPECL [`y:A`; `x:A`]) THEN
    ORBV_WITHOUT ["inv2"; "finv"]
     (ASM_REWRITE_TAC[]) THEN
    ANTS_TAC THENL
     [UNDISCH_TAC `(y:A) IN gam` THEN
      UNDISCH_TAC `(gam:A->bool) SUBSET hs` THEN SET_TAC[];
      SIMP_TAC[]];
    ALL_TAC] THEN
  (* the integral over s is the integral of the cut-off over s0 *)
  SUBGOAL_THEN
   `(\x:A. if x IN s0 then (fs:A->complex) x else vec 0) =
    (\x. if x IN s then f x else vec 0)`
  (LABEL_TAC "cut") THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:A` THEN EXPAND_TAC "fs" THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN `((x:A) IN s <=> x IN s0 /\ x IN sl)` SUBST1_TAC THENL
     [USE_THEN "s0s" MP_TAC THEN SET_TAC[]; ALL_TAC] THEN
    ASM_CASES_TAC `(x:A) IN s0` THEN ASM_REWRITE_TAC[] THEN
    COND_CASES_TAC THEN
    REWRITE_TAC[COMPLEX_MUL_RID; COMPLEX_MUL_RZERO; COMPLEX_VEC_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(measure_integrable (restrict_measure m s) (f:A->complex) <=>
     measure_integrable (restrict_measure m s0) (fs:A->complex)) /\
    measure_integral (restrict_measure m s) (f:A->complex) =
    measure_integral (restrict_measure m s0) (fs:A->complex)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[MEASURE_INTEGRAL_RESTRICT_INDICATOR]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  (* the carrier of the quotient measure *)
  SUBGOAL_THEN
   `!q:A->bool. q IN measure_carrier qm ==> CHOICE q IN group_carrier G`
  (LABEL_TAC "chq") THENL
   [EXPAND_TAC "qm" THEN
    MP_TAC(ISPECL [`G:A group`; `top:A topology`; `m:A measure_space`;
                   `hs:A->bool`; `mh:A measure_space`]
      HAAR_QUOTIENT_MEASURE_CARRIER) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    X_GEN_TAC `q:A->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`G:A group`; `hs:A->bool`; `q:A->bool`]
      RIGHT_COSET_CHOICE_IMAGE) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x0:A. x0 IN group_carrier G
           ==> !y. y IN hs ==> (f:A->complex)(group_mul G y x0) = f x0`
  (LABEL_TAC "finv1") THENL
   [REPEAT STRIP_TAC THEN USE_THEN "finv" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_TAC THEN
    USE_THEN "band" MP_TAC THEN ORBV_WITHOUT ["band"]
     (ASM_REWRITE_TAC[]) THEN
    DISCH_THEN(LABEL_TAC "bandf") THEN
    SUBGOAL_THEN
     `!q:A->bool.
        q IN measure_carrier qm
        ==> measure_real_integrable (restrict_measure mh t)
              (\y. norm((fs:A->complex)(group_mul G y (CHOICE q)))) /\
            measure_real_integral (restrict_measure mh t)
              (\y. norm(fs(group_mul G y (CHOICE q)))) =
            norm((f:A->complex)(CHOICE q)) * b /\
            measure_integrable (restrict_measure mh t)
              (\y. fs(group_mul G y (CHOICE q))) /\
            measure_integral (restrict_measure mh t)
              (\y. fs(group_mul G y (CHOICE q))) =
            f(CHOICE q) * Cx b`
    (LABEL_TAC "inn") THENL
     [X_GEN_TAC `q:A->bool` THEN DISCH_TAC THEN
      EXPAND_TAC "fs" THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC ORBV_INNER_BAND THEN EXISTS_TAC `hs:A->bool` THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!q:A->bool.
        q IN measure_carrier qm
        ==> measure_real_integral mh
              (\y. norm((f:A->complex)(group_mul G y (CHOICE q))) *
                   wt(group_mul G y (CHOICE q))) =
            norm(f(CHOICE q)) /\
            measure_integral mh
              (\y. f(group_mul G y (CHOICE q)) *
                   Cx(wt(group_mul G y (CHOICE q)))) = f(CHOICE q)`
    (LABEL_TAC "inw") THENL
     [X_GEN_TAC `q:A->bool` THEN DISCH_TAC THEN
      MATCH_MP_TAC ORBV_INNER_WEIGHT THEN EXISTS_TAC `hs:A->bool` THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    (* HAAR_QUOTIENT_INTEGRAL_ITERATED for norm(f) wt *)
    MP_TAC(BETA_RULE(ISPECL
     [`G:A group`; `top:A topology`; `m:A measure_space`; `hs:A->bool`;
      `mh:A measure_space`; `\x:A. norm((f:A->complex) x) * wt x`]
      HAAR_QUOTIENT_INTEGRAL_ITERATED)) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC MEASURE_REAL_INTEGRABLE_IMP_MEASURABLE THEN
        ASM_REWRITE_TAC[];
        REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN
        ASM_SIMP_TAC[NORM_POS_LE]];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT1) THEN
    DISCH_THEN(fun th ->
      SUBGOAL_THEN
       `measure_real_integrable qm
          (\q:A->bool. norm((f:A->complex)(CHOICE q)))`
      (LABEL_TAC "nq") THENL
       [MP_TAC th THEN
        MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] MEASURE_REAL_INTEGRABLE_EQ_ON_IMP)
        THEN ASM_SIMP_TAC[];
        ALL_TAC]) THEN
    (* HAAR_QUOTIENT_INTEGRAL_ITERATED_DOMAINS for the norm of the cut-off *)
    MP_TAC(BETA_RULE(ISPECL
     [`G:A group`; `top:A topology`; `m:A measure_space`; `hs:A->bool`;
      `mh:A measure_space`; `gam:A->bool`;
      `\x:A. norm((fs:A->complex) x)`; `s0:A->bool`; `t:A->bool`]
      HAAR_QUOTIENT_INTEGRAL_ITERATED_DOMAINS)) THEN
    ASM_REWRITE_TAC[NORM_POS_LE] THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC MEASURE_MEASURABLE_LIFT_NORM THEN ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    SUBGOAL_THEN
     `measure_ae qm
       (\q:A->bool. measure_real_integrable (restrict_measure mh t)
          (\x. norm((fs:A->complex)(group_mul G x (CHOICE q))))) /\
      measure_real_integrable qm
       (\q:A->bool. measure_real_integral (restrict_measure mh t)
          (\x. norm((fs:A->complex)(group_mul G x (CHOICE q)))))`
    (fun th -> REWRITE_TAC[th]) THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC MEASURE_AE_TRIVIAL THEN ASM_SIMP_TAC[];
        MP_TAC(ISPECL [`qm:(A->bool)measure_space`;
                       `\q:A->bool. norm((f:A->complex)(CHOICE q))`; `b:real`]
          MEASURE_REAL_INTEGRAL_LMUL) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
        MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] MEASURE_REAL_INTEGRABLE_EQ_ON_IMP)
        THEN ASM_SIMP_TAC[REAL_MUL_SYM]];
      ALL_TAC] THEN
    DISCH_THEN(LABEL_TAC "nint") THEN
    REMOVE_THEN "nint" MP_TAC THEN
    ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_RESTRICT] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:A` THEN
    USE_THEN "cut" (MP_TAC o C AP_THM `x:A`) THEN REWRITE_TAC[] THEN
    ASM_CASES_TAC `(x:A) IN s0` THEN ASM_CASES_TAC `(x:A) IN s` THEN
    ASM_REWRITE_TAC[] THEN
    TRY(DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[NORM_0] THEN NO_TAC) THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[NORM_0]);;
(* ------------------------------------------------------------------------- *)
(* The upper kernel: (x^-1 dA) sg(z x) = x^-1 ((sg(z) dA) sg(x)) in GL2 of   *)
(* the adeles of l (z a central unit, sg applied entrywise).                 *)
(* ------------------------------------------------------------------------- *)

let ORBV_UPPER_KERNEL_IDENTITY = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) (da:orbv_al^2^2) x z.
     number_field l /\ sg IN group_carrier(galois_group (k,l) h) /\
     da IN group_carrier(general_linear_group(adele_ring l)) /\
     x IN group_carrier(general_linear_group(adele_ring l)) /\
     ring_unit (adele_ring l) z
     ==> ring_matrix_mul (adele_ring l)
           (ring_matrix_mul (adele_ring l)
              (group_inv (general_linear_group(adele_ring l)) x) da)
           (sigma_adelic_act l sg
              (ring_matrix_mul (adele_ring l)
                 (ring_matrix_scalar (adele_ring l) z) x)) =
         group_mul (general_linear_group(adele_ring l))
           (group_inv (general_linear_group(adele_ring l)) x)
           (group_mul (general_linear_group(adele_ring l))
              (ring_matrix_mul (adele_ring l)
                 (ring_matrix_scalar (adele_ring l)
                    (adele_transport (l,l) sg z)) da)
              (ring_matrix_map (adele_transport (l,l) sg) x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`]
    ORBV_UPPER_SIGMA_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> let cs = CONJUNCTS th in
     MAP_EVERY (fun (n,th) -> LABEL_TAC n th)
      (zip ["asgh"; "scal"] [el 1 cs; el 5 cs])) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`]
    ORBV_UPPER_SCALAR_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> let cs = CONJUNCTS th in
     MAP_EVERY (fun (n,th) -> LABEL_TAC n th)
      (zip ["scc"; "scu"] [ORBV_HIDE_EQ(el 1 cs); el 3 cs])) THEN
  REWRITE_TAC[sigma_adelic_act;
              GSYM(CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP)))] THEN
  ABBREV_TAC
   `G = general_linear_group(adele_ring (l:B ring)):(orbv_al^2^2)group` THEN
  ABBREV_TAC
   `asg = ring_matrix_map (adele_transport (l:B ring,l) sg)
          :orbv_al^2^2->orbv_al^2^2` THEN
  USE_THEN "asgh" MP_TAC THEN
  REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(ring_matrix_scalar (adele_ring (l:B ring)) z:orbv_al^2^2) IN
    group_carrier G /\
    (ring_matrix_scalar (adele_ring (l:B ring))
       (adele_transport (l,l) sg z):orbv_al^2^2) IN group_carrier G`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "G" THEN REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_SCALAR] THEN
    CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "scu" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  USE_THEN "scal" (fun th -> REWRITE_TAC[th]) THEN
  ABBREV_TAC
   `s:orbv_al^2^2 = ring_matrix_scalar (adele_ring (l:B ring))
                      (adele_transport (l,l) sg z)` THEN
  SUBGOAL_THEN `(asg:orbv_al^2^2->orbv_al^2^2) x IN group_carrier G`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `group_mul G (group_inv G x)
      (group_mul G (group_mul G (da:orbv_al^2^2) s)
                   ((asg:orbv_al^2^2->orbv_al^2^2) x))` THEN
  CONJ_TAC THENL [GROUP_TAC; ALL_TAC] THEN
  AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
  EXPAND_TAC "s" THEN USE_THEN "scc" (MATCH_MP_TAC o REWRITE_RULE[]) THEN
  CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* The upper kernel is continuous on (ideles of l) x GL2(adeles of l).       *)
(* ------------------------------------------------------------------------- *)

let ORBV_UPPER_KERNEL_CONTINUOUS = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) (da:orbv_al^2^2)
    (ph:orbv_al^2^2->complex).
     number_field l /\ sg IN group_carrier(galois_group (k,l) h) /\
     da IN group_carrier(general_linear_group(adele_ring l)) /\
     continuous_map
      (general_linear_topology (adele_ring l) (adele_topology l),euclidean) ph
     ==> continuous_map
          (prod_topology (idele_topology l)
             (general_linear_topology (adele_ring l) (adele_topology l)),
           euclidean)
          (\p. ph(group_mul (general_linear_group(adele_ring l))
                    (group_inv (general_linear_group(adele_ring l)) (SND p))
                    (group_mul (general_linear_group(adele_ring l))
                       (ring_matrix_mul (adele_ring l)
                          (ring_matrix_scalar (adele_ring l)
                             (adele_transport (l,l) sg (FST p))) da)
                       (ring_matrix_map (adele_transport (l,l) sg)
                                        (SND p)))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `l:B ring` ORBV_ADELE_GL2_FACTS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`]
    ORBV_UPPER_SIGMA_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> let cs = CONJUNCTS th in
     MAP_EVERY (fun (n,th) -> LABEL_TAC n th)
      (zip ["asgc"; "scal"] [el 2 cs; ORBV_HIDE_EQ(el 5 cs)])) THEN
  MP_TAC(ISPEC `l:B ring`
    (INST_TYPE [`:2`,`:N`] ORBV_CONTINUOUS_MAP_IDELE_RING_MATRIX_SCALAR)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "sc") THEN
  ABBREV_TAC
   `G = general_linear_group(adele_ring (l:B ring)):(orbv_al^2^2)group` THEN
  ABBREV_TAC
   `top = general_linear_topology (adele_ring (l:B ring)) (adele_topology l)
          :(orbv_al^2^2)topology` THEN
  ABBREV_TAC
   `asg = ring_matrix_map (adele_transport (l:B ring,l) sg)
          :orbv_al^2^2->orbv_al^2^2` THEN
  SUBGOAL_THEN `topspace top = group_carrier (G:(orbv_al^2^2)group)`
  ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["top"; "G"] THEN
    REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\p:orbv_al#orbv_al^2^2.
       (ph:orbv_al^2^2->complex)
        (group_mul G (group_inv G (SND p))
           (group_mul G
              (ring_matrix_mul (adele_ring l)
                 (ring_matrix_scalar (adele_ring l)
                    (adele_transport (l:B ring,l) sg (FST p))) da)
              ((asg:orbv_al^2^2->orbv_al^2^2) (SND p))))) =
    ph o (\p. group_mul G (group_inv G (SND p))
                (group_mul G
                   (group_mul G
                      (asg (ring_matrix_scalar (adele_ring l) (FST p))) da)
                   (asg (SND p))))`
  SUBST1_TAC THENL
   [USE_THEN "scal" (fun th -> REWRITE_TAC[REWRITE_RULE[] th; o_DEF]) THEN
    EXPAND_TAC "G" THEN REWRITE_TAC[GENERAL_LINEAR_GROUP];
    ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
  EXISTS_TAC `top:(orbv_al^2^2)topology` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_MAP_GROUP_INV THEN
    ASM_REWRITE_TAC[ETA_AX; CONTINUOUS_MAP_SND];
    ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST] THEN
    SUBGOAL_THEN
     `(\p:orbv_al#orbv_al^2^2.
         (asg:orbv_al^2^2->orbv_al^2^2)
           (ring_matrix_scalar (adele_ring (l:B ring)) (FST p))) =
      asg o ring_matrix_scalar (adele_ring l) o FST`
    SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC `top:(orbv_al^2^2)topology` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC `idele_topology (l:B ring)` THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_FST];
    SUBGOAL_THEN
     `(\p:orbv_al#orbv_al^2^2. (asg:orbv_al^2^2->orbv_al^2^2) (SND p)) =
      asg o SND`
    SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC `top:(orbv_al^2^2)topology` THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_SND]]);;
(* ------------------------------------------------------------------------- *)
(* The band of an abelian closed subgroup hs of GL2 of the adeles of a       *)
(* number field, cut by the norm of the determinant, in a fundamental        *)
(* domain of a countable subgroup gam of norm 1: its measure does not        *)
(* depend on the translation x when hs has an element of the norm of x.      *)
(* (The proof of ORBV_LOWER_BAND for a general subgroup.)                    *)
(* ------------------------------------------------------------------------- *)

let ORBV_BAND_GENERAL = prove
 (`!(k:A ring) (hs:orbv_ak^2^2->bool) gam nu alpha beta dt x.
     number_field k /\
     hs subgroup_of general_linear_group(adele_ring k) /\
     (!y z. y IN hs /\ z IN hs
            ==> group_mul (general_linear_group(adele_ring k)) y z =
                group_mul (general_linear_group(adele_ring k)) z y) /\
     haar_measure
      (subgroup_generated (general_linear_group(adele_ring k)) hs)
      (subtopology (general_linear_topology (adele_ring k) (adele_topology k))
                   hs) nu /\
     gam subgroup_of general_linear_group(adele_ring k) /\
     gam SUBSET hs /\ COUNTABLE gam /\
     (!z. z IN gam
          ==> idele_norm k (ring_matrix_det (adele_ring k) z) = &1) /\
     fundamental_domain gam
      (group_mul (general_linear_group(adele_ring k))) nu dt /\
     x IN group_carrier(general_linear_group(adele_ring k)) /\
     (?z. z IN hs /\
          idele_norm k (ring_matrix_det (adele_ring k) z) =
          idele_norm k (ring_matrix_det (adele_ring k) x))
     ==> (dt INTER
          {y | y IN hs /\
               group_mul (general_linear_group(adele_ring k)) y x IN
               det_norm_slab k alpha beta} IN measure_finite nu <=>
          dt INTER
          {t | t IN hs /\
               alpha <= idele_norm k (ring_matrix_det (adele_ring k) t) /\
               idele_norm k (ring_matrix_det (adele_ring k) t) <= beta} IN
          measure_finite nu) /\
         measure_value nu
          (dt INTER
           {y | y IN hs /\
                group_mul (general_linear_group(adele_ring k)) y x IN
                det_norm_slab k alpha beta}) =
         measure_value nu
          (dt INTER
           {t | t IN hs /\
                alpha <= idele_norm k (ring_matrix_det (adele_ring k) t) /\
                idele_norm k (ring_matrix_det (adele_ring k) t) <= beta})`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (n,th) -> LABEL_TAC n th)
     (zip ["nf"; "hsub"; "hab"; "hnu"; "gsub"; "ghs"; "gcnt"; "gn1"; "fdt";
           "xg"; "sur"] (CONJUNCTS th))) THEN
  MP_TAC(SPEC `k:A ring` ORBV_IDELE_NORM_DET_FACTS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "nmul" o CONJUNCT1) THEN
  ABBREV_TAC
   `G = general_linear_group(adele_ring (k:A ring)):(orbv_ak^2^2)group` THEN
  ABBREV_TAC
   `top = general_linear_topology (adele_ring (k:A ring)) (adele_topology k)
          :(orbv_ak^2^2)topology` THEN
  ABBREV_TAC
   `nm = \gx:orbv_ak^2^2. idele_norm (k:A ring)
                           (ring_matrix_det (adele_ring k) gx)` THEN
  SUBGOAL_THEN `(hs:orbv_ak^2^2->bool) SUBSET group_carrier G` ASSUME_TAC THENL
   [MATCH_MP_TAC SUBGROUP_OF_IMP_SUBSET THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `topspace top = group_carrier (G:(orbv_ak^2^2)group)`
  ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["top"; "G"] THEN
    REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{y:orbv_ak^2^2 | y IN hs /\ group_mul G y x IN det_norm_slab k alpha beta}
     =
    {y | y IN hs /\ alpha <= nm(group_mul G y x) /\
         nm(group_mul G y x) <= beta}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; det_norm_slab] THEN
    X_GEN_TAC `y:orbv_ak^2^2` THEN
    ASM_CASES_TAC `(y:orbv_ak^2^2) IN hs` THEN ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "nm" THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `group_mul G (y:orbv_ak^2^2) x IN group_carrier G`
     (fun th -> REWRITE_TAC[th]) THEN
    MATCH_MP_TAC GROUP_MUL THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(y:orbv_ak^2^2) IN hs` THEN
    UNDISCH_TAC `(hs:orbv_ak^2^2->bool) SUBSET group_carrier G` THEN
    SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!gx:orbv_ak^2^2. idele_norm (k:A ring) (ring_matrix_det (adele_ring k) gx)
     =
                    nm gx`
   (fun th -> REWRITE_TAC[th]) THENL
   [EXPAND_TAC "nm" THEN REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC FUNDAMENTAL_DOMAIN_BAND_TRANSLATE THEN
  EXISTS_TAC `gam:orbv_ak^2^2->bool` THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [UNDISCH_TAC
     `haar_measure (subgroup_generated G (hs:orbv_ak^2^2->bool))
                   (subtopology top hs) nu` THEN
    SIMP_TAC[haar_measure];
    EXPAND_TAC "nm" THEN REWRITE_TAC[] THEN ASM_REWRITE_TAC[];
    EXPAND_TAC "nm" THEN REWRITE_TAC[] THEN ASM_REWRITE_TAC[];
    SUBGOAL_THEN
     `!s:orbv_ak^2^2->bool.
        borel_in (subtopology top hs) s ==> s IN measure_sets nu`
    MATCH_MP_TAC THENL
     [UNDISCH_TAC
       `haar_measure (subgroup_generated G (hs:orbv_ak^2^2->bool))
                     (subtopology top hs) nu` THEN
      REWRITE_TAC[haar_measure; radon_measure] THEN SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `{y:orbv_ak^2^2 | y IN hs /\ alpha <= nm y /\ nm y <= beta} =
      {gx | gx IN topspace top /\ nm gx IN real_interval[alpha,beta]} INTER hs`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM; IN_REAL_INTERVAL] THEN
      X_GEN_TAC `y:orbv_ak^2^2` THEN
      ASM_CASES_TAC `(y:orbv_ak^2^2) IN hs` THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `(y:orbv_ak^2^2) IN group_carrier G`
       (fun th -> REWRITE_TAC[th]) THEN
      UNDISCH_TAC `(y:orbv_ak^2^2) IN hs` THEN
      UNDISCH_TAC `(hs:orbv_ak^2^2->bool) SUBSET group_carrier G` THEN
      SET_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC BOREL_IN_INTER_SUBTOPOLOGY THEN
    MATCH_MP_TAC CLOSED_IMP_BOREL_IN THEN
    MATCH_MP_TAC CLOSED_IN_CONTINUOUS_MAP_PREIMAGE THEN
    EXISTS_TAC `euclideanreal` THEN
    REWRITE_TAC[GSYM REAL_CLOSED_IN; REAL_CLOSED_REAL_INTERVAL] THEN
    MP_TAC(ISPEC `k:A ring` CONTINUOUS_MAP_IDELE_NORM_DET) THEN
    ASM_REWRITE_TAC[];
    USE_THEN "sur" MP_TAC THEN EXPAND_TAC "nm" THEN REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The norm of the determinant on the adelic twisted centralizer T' of dA    *)
(* takes every value that it takes on GL2: scalar matrices of base-changed   *)
(* ideles of k are in T', and |j(u)|_l = |u|_k^n (IDELE_NORM_BASECHANGE).    *)
(* ------------------------------------------------------------------------- *)

let ORBV_UPPER_TORUS_NORM_SURJ = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) (da:orbv_al^2^2)
    (x:orbv_al^2^2).
     cbd_cyclic_extension (k,l) h sg /\
     da IN group_carrier(general_linear_group(adele_ring l)) /\
     x IN group_carrier(general_linear_group(adele_ring l))
     ==> ?t. t IN sigma_centralizer (general_linear_group(adele_ring l))
                    (ring_matrix_map (adele_transport (l,l) sg)) da /\
             idele_norm l (ring_matrix_det (adele_ring l) t) =
             idele_norm l (ring_matrix_det (adele_ring l) x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cbd_cyclic_extension] THEN STRIP_TAC THEN
  ABBREV_TAC `n = extension_degree (k,l) (h:A->B)` THEN
  ABBREV_TAC
   `rho = idele_norm l (ring_matrix_det (adele_ring (l:B ring))
                          (x:orbv_al^2^2))` THEN
  SUBGOAL_THEN `&0 < rho` ASSUME_TAC THENL
   [EXPAND_TAC "rho" THEN MATCH_MP_TAC IDELE_NORM_POS THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    UNDISCH_TAC
     `(x:orbv_al^2^2) IN group_carrier(general_linear_group(adele_ring l))`
    THEN SIMP_TAC[IN_GENERAL_LINEAR_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(n * 2 = 0)` ASSUME_TAC THENL
   [REWRITE_TAC[MULT_EQ_0; ARITH_EQ] THEN MATCH_MP_TAC PRIME_IMP_NZ THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < root (n * 2) rho /\ root (n * 2) rho pow (n * 2) = rho`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `real_sgn rho = &1 /\ abs rho = rho` STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[REAL_SGN_EQ; real_gt] THEN UNDISCH_TAC `&0 < rho` THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(SPECL [`n * 2`; `rho:real`] ROOT_WORKS) THEN
    ASM_REWRITE_TAC[REAL_POW_ONE; REAL_MUL_LID] THEN
    REWRITE_TAC[REAL_SGN_EQ; real_gt] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `root (n * 2) rho`]
    EXISTS_IDELE_NORM_EQ_AND_SND_EQ_ONE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:orbv_ak` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (K ALL_TAC) ASSUME_TAC))) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] ADELE_BASECHANGE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> let cs = CONJUNCTS th in
     ASSUME_TAC(MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM (el 0 cs)) THEN
     LABEL_TAC "jinv" (el 2 cs)) THEN
  ABBREV_TAC `w:orbv_al = adele_transport (k,l) (h:A->B) u` THEN
  SUBGOAL_THEN `ring_unit (adele_ring l) (w:orbv_al)` ASSUME_TAC THENL
   [EXPAND_TAC "w" THEN MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `adele_ring (k:A ring)` THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `idele_norm l (w:orbv_al) = root (n * 2) rho pow n`
  ASSUME_TAC THENL
   [EXPAND_TAC "w" THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `u:orbv_ak`]
      IDELE_NORM_BASECHANGE) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `adele_transport (l,l) (sg:B->B) (w:orbv_al) = w`
  ASSUME_TAC THENL
   [EXPAND_TAC "w" THEN USE_THEN "jinv" MATCH_MP_TAC THEN
    CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC RING_UNIT_IN_CARRIER THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  EXISTS_TAC `ring_matrix_scalar (adele_ring (l:B ring)) w:orbv_al^2^2` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    SUBGOAL_THEN
     `ring_matrix_det (adele_ring (l:B ring))
        (ring_matrix_scalar (adele_ring l) w:orbv_al^2^2) =
      ring_pow (adele_ring l) w 2`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL [`adele_ring (l:B ring)`; `w:orbv_al`]
        (INST_TYPE [`:2`,`:N`] RING_MATRIX_DET_SCALAR)) THEN
      ASM_SIMP_TAC[RING_UNIT_IN_CARRIER; DIMINDEX_2];
      ALL_TAC] THEN
    ASM_SIMP_TAC[IDELE_NORM_RING_POW; REAL_POW_POW]] THEN
  REWRITE_TAC[sigma_centralizer; IN_ELIM_THM] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`]
    ORBV_UPPER_SIGMA_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[el 5 (CONJUNCTS th)]) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `G = general_linear_group(adele_ring (l:B ring)):(orbv_al^2^2)group` THEN
  ABBREV_TAC
   `s:orbv_al^2^2 = ring_matrix_scalar (adele_ring (l:B ring)) w` THEN
  SUBGOAL_THEN `(s:orbv_al^2^2) IN group_carrier G` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["s"; "G"] THEN
    REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_SCALAR] THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `group_mul G (s:orbv_al^2^2) da = group_mul G da s`
  MP_TAC THENL
   [MAP_EVERY EXPAND_TAC ["s"; "G"] THEN REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN
    MATCH_MP_TAC RING_MATRIX_SCALAR_CENTRAL THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_UNIT_IN_CARRIER THEN FIRST_ASSUM ACCEPT_TAC;
      UNDISCH_TAC `(da:orbv_al^2^2) IN group_carrier G` THEN
      EXPAND_TAC "G" THEN SIMP_TAC[IN_GENERAL_LINEAR_GROUP]];
    GROUP_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The image in GL2 of the adeles of the rational twisted centralizer of d   *)
(* lies in the adelic twisted centralizer of dA.                             *)
(* ------------------------------------------------------------------------- *)

let ORBV_UPPER_RATIONAL_TORUS_SUBSET = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) (d:B^2^2).
     number_field l /\ sg IN group_carrier(galois_group (k,l) h) /\
     d IN group_carrier(general_linear_group l)
     ==> IMAGE (ring_matrix_map (adele_map l):B^2^2->orbv_al^2^2)
               (sigma_centralizer (general_linear_group l)
                  (ring_matrix_map sg) d)
         SUBSET
         sigma_centralizer (general_linear_group(adele_ring l))
           (ring_matrix_map (adele_transport (l,l) sg))
           (ring_matrix_map (adele_map l) d)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `d:B^2^2`]
    ORBV_UPPER_RATIONAL_GROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  DISCH_THEN(LABEL_TAC "sgc" o CONJUNCT1) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`]
    ORBV_UPPER_SIGMA_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> LABEL_TAC "ratsg" (el 4 (CONJUNCTS th))) THEN
  SUBGOAL_THEN
   `group_homomorphism
      (general_linear_group l,
       general_linear_group(adele_ring l):(orbv_al^2^2)group)
      (ring_matrix_map (adele_map (l:B ring)))`
  MP_TAC THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP THEN
    MATCH_MP_TAC RING_MONOMORPHISM_IMP_HOMOMORPHISM THEN
    MATCH_MP_TAC RING_MONOMORPHISM_ADELE_MAP THEN FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    STRIP_TAC] THEN
  REWRITE_TAC[sigma_centralizer; IN_ELIM_THM] THEN
  X_GEN_TAC `t:B^2^2` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_matrix_map (sg:B->B) (t:B^2^2) IN
    group_carrier (general_linear_group l)`
  ASSUME_TAC THENL
   [USE_THEN "sgc" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  USE_THEN "ratsg" (MP_TAC o SPEC `t:B^2^2`) THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `(t:B^2^2) IN group_carrier (general_linear_group l)` THEN
    SIMP_TAC[IN_GENERAL_LINEAR_GROUP];
    DISCH_THEN SUBST1_TAC] THEN
  UNDISCH_TAC
   `group_mul (general_linear_group l)
      (group_mul (general_linear_group l) (t:B^2^2) d)
      (group_inv (general_linear_group l) (ring_matrix_map (sg:B->B) t)) =
    d` THEN
  DISCH_THEN(fun th ->
    GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [SYM th]) THEN
  ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]);;
(* ------------------------------------------------------------------------- *)
(* The unfolding over a closed abelian subgroup hs of GL2 of the adeles of a *)
(* number field, for the slab of the norm of the determinant: the integral   *)
(* of a continuous function f that is invariant under hs over a fundamental  *)
(* domain s of gam in the slab is (the band of hs) times the integral of     *)
(* f wt, wt a continuous weight with compact support and unit integrals over *)
(* hs where f is not 0; and f is absolutely integrable over s when the band  *)
(* is finite. (HAAR_QUOTIENT_INTEGRAL_FUNDAMENTAL_DOMAIN_BAND and HAAR_      *)
(* QUOTIENT_INTEGRABLE_FUNDAMENTAL_DOMAIN_BAND with ORBV_BAND_GENERAL.)      *)
(* ------------------------------------------------------------------------- *)

let ORBV_UNFOLD_GENERAL = prove
 (`!(k:A ring) (hs:orbv_ak^2^2->bool) gam nu alpha beta s dt
    (f:orbv_ak^2^2->complex) (wt:orbv_ak^2^2->real).
     number_field k /\
     hs subgroup_of general_linear_group(adele_ring k) /\
     closed_in (general_linear_topology (adele_ring k) (adele_topology k)) hs
       /\
     (!y z. y IN hs /\ z IN hs
            ==> group_mul (general_linear_group(adele_ring k)) y z =
                group_mul (general_linear_group(adele_ring k)) z y) /\
     haar_measure
      (subgroup_generated (general_linear_group(adele_ring k)) hs)
      (subtopology (general_linear_topology (adele_ring k) (adele_topology k))
                   hs) nu /\
     gam subgroup_of general_linear_group(adele_ring k) /\
     gam SUBSET hs /\ COUNTABLE gam /\
     (?v. open_in (general_linear_topology (adele_ring k) (adele_topology k))
                  v /\
          v INTER gam = {group_id(general_linear_group(adele_ring k))}) /\
     (!z. z IN gam
          ==> idele_norm k (ring_matrix_det (adele_ring k) z) = &1) /\
     (!x:orbv_ak^2^2.
          x IN group_carrier(general_linear_group(adele_ring k))
          ==> ?z. z IN hs /\
                  idele_norm k (ring_matrix_det (adele_ring k) z) =
                  idele_norm k (ring_matrix_det (adele_ring k) x)) /\
     s SUBSET det_norm_slab k alpha beta /\
     fundamental_domain gam (\a x. ring_matrix_mul (adele_ring k) a x)
      (restrict_measure
        (@m. haar_measure (general_linear_group(adele_ring k))
               (general_linear_topology (adele_ring k) (adele_topology k)) m)
        (det_norm_slab k alpha beta)) s /\
     fundamental_domain gam
      (group_mul (general_linear_group(adele_ring k))) nu dt /\
     continuous_map
      (general_linear_topology (adele_ring k) (adele_topology k),euclidean) f
        /\
     (!y x. y IN hs /\
            x IN group_carrier(general_linear_group(adele_ring k))
            ==> f(group_mul (general_linear_group(adele_ring k)) y x) = f x) /\
     continuous_map
      (general_linear_topology (adele_ring k) (adele_topology k),
       euclideanreal) wt /\
     (?kw. compact_in (general_linear_topology (adele_ring k)
                         (adele_topology k)) kw /\
           !x. ~(x IN kw) ==> wt x = &0) /\
     (!x. &0 <= wt x) /\
     (!x. x IN group_carrier(general_linear_group(adele_ring k)) /\
          ~(f x = Cx(&0))
          ==> measure_real_integral nu
               (\t. wt(group_mul (general_linear_group(adele_ring k)) t x)) =
              &1)
     ==> measure_integral
          (restrict_measure
            (@m. haar_measure (general_linear_group(adele_ring k))
                   (general_linear_topology (adele_ring k) (adele_topology k))
                   m) s) f =
         Cx(measure_value nu
             (dt INTER
              {t | t IN hs /\
                   alpha <= idele_norm k (ring_matrix_det (adele_ring k) t) /\
                   idele_norm k (ring_matrix_det (adele_ring k) t) <= beta})) *
         measure_integral
          (@m. haar_measure (general_linear_group(adele_ring k))
                 (general_linear_topology (adele_ring k) (adele_topology k)) m)
          (\x. f x * Cx(wt x)) /\
         (dt INTER
          {t | t IN hs /\
               alpha <= idele_norm k (ring_matrix_det (adele_ring k) t) /\
               idele_norm k (ring_matrix_det (adele_ring k) t) <= beta} IN
          measure_finite nu
          ==> measure_real_integrable
               (restrict_measure
                 (@m. haar_measure (general_linear_group(adele_ring k))
                        (general_linear_topology (adele_ring k)
                                                 (adele_topology k)) m) s)
               (\x. norm(f x)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (n,th) -> LABEL_TAC n th)
     (zip ["nf"; "hsub"; "hcl"; "hab"; "hnu"; "gsub"; "ghs"; "gcnt"; "gdis";
           "gn1"; "sur"; "ssl"; "fds0"; "fdt"; "fc"; "finv"; "wc"; "wk";
           "wpos"; "wone"] (CONJUNCTS th))) THEN
  MP_TAC(SPEC `k:A ring` ORBV_ADELE_GL2_FACTS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> let cs = CONJUNCTS th in
     MAP_EVERY ASSUME_TAC [el 0 cs; el 1 cs; el 2 cs; el 3 cs; el 4 cs]) THEN
  MP_TAC(SPEC `k:A ring` ORBV_IDELE_NORM_DET_FACTS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "nmul" o CONJUNCT1) THEN
  MP_TAC(ISPECL [`k:A ring`; `alpha:real`; `beta:real`;
                 `(@m:(orbv_ak^2^2)measure_space.
                     haar_measure (general_linear_group(adele_ring (k:A ring)))
                       (general_linear_topology (adele_ring k)
                                                (adele_topology k)) m)`]
    DET_NORM_SLAB_HAAR_MEASURABLE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "slm") THEN
  ABBREV_TAC
   `G = general_linear_group(adele_ring (k:A ring)):(orbv_ak^2^2)group` THEN
  ABBREV_TAC
   `top = general_linear_topology (adele_ring (k:A ring)) (adele_topology k)
          :(orbv_ak^2^2)topology` THEN
  ABBREV_TAC
   `mk = (@m:(orbv_ak^2^2)measure_space. haar_measure G top m)` THEN
  ABBREV_TAC `sl = det_norm_slab (k:A ring) alpha beta` THEN
  ABBREV_TAC
   `bs = {t:orbv_ak^2^2 |
            t IN hs /\
            alpha <= idele_norm (k:A ring)
                       (ring_matrix_det (adele_ring k) t) /\
            idele_norm k (ring_matrix_det (adele_ring k) t) <= beta}` THEN
  MP_TAC(ISPECL [`G:(orbv_ak^2^2)group`; `top:(orbv_ak^2^2)topology`;
                 `mk:(orbv_ak^2^2)measure_space`] HAAR_MEASURE_BASIC_FACTS)
                   THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> let l = CONJUNCTS th in
     MAP_EVERY ASSUME_TAC [el 0 l; el 1 l; el 3 l; el 4 l; el 5 l]) THEN
  SUBGOAL_THEN
   `fundamental_domain gam (group_mul G) (restrict_measure mk sl)
                       (s:orbv_ak^2^2->bool)`
   (LABEL_TAC "fds") THENL
   [USE_THEN "fds0" MP_TAC THEN EXPAND_TAC "G" THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP; ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN `(hs:orbv_ak^2^2->bool) SUBSET group_carrier G` ASSUME_TAC THENL
   [MATCH_MP_TAC SUBGROUP_OF_IMP_SUBSET THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(gam:orbv_ak^2^2->bool) SUBSET group_carrier G` ASSUME_TAC
    THENL
   [MATCH_MP_TAC SUBGROUP_OF_IMP_SUBSET THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!z x:orbv_ak^2^2. z IN gam /\ x IN sl ==> group_mul G z x IN sl`
   (LABEL_TAC "slinv") THENL
   [EXPAND_TAC "sl" THEN REWRITE_TAC[det_norm_slab; IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `(z:orbv_ak^2^2) IN group_carrier G` ASSUME_TAC THENL
     [UNDISCH_TAC `(z:orbv_ak^2^2) IN gam` THEN
      UNDISCH_TAC `(gam:orbv_ak^2^2->bool) SUBSET group_carrier G` THEN
      SET_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_MUL; REAL_MUL_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `right_invariant_measure
      (subgroup_generated G (hs:orbv_ak^2^2->bool)) nu`
   (LABEL_TAC "ri") THENL
   [MATCH_MP_TAC ABELIAN_LEFT_INVARIANT_IMP_RIGHT_INVARIANT THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[abelian_group; CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                   CONJUNCT2 SUBGROUP_GENERATED] THEN
      USE_THEN "hab" ACCEPT_TAC;
      USE_THEN "hnu" MP_TAC THEN SIMP_TAC[haar_measure]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:orbv_ak^2^2.
        x IN group_carrier G
        ==> ((dt:orbv_ak^2^2->bool) INTER
             {y | y IN hs /\ group_mul G y x IN sl} IN measure_finite nu <=>
             dt INTER bs IN measure_finite nu) /\
            measure_value nu
             (dt INTER {y | y IN hs /\ group_mul G y x IN sl}) =
            measure_value nu (dt INTER bs)`
   (LABEL_TAC "band") THENL
   [X_GEN_TAC `x:orbv_ak^2^2` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `hs:orbv_ak^2^2->bool`; `gam:orbv_ak^2^2->bool`;
      `nu:(orbv_ak^2^2)measure_space`; `alpha:real`; `beta:real`;
      `dt:orbv_ak^2^2->bool`; `x:orbv_ak^2^2`] ORBV_BAND_GENERAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    USE_THEN "sur" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `measure_measurable mk (f:orbv_ak^2^2->complex)`
   (LABEL_TAC "fm") THENL
   [MATCH_MP_TAC BOREL_MEASURABLE_MAP_IMP_MEASURE_MEASURABLE THEN
    EXISTS_TAC `top:(orbv_ak^2^2)topology` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CONTINUOUS_IMP_BOREL_MEASURABLE_MAP THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `measure_measurable mk (lift o (wt:orbv_ak^2^2->real))`
   (LABEL_TAC "wmeas") THENL
   [MATCH_MP_TAC MEASURE_MEASURABLE_CONTINUOUS_REAL THEN
    EXISTS_TAC `top:(orbv_ak^2^2)topology` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:orbv_ak^2^2.
        x IN group_carrier G /\ ~((f:orbv_ak^2^2->complex) x = Cx(&0))
        ==> measure_real_integrable nu (\y. wt(group_mul G y x)) /\
            measure_real_integral nu (\y. wt(group_mul G y x)) = &1`
   (LABEL_TAC "wone2") THENL
   [X_GEN_TAC `x:orbv_ak^2^2` THEN DISCH_TAC THEN
    MATCH_MP_TAC(MESON[MEASURE_REAL_INTEGRAL_EQ_1_IMP_INTEGRABLE]
     `measure_real_integral (m:A measure_space) fq = &1
      ==> measure_real_integrable m fq /\
          measure_real_integral m fq = &1`) THEN
    USE_THEN "wone" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  USE_THEN "wk" (X_CHOOSE_THEN `kw:orbv_ak^2^2->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `measure_integrable mk
     (\x:orbv_ak^2^2. (f:orbv_ak^2^2->complex) x * Cx(wt x))`
   (LABEL_TAC "fwi") THENL
   [MP_TAC(ISPECL
     [`top:(orbv_ak^2^2)topology`;
      `\x:orbv_ak^2^2. (f:orbv_ak^2^2->complex) x * Cx(wt x)`;
      `kw:orbv_ak^2^2->bool`] CONTINUOUS_MAP_COMPACT_SUPPORT_NORM_BOUND) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL THEN CONJ_TAC THENL
         [USE_THEN "fc" ACCEPT_TAC;
          MATCH_MP_TAC CONTINUOUS_MAP_CX THEN USE_THEN "wc" ACCEPT_TAC];
        FIRST_ASSUM ACCEPT_TAC;
        X_GEN_TAC `x:orbv_ak^2^2` THEN DISCH_TAC THEN
        ASM_SIMP_TAC[COMPLEX_MUL_RZERO]];
      DISCH_THEN(X_CHOOSE_TAC `bb1:real` o BETA_RULE)] THEN
    MATCH_MP_TAC MEASURE_INTEGRABLE_BOUNDED_FINITE_SUPPORT THEN
    MAP_EVERY EXISTS_TAC [`kw:orbv_ak^2^2->bool`; `bb1:real`] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC MEASURE_MEASURABLE_COMPLEX_MUL_CX THEN
      CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MATCH_ACCEPT_TAC o check (fun th ->
        can (find_term ((=) `bb1:real`)) (concl th)));
      X_GEN_TAC `x:orbv_ak^2^2` THEN STRIP_TAC THEN
      ASM_SIMP_TAC[COMPLEX_MUL_RZERO]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_real_integrable mk
     (\x:orbv_ak^2^2. norm((f:orbv_ak^2^2->complex) x) * wt x)`
   (LABEL_TAC "fwint") THENL
   [MP_TAC(ISPECL [`mk:(orbv_ak^2^2)measure_space`;
                   `\x:orbv_ak^2^2. (f:orbv_ak^2^2->complex) x * Cx(wt x)`]
      MEASURE_INTEGRABLE_IMP_NORM_INTEGRABLE) THEN
    ASM_REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2) THEN
    MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN ABS_TAC THEN AP_TERM_TAC THEN
    ASM_REWRITE_TAC[REAL_ABS_REFL];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`G:(orbv_ak^2^2)group`; `top:(orbv_ak^2^2)topology`;
    `mk:(orbv_ak^2^2)measure_space`; `hs:orbv_ak^2^2->bool`;
    `nu:(orbv_ak^2^2)measure_space`; `gam:orbv_ak^2^2->bool`;
    `sl:orbv_ak^2^2->bool`; `s:orbv_ak^2^2->bool`; `dt:orbv_ak^2^2->bool`;
    `f:orbv_ak^2^2->complex`; `wt:orbv_ak^2^2->real`;
    `(dt:orbv_ak^2^2->bool) INTER bs IN
     measure_finite (nu:(orbv_ak^2^2)measure_space)`;
    `measure_value (nu:(orbv_ak^2^2)measure_space) (dt INTER bs)`]
    HAAR_QUOTIENT_INTEGRAL_FUNDAMENTAL_DOMAIN_BAND) THEN
  MP_TAC(ISPECL
   [`G:(orbv_ak^2^2)group`; `top:(orbv_ak^2^2)topology`;
    `mk:(orbv_ak^2^2)measure_space`; `hs:orbv_ak^2^2->bool`;
    `nu:(orbv_ak^2^2)measure_space`; `gam:orbv_ak^2^2->bool`;
    `sl:orbv_ak^2^2->bool`; `s:orbv_ak^2^2->bool`; `dt:orbv_ak^2^2->bool`;
    `f:orbv_ak^2^2->complex`; `wt:orbv_ak^2^2->real`;
    `(dt:orbv_ak^2^2->bool) INTER bs IN
     measure_finite (nu:(orbv_ak^2^2)measure_space)`;
    `measure_value (nu:(orbv_ak^2^2)measure_space) (dt INTER bs)`]
    HAAR_QUOTIENT_INTEGRABLE_FUNDAMENTAL_DOMAIN_BAND) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[]);;
(* ------------------------------------------------------------------------- *)
(* A twisted conjugate x^-1 (d s(x)) does not change when x is multiplied on *)
(* the left by an element y of the twisted centralizer of d.                 *)
(* ------------------------------------------------------------------------- *)

let GROUP_TWISTED_CONJ_INVARIANT = prove
 (`!(G:A group) (s:A->A) d y x.
        group_homomorphism (G,G) s /\
        d IN group_carrier G /\ y IN group_carrier G /\
        x IN group_carrier G /\
        group_mul G (group_mul G y d) (group_inv G (s y)) = d
        ==> group_mul G (group_inv G (group_mul G y x))
                        (group_mul G d (s (group_mul G y x))) =
            group_mul G (group_inv G x) (group_mul G d (s x))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)))) THEN
  SUBGOAL_THEN
   `(s:A->A) y IN group_carrier G /\ s x IN group_carrier G`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN GROUP_TAC);;

(* ------------------------------------------------------------------------- *)
(* The unfolding on the upper side for one central unit w: the integral of   *)
(* x |-> ph(x^-1 ((w dA) sg(x))) over a fundamental domain s, in the slab,   *)
(* of the rational twisted centralizer is (the band of the adelic twisted    *)
(* centralizer T') times the integral with a weight wt; absolute             *)
(* integrability when the band is finite. (ORBV_UNFOLD_GENERAL for T'.)      *)
(* ------------------------------------------------------------------------- *)

let ORBV_UPPER_UNFOLD_Z = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) (c:A^2^2) (d:B^2^2) nu2
    alpha beta s dt (ph:orbv_al^2^2->complex) (wt:orbv_al^2^2->real) w.
     cbd_cyclic_extension (k,l) h sg /\
     c IN gl2_elliptic_cell k /\ d IN group_carrier(general_linear_group l) /\
     is_norm_rep (k,l) h sg c d /\
     haar_measure
      (subgroup_generated (general_linear_group(adele_ring l))
        (sigma_centralizer (general_linear_group(adele_ring l))
           (ring_matrix_map (adele_transport (l,l) sg))
           (ring_matrix_map (adele_map l) d:orbv_al^2^2)))
      (subtopology (general_linear_topology (adele_ring l) (adele_topology l))
        (sigma_centralizer (general_linear_group(adele_ring l))
           (ring_matrix_map (adele_transport (l,l) sg))
           (ring_matrix_map (adele_map l) d))) nu2 /\
     s SUBSET det_norm_slab l alpha beta /\
     fundamental_domain
      (IMAGE (ring_matrix_map (adele_map l))
             (sigma_centralizer (general_linear_group l)
                (ring_matrix_map sg) d))
      (\a x. ring_matrix_mul (adele_ring l) a x)
      (restrict_measure
        (@m. haar_measure (general_linear_group(adele_ring l))
               (general_linear_topology (adele_ring l) (adele_topology l)) m)
        (det_norm_slab l alpha beta)) s /\
     fundamental_domain
      (IMAGE (ring_matrix_map (adele_map l))
             (sigma_centralizer (general_linear_group l)
                (ring_matrix_map sg) d))
      (group_mul (general_linear_group(adele_ring l))) nu2 dt /\
     continuous_map
      (general_linear_topology (adele_ring l) (adele_topology l),euclidean)
      ph /\
     ring_unit (adele_ring l) w /\
     continuous_map
      (general_linear_topology (adele_ring l) (adele_topology l),
       euclideanreal) wt /\
     (?kw. compact_in (general_linear_topology (adele_ring l)
                         (adele_topology l)) kw /\
           !x. ~(x IN kw) ==> wt x = &0) /\
     (!x. &0 <= wt x) /\
     (!x. x IN group_carrier(general_linear_group(adele_ring l)) /\
          ~(ph(group_mul (general_linear_group(adele_ring l))
                 (group_inv (general_linear_group(adele_ring l)) x)
                 (group_mul (general_linear_group(adele_ring l))
                    (ring_matrix_mul (adele_ring l)
                       (ring_matrix_scalar (adele_ring l) w)
                       (ring_matrix_map (adele_map l) d))
                    (ring_matrix_map (adele_transport (l,l) sg) x))) =
            Cx(&0))
          ==> measure_real_integral nu2
               (\t. wt(group_mul (general_linear_group(adele_ring l)) t x)) =
              &1)
     ==> measure_integral
          (restrict_measure
            (@m. haar_measure (general_linear_group(adele_ring l))
                   (general_linear_topology (adele_ring l) (adele_topology l))
                   m) s)
          (\x. ph(group_mul (general_linear_group(adele_ring l))
                    (group_inv (general_linear_group(adele_ring l)) x)
                    (group_mul (general_linear_group(adele_ring l))
                       (ring_matrix_mul (adele_ring l)
                          (ring_matrix_scalar (adele_ring l) w)
                          (ring_matrix_map (adele_map l) d))
                       (ring_matrix_map (adele_transport (l,l) sg) x)))) =
         Cx(measure_value nu2
             (dt INTER
              {t | t IN sigma_centralizer (general_linear_group(adele_ring l))
                          (ring_matrix_map (adele_transport (l,l) sg))
                          (ring_matrix_map (adele_map l) d) /\
                   alpha <= idele_norm l (ring_matrix_det (adele_ring l) t) /\
                   idele_norm l (ring_matrix_det (adele_ring l) t) <= beta})) *
         measure_integral
          (@m. haar_measure (general_linear_group(adele_ring l))
                 (general_linear_topology (adele_ring l) (adele_topology l)) m)
          (\x. ph(group_mul (general_linear_group(adele_ring l))
                    (group_inv (general_linear_group(adele_ring l)) x)
                    (group_mul (general_linear_group(adele_ring l))
                       (ring_matrix_mul (adele_ring l)
                          (ring_matrix_scalar (adele_ring l) w)
                          (ring_matrix_map (adele_map l) d))
                       (ring_matrix_map (adele_transport (l,l) sg) x))) *
               Cx(wt x)) /\
         (dt INTER
          {t | t IN sigma_centralizer (general_linear_group(adele_ring l))
                      (ring_matrix_map (adele_transport (l,l) sg))
                      (ring_matrix_map (adele_map l) d) /\
               alpha <= idele_norm l (ring_matrix_det (adele_ring l) t) /\
               idele_norm l (ring_matrix_det (adele_ring l) t) <= beta} IN
          measure_finite nu2
          ==> measure_real_integrable
               (restrict_measure
                 (@m. haar_measure (general_linear_group(adele_ring l))
                        (general_linear_topology (adele_ring l)
                                                 (adele_topology l)) m) s)
               (\x. norm(ph(group_mul (general_linear_group(adele_ring l))
                    (group_inv (general_linear_group(adele_ring l)) x)
                    (group_mul (general_linear_group(adele_ring l))
                       (ring_matrix_mul (adele_ring l)
                          (ring_matrix_scalar (adele_ring l) w)
                          (ring_matrix_map (adele_map l) d))
                       (ring_matrix_map (adele_transport (l,l) sg) x))))))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (n,th) -> LABEL_TAC n th)
     (zip ["cyc"; "cell"; "dg"; "nrep"; "hnu"; "ssl"; "fds0"; "fdt"; "phc";
           "wu"; "wc"; "wk"; "wpos"; "wone"] (CONJUNCTS th))) THEN
  USE_THEN "cyc" (STRIP_ASSUME_TAC o REWRITE_RULE[cbd_cyclic_extension]) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `c:A^2^2`;
                 `d:B^2^2`] ORBV_UPPER_NORM_REP_ADELIC) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:B^2^2` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "arel" o ORBV_HIDE_EQ)))) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `c:A^2^2`;
                 `d:B^2^2`; `y:B^2^2`] ORBV_UPPER_TORUS_ABELIAN) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN
    (FIRST_ASSUM ACCEPT_TAC ORELSE
     USE_THEN "arel" (ACCEPT_TAC o REWRITE_RULE[]));
    DISCH_THEN(LABEL_TAC "ab" o CONJUNCT2)] THEN
  SUBGOAL_THEN
   `(ring_matrix_map (adele_map l) (d:B^2^2):orbv_al^2^2) IN
    group_carrier(general_linear_group(adele_ring l))`
   (LABEL_TAC "dA") THENL
   [SUBGOAL_THEN
     `group_homomorphism
        (general_linear_group l,
         general_linear_group(adele_ring l):(orbv_al^2^2)group)
        (ring_matrix_map (adele_map (l:B ring)))`
    MP_TAC THENL
     [MATCH_MP_TAC GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP THEN
      MATCH_MP_TAC RING_MONOMORPHISM_IMP_HOMOMORPHISM THEN
      MATCH_MP_TAC RING_MONOMORPHISM_ADELE_MAP THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN USE_THEN "dg" ACCEPT_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`;
    `ring_matrix_map (adele_map l) (d:B^2^2):orbv_al^2^2`]
    ORBV_UPPER_TORUS_FACTS) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th -> let cs = CONJUNCTS th in
     MAP_EVERY (fun (n,th) -> LABEL_TAC n th)
      (zip ["tsub"; "tcl"; "tsame"] cs)) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `d:B^2^2`]
    ORBV_UPPER_RATIONAL_GROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o el 1 o CONJUNCTS) THEN
  MP_TAC(ISPECL
   [`l:B ring`;
    `sigma_centralizer (general_linear_group l) (ring_matrix_map (sg:B->B))
                       (d:B^2^2)`] ORBV_RATIONAL_SUBGROUP_FACTS) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th -> let cs = CONJUNCTS th in
     MAP_EVERY (fun (n,th) -> LABEL_TAC n th)
      (zip ["gsub"; "gcnt"; "gdis"; "gn1"]
           [el 1 cs; el 2 cs; el 3 cs; el 4 cs])) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `d:B^2^2`]
    ORBV_UPPER_RATIONAL_TORUS_SUBSET) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(LABEL_TAC "ghs")] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`]
    ORBV_UPPER_SIGMA_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> let cs = CONJUNCTS th in
     MAP_EVERY (fun (n,th) -> LABEL_TAC n th)
      (zip ["asgh"; "asgc"] [el 1 cs; el 2 cs])) THEN
  MP_TAC(ISPEC `l:B ring` ORBV_ADELE_GL2_FACTS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  ABBREV_TAC
   `G = general_linear_group(adele_ring (l:B ring)):(orbv_al^2^2)group` THEN
  ABBREV_TAC
   `top = general_linear_topology (adele_ring (l:B ring)) (adele_topology l)
          :(orbv_al^2^2)topology` THEN
  ABBREV_TAC
   `asg = ring_matrix_map (adele_transport (l:B ring,l) sg)
          :orbv_al^2^2->orbv_al^2^2` THEN
  ABBREV_TAC
   `da:orbv_al^2^2 = ring_matrix_map (adele_map (l:B ring)) (d:B^2^2)` THEN
  ABBREV_TAC
   `dw:orbv_al^2^2 = ring_matrix_mul (adele_ring (l:B ring))
                       (ring_matrix_scalar (adele_ring l) w) da` THEN
  ABBREV_TAC
   `ts = sigma_centralizer G (asg:orbv_al^2^2->orbv_al^2^2) da` THEN
  SUBGOAL_THEN `topspace top = group_carrier (G:(orbv_al^2^2)group)`
  ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["top"; "G"] THEN
    REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY];
    ALL_TAC] THEN
  SUBGOAL_THEN `(dw:orbv_al^2^2) IN group_carrier G` ASSUME_TAC THENL
   [EXPAND_TAC "dw" THEN
    SUBGOAL_THEN
     `(ring_matrix_mul (adele_ring (l:B ring))
       :orbv_al^2^2->orbv_al^2^2->orbv_al^2^2) = group_mul G`
    SUBST1_TAC THENL
     [EXPAND_TAC "G" THEN REWRITE_TAC[GENERAL_LINEAR_GROUP]; ALL_TAC] THEN
    MATCH_MP_TAC GROUP_MUL THEN CONJ_TAC THENL
     [EXPAND_TAC "G" THEN REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_SCALAR] THEN
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `sigma_centralizer G (asg:orbv_al^2^2->orbv_al^2^2) dw = ts`
   (LABEL_TAC "tsw") THENL
   [EXPAND_TAC "dw" THEN USE_THEN "tsame" MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y:orbv_al^2^2.
        y IN ts
        ==> y IN group_carrier G /\
            group_mul G (group_mul G y dw)
              (group_inv G ((asg:orbv_al^2^2->orbv_al^2^2) y)) = dw`
   (LABEL_TAC "tsm") THENL
   [USE_THEN "tsw" (SUBST1_TAC o SYM) THEN
    REWRITE_TAC[sigma_centralizer; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `continuous_map (top,euclidean)
     (\x:orbv_al^2^2.
        (ph:orbv_al^2^2->complex)
         (group_mul G (group_inv G x)
            (group_mul G dw ((asg:orbv_al^2^2->orbv_al^2^2) x))))`
   (LABEL_TAC "fc") THENL
   [SUBGOAL_THEN
     `(\x:orbv_al^2^2.
        (ph:orbv_al^2^2->complex)
         (group_mul G (group_inv G x)
            (group_mul G dw ((asg:orbv_al^2^2->orbv_al^2^2) x)))) =
      ph o (\x. group_mul G (group_inv G x) (group_mul G dw (asg x)))`
    SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC `top:(orbv_al^2^2)topology` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_MAP_GROUP_INV THEN
      ASM_REWRITE_TAC[ETA_AX; CONTINUOUS_MAP_ID];
      MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
      ASM_REWRITE_TAC[ETA_AX; CONTINUOUS_MAP_CONST]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y x:orbv_al^2^2.
        y IN ts /\ x IN group_carrier G
        ==> (ph:orbv_al^2^2->complex)
             (group_mul G (group_inv G (group_mul G y x))
                (group_mul G dw
                   ((asg:orbv_al^2^2->orbv_al^2^2) (group_mul G y x)))) =
            ph(group_mul G (group_inv G x) (group_mul G dw (asg x)))`
   (LABEL_TAC "finv") THENL
   [MAP_EVERY X_GEN_TAC [`t:orbv_al^2^2`; `x:orbv_al^2^2`] THEN STRIP_TAC THEN
    AP_TERM_TAC THEN MATCH_MP_TAC GROUP_TWISTED_CONJ_INVARIANT THEN
    USE_THEN "tsm" (MP_TAC o SPEC `t:orbv_al^2^2`) THEN
    ORBV_WITHOUT ["tsm"] (ASM_REWRITE_TAC[]) THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:orbv_al^2^2.
        x IN group_carrier G
        ==> ?z:orbv_al^2^2.
                z IN ts /\
                idele_norm l (ring_matrix_det (adele_ring l) z) =
                idele_norm l (ring_matrix_det (adele_ring l) x)`
   (LABEL_TAC "sur") THENL
   [X_GEN_TAC `x:orbv_al^2^2` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `da:orbv_al^2^2`;
      `x:orbv_al^2^2`] ORBV_UPPER_TORUS_NORM_SURJ) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL
   [`l:B ring`; `ts:orbv_al^2^2->bool`;
    `IMAGE (ring_matrix_map (adele_map (l:B ring)):B^2^2->orbv_al^2^2)
           (sigma_centralizer (general_linear_group l)
              (ring_matrix_map (sg:B->B)) (d:B^2^2))`;
    `nu2:(orbv_al^2^2)measure_space`; `alpha:real`; `beta:real`;
    `s:orbv_al^2^2->bool`; `dt:orbv_al^2^2->bool`;
    `\x:orbv_al^2^2.
        (ph:orbv_al^2^2->complex)
         (group_mul G (group_inv G x)
            (group_mul G dw ((asg:orbv_al^2^2->orbv_al^2^2) x)))`;
    `wt:orbv_al^2^2->real`] ORBV_UNFOLD_GENERAL)) THEN
  ASM_REWRITE_TAC[]);;
(* ------------------------------------------------------------------------- *)
(* The twisted conjugate with a central factor is invariant under the graph  *)
(* relation of the folding group: if g d = (sw d) s(g) and sz is central,    *)
(* then (g x)^-1 (((sw sz) d) s(g x)) = x^-1 ((sz d) s(x)).                  *)
(* ------------------------------------------------------------------------- *)

let GROUP_TWISTED_CONJ_GRAPH_INVARIANT = prove
 (`!(G:A group) (s:A->A) d sw sz gx x.
        group_homomorphism (G,G) s /\
        d IN group_carrier G /\ sw IN group_carrier G /\
        sz IN group_carrier G /\ gx IN group_carrier G /\
        x IN group_carrier G /\
        (!y. y IN group_carrier G ==> group_mul G sz y = group_mul G y sz) /\
        group_mul G gx d = group_mul G (group_mul G sw d) (s gx)
        ==> group_mul G (group_inv G (group_mul G gx x))
              (group_mul G (group_mul G (group_mul G sw sz) d)
                           (s (group_mul G gx x))) =
            group_mul G (group_inv G x)
              (group_mul G (group_mul G sz d) (s x))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC (fun th ->
    let cs = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (butlast(butlast cs)) THEN
    LABEL_TAC "cen" (ORBV_HIDE_EQ(el 5 cs)) THEN
    LABEL_TAC "rel" (ORBV_HIDE_EQ(el 6 cs)))) THEN
  SUBGOAL_THEN
   `(s:A->A) gx IN group_carrier G /\ s x IN group_carrier G`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  ABBREV_TAC `sg1:A = (s:A->A) gx` THEN ABBREV_TAC `sx1:A = (s:A->A) x` THEN
  TRANS_TAC EQ_TRANS
   `group_mul G (group_inv G x)
      (group_mul G (group_mul G (group_mul G (group_inv G gx) sw) sz)
                   (group_mul G d (group_mul G sg1 sx1))):A` THEN
  CONJ_TAC THENL [GROUP_TAC; ALL_TAC] THEN
  USE_THEN "cen" (MP_TAC o SPEC `group_mul G (group_inv G gx) sw:A` o
    REWRITE_RULE[]) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  TRANS_TAC EQ_TRANS
   `group_mul G (group_inv G x)
      (group_mul G sz
         (group_mul G
            (group_mul G (group_inv G gx)
               (group_mul G (group_mul G sw d) sg1)) sx1)):A` THEN
  CONJ_TAC THENL [GROUP_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul G (group_inv G gx) (group_mul G (group_mul G sw d) sg1) = d:A`
  SUBST1_TAC THENL
   [USE_THEN "rel" (MP_TAC o REWRITE_RULE[]) THEN GROUP_TAC;
    GROUP_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The upper kernel is invariant under the group gp of the folding: for      *)
(* (w,gq) in gp the twisted conjugate at (sg(w z), gq x) is the twisted      *)
(* conjugate at (sg(z), x).                                                  *)
(* ------------------------------------------------------------------------- *)

let ORBV_UPPER_PHI_INVARIANT = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) (d:B^2^2) tl gb gp w gq z x.
     number_field l /\ sg IN group_carrier(galois_group (k,l) h) /\
     d IN group_carrier(general_linear_group l) /\
     tl = sigma_centralizer (general_linear_group l) (ring_matrix_map sg) d /\
     gb = IMAGE (ring_matrix_map (adele_map l):B^2^2->orbv_al^2^2)
            {x | ?b t. ring_unit l b /\ t IN tl /\
                       x = ring_matrix_mul l (ring_matrix_scalar l b) t} /\
     gp = {(w,gq) | w IN principal_ideles l /\ gq IN gb /\
                   group_mul (general_linear_group(adele_ring l)) gq
                     (ring_matrix_map (adele_map l) d) =
                   group_mul (general_linear_group(adele_ring l))
                     (group_mul (general_linear_group(adele_ring l))
                        (ring_matrix_scalar (adele_ring l)
                           (adele_transport (l,l) sg w))
                        (ring_matrix_map (adele_map l) d))
                     (ring_matrix_map (adele_transport (l,l) sg) gq)} /\
     (w,gq) IN gp /\ ring_unit (adele_ring l) z /\
     x IN group_carrier(general_linear_group(adele_ring l))
     ==> group_mul (general_linear_group(adele_ring l))
           (group_inv (general_linear_group(adele_ring l))
              (group_mul (general_linear_group(adele_ring l)) gq x))
           (group_mul (general_linear_group(adele_ring l))
              (ring_matrix_mul (adele_ring l)
                 (ring_matrix_scalar (adele_ring l)
                    (adele_transport (l,l) sg (ring_mul (adele_ring l) w z)))
                 (ring_matrix_map (adele_map l) d))
              (ring_matrix_map (adele_transport (l,l) sg)
                 (group_mul (general_linear_group(adele_ring l)) gq x))) =
         group_mul (general_linear_group(adele_ring l))
           (group_inv (general_linear_group(adele_ring l)) x)
           (group_mul (general_linear_group(adele_ring l))
              (ring_matrix_mul (adele_ring l)
                 (ring_matrix_scalar (adele_ring l)
                    (adele_transport (l,l) sg z))
                 (ring_matrix_map (adele_map l) d))
              (ring_matrix_map (adele_transport (l,l) sg) x))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    MAP_EVERY (fun (n,th) -> LABEL_TAC n th)
     (zip ["nf"; "sgg"; "dg"; "tldef"; "gbdef"; "gpdef"; "mem"; "zu"; "xg"]
          [el 0 cs; el 1 cs; el 2 cs; ORBV_HIDE_EQ(el 3 cs);
           ORBV_HIDE_EQ(el 4 cs); ORBV_HIDE_EQ(el 5 cs); el 6 cs; el 7 cs;
           el 8 cs])) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `d:B^2^2`;
    `tl:B^2^2->bool`; `gb:orbv_al^2^2->bool`;
    `gp:orbv_al#orbv_al^2^2->bool`] ORBV_UPPER_GP_FACTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [USE_THEN "tldef" (ACCEPT_TAC o REWRITE_RULE[]);
      USE_THEN "gbdef" (ACCEPT_TAC o REWRITE_RULE[]);
      USE_THEN "gpdef" (ACCEPT_TAC o REWRITE_RULE[])];
    DISCH_THEN(fun th ->
      LABEL_TAC "gbs" (MATCH_MP SUBGROUP_OF_IMP_SUBSET (el 0 (CONJUNCTS th))))]
  THEN
  USE_THEN "mem" MP_TAC THEN
  USE_THEN "gpdef" (SUBST1_TAC o REWRITE_RULE[]) THEN
  REWRITE_TAC[IN_ELIM_PAIR_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "rel" o ORBV_HIDE_EQ))) THEN
  MP_TAC(ISPEC `l:B ring` PRINCIPAL_IDELES_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  REWRITE_TAC[UNIT_GROUP; SUBSET; IN_ELIM_THM] THEN
  DISCH_THEN(MP_TAC o SPEC `w:orbv_al`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`]
    ORBV_UPPER_SIGMA_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> let cs = CONJUNCTS th in
     MAP_EVERY (fun (n,th) -> LABEL_TAC n th)
      (zip ["trh"; "asgh"] [el 0 cs; el 1 cs])) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`]
    ORBV_UPPER_SCALAR_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> let cs = CONJUNCTS th in
     MAP_EVERY (fun (n,th) -> LABEL_TAC n th)
      (zip ["scc"; "scu"] [ORBV_HIDE_EQ(el 1 cs); el 3 cs])) THEN
  SUBGOAL_THEN
   `(ring_matrix_map (adele_map l) (d:B^2^2):orbv_al^2^2) IN
    group_carrier(general_linear_group(adele_ring l))`
   (LABEL_TAC "dA") THENL
   [SUBGOAL_THEN
     `group_homomorphism
        (general_linear_group l,
         general_linear_group(adele_ring l):(orbv_al^2^2)group)
        (ring_matrix_map (adele_map (l:B ring)))`
    MP_TAC THENL
     [MATCH_MP_TAC GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP THEN
      MATCH_MP_TAC RING_MONOMORPHISM_IMP_HOMOMORPHISM THEN
      MATCH_MP_TAC RING_MONOMORPHISM_ADELE_MAP THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN USE_THEN "dg" ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(gq:orbv_al^2^2) IN group_carrier(general_linear_group(adele_ring l))`
  ASSUME_TAC THENL
   [USE_THEN "gbs" MP_TAC THEN REWRITE_TAC[SUBSET] THEN
    DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `adele_transport (l,l) (sg:B->B) (ring_mul (adele_ring l) w z) =
    ring_mul (adele_ring l) (adele_transport (l,l) sg w)
                            (adele_transport (l,l) sg (z:orbv_al))`
  SUBST1_TAC THENL
   [USE_THEN "trh" MP_TAC THEN REWRITE_TAC[RING_HOMOMORPHISM] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
    CONJ_TAC THEN MATCH_MP_TAC RING_UNIT_IN_CARRIER THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `w1:orbv_al = adele_transport (l,l) (sg:B->B) w` THEN
  ABBREV_TAC `z1:orbv_al = adele_transport (l,l) (sg:B->B) z` THEN
  SUBGOAL_THEN
   `ring_unit (adele_ring l) (w1:orbv_al) /\
    ring_unit (adele_ring l) (z1:orbv_al)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["w1"; "z1"] THEN CONJ_TAC THEN
    USE_THEN "scu" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_scalar (adele_ring (l:B ring))
      (ring_mul (adele_ring l) w1 z1):orbv_al^2^2 =
    ring_matrix_mul (adele_ring l)
      (ring_matrix_scalar (adele_ring l) w1)
      (ring_matrix_scalar (adele_ring l) z1)`
  SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_MATRIX_SCALAR_MUL THEN
    CONJ_TAC THEN MATCH_MP_TAC RING_UNIT_IN_CARRIER THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[GSYM(CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP)))] THEN
  MATCH_MP_TAC GROUP_TWISTED_CONJ_GRAPH_INVARIANT THEN
  REWRITE_TAC[ETA_AX] THEN REPEAT CONJ_TAC THENL
   [USE_THEN "asgh" ACCEPT_TAC;
    USE_THEN "dA" ACCEPT_TAC;
    REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_SCALAR] THEN FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_SCALAR] THEN FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    USE_THEN "xg" ACCEPT_TAC;
    X_GEN_TAC `y:orbv_al^2^2` THEN DISCH_TAC THEN EXPAND_TAC "z1" THEN
    USE_THEN "scc" (MATCH_MP_TAC o REWRITE_RULE[]) THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    USE_THEN "rel" (ACCEPT_TAC o REWRITE_RULE[])]);;
(* ------------------------------------------------------------------------- *)
(* An exact domain D of a subgroup gam, cut by a set sl that is stable under *)
(* gam, is a fundamental domain for the measure restricted to sl.            *)
(* ------------------------------------------------------------------------- *)

let FUNDAMENTAL_DOMAIN_EXACT_INTER_STABLE = prove
 (`!(G:A group) (m:A measure_space) gam D sl.
        gam subgroup_of G /\
        D IN measure_sets m /\ sl IN measure_sets m /\
        sl SUBSET group_carrier G /\
        (!x. x IN group_carrier G
             ==> ?!y. y IN gam /\ group_mul G y x IN D) /\
        (!z x. z IN gam /\ x IN sl ==> group_mul G z x IN sl)
        ==> fundamental_domain gam (group_mul G) (restrict_measure m sl)
                               (D INTER sl)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (n,th) -> LABEL_TAC n th)
     (zip ["gs"; "dm"; "slm"; "slc"; "ex"; "st"] (CONJUNCTS th))) THEN
  SUBGOAL_THEN `(gam:A->bool) SUBSET group_carrier G` (LABEL_TAC "gc") THENL
   [MATCH_MP_TAC SUBGROUP_OF_IMP_SUBSET THEN USE_THEN "gs" ACCEPT_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC FUNDAMENTAL_DOMAIN_OF_EXACT THEN
  USE_THEN "slm" (fun th -> REWRITE_TAC[MATCH_MP RESTRICT_MEASURE th]) THEN
  REWRITE_TAC[IN_ELIM_THM; INTER_SUBSET; IN_INTER] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC MEASURE_SETS_INTER THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    USE_THEN "ex" (MP_TAC o SPEC `x:A`) THEN
    ANTS_TAC THENL
     [USE_THEN "slc" MP_TAC THEN REWRITE_TAC[SUBSET] THEN
      DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[EXISTS_UNIQUE_THM] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `z:A` THEN STRIP_TAC THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "st" MATCH_MP_TAC THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`z:A`; `w:A`; `x:A`; `y:A`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(z:A) IN group_carrier G /\ w IN group_carrier G /\
    x IN group_carrier G /\ y IN group_carrier G`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "gc" MP_TAC THEN USE_THEN "slc" MP_TAC THEN
    REWRITE_TAC[SUBSET] THEN REPEAT DISCH_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  USE_THEN "ex" (MP_TAC o SPEC `x:A`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`group_mul G (group_inv G w) z:A`; `group_id G:A`] o CONJUNCT2) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC IN_SUBGROUP_MUL THEN CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC IN_SUBGROUP_INV THEN
        CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC];
      SUBGOAL_THEN
       `group_mul G (group_mul G (group_inv G w) z) x = y:A`
      SUBST1_TAC THENL
       [UNDISCH_TAC `group_mul G z x = group_mul G w y:A` THEN GROUP_TAC;
        FIRST_ASSUM ACCEPT_TAC];
      MATCH_MP_TAC IN_SUBGROUP_ID THEN FIRST_ASSUM ACCEPT_TAC;
      ASM_SIMP_TAC[GROUP_MUL_LID]];
    GROUP_TAC]);;

(* The same without a stable set: an exact domain of a subgroup is a         *)
(* fundamental domain.                                                       *)

let FUNDAMENTAL_DOMAIN_OF_EXACT_SUBGROUP = prove
 (`!(G:A group) (m:A measure_space) gam D.
        gam subgroup_of G /\ measure_carrier m = group_carrier G /\
        D IN measure_sets m /\
        (!x. x IN group_carrier G
             ==> ?!y. y IN gam /\ group_mul G y x IN D)
        ==> fundamental_domain gam (group_mul G) m D`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (n,th) -> LABEL_TAC n th)
     (zip ["gs"; "mc"; "dm"; "ex"] (CONJUNCTS th))) THEN
  SUBGOAL_THEN `(gam:A->bool) SUBSET group_carrier G` (LABEL_TAC "gc") THENL
   [MATCH_MP_TAC SUBGROUP_OF_IMP_SUBSET THEN USE_THEN "gs" ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(D:A->bool) SUBSET group_carrier G` (LABEL_TAC "dc") THENL
   [USE_THEN "mc" (SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC MEASURE_SETS_SUBSET_CARRIER THEN USE_THEN "dm" ACCEPT_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC FUNDAMENTAL_DOMAIN_OF_EXACT THEN REPEAT CONJ_TAC THENL
   [USE_THEN "dm" ACCEPT_TAC;
    USE_THEN "mc" SUBST1_TAC THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    USE_THEN "ex" (MP_TAC o SPEC `x:A`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[EXISTS_UNIQUE_THM] THEN DISCH_THEN(ACCEPT_TAC o CONJUNCT1);
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`z:A`; `w:A`; `x:A`; `y:A`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(z:A) IN group_carrier G /\ w IN group_carrier G /\
    x IN group_carrier G /\ y IN group_carrier G`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "gc" MP_TAC THEN USE_THEN "dc" MP_TAC THEN
    REWRITE_TAC[SUBSET] THEN REPEAT DISCH_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  USE_THEN "ex" (MP_TAC o SPEC `x:A`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`group_mul G (group_inv G w) z:A`; `group_id G:A`] o CONJUNCT2) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC IN_SUBGROUP_MUL THEN CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC IN_SUBGROUP_INV THEN
        CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC];
      SUBGOAL_THEN
       `group_mul G (group_mul G (group_inv G w) z) x = y:A`
      SUBST1_TAC THENL
       [UNDISCH_TAC `group_mul G z x = group_mul G w y:A` THEN GROUP_TAC;
        FIRST_ASSUM ACCEPT_TAC];
      MATCH_MP_TAC IN_SUBGROUP_ID THEN FIRST_ASSUM ACCEPT_TAC;
      ASM_SIMP_TAC[GROUP_MUL_LID]];
    GROUP_TAC]);;
(* ------------------------------------------------------------------------- *)
(* Integrability on a product from the sections (Tonelli with the first      *)
(* variable outside): a measurable vector function whose sections have norm  *)
(* integrals b times the section integrals of an integrable function >= 0    *)
(* is integrable. The first lemma is the local lemma l112_integrable_of_norm *)
(* of FLT/measureusums.ml (same proof).                                      *)
(* ------------------------------------------------------------------------- *)

let ORBV_INTEGRABLE_OF_NORM = prove
 (`!(m:A measure_space) (f:A->real^N).
        measure_measurable m f /\ measure_real_integrable m (\x. norm(f x))
        ==> measure_integrable m f`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[measure_integrable] THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  MATCH_MP_TAC MEASURE_REAL_INTEGRABLE_COMPONENT_NORM THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`m:A measure_space`; `f:A->real^N`; `\y:real^N. lift(y$i)`]
    MEASURE_MEASURABLE_COMPOSE_CONTINUOUS) THEN
  ASM_REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN GEN_TAC THEN
  MATCH_MP_TAC CONTINUOUS_LIFT_COMPONENT_COMPOSE THEN
  REWRITE_TAC[CONTINUOUS_AT_ID]);;

let PROD_MEASURE_INTEGRABLE_OF_SECTIONS = prove
 (`!(m1:A measure_space) (m2:B measure_space) (f:A#B->real^N)
    (gr:A#B->real) b.
        sigma_finite_measure m1 /\ sigma_finite_measure m2 /\
        measure_measurable (prod_measure m1 m2) f /\
        measure_real_integrable (prod_measure m1 m2) gr /\
        (!q. q IN measure_carrier(prod_measure m1 m2) ==> &0 <= gr q) /\
        (!z. z IN measure_carrier m1
             ==> measure_real_integrable m2 (\x. norm(f(z,x))) /\
                 measure_real_integral m2 (\x. norm(f(z,x))) =
                 b * measure_real_integral m2 (\x. gr(z,x)))
        ==> measure_integrable (prod_measure m1 m2) f`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (n,th) -> LABEL_TAC n th)
     (zip ["sf1"; "sf2"; "fm"; "gi"; "gpos"; "sec"] (CONJUNCTS th))) THEN
  MATCH_MP_TAC ORBV_INTEGRABLE_OF_NORM THEN
  CONJ_TAC THENL [USE_THEN "fm" ACCEPT_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`m1:A measure_space`; `m2:B measure_space`;
                 `\q:A#B. norm((f:A#B->real^N) q)`] PROD_TONELLI) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "sf1" ACCEPT_TAC;
    USE_THEN "sf2" ACCEPT_TAC;
    MP_TAC(ISPECL [`prod_measure (m1:A measure_space) (m2:B measure_space)`;
                   `f:A#B->real^N`; `\y:real^N. lift(norm y)`]
      MEASURE_MEASURABLE_COMPOSE_CONTINUOUS) THEN
    ASM_REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN GEN_TAC THEN
    MATCH_MP_TAC CONTINUOUS_LIFT_NORM_COMPOSE THEN
    REWRITE_TAC[CONTINUOUS_AT_ID];
    REWRITE_TAC[NORM_POS_LE];
    MATCH_MP_TAC MEASURE_AE_TRIVIAL THEN X_GEN_TAC `z:A` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    USE_THEN "sec" (fun th ->
      FIRST_ASSUM(fun th2 -> ACCEPT_TAC(CONJUNCT1(MATCH_MP th th2))));
    MP_TAC(ISPECL
     [`m1:A measure_space`;
      `\z:A. b * measure_real_integral (m2:B measure_space)
                   (\x. (gr:A#B->real)(z,x))`;
      `\z:A. measure_real_integral (m2:B measure_space)
               (\x. norm((f:A#B->real^N)(z,x)))`]
      MEASURE_REAL_INTEGRAL_EQ_ON) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [X_GEN_TAC `z:A` THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN
      USE_THEN "sec" (fun th ->
        FIRST_ASSUM(fun th2 -> ACCEPT_TAC(CONJUNCT2(MATCH_MP th th2))));
      DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1)] THEN
    MP_TAC(ISPECL
     [`m1:A measure_space`;
      `\z:A. measure_real_integral (m2:B measure_space)
               (\x. (gr:A#B->real)(z,x))`; `b:real`]
      MEASURE_REAL_INTEGRAL_LMUL) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    MP_TAC(ISPECL [`m1:A measure_space`; `m2:B measure_space`;
                   `gr:A#B->real`] PROD_FUBINI_POS) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[]]);;

(* The restriction of a Borel function to a Borel rectangle.                 *)

let BOREL_MEASURABLE_MAP_CROSS_RESTRICT = prove
 (`!(topa:A topology) (topb:B topology) s t (f:A#B->complex).
        borel_in topa s /\ borel_in topb t /\
        borel_measurable_map (prod_topology topa topb,euclidean) f
        ==> borel_measurable_map (prod_topology topa topb,euclidean)
              (\q. if q IN s CROSS t then f q else vec 0)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\q. if q IN s CROSS t then (f:A#B->complex) q else vec 0) =
    (\q. (if FST q IN s then Cx(&1) else Cx(&0)) *
         ((if SND q IN t then Cx(&1) else Cx(&0)) * f q))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM; IN_CROSS; FST; SND] THEN
    MAP_EVERY X_GEN_TAC [`z:A`; `x:B`] THEN
    ASM_CASES_TAC `(z:A) IN s` THEN ASM_CASES_TAC `(x:B) IN t` THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_LID; COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO;
                    COMPLEX_VEC_0];
    ALL_TAC] THEN
  MATCH_MP_TAC BOREL_MEASURABLE_MAP_COMPLEX_MUL THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`topa:A topology`; `topb:B topology`; `euclidean:(complex)topology`;
      `\z:A. if z IN s then Cx(&1) else Cx(&0)`]
      BOREL_MEASURABLE_MAP_FST_COMPOSE) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC BOREL_MEASURABLE_MAP_COND_CONST THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC BOREL_MEASURABLE_MAP_COMPLEX_MUL THEN CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`topa:A topology`; `topb:B topology`; `euclidean:(complex)topology`;
        `\x:B. if x IN t then Cx(&1) else Cx(&0)`]
        BOREL_MEASURABLE_MAP_SND_COMPOSE) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      MATCH_MP_TAC BOREL_MEASURABLE_MAP_COND_CONST THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[ETA_AX]]]);;
(* ------------------------------------------------------------------------- *)
(* The folded form of the upper term of one class: with om the domain of     *)
(* ORBV_UPPER_DOMAIN_P1, nu2 a Haar measure of the adelic twisted            *)
(* centralizer T' of dA, dt a fundamental domain of the rational twisted     *)
(* centralizer in T' with a band of finite measure: the upper term is (the   *)
(* band) times the integral over om of xil(z) times the twisted orbital      *)
(* integral at sg(z) d written with one weight wt. (PROD_FUNDAMENTAL_DOMAIN_ *)
(* FOLD for the group gp, ORBV_UPPER_UNFOLD_Z for every z, PROD_TONELLI.)    *)
(* ------------------------------------------------------------------------- *)

let ORBV_UPPER_FOLDED = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) nuzl xil alpha beta om
    (c:A^2^2) (d:B^2^2) (ph:orbv_al^2^2->complex) dl nu2 dt.
     cbd_cyclic_extension (k,l) h sg /\ real_infinite_places l = {} /\
     cbd_arch_kind (k,l) h /\
     haar_measure (unit_group (adele_ring l)) (idele_topology l) nuzl /\
     hecke_character l xil /\
     borel_in (idele_topology l) om /\
     (!z. ring_unit (adele_ring l) z
          ==> ?c. ring_unit l c /\ algebra_norm (k,l) h c = ring_1 k /\
                  ring_mul (adele_ring l) (adele_map l c) z IN om) /\
     (!c z. ring_unit l c /\ algebra_norm (k,l) h c = ring_1 k /\
            z IN om /\ ring_mul (adele_ring l) (adele_map l c) z IN om
            ==> adele_map l c = ring_1 (adele_ring l)) /\
     (!cs. compact_in (general_linear_topology (adele_ring l) (adele_topology
       l)) cs
           ==> ?cz. compact_in (idele_topology l) cz /\
                    !x z. x IN group_carrier (general_linear_group(adele_ring
                      l)) /\ z IN om /\ (group_mul
                      (general_linear_group(adele_ring l)) (group_inv
                      (general_linear_group(adele_ring l)) x) (group_mul
                      (general_linear_group(adele_ring l)) (ring_matrix_mul
                      (adele_ring l) (ring_matrix_scalar (adele_ring l)
                      (adele_transport (l,l) sg z)) (ring_matrix_map
                      (adele_map l) d:orbv_al^2^2)) ((ring_matrix_map
                      (adele_transport (l,l) sg)) x))) IN cs
                          ==> z IN cz) /\
     c IN gl2_elliptic_cell k /\
     d IN group_carrier(general_linear_group l) /\
     is_norm_rep (k,l) h sg c d /\
     continuous_map ((general_linear_topology (adele_ring l) (adele_topology
       l)),euclidean) ph /\
     (?cs. compact_in (general_linear_topology (adele_ring l) (adele_topology
       l)) cs /\ !x. ~(x IN cs) ==> ph x = Cx(&0)) /\
     dl SUBSET (det_norm_slab l alpha beta) /\
     fundamental_domain (IMAGE (ring_matrix_map (adele_map l)) {x | ?b t.
       ring_unit l b /\ t IN (sigma_centralizer (general_linear_group l)
       (ring_matrix_map sg) d) /\ x = ring_matrix_mul l (ring_matrix_scalar l
       b) t}) (\a x. ring_matrix_mul (adele_ring l) a x)
       (restrict_measure (@m. haar_measure (general_linear_group(adele_ring
         l)) (general_linear_topology (adele_ring l) (adele_topology l)) m)
         (det_norm_slab l alpha beta)) dl /\
     haar_measure (subgroup_generated (general_linear_group(adele_ring l))
       (sigma_centralizer (general_linear_group(adele_ring l))
       (ring_matrix_map (adele_transport (l,l) sg)) (ring_matrix_map
       (adele_map l) d:orbv_al^2^2))) (subtopology (general_linear_topology
       (adele_ring l) (adele_topology l)) (sigma_centralizer
       (general_linear_group(adele_ring l)) (ring_matrix_map (adele_transport
       (l,l) sg)) (ring_matrix_map (adele_map l) d:orbv_al^2^2))) nu2 /\
     fundamental_domain (IMAGE (ring_matrix_map (adele_map l))
       (sigma_centralizer (general_linear_group l) (ring_matrix_map sg) d))
       (group_mul (general_linear_group(adele_ring l))) nu2 dt /\
     (dt INTER {t | t IN (sigma_centralizer (general_linear_group(adele_ring
       l)) (ring_matrix_map (adele_transport (l,l) sg)) (ring_matrix_map
       (adele_map l) d:orbv_al^2^2)) /\ alpha <= idele_norm l (ring_matrix_det
       (adele_ring l) t) /\ idele_norm l (ring_matrix_det (adele_ring l) t) <=
       beta}) IN measure_finite nu2
     ==> ?wt. (!x. &0 <= wt x) /\
              continuous_map ((general_linear_topology (adele_ring l)
                (adele_topology l)),euclideanreal) wt /\
              (?kw. compact_in (general_linear_topology (adele_ring l)
                (adele_topology l)) kw /\ !x. ~(x IN kw) ==> wt x = &0) /\
              (!z x. z IN om /\ x IN group_carrier
                (general_linear_group(adele_ring l)) /\
                     ~(ph (group_mul (general_linear_group(adele_ring l))
                       (group_inv (general_linear_group(adele_ring l)) x)
                       (group_mul (general_linear_group(adele_ring l))
                       (ring_matrix_mul (adele_ring l) (ring_matrix_scalar
                       (adele_ring l) (adele_transport (l,l) sg z))
                       (ring_matrix_map (adele_map l) d:orbv_al^2^2))
                       ((ring_matrix_map (adele_transport (l,l) sg)) x))) =
                       Cx(&0))
                     ==> measure_real_integral nu2
                          (\t. wt(group_mul (general_linear_group(adele_ring
                            l)) t x)) = &1) /\
              measure_integral (restrict_measure (@m. haar_measure
                (general_linear_group(adele_ring l)) (general_linear_topology
                (adele_ring l) (adele_topology l)) m) dl)
               (\x. measure_integral nuzl (\z. xil z * ph (ring_matrix_mul
                 (adele_ring l) (ring_matrix_mul (adele_ring l) (group_inv
                 (general_linear_group(adele_ring l)) x) (ring_matrix_map
                 (adele_map l) d:orbv_al^2^2)) (sigma_adelic_act l sg
                 (ring_matrix_mul (adele_ring l) (ring_matrix_scalar
                 (adele_ring l) z) x))))) =
              Cx(measure_value nu2 (dt INTER {t | t IN (sigma_centralizer
                (general_linear_group(adele_ring l)) (ring_matrix_map
                (adele_transport (l,l) sg)) (ring_matrix_map (adele_map l)
                d:orbv_al^2^2)) /\ alpha <= idele_norm l (ring_matrix_det
                (adele_ring l) t) /\ idele_norm l (ring_matrix_det (adele_ring
                l) t) <= beta})) *
              measure_integral (restrict_measure nuzl om)
               (\z. xil z *
                    measure_integral (@m. haar_measure
                      (general_linear_group(adele_ring l))
                      (general_linear_topology (adele_ring l) (adele_topology
                      l)) m) (\x. ph (group_mul
                      (general_linear_group(adele_ring l)) (group_inv
                      (general_linear_group(adele_ring l)) x) (group_mul
                      (general_linear_group(adele_ring l)) (ring_matrix_mul
                      (adele_ring l) (ring_matrix_scalar (adele_ring l)
                      (adele_transport (l,l) sg z)) (ring_matrix_map
                      (adele_map l) d:orbv_al^2^2)) ((ring_matrix_map
                      (adele_transport (l,l) sg)) x))) * Cx(wt x)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (n,th) -> LABEL_TAC n th)
     (zip ["cyc"; "nr"; "ak"; "hnz"; "hx"; "omb"; "ome"; "omu"; "omc";
           "cell"; "dg"; "nrep"; "phc"; "phs"; "dls"; "fdl0"; "hnu"; "fdt";
           "bfin"] (CONJUNCTS th))) THEN
  USE_THEN "cyc" (STRIP_ASSUME_TAC o REWRITE_RULE[cbd_cyclic_extension]) THEN
  USE_THEN "hx" (fun th ->
    let cs = CONJUNCTS(REWRITE_RULE[hecke_character] th) in
    MAP_EVERY (fun (n,th) -> LABEL_TAC n th) (zip ["xh"; "xp"; "xc"] cs)) THEN
  MP_TAC(ISPEC `l:B ring` ORBV_ADELE_GL2_FACTS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> let cs = CONJUNCTS th in
     MAP_EVERY ASSUME_TAC [el 0 cs; el 1 cs; el 2 cs; el 3 cs; el 4 cs]) THEN
  USE_THEN "phs" (X_CHOOSE_THEN `cs:orbv_al^2^2->bool`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "phz"))) THEN
  USE_THEN "omc" (MP_TAC o SPEC `cs:orbv_al^2^2->bool`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `cz:orbv_al->bool`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "czp"))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `c:A^2^2`; `d:B^2^2`;
    `cz:orbv_al->bool`; `cs:orbv_al^2^2->bool`;
    `nu2:(orbv_al^2^2)measure_space`] ORBV_UPPER_WEIGHT) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ri")
   (X_CHOOSE_THEN `wt:orbv_al^2^2->real` (fun th ->
      let cs = CONJUNCTS th in
      MAP_EVERY (fun (n,th) -> LABEL_TAC n th)
       (zip ["wc"; "wk"; "wpos"; "wone"] cs)))) THEN
  EXISTS_TAC `wt:orbv_al^2^2->real` THEN
  CONJ_TAC THENL [USE_THEN "wpos" ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [USE_THEN "wc" ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [USE_THEN "wk" ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!z x. z IN om /\ x IN group_carrier (general_linear_group(adele_ring l))
     /\ ~(ph (group_mul (general_linear_group(adele_ring l)) (group_inv
     (general_linear_group(adele_ring l)) x) (group_mul
     (general_linear_group(adele_ring l)) (ring_matrix_mul (adele_ring l)
     (ring_matrix_scalar (adele_ring l) (adele_transport (l,l) sg z))
     (ring_matrix_map (adele_map l) d:orbv_al^2^2)) ((ring_matrix_map
     (adele_transport (l,l) sg)) x))) = Cx(&0))
          ==> measure_real_integral nu2 (\t. wt(group_mul
            (general_linear_group(adele_ring l)) t x)) = &1`
   (LABEL_TAC "wz") THENL
   [MAP_EVERY X_GEN_TAC [`z:orbv_al`; `x:orbv_al^2^2`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(group_mul (general_linear_group(adele_ring l)) (group_inv
      (general_linear_group(adele_ring l)) x) (group_mul
      (general_linear_group(adele_ring l)) (ring_matrix_mul (adele_ring l)
      (ring_matrix_scalar (adele_ring l) (adele_transport (l,l) sg z))
      (ring_matrix_map (adele_map l) d:orbv_al^2^2)) ((ring_matrix_map
      (adele_transport (l,l) sg)) x))) IN cs` ASSUME_TAC THENL
     [USE_THEN "phz" (MP_TAC o SPEC `(group_mul
       (general_linear_group(adele_ring l)) (group_inv
       (general_linear_group(adele_ring l)) x) (group_mul
       (general_linear_group(adele_ring l)) (ring_matrix_mul (adele_ring l)
       (ring_matrix_scalar (adele_ring l) (adele_transport (l,l) sg z))
       (ring_matrix_map (adele_map l) d:orbv_al^2^2)) ((ring_matrix_map
       (adele_transport (l,l) sg)) x)))`) THEN
      ORBV_WITHOUT ["phz"] (ASM_REWRITE_TAC[]);
      ALL_TAC] THEN
    USE_THEN "wone" MATCH_MP_TAC THEN EXISTS_TAC `z:orbv_al` THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "czp" MATCH_MP_TAC THEN EXISTS_TAC `x:orbv_al^2^2` THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  CONJ_TAC THENL [USE_THEN "wz" ACCEPT_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `d:B^2^2`]
    ORBV_UPPER_RATIONAL_GROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "tlsub" o el 1 o CONJUNCTS) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `d:B^2^2`]
    ORBV_UPPER_RATIONAL_TORUS_SUBSET) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(LABEL_TAC "ghs")] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`]
    ORBV_UPPER_SIGMA_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> let cs = CONJUNCTS th in
     MAP_EVERY (fun (n,th) -> LABEL_TAC n th)
      (zip ["asgh"; "asgc"] [el 1 cs; el 2 cs])) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`]
    ORBV_UPPER_SCALAR_FACTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "scu" o el 3 o CONJUNCTS) THEN
  MP_TAC(ISPECL
   [`unit_group(adele_ring (l:B ring))`; `idele_topology (l:B ring)`;
    `nuzl:(orbv_al)measure_space`] HAAR_MEASURE_BASIC_FACTS) THEN
  ASM_SIMP_TAC[SECOND_COUNTABLE_IDELE_TOPOLOGY] THEN
  DISCH_THEN(fun th -> let cs = CONJUNCTS th in
     MAP_EVERY (fun (n,th) -> LABEL_TAC n th)
      (zip ["zc1"; "zc2"; "zc3"; "zb"; "zk"; "zsf"] cs)) THEN
  ABBREV_TAC
   `G = general_linear_group(adele_ring (l:B ring)):(orbv_al^2^2)group` THEN
  ABBREV_TAC
   `top = general_linear_topology (adele_ring (l:B ring)) (adele_topology l)
          :(orbv_al^2^2)topology` THEN
  ABBREV_TAC
   `asg = ring_matrix_map (adele_transport (l:B ring,l) sg)
          :orbv_al^2^2->orbv_al^2^2` THEN
  ABBREV_TAC
   `da:orbv_al^2^2 = ring_matrix_map (adele_map (l:B ring)) (d:B^2^2)` THEN
  ABBREV_TAC
   `ml = (@m:(orbv_al^2^2)measure_space. haar_measure G top m)` THEN
  ABBREV_TAC `sl = det_norm_slab (l:B ring) alpha beta` THEN
  ABBREV_TAC
   `tl = sigma_centralizer (general_linear_group l)
           (ring_matrix_map (sg:B->B)) (d:B^2^2)` THEN
  ABBREV_TAC
   `gaml = IMAGE (ring_matrix_map (adele_map (l:B ring)):B^2^2->orbv_al^2^2)
                 tl` THEN
  ABBREV_TAC
   `ts = sigma_centralizer G (asg:orbv_al^2^2->orbv_al^2^2) da` THEN
  ABBREV_TAC
   `bs = {t:orbv_al^2^2 |
            t IN ts /\
            alpha <= idele_norm (l:B ring)
                       (ring_matrix_det (adele_ring l) t) /\
            idele_norm l (ring_matrix_det (adele_ring l) t) <= beta}` THEN
  MP_TAC(ISPECL [`G:(orbv_al^2^2)group`; `top:(orbv_al^2^2)topology`;
                 `ml:(orbv_al^2^2)measure_space`] HAAR_MEASURE_BASIC_FACTS)
                   THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> let cs = CONJUNCTS th in
     MAP_EVERY (fun (n,th) -> LABEL_TAC n th)
      (zip ["gc1"; "gc2"; "gc3"; "gb"; "gk"; "gsf"] cs)) THEN
  MP_TAC(ISPECL [`l:B ring`; `tl:B^2^2->bool`]
    ORBV_RATIONAL_SUBGROUP_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> let cs = CONJUNCTS th in
     MAP_EVERY (fun (n,th) -> LABEL_TAC n th)
      (zip ["rath"; "gsub"; "gcnt"; "gdis"; "gn1"] cs)) THEN
  MP_TAC(ISPECL
   [`G:(orbv_al^2^2)group`; `top:(orbv_al^2^2)topology`;
    `gaml:orbv_al^2^2->bool`]
    EXACT_FUNDAMENTAL_DOMAIN_DISCRETE_SUBGROUP_COMPACT) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `d0:orbv_al^2^2->bool` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "d0ex") (K ALL_TAC)))) THEN
  MP_TAC(ISPECL [`l:B ring`; `alpha:real`; `beta:real`;
                 `ml:(orbv_al^2^2)measure_space`]
    DET_NORM_SLAB_HAAR_MEASURABLE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "slm") THEN
  SUBGOAL_THEN `!x:orbv_al^2^2. x IN sl ==> x IN group_carrier G`
   (LABEL_TAC "slcar") THENL
   [EXPAND_TAC "sl" THEN REWRITE_TAC[det_norm_slab; IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPEC `l:B ring` ORBV_IDELE_NORM_DET_FACTS) THEN ASM_REWRITE_TAC[]
    THEN
  DISCH_THEN(LABEL_TAC "nmul" o CONJUNCT1) THEN
  SUBGOAL_THEN
   `!z x:orbv_al^2^2.
        z IN group_carrier G /\
        idele_norm l (ring_matrix_det (adele_ring l) z) = &1 /\
        x IN group_carrier G
        ==> (group_mul G z x IN sl <=> x IN sl)`
   (LABEL_TAC "slst") THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "sl" THEN
    REWRITE_TAC[det_norm_slab; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[GROUP_MUL; REAL_MUL_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN `(gaml:orbv_al^2^2->bool) SUBSET group_carrier G`
   (LABEL_TAC "gcar") THENL
   [MATCH_MP_TAC SUBGROUP_OF_IMP_SUBSET THEN USE_THEN "gsub" ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`G:(orbv_al^2^2)group`; `ml:(orbv_al^2^2)measure_space`;
    `gaml:orbv_al^2^2->bool`; `d0:orbv_al^2^2->bool`;
    `sl:orbv_al^2^2->bool`] FUNDAMENTAL_DOMAIN_EXACT_INTER_STABLE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "gsub" ACCEPT_TAC;
      USE_THEN "gb" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "slm" ACCEPT_TAC;
      REWRITE_TAC[SUBSET] THEN USE_THEN "slcar" ACCEPT_TAC;
      USE_THEN "d0ex" ACCEPT_TAC;
      MAP_EVERY X_GEN_TAC [`z:orbv_al^2^2`; `x:orbv_al^2^2`] THEN
      STRIP_TAC THEN
      USE_THEN "slst" (MP_TAC o SPECL [`z:orbv_al^2^2`; `x:orbv_al^2^2`]) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THENL
         [USE_THEN "gcar" MP_TAC THEN REWRITE_TAC[SUBSET] THEN
          DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
          USE_THEN "gn1" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
          USE_THEN "slcar" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
        DISCH_THEN SUBST1_TAC THEN FIRST_ASSUM ACCEPT_TAC]];
    DISCH_THEN(LABEL_TAC "fd0s")] THEN
  SUBGOAL_THEN
   `fundamental_domain gaml (\a x. ring_matrix_mul (adele_ring l) a x)
      (restrict_measure ml sl) ((d0:orbv_al^2^2->bool) INTER sl)`
   (LABEL_TAC "fd0r") THENL
   [USE_THEN "fd0s" MP_TAC THEN EXPAND_TAC "G" THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP; ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN `!z:orbv_al. z IN om ==> ring_unit (adele_ring (l:B ring)) z`
   (LABEL_TAC "omun") THENL
   [MP_TAC(ISPECL [`idele_topology (l:B ring)`; `om:orbv_al->bool`]
      BOREL_IN_SUBSET_TOPSPACE) THEN
    ASM_SIMP_TAC[TOPSPACE_IDELE_TOPOLOGY; SUBSET; IN_ELIM_THM] THEN
    REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!ph2:orbv_al^2^2->complex.
      continuous_map (top,euclidean) ph2 /\
      (!y. (ph:orbv_al^2^2->complex) y = Cx(&0) ==> ph2 y = Cx(&0))
      ==> !z:orbv_al.
            z IN om
            ==> measure_integral (restrict_measure ml (d0 INTER sl))
                 (\x. ph2 (group_mul G (group_inv G (x:orbv_al^2^2))
                   (group_mul G (ring_matrix_mul (adele_ring l)
                   (ring_matrix_scalar (adele_ring l) (adele_transport (l,l)
                   sg z)) da) (asg x)))) =
                Cx(measure_value (nu2:(orbv_al^2^2)measure_space)
                     (dt INTER bs)) *
                measure_integral ml (\x. ph2 (group_mul G (group_inv G
                  (x:orbv_al^2^2)) (group_mul G (ring_matrix_mul (adele_ring
                  l) (ring_matrix_scalar (adele_ring l) (adele_transport (l,l)
                  sg z)) da) (asg x))) * Cx(wt x)) /\
                measure_real_integrable (restrict_measure ml (d0 INTER sl))
                 (\x. norm(ph2 (group_mul G (group_inv G (x:orbv_al^2^2))
                   (group_mul G (ring_matrix_mul (adele_ring l)
                   (ring_matrix_scalar (adele_ring l) (adele_transport (l,l)
                   sg z)) da) (asg x)))))`
   (LABEL_TAC "uzg") THENL
   [X_GEN_TAC `ph2:orbv_al^2^2->complex` THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "p2c") (LABEL_TAC "p2z")) THEN
    X_GEN_TAC `z:orbv_al` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_unit (adele_ring l) (adele_transport (l:B ring,l) sg z)`
    ASSUME_TAC THENL
     [USE_THEN "scu" MATCH_MP_TAC THEN USE_THEN "omun" MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `c:A^2^2`; `d:B^2^2`;
      `nu2:(orbv_al^2^2)measure_space`; `alpha:real`; `beta:real`;
      `(d0:orbv_al^2^2->bool) INTER sl`; `dt:orbv_al^2^2->bool`;
      `ph2:orbv_al^2^2->complex`; `wt:orbv_al^2^2->real`;
      `adele_transport (l:B ring,l) sg (z:orbv_al)`]
      ORBV_UPPER_UNFOLD_Z) THEN
    ASM_REWRITE_TAC[INTER_SUBSET] THEN
    ANTS_TAC THENL
     [X_GEN_TAC `x:orbv_al^2^2` THEN STRIP_TAC THEN
      USE_THEN "wz" MATCH_MP_TAC THEN EXISTS_TAC `z:orbv_al` THEN
      REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC;
        DISCH_THEN(fun th -> USE_THEN "p2z" (MP_TAC o C MATCH_MP th)) THEN
        ASM_REWRITE_TAC[]];
      SIMP_TAC[]];
    ALL_TAC] THEN
  USE_THEN "uzg" (MP_TAC o SPEC `ph:orbv_al^2^2->complex`) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [USE_THEN "phc" ACCEPT_TAC; REWRITE_TAC[]];
    DISCH_THEN(LABEL_TAC "uz")] THEN
  USE_THEN "uzg" (MP_TAC o SPEC
   `\y:orbv_al^2^2. Cx(norm((ph:orbv_al^2^2->complex) y))`) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_MAP_CX THEN
      MATCH_MP_TAC CONTINUOUS_MAP_NORM THEN USE_THEN "phc" ACCEPT_TAC;
      GEN_TAC THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[COMPLEX_NORM_CX; REAL_ABS_NUM]];
    REWRITE_TAC[GSYM CX_MUL; MEASURE_INTEGRAL_CX; CX_INJ; COMPLEX_NORM_CX;
                REAL_ABS_NORM] THEN
    DISCH_THEN(LABEL_TAC "uz2")] THEN
  ABBREV_TAC
   `gb = IMAGE (ring_matrix_map (adele_map (l:B ring)):B^2^2->orbv_al^2^2)
               {x | ?b t. ring_unit l b /\ t IN tl /\
                          x = ring_matrix_mul l (ring_matrix_scalar l b) t}`
  THEN
  ABBREV_TAC
   `gp = {(w:orbv_al,gq:orbv_al^2^2) |
            w IN principal_ideles (l:B ring) /\ gq IN gb /\
            group_mul G gq da =
            group_mul G
              (group_mul G
                 (ring_matrix_scalar (adele_ring l)
                    (adele_transport (l,l) sg w)) da)
              (asg gq)}` THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `d:B^2^2`;
    `tl:B^2^2->bool`; `gb:orbv_al^2^2->bool`;
    `gp:orbv_al#orbv_al^2^2->bool`] ORBV_UPPER_GP_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> let cs = CONJUNCTS th in
     MAP_EVERY (fun (n,th) -> LABEL_TAC n th)
      (zip ["bsub"; "bcnt"; "bdis"; "bn1"; "psub"; "pcnt"; "pinj"; "psnd";
            "pker"] cs)) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `d:B^2^2`;
    `tl:B^2^2->bool`; `gb:orbv_al^2^2->bool`;
    `gp:orbv_al#orbv_al^2^2->bool`] ORBV_UPPER_GP_FST) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "pfst") THEN
  SUBGOAL_THEN `(gb:orbv_al^2^2->bool) SUBSET group_carrier G`
   (LABEL_TAC "bcar") THENL
   [MATCH_MP_TAC SUBGROUP_OF_IMP_SUBSET THEN USE_THEN "bsub" ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`G:(orbv_al^2^2)group`; `top:(orbv_al^2^2)topology`;
    `ml:(orbv_al^2^2)measure_space`; `gb:orbv_al^2^2->bool`;
    `sl:orbv_al^2^2->bool`; `dl:orbv_al^2^2->bool`]
    FUNDAMENTAL_DOMAIN_EXTEND_INVARIANT_SUBSET) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "bsub" ACCEPT_TAC;
      USE_THEN "bdis" ACCEPT_TAC;
      USE_THEN "slm" ACCEPT_TAC;
      MAP_EVERY X_GEN_TAC [`z:orbv_al^2^2`; `x:orbv_al^2^2`] THEN
      STRIP_TAC THEN
      USE_THEN "slst" (MP_TAC o SPECL [`z:orbv_al^2^2`; `x:orbv_al^2^2`]) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THENL
         [USE_THEN "bcar" MP_TAC THEN REWRITE_TAC[SUBSET] THEN
          DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
          USE_THEN "bn1" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
          USE_THEN "slcar" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
        DISCH_THEN SUBST1_TAC THEN FIRST_ASSUM ACCEPT_TAC];
      USE_THEN "dls" ACCEPT_TAC;
      USE_THEN "fdl0" MP_TAC THEN EXPAND_TAC "G" THEN
      REWRITE_TAC[GENERAL_LINEAR_GROUP; ETA_AX]];
    DISCH_THEN(X_CHOOSE_THEN `dl0:orbv_al^2^2->bool`
      (CONJUNCTS_THEN2 (LABEL_TAC "fdl") (LABEL_TAC "dl0s")))] THEN
  USE_THEN "pker" (fun th ->
    LABEL_TAC "pk"
     (REWRITE_RULE[IN_ELIM_THM] (GEN_REWRITE_RULE I [EXTENSION] th))) THEN
  SUBGOAL_THEN
   `!z:orbv_al.
        z IN group_carrier (unit_group (adele_ring (l:B ring)))
        ==> ?u v. (u,v) IN (gp:orbv_al#orbv_al^2^2->bool) /\
                  group_mul (unit_group (adele_ring l)) u z IN om`
   (LABEL_TAC "fe1") THENL
   [X_GEN_TAC `z:orbv_al` THEN REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN
    DISCH_TAC THEN USE_THEN "ome" (MP_TAC o SPEC `z:orbv_al`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `c1:B` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `d:B^2^2`;
      `tl:B^2^2->bool`; `gb:orbv_al^2^2->bool`;
      `gp:orbv_al#orbv_al^2^2->bool`; `c1:B`] ORBV_UPPER_GP_NORM_ONE) THEN
    ORBV_WITHOUT ["pfst"] (ASM_REWRITE_TAC[]) THEN REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `p:orbv_al#orbv_al^2^2`
      (CONJUNCTS_THEN2 (LABEL_TAC "cp") ASSUME_TAC)) THEN
    MAP_EVERY EXISTS_TAC
     [`FST(p:orbv_al#orbv_al^2^2)`; `SND(p:orbv_al#orbv_al^2^2)`] THEN
    REWRITE_TAC[PAIR] THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REMOVE_THEN "cp" (SUBST1_TAC o SYM) THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u v z:orbv_al.
        (u,v) IN (gp:orbv_al#orbv_al^2^2->bool) /\ z IN om /\
        group_mul (unit_group (adele_ring l)) u z IN om
        ==> u = group_id (unit_group (adele_ring (l:B ring)))`
   (LABEL_TAC "fu1") THENL
   [REWRITE_TAC[UNIT_GROUP] THEN
    MAP_EVERY X_GEN_TAC [`u:orbv_al`; `v:orbv_al^2^2`; `z:orbv_al`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `(u:orbv_al) IN IMAGE FST (gp:orbv_al#orbv_al^2^2->bool)`
    MP_TAC THENL
     [REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `(u:orbv_al,v:orbv_al^2^2)` THEN
      REWRITE_TAC[] THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    USE_THEN "pfst" (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `c1:B`
      (CONJUNCTS_THEN2 SUBST_ALL_TAC STRIP_ASSUME_TAC)) THEN
    USE_THEN "omu" MATCH_MP_TAC THEN EXISTS_TAC `z:orbv_al` THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:orbv_al^2^2.
        x IN group_carrier G
        ==> ?v. (group_id (unit_group (adele_ring (l:B ring))),v) IN
                (gp:orbv_al#orbv_al^2^2->bool) /\
                group_mul G v x IN d0`
   (LABEL_TAC "fe2") THENL
   [X_GEN_TAC `x:orbv_al^2^2` THEN DISCH_TAC THEN
    USE_THEN "d0ex" (MP_TAC o SPEC `x:orbv_al^2^2`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[EXISTS_UNIQUE_THM] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `v:orbv_al^2^2` THEN
    REWRITE_TAC[UNIT_GROUP] THEN
    USE_THEN "pk" (fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!v x:orbv_al^2^2.
        (group_id (unit_group (adele_ring (l:B ring))),v) IN
        (gp:orbv_al#orbv_al^2^2->bool) /\
        x IN d0 /\ group_mul G v x IN d0
        ==> v = group_id G`
   (LABEL_TAC "fu2") THENL
   [REWRITE_TAC[UNIT_GROUP] THEN
    USE_THEN "pk" (fun th -> REWRITE_TAC[th]) THEN
    MAP_EVERY X_GEN_TAC [`v:orbv_al^2^2`; `x:orbv_al^2^2`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(x:orbv_al^2^2) IN group_carrier G` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`top:(orbv_al^2^2)topology`; `d0:orbv_al^2^2->bool`]
        BOREL_IN_SUBSET_TOPSPACE) THEN
      ASM_REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    USE_THEN "d0ex" (MP_TAC o SPEC `x:orbv_al^2^2`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
    DISCH_THEN(MP_TAC o SPECL [`v:orbv_al^2^2`; `group_id G:orbv_al^2^2`] o
      CONJUNCT2) THEN
    ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC IN_SUBGROUP_ID THEN USE_THEN "gsub" ACCEPT_TAC;
      ASM_SIMP_TAC[GROUP_MUL_LID]];
    ALL_TAC] THEN
  SUBGOAL_THEN `borel_in top (sl:orbv_al^2^2->bool)` (LABEL_TAC "slb") THENL
   [SUBGOAL_THEN
     `(sl:orbv_al^2^2->bool) =
      {gx | gx IN topspace top /\
            idele_norm l (ring_matrix_det (adele_ring l) gx) IN
            real_interval[alpha,beta]}`
    SUBST1_TAC THENL
     [EXPAND_TAC "sl" THEN
      REWRITE_TAC[det_norm_slab; EXTENSION; IN_ELIM_THM; IN_REAL_INTERVAL] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC CLOSED_IMP_BOREL_IN THEN
    MATCH_MP_TAC CLOSED_IN_CONTINUOUS_MAP_PREIMAGE THEN
    EXISTS_TAC `euclideanreal` THEN
    REWRITE_TAC[GSYM REAL_CLOSED_IN; REAL_CLOSED_REAL_INTERVAL] THEN
    MP_TAC(ISPEC `l:B ring` CONTINUOUS_MAP_IDELE_NORM_DET) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(da:orbv_al^2^2) IN group_carrier G` (LABEL_TAC "dA") THENL
   [EXPAND_TAC "da" THEN USE_THEN "rath" MP_TAC THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN USE_THEN "dg" ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `da:orbv_al^2^2`;
    `ph:orbv_al^2^2->complex`] ORBV_UPPER_KERNEL_CONTINUOUS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "kc") THEN
  ABBREV_TAC
   `kf = \p:orbv_al#orbv_al^2^2.
            if SND p IN sl
            then (xil:orbv_al->complex) (FST p) *
                 (ph:orbv_al^2^2->complex) (group_mul G (group_inv G ((SND
                   p):orbv_al^2^2)) (group_mul G (ring_matrix_mul (adele_ring
                   l) (ring_matrix_scalar (adele_ring l) (adele_transport
                   (l,l) sg (FST p))) da) (asg (SND p))))
            else Cx(&0)` THEN
  SUBGOAL_THEN
   `borel_measurable_map
     (prod_topology (idele_topology (l:B ring)) top,euclidean)
     (kf:orbv_al#orbv_al^2^2->complex)`
   (LABEL_TAC "kfb") THENL
   [SUBGOAL_THEN
     `(kf:orbv_al#orbv_al^2^2->complex) =
      \p. (if SND p IN sl then Cx(&1) else Cx(&0)) *
          ((xil:orbv_al->complex) (FST p) *
           (ph:orbv_al^2^2->complex) (group_mul G (group_inv G ((SND
             p):orbv_al^2^2)) (group_mul G (ring_matrix_mul (adele_ring l)
             (ring_matrix_scalar (adele_ring l) (adele_transport (l,l) sg (FST
             p))) da) (asg (SND p)))))`
    SUBST1_TAC THENL
     [EXPAND_TAC "kf" THEN REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN
      REWRITE_TAC[] THEN COND_CASES_TAC THEN
      REWRITE_TAC[COMPLEX_MUL_LID; COMPLEX_MUL_LZERO];
      ALL_TAC] THEN
    MATCH_MP_TAC BOREL_MEASURABLE_MAP_COMPLEX_MUL THEN CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`idele_topology (l:B ring)`; `top:(orbv_al^2^2)topology`;
        `euclidean:(complex)topology`;
        `\x:orbv_al^2^2. if x IN sl then Cx(&1) else Cx(&0)`]
        BOREL_MEASURABLE_MAP_SND_COMPOSE) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      MATCH_MP_TAC BOREL_MEASURABLE_MAP_COND_CONST THEN
      USE_THEN "slb" ACCEPT_TAC;
      MATCH_MP_TAC BOREL_MEASURABLE_MAP_COMPLEX_MUL THEN CONJ_TAC THENL
       [MP_TAC(ISPECL
         [`idele_topology (l:B ring)`; `top:(orbv_al^2^2)topology`;
          `euclidean:(complex)topology`; `xil:orbv_al->complex`]
          BOREL_MEASURABLE_MAP_FST_COMPOSE) THEN
        REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
        MATCH_MP_TAC CONTINUOUS_IMP_BOREL_MEASURABLE_MAP THEN
        USE_THEN "xc" ACCEPT_TAC;
        MATCH_MP_TAC CONTINUOUS_IMP_BOREL_MEASURABLE_MAP THEN
        USE_THEN "kc" ACCEPT_TAC]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!s1. borel_in (prod_topology (idele_topology (l:B ring)) top) s1
          ==> s1 IN measure_sets (prod_measure nuzl ml)) /\
    measure_carrier (prod_measure nuzl ml) =
    topspace (prod_topology (idele_topology (l:B ring))
                            (top:(orbv_al^2^2)topology))`
   (CONJUNCTS_THEN2 (LABEL_TAC "pb") (LABEL_TAC "pc")) THENL
   [CONJ_TAC THENL
     [X_GEN_TAC `s1:orbv_al#orbv_al^2^2->bool` THEN DISCH_TAC THEN
      MATCH_MP_TAC BOREL_IN_PROD_MEASURE_SETS THEN
      MAP_EVERY EXISTS_TAC
       [`idele_topology (l:B ring)`; `top:(orbv_al^2^2)topology`] THEN
      ASM_SIMP_TAC[SECOND_COUNTABLE_IDELE_TOPOLOGY; OPEN_IMP_BOREL_IN];
      REWRITE_TAC[PROD_MEASURE_CARRIER; TOPSPACE_PROD_TOPOLOGY] THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_measurable (prod_measure nuzl ml)
     (kf:orbv_al#orbv_al^2^2->complex)`
   (LABEL_TAC "fm") THENL
   [MATCH_MP_TAC BOREL_MEASURABLE_MAP_IMP_MEASURE_MEASURABLE THEN
    EXISTS_TAC
     `prod_topology (idele_topology (l:B ring))
                    (top:(orbv_al^2^2)topology)` THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p q. p IN gp /\
          q IN group_carrier (unit_group (adele_ring (l:B ring))) CROSS
               group_carrier G
          ==> (kf:orbv_al#orbv_al^2^2->complex)
                (group_mul (prod_group (unit_group (adele_ring l)) G) p q) =
              kf q`
   (LABEL_TAC "finv") THENL
   [GEN_REWRITE_TAC I [FORALL_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC [`w:orbv_al`; `gq:orbv_al^2^2`] THEN
    GEN_REWRITE_TAC I [FORALL_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC [`z:orbv_al`; `x:orbv_al^2^2`] THEN
    REWRITE_TAC[IN_CROSS; PROD_GROUP] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "wg")
      (CONJUNCTS_THEN2 (LABEL_TAC "zu") (LABEL_TAC "xg"))) THEN
    SUBGOAL_THEN
     `(w:orbv_al) IN group_carrier (unit_group (adele_ring (l:B ring))) /\
      (gq:orbv_al^2^2) IN group_carrier G`
     (CONJUNCTS_THEN2 (LABEL_TAC "wu") (LABEL_TAC "gqg")) THENL
     [USE_THEN "psub" (MP_TAC o CONJUNCT1 o REWRITE_RULE[subgroup_of]) THEN
      REWRITE_TAC[SUBSET; PROD_GROUP] THEN
      DISCH_THEN(MP_TAC o SPEC `(w:orbv_al,gq:orbv_al^2^2)`) THEN
      ASM_REWRITE_TAC[IN_CROSS];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_unit (adele_ring (l:B ring)) (z:orbv_al)`
     (LABEL_TAC "zr") THENL
     [USE_THEN "zu" MP_TAC THEN REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(w:orbv_al) IN principal_ideles (l:B ring) /\ (gq:orbv_al^2^2) IN gb`
     (CONJUNCTS_THEN2 (LABEL_TAC "wp") (LABEL_TAC "gqb")) THENL
     [USE_THEN "wg" MP_TAC THEN EXPAND_TAC "gp" THEN
      REWRITE_TAC[IN_ELIM_PAIR_THM] THEN STRIP_TAC THEN
      CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `group_mul G (gq:orbv_al^2^2) x IN sl <=> x IN sl`
     (LABEL_TAC "sli") THENL
     [USE_THEN "slst" MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
       [USE_THEN "gqg" ACCEPT_TAC;
        USE_THEN "bn1" MATCH_MP_TAC THEN USE_THEN "gqb" ACCEPT_TAC;
        USE_THEN "xg" ACCEPT_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(xil:orbv_al->complex) (ring_mul (adele_ring (l:B ring)) w z) = xil z`
     (LABEL_TAC "xe") THENL
     [USE_THEN "xh"
       (MP_TAC o CONJUNCT2 o REWRITE_RULE[GROUP_HOMOMORPHISM]) THEN
      DISCH_THEN(MP_TAC o SPECL [`w:orbv_al`; `z:orbv_al`]) THEN
      ASM_REWRITE_TAC[UNIT_GROUP; COMPLEX_RING_CLAUSES] THEN
      DISCH_THEN SUBST1_TAC THEN
      USE_THEN "wp" (fun th1 ->
        USE_THEN "xp" (fun th2 -> SUBST1_TAC(MATCH_MP th2 th1))) THEN
      REWRITE_TAC[COMPLEX_MUL_LID];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `d:B^2^2`;
      `tl:B^2^2->bool`; `gb:orbv_al^2^2->bool`;
      `gp:orbv_al#orbv_al^2^2->bool`; `w:orbv_al`; `gq:orbv_al^2^2`;
      `z:orbv_al`; `x:orbv_al^2^2`] ORBV_UPPER_PHI_INVARIANT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "tce") THEN
    EXPAND_TAC "kf" THEN REWRITE_TAC[FST; SND; UNIT_GROUP] THEN
    USE_THEN "sli" SUBST1_TAC THEN USE_THEN "xe" SUBST1_TAC THEN
    USE_THEN "tce" SUBST1_TAC THEN REFL_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_measurable (prod_measure nuzl ml)
     (\q. if q IN (om:orbv_al->bool) CROSS (d0:orbv_al^2^2->bool)
          then (kf:orbv_al#orbv_al^2^2->complex) q else vec 0)`
   (LABEL_TAC "f0m") THENL
   [MATCH_MP_TAC BOREL_MEASURABLE_MAP_IMP_MEASURE_MEASURABLE THEN
    EXISTS_TAC
     `prod_topology (idele_topology (l:B ring))
                    (top:(orbv_al^2^2)topology)` THEN
    REPEAT CONJ_TAC THENL
     [USE_THEN "pc" ACCEPT_TAC;
      USE_THEN "pb" ACCEPT_TAC;
      MATCH_MP_TAC BOREL_MEASURABLE_MAP_CROSS_RESTRICT THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?bx. !z:orbv_al. z IN cz ==> norm((xil:orbv_al->complex) z) <= bx`
   (X_CHOOSE_THEN `bx:real` (LABEL_TAC "bx")) THENL
   [MP_TAC(ISPECL
     [`idele_topology (l:B ring)`; `euclidean:(complex)topology`;
      `xil:orbv_al->complex`; `cz:orbv_al->bool`] IMAGE_COMPACT_IN) THEN
    ASM_REWRITE_TAC[COMPACT_IN_EUCLIDEAN] THEN
    DISCH_THEN(MP_TAC o MATCH_MP COMPACT_IMP_BOUNDED) THEN
    REWRITE_TAC[bounded; FORALL_IN_IMAGE] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`top:(orbv_al^2^2)topology`; `ph:orbv_al^2^2->complex`;
    `cs:orbv_al^2^2->bool`] CONTINUOUS_MAP_COMPACT_SUPPORT_NORM_BOUND) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `bp:real` (LABEL_TAC "bp")) THEN
  USE_THEN "wk" (X_CHOOSE_THEN `kw:orbv_al^2^2->bool`
    (CONJUNCTS_THEN2 (LABEL_TAC "kwc") (LABEL_TAC "kwz"))) THEN
  MP_TAC(ISPECL
   [`top:(orbv_al^2^2)topology`; `\x:orbv_al^2^2. Cx(wt x)`;
    `kw:orbv_al^2^2->bool`] CONTINUOUS_MAP_COMPACT_SUPPORT_NORM_BOUND) THEN
  REWRITE_TAC[COMPLEX_NORM_CX; CX_INJ] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_MAP_CX THEN ASM_REWRITE_TAC[ETA_AX];
      USE_THEN "kwc" ACCEPT_TAC;
      USE_THEN "kwz" ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `bw:real` (LABEL_TAC "bw")) THEN
  SUBGOAL_THEN
   `!z:orbv_al x:orbv_al^2^2.
      x IN group_carrier G /\ z IN om /\
      ~((ph:orbv_al^2^2->complex) (group_mul G (group_inv G (x:orbv_al^2^2))
        (group_mul G (ring_matrix_mul (adele_ring l) (ring_matrix_scalar
        (adele_ring l) (adele_transport (l,l) sg z)) da) (asg x))) = Cx(&0))
      ==> z IN cz`
   (LABEL_TAC "gz") THENL
   [REPEAT STRIP_TAC THEN USE_THEN "czp" MATCH_MP_TAC THEN
    EXISTS_TAC `x:orbv_al^2^2` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
    DISCH_THEN(fun th -> USE_THEN "phz" (MP_TAC o C MATCH_MP th)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `gr = \p:orbv_al#orbv_al^2^2.
            if FST p IN om
            then norm((xil:orbv_al->complex) (FST p) *
                      (ph:orbv_al^2^2->complex) (group_mul G (group_inv G
                        ((SND p):orbv_al^2^2)) (group_mul G (ring_matrix_mul
                        (adele_ring l) (ring_matrix_scalar (adele_ring l)
                        (adele_transport (l,l) sg (FST p))) da) (asg (SND
                        p))))) *
                 (wt:orbv_al^2^2->real) (SND p)
            else &0` THEN
  SUBGOAL_THEN
   `borel_measurable_map
     (prod_topology (idele_topology (l:B ring)) top,euclidean)
     (\p:orbv_al#orbv_al^2^2. Cx(gr p))`
   (LABEL_TAC "gcb") THENL
   [SUBGOAL_THEN
     `(\p:orbv_al#orbv_al^2^2. Cx(gr p)) =
      \p. (if FST p IN om then Cx(&1) else Cx(&0)) *
          (Cx(norm((xil:orbv_al->complex) (FST p) *
                   (ph:orbv_al^2^2->complex) (group_mul G (group_inv G ((SND
                     p):orbv_al^2^2)) (group_mul G (ring_matrix_mul
                     (adele_ring l) (ring_matrix_scalar (adele_ring l)
                     (adele_transport (l,l) sg (FST p))) da) (asg (SND p))))))
                     *
           Cx((wt:orbv_al^2^2->real) (SND p)))`
    SUBST1_TAC THENL
     [EXPAND_TAC "gr" THEN REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN
      REWRITE_TAC[] THEN COND_CASES_TAC THEN
      REWRITE_TAC[COMPLEX_MUL_LID; COMPLEX_MUL_LZERO; CX_MUL];
      ALL_TAC] THEN
    MATCH_MP_TAC BOREL_MEASURABLE_MAP_COMPLEX_MUL THEN CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`idele_topology (l:B ring)`; `top:(orbv_al^2^2)topology`;
        `euclidean:(complex)topology`;
        `\z:orbv_al. if z IN om then Cx(&1) else Cx(&0)`]
        BOREL_MEASURABLE_MAP_FST_COMPOSE) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      MATCH_MP_TAC BOREL_MEASURABLE_MAP_COND_CONST THEN
      USE_THEN "omb" ACCEPT_TAC;
      MATCH_MP_TAC BOREL_MEASURABLE_MAP_COMPLEX_MUL THEN CONJ_TAC THENL
       [MATCH_MP_TAC CONTINUOUS_IMP_BOREL_MEASURABLE_MAP THEN
        MATCH_MP_TAC CONTINUOUS_MAP_CX THEN
        MATCH_MP_TAC CONTINUOUS_MAP_NORM THEN
        MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL THEN CONJ_TAC THENL
         [REWRITE_TAC[CONTINUOUS_MAP_OF_FST] THEN DISJ2_TAC THEN
          USE_THEN "xc" ACCEPT_TAC;
          USE_THEN "kc" ACCEPT_TAC];
        MP_TAC(ISPECL
         [`idele_topology (l:B ring)`; `top:(orbv_al^2^2)topology`;
          `euclidean:(complex)topology`; `\x:orbv_al^2^2. Cx(wt x)`]
          BOREL_MEASURABLE_MAP_SND_COMPOSE) THEN
        REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
        MATCH_MP_TAC CONTINUOUS_IMP_BOREL_MEASURABLE_MAP THEN
        MATCH_MP_TAC CONTINUOUS_MAP_CX THEN ASM_REWRITE_TAC[ETA_AX]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z:orbv_al x:orbv_al^2^2.
      z IN group_carrier (unit_group (adele_ring (l:B ring))) /\
      x IN group_carrier G
      ==> norm(Cx((gr:orbv_al#orbv_al^2^2->real) (z,x))) <=
          (abs bx * abs bp) * abs bw`
   (LABEL_TAC "gbd") THENL
   [MAP_EVERY X_GEN_TAC [`z:orbv_al`; `x:orbv_al^2^2`] THEN STRIP_TAC THEN
    EXPAND_TAC "gr" THEN REWRITE_TAC[FST; SND; COMPLEX_NORM_CX] THEN
    SUBGOAL_THEN `&0 <= (abs bx * abs bp) * abs bw` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_ABS_POS];
      ALL_TAC] THEN
    ASM_CASES_TAC `(z:orbv_al) IN om` THEN ASM_REWRITE_TAC[REAL_ABS_NUM] THEN
    ASM_CASES_TAC `(ph:orbv_al^2^2->complex) (group_mul G (group_inv G
      (x:orbv_al^2^2)) (group_mul G (ring_matrix_mul (adele_ring l)
      (ring_matrix_scalar (adele_ring l) (adele_transport (l,l) sg z)) da)
      (asg x))) = Cx(&0)` THENL
     [ASM_REWRITE_TAC[COMPLEX_MUL_RZERO; COMPLEX_NORM_CX; REAL_MUL_LZERO;
                      REAL_ABS_NUM];
      ALL_TAC] THEN
    REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_NORM; COMPLEX_NORM_MUL] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[NORM_POS_LE];
      MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC[NORM_POS_LE] THEN
      CONJ_TAC THEN MATCH_MP_TAC(REAL_ARITH `a <= b ==> a <= abs b`) THENL
       [USE_THEN "bx" MATCH_MP_TAC THEN USE_THEN "gz" MATCH_MP_TAC THEN
        EXISTS_TAC `x:orbv_al^2^2` THEN ASM_REWRITE_TAC[];
        USE_THEN "bp" MATCH_ACCEPT_TAC];
      REWRITE_TAC[REAL_ABS_POS];
      MATCH_MP_TAC(REAL_ARITH `a <= b ==> a <= abs b`) THEN
      USE_THEN "bw" MATCH_ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z:orbv_al x:orbv_al^2^2.
      z IN group_carrier (unit_group (adele_ring (l:B ring))) /\
      x IN group_carrier G /\ ~(z IN cz /\ x IN kw)
      ==> Cx((gr:orbv_al#orbv_al^2^2->real) (z,x)) = Cx(&0)`
   (LABEL_TAC "gsp") THENL
   [MAP_EVERY X_GEN_TAC [`z:orbv_al`; `x:orbv_al^2^2`] THEN STRIP_TAC THEN
    EXPAND_TAC "gr" THEN REWRITE_TAC[FST; SND; CX_INJ] THEN
    ASM_CASES_TAC `(z:orbv_al) IN om` THEN ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `(ph:orbv_al^2^2->complex) (group_mul G (group_inv G
      (x:orbv_al^2^2)) (group_mul G (ring_matrix_mul (adele_ring l)
      (ring_matrix_scalar (adele_ring l) (adele_transport (l,l) sg z)) da)
      (asg x))) = Cx(&0)` THENL
     [ASM_REWRITE_TAC[COMPLEX_MUL_RZERO; COMPLEX_NORM_CX; REAL_MUL_LZERO;
                      REAL_ABS_NUM];
      ALL_TAC] THEN
    SUBGOAL_THEN `(z:orbv_al) IN cz` ASSUME_TAC THENL
     [USE_THEN "gz" MATCH_MP_TAC THEN EXISTS_TAC `x:orbv_al^2^2` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(wt:orbv_al^2^2->real) x = &0` SUBST1_TAC THENL
     [USE_THEN "kwz" MATCH_MP_TAC THEN
      UNDISCH_TAC `~((z:orbv_al) IN cz /\ (x:orbv_al^2^2) IN kw)` THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[REAL_MUL_RZERO]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_real_integrable (prod_measure nuzl ml)
      (gr:orbv_al#orbv_al^2^2->real)`
   (LABEL_TAC "gri") THENL
   [MP_TAC(ISPECL
     [`idele_topology (l:B ring)`; `top:(orbv_al^2^2)topology`;
      `nuzl:(orbv_al)measure_space`; `ml:(orbv_al^2^2)measure_space`;
      `\p:orbv_al#orbv_al^2^2. Cx(gr p)`;
      `cz:orbv_al->bool`; `kw:orbv_al^2^2->bool`;
      `(abs bx * abs bp) * abs bw`]
      MEASURE_INTEGRABLE_PROD_BOREL_BOUNDED_SUPPORT) THEN
    REWRITE_TAC[ORBM_MEASURE_INTEGRABLE_CX; ETA_AX] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC SECOND_COUNTABLE_IDELE_TOPOLOGY THEN
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "zsf" ACCEPT_TAC;
      USE_THEN "gsf" ACCEPT_TAC;
      USE_THEN "zc1" ACCEPT_TAC;
      USE_THEN "gc1" ACCEPT_TAC;
      GEN_TAC THEN DISCH_TAC THEN USE_THEN "zb" MATCH_MP_TAC THEN
      MATCH_MP_TAC OPEN_IMP_BOREL_IN THEN FIRST_ASSUM ACCEPT_TAC;
      GEN_TAC THEN DISCH_TAC THEN USE_THEN "gb" MATCH_MP_TAC THEN
      MATCH_MP_TAC OPEN_IMP_BOREL_IN THEN FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "gcb" ACCEPT_TAC;
      USE_THEN "zk" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "gk" MATCH_MP_TAC THEN USE_THEN "kwc" ACCEPT_TAC;
      ASM_REWRITE_TAC[] THEN USE_THEN "gbd" ACCEPT_TAC;
      ASM_REWRITE_TAC[] THEN USE_THEN "gsp" ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `!q:orbv_al#orbv_al^2^2. &0 <= gr q` (LABEL_TAC "gpos") THENL
   [GEN_TAC THEN EXPAND_TAC "gr" THEN COND_CASES_TAC THEN
    REWRITE_TAC[REAL_LE_REFL] THEN MATCH_MP_TAC REAL_LE_MUL THEN
    ASM_REWRITE_TAC[NORM_POS_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_integrable (prod_measure nuzl ml)
     (\q. if q IN (om:orbv_al->bool) CROSS (d0:orbv_al^2^2->bool)
          then (kf:orbv_al#orbv_al^2^2->complex) q else vec 0)`
   (LABEL_TAC "fint") THENL
   [MP_TAC(ISPECL
     [`nuzl:(orbv_al)measure_space`; `ml:(orbv_al^2^2)measure_space`;
      `\q. if q IN (om:orbv_al->bool) CROSS (d0:orbv_al^2^2->bool)
           then (kf:orbv_al#orbv_al^2^2->complex) q else vec 0`;
      `gr:orbv_al#orbv_al^2^2->real`;
      `measure_value (nu2:(orbv_al^2^2)measure_space) (dt INTER bs)`]
      PROD_MEASURE_INTEGRABLE_OF_SECTIONS) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    REPEAT CONJ_TAC THENL
     [USE_THEN "zsf" ACCEPT_TAC;
      USE_THEN "gsf" ACCEPT_TAC;
      USE_THEN "f0m" ACCEPT_TAC;
      USE_THEN "gri" ACCEPT_TAC;
      GEN_TAC THEN DISCH_TAC THEN USE_THEN "gpos" MATCH_ACCEPT_TAC;
      ALL_TAC] THEN
    X_GEN_TAC `z:orbv_al` THEN DISCH_TAC THEN
    ASM_CASES_TAC `(z:orbv_al) IN om` THENL
     [ALL_TAC;
      ASM_REWRITE_TAC[IN_CROSS; NORM_0; MEASURE_REAL_INTEGRAL_ZERO] THEN
      EXPAND_TAC "gr" THEN
      ASM_REWRITE_TAC[FST; MEASURE_REAL_INTEGRAL_ZERO; REAL_MUL_RZERO]] THEN
    SUBGOAL_THEN
     `(\x:orbv_al^2^2.
         norm(if (z,x) IN (om:orbv_al->bool) CROSS (d0:orbv_al^2^2->bool)
              then (kf:orbv_al#orbv_al^2^2->complex) (z,x) else vec 0)) =
      (\x. if x IN d0 INTER sl
           then norm((xil:orbv_al->complex) z *
                     (ph:orbv_al^2^2->complex) (group_mul G (group_inv G
                       (x:orbv_al^2^2)) (group_mul G (ring_matrix_mul
                       (adele_ring l) (ring_matrix_scalar (adele_ring l)
                       (adele_transport (l,l) sg z)) da) (asg x))))
           else &0)`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:orbv_al^2^2` THEN
      EXPAND_TAC "kf" THEN ASM_REWRITE_TAC[IN_CROSS; IN_INTER; FST; SND] THEN
      ASM_CASES_TAC `(x:orbv_al^2^2) IN d0` THEN
      ASM_CASES_TAC `(x:orbv_al^2^2) IN sl` THEN
      ASM_REWRITE_TAC[NORM_0; COMPLEX_NORM_0];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(\x:orbv_al^2^2. (gr:orbv_al#orbv_al^2^2->real) (z,x)) =
      (\x. norm((xil:orbv_al->complex) z *
                (ph:orbv_al^2^2->complex) (group_mul G (group_inv G
                  (x:orbv_al^2^2)) (group_mul G (ring_matrix_mul (adele_ring
                  l) (ring_matrix_scalar (adele_ring l) (adele_transport (l,l)
                  sg z)) da) (asg x)))) * wt x)`
    SUBST1_TAC THENL
     [EXPAND_TAC "gr" THEN ASM_REWRITE_TAC[FST; SND]; ALL_TAC] THEN
    SUBGOAL_THEN `(d0:orbv_al^2^2->bool) INTER sl IN measure_sets ml`
    ASSUME_TAC THENL
     [USE_THEN "gb" MATCH_MP_TAC THEN MATCH_MP_TAC BOREL_IN_INTER THEN
      CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; USE_THEN "slb" ACCEPT_TAC];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`ml:(orbv_al^2^2)measure_space`; `(d0:orbv_al^2^2->bool) INTER sl`;
      `\x:orbv_al^2^2.
          norm((xil:orbv_al->complex) z *
               (ph:orbv_al^2^2->complex) (group_mul G (group_inv G
                 (x:orbv_al^2^2)) (group_mul G (ring_matrix_mul (adele_ring l)
                 (ring_matrix_scalar (adele_ring l) (adele_transport (l,l) sg
                 z)) da) (asg x))))`]
      MEASURE_REAL_INTEGRAL_RESTRICT) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (SUBST1_TAC o SYM) (SUBST1_TAC o SYM)) THEN
    USE_THEN "uzg" (MP_TAC o SPEC
     `\y:orbv_al^2^2.
         Cx(norm((xil:orbv_al->complex) z *
                 (ph:orbv_al^2^2->complex) y))`) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC CONTINUOUS_MAP_CX THEN
        MATCH_MP_TAC CONTINUOUS_MAP_NORM THEN
        MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_LMUL THEN
        ASM_REWRITE_TAC[ETA_AX];
        GEN_TAC THEN DISCH_THEN SUBST1_TAC THEN
        REWRITE_TAC[COMPLEX_MUL_RZERO; COMPLEX_NORM_CX; REAL_ABS_NUM]];
      DISCH_THEN(MP_TAC o SPEC `z:orbv_al`)] THEN
    ASM_REWRITE_TAC[GSYM CX_MUL; MEASURE_INTEGRAL_CX; CX_INJ;
                    COMPLEX_NORM_CX; REAL_ABS_NORM] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`unit_group (adele_ring (l:B ring))`; `G:(orbv_al^2^2)group`;
    `nuzl:(orbv_al)measure_space`; `ml:(orbv_al^2^2)measure_space`;
    `gp:orbv_al#orbv_al^2^2->bool`; `dl0:orbv_al^2^2->bool`;
    `om:orbv_al->bool`; `d0:orbv_al^2^2->bool`;
    `kf:orbv_al#orbv_al^2^2->complex`] PROD_FUNDAMENTAL_DOMAIN_FOLD) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "zsf" ACCEPT_TAC;
      USE_THEN "gsf" ACCEPT_TAC;
      USE_THEN "hnz" (MP_TAC o REWRITE_RULE[haar_measure]) THEN SIMP_TAC[];
      UNDISCH_TAC `haar_measure G top (ml:(orbv_al^2^2)measure_space)` THEN
      REWRITE_TAC[haar_measure] THEN SIMP_TAC[];
      USE_THEN "psub" ACCEPT_TAC;
      USE_THEN "pcnt" ACCEPT_TAC;
      USE_THEN "pinj" ACCEPT_TAC;
      USE_THEN "psnd" SUBST1_TAC THEN USE_THEN "fdl" ACCEPT_TAC;
      USE_THEN "zb" MATCH_MP_TAC THEN USE_THEN "omb" ACCEPT_TAC;
      USE_THEN "fe1" ACCEPT_TAC;
      USE_THEN "fu1" ACCEPT_TAC;
      USE_THEN "gb" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "fe2" ACCEPT_TAC;
      USE_THEN "fu2" ACCEPT_TAC;
      USE_THEN "fm" ACCEPT_TAC;
      USE_THEN "finv" ACCEPT_TAC;
      USE_THEN "fint" ACCEPT_TAC];
    DISCH_THEN(LABEL_TAC "fold")] THEN
  SUBGOAL_THEN `(dl:orbv_al^2^2->bool) IN measure_sets ml`
   (LABEL_TAC "dlm") THENL
   [USE_THEN "dl0s" (SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC MEASURE_SETS_INTER THEN CONJ_TAC THENL
     [USE_THEN "fdl"
       (ACCEPT_TAC o CONJUNCT1 o REWRITE_RULE[fundamental_domain]);
      USE_THEN "slm" ACCEPT_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`ml:(orbv_al^2^2)measure_space`; `dl:orbv_al^2^2->bool`;
    `\x:orbv_al^2^2.
        measure_integral nuzl
         (\z. (xil:orbv_al->complex) z *
              (ph:orbv_al^2^2->complex) (ring_matrix_mul (adele_ring l)
                (ring_matrix_mul (adele_ring l) (group_inv G (x:orbv_al^2^2))
                da) (sigma_adelic_act l sg (ring_matrix_mul (adele_ring l)
                (ring_matrix_scalar (adele_ring l) z) x))))`]
    MEASURE_INTEGRAL_RESTRICT_INDICATOR) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [USE_THEN "dlm" ACCEPT_TAC; DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
  SUBGOAL_THEN
   `measure_integral ml
     (\x:orbv_al^2^2.
        if x IN dl
        then measure_integral nuzl
              (\z. (xil:orbv_al->complex) z *
                   (ph:orbv_al^2^2->complex) (ring_matrix_mul (adele_ring l)
                     (ring_matrix_mul (adele_ring l) (group_inv G
                     (x:orbv_al^2^2)) da) (sigma_adelic_act l sg
                     (ring_matrix_mul (adele_ring l) (ring_matrix_scalar
                     (adele_ring l) z) x))))
        else vec 0) =
    measure_integral ml
     (\x. if x IN dl0
          then measure_integral nuzl
                (\z. (kf:orbv_al#orbv_al^2^2->complex) (z,x))
          else vec 0)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC(MESON[MEASURE_INTEGRAL_EQ_ON]
     `!m (f:A->real^N) f'.
        (!x. x IN measure_carrier m ==> f x = f' x)
        ==> measure_integral m f = measure_integral m f'`) THEN
    X_GEN_TAC `x:orbv_al^2^2` THEN REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `(x:orbv_al^2^2) IN group_carrier G` ASSUME_TAC THENL
     [USE_THEN "gc3" (SUBST1_TAC o SYM) THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    USE_THEN "dl0s" (SUBST1_TAC o SYM) THEN REWRITE_TAC[IN_INTER] THEN
    ASM_CASES_TAC `(x:orbv_al^2^2) IN dl0` THEN ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "kf" THEN REWRITE_TAC[FST; SND] THEN
    ASM_CASES_TAC `(x:orbv_al^2^2) IN sl` THEN ASM_REWRITE_TAC[] THENL
     [ALL_TAC; REWRITE_TAC[GSYM COMPLEX_VEC_0; MEASURE_INTEGRAL_0]] THEN
    MATCH_MP_TAC(MESON[MEASURE_INTEGRAL_EQ_ON]
     `!m (f:A->real^N) f'.
        (!x. x IN measure_carrier m ==> f x = f' x)
        ==> measure_integral m f = measure_integral m f'`) THEN
    X_GEN_TAC `z:orbv_al` THEN REWRITE_TAC[] THEN DISCH_TAC THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN
    SUBGOAL_THEN `ring_unit (adele_ring (l:B ring)) (z:orbv_al)`
    ASSUME_TAC THENL
     [UNDISCH_TAC `(z:orbv_al) IN measure_carrier nuzl` THEN
      ASM_REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `da:orbv_al^2^2`;
      `x:orbv_al^2^2`; `z:orbv_al`] ORBV_UPPER_KERNEL_IDENTITY) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN ACCEPT_TAC;
    ALL_TAC] THEN
  USE_THEN "fold" SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`nuzl:(orbv_al)measure_space`; `om:orbv_al->bool`;
    `\z:orbv_al.
        (xil:orbv_al->complex) z *
        measure_integral ml
         (\x. (ph:orbv_al^2^2->complex) (group_mul G (group_inv G
           (x:orbv_al^2^2)) (group_mul G (ring_matrix_mul (adele_ring l)
           (ring_matrix_scalar (adele_ring l) (adele_transport (l,l) sg z))
           da) (asg x))) * Cx(wt x))`]
    MEASURE_INTEGRAL_RESTRICT_INDICATOR) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [USE_THEN "zb" MATCH_MP_TAC THEN USE_THEN "omb" ACCEPT_TAC;
    DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM MEASURE_INTEGRAL_COMPLEX_LMUL_GEN] THEN
  MATCH_MP_TAC(MESON[MEASURE_INTEGRAL_EQ_ON]
   `!m (f:A->real^N) f'.
      (!x. x IN measure_carrier m ==> f x = f' x)
      ==> measure_integral m f = measure_integral m f'`) THEN
  X_GEN_TAC `z:orbv_al` THEN REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_CASES_TAC `(z:orbv_al) IN om` THEN
  ASM_REWRITE_TAC[COMPLEX_VEC_0; COMPLEX_MUL_RZERO] THEN
  SUBGOAL_THEN
   `(\x:orbv_al^2^2.
       if x IN d0 then (kf:orbv_al#orbv_al^2^2->complex) (z,x) else Cx(&0)) =
    (\x. if x IN d0 INTER sl
         then (xil:orbv_al->complex) z * (ph:orbv_al^2^2->complex) (group_mul
           G (group_inv G (x:orbv_al^2^2)) (group_mul G (ring_matrix_mul
           (adele_ring l) (ring_matrix_scalar (adele_ring l) (adele_transport
           (l,l) sg z)) da) (asg x)))
         else vec 0)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:orbv_al^2^2` THEN
    EXPAND_TAC "kf" THEN REWRITE_TAC[FST; SND; IN_INTER; COMPLEX_VEC_0] THEN
    ASM_CASES_TAC `(x:orbv_al^2^2) IN d0` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`ml:(orbv_al^2^2)measure_space`; `(d0:orbv_al^2^2->bool) INTER sl`;
    `\x:orbv_al^2^2.
        (xil:orbv_al->complex) z * (ph:orbv_al^2^2->complex) (group_mul G
          (group_inv G (x:orbv_al^2^2)) (group_mul G (ring_matrix_mul
          (adele_ring l) (ring_matrix_scalar (adele_ring l) (adele_transport
          (l,l) sg z)) da) (asg x)))`]
    MEASURE_INTEGRAL_RESTRICT_INDICATOR) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [USE_THEN "gb" MATCH_MP_TAC THEN MATCH_MP_TAC BOREL_IN_INTER THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; USE_THEN "slb" ACCEPT_TAC];
    DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2)] THEN
  GEN_REWRITE_TAC LAND_CONV [MEASURE_INTEGRAL_COMPLEX_LMUL_GEN] THEN
  USE_THEN "uz" (fun th ->
    FIRST_ASSUM(fun th2 -> SUBST1_TAC(CONJUNCT1(MATCH_MP th th2)))) THEN
  REWRITE_TAC[COMPLEX_MUL_AC]);;
(* ------------------------------------------------------------------------- *)
(* Two measures that are proportional on the sets measurable for both:       *)
(* integrals of functions measurable for both are proportional. The proofs   *)
(* are those of BOREL_SCALED_MEASURE_REAL_INTEGRAL_SIGNED and MEASURE_       *)
(* INTEGRAL_BOREL_SCALED_MEASURE of FLT/archorbsplit.ml, on top of SCALED_   *)
(* MEASURE_REAL_INTEGRAL_NONNEG, without the Borel hypothesis.               *)
(* ------------------------------------------------------------------------- *)

let ORBV_CONTINUOUS_AT_MAX_SCALE = prove
 (`!c y. (\y:real^1. lift(max (c * drop y) (&0))) continuous at y`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`\x:real^1. c % x`; `\x:real^1. vec 0:real^1`;
                 `(:real^1)`] CONTINUOUS_ON_MAX) THEN
  SIMP_TAC[CONTINUOUS_ON_CMUL; CONTINUOUS_ON_ID; CONTINUOUS_ON_CONST] THEN
  SIMP_TAC[CONTINUOUS_ON_EQ_CONTINUOUS_AT; OPEN_UNIV; IN_UNIV] THEN
  DISCH_THEN(MP_TAC o SPEC `y:real^1`) THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  SIMP_TAC[FUN_EQ_THM; CART_EQ; DIMINDEX_1; FORALL_1; LAMBDA_BETA; LE_REFL;
           drop; LIFT_COMPONENT; VEC_COMPONENT; VECTOR_MUL_COMPONENT]);;

let SCALED_MEASURE_REAL_INTEGRAL_SIGNED = prove
 (`!(m:A measure_space) (m':A measure_space) (a:real) (gf:A->real).
     &0 < a /\ measure_carrier m' = measure_carrier m /\
     (!s. s IN measure_sets m /\ s IN measure_sets m'
          ==> (s IN measure_finite m' <=> s IN measure_finite m) /\
              measure_value m' s = a * measure_value m s) /\
     measure_measurable m (lift o gf) /\ measure_measurable m' (lift o gf)
     ==> (measure_real_integrable m' gf <=> measure_real_integrable m gf) /\
         measure_real_integral m' gf = a * measure_real_integral m gf`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!c. measure_measurable m (lift o (\x. max (c * (gf:A->real) x) (&0))) /\
        measure_measurable m' (lift o (\x. max (c * (gf:A->real) x) (&0)))`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    SUBGOAL_THEN
     `lift o (\x. max (c * (gf:A->real) x) (&0)) =
      (\y:real^1. lift(max (c * drop y) (&0))) o lift o gf`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM; LIFT_DROP]; ALL_TAC] THEN
    CONJ_TAC THEN MATCH_MP_TAC MEASURE_MEASURABLE_COMPOSE_CONTINUOUS THEN
    ASM_REWRITE_TAC[ORBV_CONTINUOUS_AT_MAX_SCALE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`m:A measure_space`; `m':A measure_space`;
                 `a:real`; `\x. max (&1 * (gf:A->real) x) (&0)`]
         SCALED_MEASURE_REAL_INTEGRAL_NONNEG) THEN
  MP_TAC(ISPECL [`m:A measure_space`; `m':A measure_space`;
                 `a:real`; `\x. max (-- &1 * (gf:A->real) x) (&0)`]
         SCALED_MEASURE_REAL_INTEGRAL_NONNEG) THEN
  ASM_REWRITE_TAC[REAL_ARITH `&0 <= max (x:real) (&0)`] THEN
  REWRITE_TAC[REAL_MUL_LID; REAL_MUL_LNEG] THEN
  REPEAT(DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `measure_real_integrable m' (gf:A->real) <=> measure_real_integrable m gf`
  ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[MEASURE_REAL_INTEGRABLE_POSNEG_EQ] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `measure_real_integrable m (gf:A->real)` THENL
   [MP_TAC(MATCH_MP MEASURE_REAL_INTEGRAL_POSNEG
      (ASSUME `measure_real_integrable m (gf:A->real)`)) THEN
    SUBGOAL_THEN `measure_real_integrable m' (gf:A->real)` MP_TAC THENL
     [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o MATCH_MP MEASURE_REAL_INTEGRAL_POSNEG) THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    REWRITE_TAC[measure_real_integral] THEN ASM_REWRITE_TAC[REAL_MUL_RZERO]]);;

let SCALED_MEASURE_INTEGRAL = prove
 (`!(m:A measure_space) (m':A measure_space) (a:real) (f:A->real^N).
     &0 < a /\ measure_carrier m' = measure_carrier m /\
     (!s. s IN measure_sets m /\ s IN measure_sets m'
          ==> (s IN measure_finite m' <=> s IN measure_finite m) /\
              measure_value m' s = a * measure_value m s) /\
     measure_measurable m f /\ measure_measurable m' f
     ==> (measure_integrable m' f <=> measure_integrable m f) /\
         measure_integral m' f = a % measure_integral m f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!i:num. 1 <= i /\ i <= dimindex(:N)
        ==> (measure_real_integrable m' (\x. (f:A->real^N) x$i) <=>
             measure_real_integrable m (\x. f x$i)) /\
            measure_real_integral m' (\x. f x$i) =
            a * measure_real_integral m (\x. f x$i)`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC SCALED_MEASURE_REAL_INTEGRAL_SIGNED THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `lift o (\x. (f:A->real^N) x$i) = (\y:real^N. lift(y$i)) o f`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    CONJ_TAC THEN MATCH_MP_TAC MEASURE_MEASURABLE_COMPOSE_CONTINUOUS THEN
    ASM_REWRITE_TAC[] THEN GEN_TAC THEN
    MATCH_MP_TAC CONTINUOUS_LIFT_COMPONENT_COMPOSE THEN
    REWRITE_TAC[CONTINUOUS_AT_ID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_integrable m' (f:A->real^N) <=> measure_integrable m f`
  ASSUME_TAC THENL
   [REWRITE_TAC[measure_integrable] THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[measure_integral] THEN COND_CASES_TAC THEN
  REWRITE_TAC[VECTOR_MUL_RZERO] THEN
  SIMP_TAC[CART_EQ; LAMBDA_BETA; VECTOR_MUL_COMPONENT] THEN ASM_SIMP_TAC[]);;

(* Two measures proportional on the Borel sets, the first a Radon measure:   *)
(* they are proportional on all the sets measurable for the first one (the   *)
(* pattern of HAAR_MEASURE_TWISTED_IMAGE in FLT/haarmeasure.ml).             *)

let RADON_MEASURE_BOREL_SCALED_EXTEND = prove
 (`!(top:A topology) (m:A measure_space) (m':A measure_space) a.
     radon_measure top m /\ measure_carrier m' = topspace top /\
     (!s. borel_in top s
          ==> s IN measure_sets m' /\
              (s IN measure_finite m' <=> s IN measure_finite m) /\
              measure_value m' s = a * measure_value m s)
     ==> !s. s IN measure_sets m
             ==> s IN measure_sets m' /\
                 (s IN measure_finite m' <=> s IN measure_finite m) /\
                 measure_value m' s = a * measure_value m s`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "rad")
    (CONJUNCTS_THEN2 (LABEL_TAC "mc") (LABEL_TAC "sc"))) THEN
  X_GEN_TAC `s:A->bool` THEN DISCH_THEN(LABEL_TAC "sm") THEN
  USE_THEN "rad" (LABEL_TAC "r0" o el 0 o CONJUNCTS o
    GEN_REWRITE_RULE I [radon_measure]) THEN
  USE_THEN "rad" (LABEL_TAC "rb" o el 1 o CONJUNCTS o
    GEN_REWRITE_RULE I [radon_measure]) THEN
  USE_THEN "sm" (fun th -> USE_THEN "rad"
   (X_CHOOSE_THEN `t:A->bool`
     (CONJUNCTS_THEN2 (LABEL_TAC "tb") (LABEL_TAC "tn")) o
    C MATCH_MP th o el 2 o CONJUNCTS o
    GEN_REWRITE_RULE I [radon_measure])) THEN
  MP_TAC(ISPECL [`top:A topology`; `m:A measure_space`;
                 `(s DIFF t) UNION (t DIFF s):A->bool`]
    RADON_MEASURE_NULL_BOREL_HULL) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [USE_THEN "rad" ACCEPT_TAC; USE_THEN "tn" ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:A->bool` (CONJUNCTS_THEN2 (LABEL_TAC "bb")
    (CONJUNCTS_THEN2 (LABEL_TAC "bs") (LABEL_TAC "bn")))) THEN
  SUBGOAL_THEN `t DIFF b = (s:A->bool) DIFF b` (LABEL_TAC "eq") THENL
   [USE_THEN "bs" MP_TAC THEN SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(s:A->bool) SUBSET topspace top` (LABEL_TAC "st") THENL
   [USE_THEN "r0" (SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC MEASURE_SETS_SUBSET_CARRIER THEN USE_THEN "sm" ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `measure_null m' (b:A->bool)` (LABEL_TAC "bn2") THENL
   [USE_THEN "bn" MP_TAC THEN REWRITE_TAC[measure_null] THEN STRIP_TAC THEN
    USE_THEN "bb" (fun th -> USE_THEN "sc" (MP_TAC o C MATCH_MP th)) THEN
    ASM_REWRITE_TAC[REAL_MUL_RZERO] THEN SIMP_TAC[];
    ALL_TAC] THEN
  USE_THEN "tb" (fun th -> USE_THEN "rb" (LABEL_TAC "t1" o C MATCH_MP th)) THEN
  USE_THEN "tb" (fun th ->
    USE_THEN "sc" (STRIP_ASSUME_TAC o C MATCH_MP th)) THEN
  MP_TAC(ISPECL [`m:A measure_space`; `t:A->bool`; `s:A->bool`;
                 `b:A->bool`] MEASURE_NULL_DIFF_EQ) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`m':A measure_space`; `t:A->bool`; `s:A->bool`;
                 `b:A->bool`] MEASURE_NULL_DIFF_EQ) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[]);;

let RADON_MEASURE_BOREL_SCALED_INTEGRAL = prove
 (`!(top:A topology) (m:A measure_space) (m':A measure_space) a
    (f:A->real^N).
     &0 < a /\ radon_measure top m /\ measure_carrier m' = topspace top /\
     (!s. borel_in top s
          ==> s IN measure_sets m' /\
              (s IN measure_finite m' <=> s IN measure_finite m) /\
              measure_value m' s = a * measure_value m s) /\
     measure_measurable m f
     ==> (measure_integrable m' f <=> measure_integrable m f) /\
         measure_integral m' f = a % measure_integral m f`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (n,th) -> LABEL_TAC n th)
     (zip ["a"; "rad"; "mc"; "sc"; "fm"] (CONJUNCTS th))) THEN
  MP_TAC(ISPECL [`top:A topology`; `m:A measure_space`;
                 `m':A measure_space`; `a:real`]
    RADON_MEASURE_BOREL_SCALED_EXTEND) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "ext") THEN
  USE_THEN "rad" (LABEL_TAC "r0" o el 0 o CONJUNCTS o
    GEN_REWRITE_RULE I [radon_measure]) THEN
  MATCH_MP_TAC SCALED_MEASURE_INTEGRAL THEN REPEAT CONJ_TAC THENL
   [USE_THEN "a" ACCEPT_TAC;
    USE_THEN "mc" SUBST1_TAC THEN USE_THEN "r0" SUBST1_TAC THEN REFL_TAC;
    X_GEN_TAC `s:A->bool` THEN
    DISCH_THEN(fun th -> USE_THEN "ext" (MP_TAC o C MATCH_MP (CONJUNCT1 th)))
    THEN SIMP_TAC[];
    USE_THEN "fm" ACCEPT_TAC;
    USE_THEN "fm" MP_TAC THEN REWRITE_TAC[measure_measurable] THEN
    USE_THEN "mc" SUBST1_TAC THEN USE_THEN "r0" SUBST1_TAC THEN
    MATCH_MP_TAC MONO_FORALL THEN GEN_TAC THEN
    MATCH_MP_TAC MONO_IMP THEN REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> USE_THEN "ext" (MP_TAC o C MATCH_MP th)) THEN
    SIMP_TAC[]]);;
(* ------------------------------------------------------------------------- *)
(* The push-forward of the Haar measure of the ideles of l, cut down to an   *)
(* exact domain om of the principal ideles of norm one, under the idelic     *)
(* norm: it is lam times the Haar measure of the ideles of k on the image of *)
(* the norm, and so for the integrals of all functions measurable there.     *)
(* The constant depends on the two Haar measures and on om only.             *)
(* ------------------------------------------------------------------------- *)

let ORBV_NORM_PUSHFORWARD = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) nuzk nuzl om.
     cbd_cyclic_extension (k,l) h sg /\
     haar_measure (unit_group(adele_ring k)) (idele_topology k) nuzk /\
     haar_measure (unit_group(adele_ring l)) (idele_topology l) nuzl /\
     borel_in (idele_topology l) om /\
     (!x. x IN group_carrier(unit_group(adele_ring l))
          ==> ?!y. y IN IMAGE (adele_map l)
                          {c | ring_unit l c /\
                               algebra_norm (k,l) h c = ring_1 k} /\
                   group_mul (unit_group(adele_ring l)) y x IN om)
     ==> ?lam. &0 < lam /\
               !F1:orbv_ak->complex.
                  measure_measurable
                   (restrict_measure nuzk
                     (IMAGE (idelic_norm (k,l) h)
                            {y | ring_unit (adele_ring l) y})) F1
                  ==> measure_integral (restrict_measure nuzl om)
                       (\z. F1(idelic_norm (k,l) h z)) =
                      Cx lam *
                      measure_integral
                       (restrict_measure nuzk
                         (IMAGE (idelic_norm (k,l) h)
                                {y | ring_unit (adele_ring l) y})) F1`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (n,th) -> LABEL_TAC n th)
     (zip ["cyc"; "hk"; "hl"; "omb"; "omx"] (CONJUNCTS th))) THEN
  USE_THEN "cyc" (STRIP_ASSUME_TAC o REWRITE_RULE[cbd_cyclic_extension]) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    IDELIC_NORM_UNIT_CLAUSES) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "nu") (CONJUNCTS_THEN2
    (LABEL_TAC "n1") (CONJUNCTS_THEN2 (LABEL_TAC "ninv")
      (LABEL_TAC "nmul")))) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    CONTINUOUS_MAP_IDELIC_NORM) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "ncont" o CONJUNCT2) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    IDELIC_NORM_OPEN_MAP_GALOIS) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "nopen") THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    IDELIC_NORM_IMAGE_OPEN) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "nio") THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    ORBV_IDELIC_NORM_KERNEL_COVER) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c0:orbv_al->bool`
    (CONJUNCTS_THEN2 (LABEL_TAC "c0c") (LABEL_TAC "ker"))) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`]
    ORBV_NORM_ONE_PRINCIPAL_SUBGROUP) THEN
  ANTS_TAC THENL [USE_THEN "cyc" ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "p1s") THEN
  MP_TAC(ISPECL
   [`unit_group(adele_ring (l:B ring))`; `idele_topology (l:B ring)`;
    `nuzl:(orbv_al)measure_space`] HAAR_MEASURE_BASIC_FACTS) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [USE_THEN "hl" ACCEPT_TAC;
      MATCH_MP_TAC SECOND_COUNTABLE_IDELE_TOPOLOGY THEN
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (n,th) -> LABEL_TAC n th)
     (zip ["zc1"; "zc2"; "zc3"; "zb"; "zk"; "zsf"] (CONJUNCTS th))) THEN
  SUBGOAL_THEN
   `!x:B. x IN ring_carrier l
          ==> idelic_norm (k,l) (h:A->B) (adele_map l x) =
              adele_map k (algebra_norm (k,l) h x)`
   (LABEL_TAC "nam") THENL
   [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC IDELIC_NORM_ADELE_MAP THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `adele_map k (ring_1 k) = ring_1 (adele_ring (k:A ring))`
   (LABEL_TAC "am1") THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_1 THEN
    MATCH_MP_TAC RING_MONOMORPHISM_IMP_HOMOMORPHISM THEN
    MATCH_MP_TAC RING_MONOMORPHISM_ADELE_MAP THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[GSYM(CONJUNCT1 UNIT_GROUP)] THEN
  ABBREV_TAC `nm = idelic_norm (k:A ring,l:B ring) h` THEN
  ABBREV_TAC
   `ni = IMAGE (nm:orbv_al->orbv_ak)
               (group_carrier (unit_group (adele_ring (l:B ring))))` THEN
  ABBREV_TAC
   `p1 = IMAGE (adele_map (l:B ring))
               {c | ring_unit l c /\
                    algebra_norm (k,l) (h:A->B) c = ring_1 k}` THEN
  SUBGOAL_THEN
   `group_homomorphism
     (unit_group (adele_ring (l:B ring)),unit_group (adele_ring (k:A ring)))
     (nm:orbv_al->orbv_ak)`
   (LABEL_TAC "hom0") THENL
   [REWRITE_TAC[GROUP_HOMOMORPHISM; UNIT_GROUP; SUBSET; FORALL_IN_IMAGE;
                IN_ELIM_THM] THEN
    CONJ_TAC THENL [USE_THEN "nu" ACCEPT_TAC; USE_THEN "nmul" ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(ni:orbv_ak->bool) subgroup_of unit_group (adele_ring (k:A ring))`
   (LABEL_TAC "nis") THENL
   [EXPAND_TAC "ni" THEN MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `unit_group (adele_ring (l:B ring))` THEN
    CONJ_TAC THENL
     [USE_THEN "hom0" ACCEPT_TAC; REWRITE_TAC[CARRIER_SUBGROUP_OF]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`unit_group (adele_ring (k:A ring))`; `idele_topology (k:A ring)`;
    `nuzk:(orbv_ak)measure_space`; `ni:orbv_ak->bool`]
    HAAR_MEASURE_RESTRICT_OPEN_SUBGROUP) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "hk" ACCEPT_TAC; USE_THEN "nis" ACCEPT_TAC;
      USE_THEN "nio" ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "hn1") THEN
  SUBGOAL_THEN
   `IMAGE (nm:orbv_al->orbv_ak)
          (group_carrier (unit_group (adele_ring (l:B ring)))) SUBSET ni`
   (LABEL_TAC "nim") THENL
   [EXPAND_TAC "ni" THEN REWRITE_TAC[SUBSET_REFL]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`unit_group (adele_ring (l:B ring))`; `idele_topology (l:B ring)`;
    `subgroup_generated (unit_group (adele_ring (k:A ring)))
                        (ni:orbv_ak->bool)`;
    `subtopology (idele_topology (k:A ring)) (ni:orbv_ak->bool)`;
    `nuzl:(orbv_al)measure_space`;
    `restrict_measure (nuzk:(orbv_ak)measure_space) ni`;
    `nm:orbv_al->orbv_ak`; `p1:orbv_al->bool`; `c0:orbv_al->bool`;
    `om:orbv_al->bool`]
    HAAR_MEASURE_PUSHFORWARD_RESTRICT_FUNDAMENTAL_DOMAIN_EQ_SCALE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REWRITE_TAC[ABELIAN_UNIT_GROUP];
      MATCH_MP_TAC ABELIAN_SUBGROUP_GENERATED THEN
      REWRITE_TAC[ABELIAN_UNIT_GROUP];
      USE_THEN "hl" ACCEPT_TAC;
      USE_THEN "hn1" ACCEPT_TAC;
      MATCH_MP_TAC SECOND_COUNTABLE_IDELE_TOPOLOGY THEN
      FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC GROUP_HOMOMORPHISM_INTO_SUBGROUP THEN
      CONJ_TAC THENL [USE_THEN "hom0" ACCEPT_TAC; USE_THEN "nim" ACCEPT_TAC];
      REWRITE_TAC[CONTINUOUS_MAP_IN_SUBTOPOLOGY] THEN
      CONJ_TAC THENL
       [USE_THEN "ncont" ACCEPT_TAC;
        USE_THEN "zc2" SUBST1_TAC THEN USE_THEN "nim" ACCEPT_TAC];
      MATCH_MP_TAC OPEN_MAP_INTO_SUBTOPOLOGY THEN
      CONJ_TAC THENL
       [USE_THEN "nopen" ACCEPT_TAC;
        USE_THEN "zc2" SUBST1_TAC THEN USE_THEN "nim" ACCEPT_TAC];
      MP_TAC(ISPECL [`unit_group (adele_ring (k:A ring))`;
                     `ni:orbv_ak->bool`]
        CARRIER_SUBGROUP_GENERATED_SUBGROUP) THEN
      ANTS_TAC THENL
       [USE_THEN "nis" ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
      FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "p1s" ACCEPT_TAC;
      MATCH_MP_TAC COUNTABLE_SUBSET THEN
      EXISTS_TAC `principal_ideles (l:B ring)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC COUNTABLE_PRINCIPAL_IDELES THEN FIRST_ASSUM ACCEPT_TAC;
        EXPAND_TAC "p1" THEN REWRITE_TAC[principal_ideles] THEN
        MATCH_MP_TAC IMAGE_SUBSET THEN SIMP_TAC[SUBSET; IN_ELIM_THM]];
      EXPAND_TAC "p1" THEN
      REWRITE_TAC[FORALL_IN_IMAGE; IN_ELIM_THM; SUBGROUP_GENERATED;
                  UNIT_GROUP] THEN
      X_GEN_TAC `c:B` THEN STRIP_TAC THEN
      USE_THEN "nam" (MP_TAC o SPEC `c:B`) THEN
      ANTS_TAC THENL
       [MATCH_MP_TAC RING_UNIT_IN_CARRIER THEN FIRST_ASSUM ACCEPT_TAC;
        DISCH_THEN SUBST1_TAC] THEN
      ASM_REWRITE_TAC[];
      USE_THEN "c0c" ACCEPT_TAC;
      REWRITE_TAC[group_kernel; group_setmul; SUBSET; IN_ELIM_THM;
                  SUBGROUP_GENERATED; UNIT_GROUP] THEN
      X_GEN_TAC `z:orbv_al` THEN STRIP_TAC THEN
      USE_THEN "ker" (MP_TAC o SPEC `z:orbv_al`) THEN
      ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `c:B` (X_CHOOSE_THEN `v:orbv_al`
        STRIP_ASSUME_TAC)) THEN
      MAP_EVERY EXISTS_TAC [`adele_map (l:B ring) c`; `v:orbv_al`] THEN
      REPEAT CONJ_TAC THENL
       [EXPAND_TAC "p1" THEN REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
        EXISTS_TAC `c:B` THEN ASM_REWRITE_TAC[];
        FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC];
      MATCH_MP_TAC FUNDAMENTAL_DOMAIN_OF_EXACT_SUBGROUP THEN
      REPEAT CONJ_TAC THENL
       [USE_THEN "p1s" ACCEPT_TAC;
        USE_THEN "zc3" ACCEPT_TAC;
        USE_THEN "zb" MATCH_MP_TAC THEN USE_THEN "omb" ACCEPT_TAC;
        USE_THEN "omx" ACCEPT_TAC]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `lam:real`
    (CONJUNCTS_THEN2 (LABEL_TAC "lam") (LABEL_TAC "sc"))) THEN
  EXISTS_TAC `lam:real` THEN
  CONJ_TAC THENL [USE_THEN "lam" ACCEPT_TAC; ALL_TAC] THEN
  X_GEN_TAC `F1:orbv_ak->complex` THEN DISCH_THEN(LABEL_TAC "f1m") THEN
  SUBGOAL_THEN `(om:orbv_al->bool) IN measure_sets nuzl`
   (LABEL_TAC "omm") THENL
   [USE_THEN "zb" MATCH_MP_TAC THEN USE_THEN "omb" ACCEPT_TAC; ALL_TAC] THEN
  USE_THEN "omm" (fun th ->
    MAP_EVERY (fun (n,th) -> LABEL_TAC n th)
     (zip ["rc"; "rs"; "rf"; "rv"]
          (CONJUNCTS(MATCH_MP RESTRICT_MEASURE th)))) THEN
  SUBGOAL_THEN
   `!x:orbv_al. x IN om
                ==> x IN group_carrier (unit_group (adele_ring (l:B ring)))`
   (LABEL_TAC "omc") THENL
   [MP_TAC(ISPECL [`idele_topology (l:B ring)`; `om:orbv_al->bool`]
      BOREL_IN_SUBSET_TOPSPACE) THEN
    ANTS_TAC THENL [USE_THEN "omb" ACCEPT_TAC; ALL_TAC] THEN
    USE_THEN "zc2" SUBST1_TAC THEN REWRITE_TAC[SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:orbv_al. x IN measure_carrier (restrict_measure nuzl om)
                ==> (nm:orbv_al->orbv_ak) x IN ni`
   (LABEL_TAC "pim") THENL
   [USE_THEN "rc" SUBST1_TAC THEN X_GEN_TAC `x:orbv_al` THEN DISCH_TAC THEN
    USE_THEN "nim" MP_TAC THEN REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN MATCH_MP_TAC THEN USE_THEN "omc" MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  USE_THEN "pim" (fun th ->
    MAP_EVERY (fun (n,th) -> LABEL_TAC n th)
     (zip ["pc"; "ps"; "pf"; "pv"]
          (CONJUNCTS(MATCH_MP PUSHFORWARD_MEASURE th)))) THEN
  SUBGOAL_THEN
   `topspace (subtopology (idele_topology (k:A ring)) ni) =
    (ni:orbv_ak->bool)`
   (LABEL_TAC "tsn") THENL
   [REWRITE_TAC[TOPSPACE_SUBTOPOLOGY] THEN
    MP_TAC(ISPECL [`idele_topology (k:A ring)`; `ni:orbv_ak->bool`]
      OPEN_IN_SUBSET) THEN
    ANTS_TAC THENL [USE_THEN "nio" ACCEPT_TAC; SET_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`subtopology (idele_topology (k:A ring)) (ni:orbv_ak->bool)`;
    `restrict_measure (nuzk:(orbv_ak)measure_space) ni`;
    `pushforward_measure (nm:orbv_al->orbv_ak) ni
                         (restrict_measure nuzl om)`;
    `lam:real`; `F1:orbv_ak->complex`]
    RADON_MEASURE_BOREL_SCALED_INTEGRAL) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "lam" ACCEPT_TAC;
      USE_THEN "hn1" (MP_TAC o REWRITE_RULE[haar_measure]) THEN SIMP_TAC[];
      USE_THEN "pc" SUBST1_TAC THEN USE_THEN "tsn" SUBST1_TAC THEN REFL_TAC;
      X_GEN_TAC `t:orbv_ak->bool` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(t:orbv_ak->bool) SUBSET ni` ASSUME_TAC THENL
       [MP_TAC(ISPECL
         [`subtopology (idele_topology (k:A ring)) (ni:orbv_ak->bool)`;
          `t:orbv_ak->bool`] BOREL_IN_SUBSET_TOPSPACE) THEN
        ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
        USE_THEN "tsn" SUBST1_TAC THEN REWRITE_TAC[];
        ALL_TAC] THEN
      USE_THEN "sc" (MP_TAC o SPEC `t:orbv_ak->bool`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      USE_THEN "ps" SUBST1_TAC THEN USE_THEN "pf" SUBST1_TAC THEN
      USE_THEN "pv" SUBST1_TAC THEN USE_THEN "rc" SUBST1_TAC THEN
      USE_THEN "rs" SUBST1_TAC THEN USE_THEN "rf" SUBST1_TAC THEN
      USE_THEN "rv" SUBST1_TAC THEN
      ASM_REWRITE_TAC[IN_ELIM_THM; SUBSET_RESTRICT];
      USE_THEN "f1m" ACCEPT_TAC];
    DISCH_THEN(MP_TAC o CONJUNCT2)] THEN
  USE_THEN "pim" (MP_TAC o CONJUNCT2 o ISPEC `F1:orbv_ak->complex` o
    MATCH_MP MEASURE_INTEGRAL_PUSHFORWARD) THEN
  REWRITE_TAC[o_DEF; COMPLEX_CMUL] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  DISCH_THEN ACCEPT_TAC);;
(* ------------------------------------------------------------------------- *)
(* The measure of a band is proportional to the logarithm of its width: a    *)
(* family of sets bs a b (0 < a <= b) that is measurable, finite for a < b,  *)
(* splits at intermediate points, has disjoint degenerate members, is        *)
(* monotone and has values invariant under scaling.                          *)
(* ------------------------------------------------------------------------- *)

let MEASURE_BAND_FUNCTION_LOG = prove
 (`!(m:A measure_space) (bs:real->real->A->bool).
     (!a b. &0 < a /\ a <= b ==> bs a b IN measure_sets m) /\
     (!a b. &0 < a /\ a < b ==> bs a b IN measure_finite m) /\
     (!a b c. &0 < a /\ a <= b /\ b <= c
              ==> bs a c = bs a b UNION bs b c /\
                  bs a b INTER bs b c = bs b b) /\
     (!a b. &0 < a /\ a < b ==> DISJOINT (bs a a) (bs b b)) /\
     (!a b a' b'. &0 < a /\ a <= a' /\ a' <= b' /\ b' <= b
                  ==> bs a' b' SUBSET bs a b) /\
     (!a b c. &0 < c /\ &0 < a /\ a <= b
              ==> measure_value m (bs (c * a) (c * b)) =
                  measure_value m (bs a b))
     ==> !a b. &0 < a /\ a <= b
               ==> measure_value m (bs a b) =
                   measure_value m (bs (&1) (exp(&1))) * log(b / a)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (n,th) -> LABEL_TAC n th)
     (zip ["ms"; "fin0"; "spl"; "dj"; "mono"; "sc"] (CONJUNCTS th))) THEN
  SUBGOAL_THEN
   `!a b. &0 < a /\ a <= b
          ==> (bs:real->real->A->bool) a b IN measure_finite m`
   (LABEL_TAC "fin") THENL
   [REPEAT STRIP_TAC THEN ASM_CASES_TAC `a:real = b` THENL
     [MATCH_MP_TAC MEASURE_FINITE_SUBSET THEN
      EXISTS_TAC `(bs:real->real->A->bool) a (&2 * a)` THEN
      REPEAT CONJ_TAC THENL
       [USE_THEN "ms" MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
        USE_THEN "fin0" MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
        USE_THEN "mono" MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC];
      USE_THEN "fin0" MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  ABBREV_TAC
   `dz = measure_value (m:A measure_space) (bs (&1) (&1))` THEN
  SUBGOAL_THEN
   `!b. &0 < b ==> measure_value (m:A measure_space) (bs b b) = dz`
   (LABEL_TAC "F4") THENL
   [X_GEN_TAC `b:real` THEN DISCH_TAC THEN
    USE_THEN "sc" (MP_TAC o SPECL [`&1`; `&1`; `b:real`]) THEN
    REWRITE_TAC[REAL_MUL_RID; REAL_LT_01; REAL_LE_REFL] THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a b c. &0 < a /\ a <= b /\ b <= c
            ==> measure_value (m:A measure_space) (bs a c) =
                measure_value m (bs a b) + measure_value m (bs b c) - dz`
   (LABEL_TAC "F1") THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "spl" (MP_TAC o SPECL [`a:real`; `b:real`; `c:real`]) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC (LABEL_TAC "ie")) THEN
    MP_TAC(ISPECL [`m:A measure_space`; `(bs:real->real->A->bool) a b`;
                   `(bs:real->real->A->bool) b c`] MEASURE_VALUE_UNION) THEN
    ANTS_TAC THENL
     [CONJ_TAC THEN USE_THEN "fin" MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "ie" SUBST1_TAC THEN
    USE_THEN "F4" (MP_TAC o SPEC `b:real`) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
    REFL_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a b a' b'. &0 < a /\ a <= a' /\ a' <= b' /\ b' <= b
                ==> measure_value (m:A measure_space) (bs a' b') <=
                    measure_value m (bs a b)`
   (LABEL_TAC "F2") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC MEASURE_VALUE_MONO THEN
    REPEAT CONJ_TAC THENL
     [USE_THEN "ms" MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
      USE_THEN "fin" MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
      USE_THEN "mono" MATCH_MP_TAC THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a b. &0 < a /\ a < b
          ==> dz + dz <= measure_value (m:A measure_space) (bs a b)`
   (LABEL_TAC "F3") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC
     `measure_value m ((bs:real->real->A->bool) a a UNION bs b b)` THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`m:A measure_space`; `(bs:real->real->A->bool) a a`;
                     `(bs:real->real->A->bool) b b`]
        MEASURE_VALUE_DISJOINT_UNION) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THENL
         [USE_THEN "fin" MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
          USE_THEN "fin" MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
          USE_THEN "dj" MATCH_MP_TAC THEN CONJ_TAC THEN
          FIRST_ASSUM ACCEPT_TAC];
        DISCH_THEN SUBST1_TAC] THEN
      SUBGOAL_THEN
       `measure_value (m:A measure_space)
                      ((bs:real->real->A->bool) a a) = dz /\
        measure_value m (bs b b) = dz`
       (CONJUNCTS_THEN2 SUBST1_TAC SUBST1_TAC) THENL
       [CONJ_TAC THEN USE_THEN "F4" MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
        REWRITE_TAC[REAL_LE_REFL]];
      MATCH_MP_TAC MEASURE_VALUE_MONO THEN REPEAT CONJ_TAC THENL
       [MP_TAC(ISPEC `m:A measure_space` MEASURE_FINITE_SUBSET_SETS) THEN
        REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
        MATCH_MP_TAC MEASURE_FINITE_UNION THEN CONJ_TAC THEN
        USE_THEN "fin" MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
        USE_THEN "fin" MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
        REWRITE_TAC[UNION_SUBSET] THEN CONJ_TAC THEN
        USE_THEN "mono" MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC]];
    ALL_TAC] THEN
  MP_TAC(SPEC
   `\(a:real) (b:real).
       measure_value (m:A measure_space) ((bs:real->real->A->bool) a b) - dz`
    REAL_BAND_FUNCTION_LOG) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      USE_THEN "sc" MATCH_MP_TAC THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      REPEAT STRIP_TAC THEN
      USE_THEN "F1" (MP_TAC o SPECL [`a:real`; `b:real`; `c:real`]) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      USE_THEN "F4" (MP_TAC o SPEC `b:real`) THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      REAL_ARITH_TAC;
      REPEAT STRIP_TAC THEN
      MATCH_MP_TAC(REAL_ARITH `x <= y ==> x - d <= y - d`) THEN
      USE_THEN "F2" MATCH_MP_TAC THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      REPEAT STRIP_TAC THEN
      USE_THEN "F4" (fun th ->
        FIRST_ASSUM(fun th2 -> SUBST1_TAC(MATCH_MP th th2))) THEN
      REWRITE_TAC[REAL_SUB_REFL]];
    DISCH_THEN(LABEL_TAC "lg")] THEN
  ABBREV_TAC
   `cq = measure_value (m:A measure_space) (bs (&1) (exp(&1))) - dz` THEN
  SUBGOAL_THEN `!t. &0 < t ==> dz <= cq * t` (LABEL_TAC "tb") THENL
   [X_GEN_TAC `t:real` THEN DISCH_TAC THEN
    SUBGOAL_THEN `&1 < exp t` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_EXP_LT_1 THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    USE_THEN "F3" (MP_TAC o SPECL [`&1`; `exp t`]) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [REWRITE_TAC[REAL_LT_01]; FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC] THEN
    USE_THEN "lg" (MP_TAC o SPECL [`&1`; `exp t`]) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [REWRITE_TAC[REAL_LT_01];
        MATCH_MP_TAC REAL_LT_IMP_LE THEN FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC] THEN
    REWRITE_TAC[REAL_DIV_1; LOG_EXP] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `dz = &0` (LABEL_TAC "dz0") THENL
   [MATCH_MP_TAC(REAL_ARITH `&0 <= d /\ ~(&0 < d) ==> d = &0`) THEN
    CONJ_TAC THENL
     [EXPAND_TAC "dz" THEN REWRITE_TAC[MEASURE_VALUE_POS]; DISCH_TAC] THEN
    ASM_CASES_TAC `&0 < cq` THENL
     [USE_THEN "tb" (MP_TAC o SPEC `dz / (&2 * cq)`) THEN
      ANTS_TAC THENL
       [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN `cq * dz / (&2 * cq) = dz / &2` SUBST1_TAC THENL
       [UNDISCH_TAC `&0 < cq` THEN CONV_TAC REAL_FIELD;
        ASM_REAL_ARITH_TAC];
      USE_THEN "tb" (MP_TAC o SPEC `&1`) THEN
      REWRITE_TAC[REAL_LT_01; REAL_MUL_RID] THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:real`; `b:real`] THEN STRIP_TAC THEN
  USE_THEN "lg" (MP_TAC o SPECL [`a:real`; `b:real`]) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_value (m:A measure_space) (bs (&1) (exp(&1))) = cq`
  SUBST1_TAC THENL
   [EXPAND_TAC "cq" THEN USE_THEN "dz0" SUBST1_TAC THEN
    REWRITE_TAC[REAL_SUB_RZERO];
    ALL_TAC] THEN
  USE_THEN "dz0" SUBST1_TAC THEN REWRITE_TAC[REAL_SUB_RZERO]);;

(* The set identities of the bands cut by a real function.                   *)

let ORBV_BAND_SETS = prove
 (`!(D:A->bool) hs (nm:A->real).
     (!a b c. a <= b /\ b <= c
              ==> D INTER {y | y IN hs /\ a <= nm y /\ nm y <= c} =
                  (D INTER {y | y IN hs /\ a <= nm y /\ nm y <= b}) UNION
                  (D INTER {y | y IN hs /\ b <= nm y /\ nm y <= c}) /\
                  (D INTER {y | y IN hs /\ a <= nm y /\ nm y <= b}) INTER
                  (D INTER {y | y IN hs /\ b <= nm y /\ nm y <= c}) =
                  D INTER {y | y IN hs /\ b <= nm y /\ nm y <= b}) /\
     (!a b. a < b
            ==> DISJOINT (D INTER {y | y IN hs /\ a <= nm y /\ nm y <= a})
                         (D INTER {y | y IN hs /\ b <= nm y /\ nm y <= b})) /\
     (!a b a' b'. a <= a' /\ b' <= b
                  ==> D INTER {y | y IN hs /\ a' <= nm y /\ nm y <= b'} SUBSET
                      D INTER {y | y IN hs /\ a <= nm y /\ nm y <= b})`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[EXTENSION; DISJOINT; SUBSET; IN_INTER; IN_UNION; IN_ELIM_THM;
              NOT_IN_EMPTY] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  TRY CONJ_TAC THEN X_GEN_TAC `y:A` THEN
  ASM_CASES_TAC `(y:A) IN D` THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `(y:A) IN hs` THEN ASM_REWRITE_TAC[] THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check
   (fun th -> is_binary "real_le" (concl th) ||
              is_binary "real_lt" (concl th)))) THEN
  REAL_ARITH_TAC);;

(* Every positive real is the norm of the determinant of an element of GL2   *)
(* of the adeles (a scalar matrix).                                          *)

let ORBV_GL2_NORM_SURJ = prove
 (`!(k:A ring) q.
     number_field k /\ &0 < q
     ==> ?x:orbv_ak^2^2.
           x IN group_carrier(general_linear_group(adele_ring k)) /\
           idele_norm k (ring_matrix_det (adele_ring k) x) = q`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `sqrt q`]
    EXISTS_IDELE_NORM_EQ_AND_SND_EQ_ONE) THEN
  ASM_SIMP_TAC[SQRT_POS_LT] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:orbv_ak` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (K ALL_TAC) ASSUME_TAC))) THEN
  EXISTS_TAC `ring_matrix_scalar (adele_ring (k:A ring)) u:orbv_ak^2^2` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_SCALAR] THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_det (adele_ring (k:A ring))
      (ring_matrix_scalar (adele_ring k) u:orbv_ak^2^2) =
    ring_pow (adele_ring k) u 2`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`adele_ring (k:A ring)`; `u:orbv_ak`]
      (INST_TYPE [`:2`,`:N`] RING_MATRIX_DET_SCALAR)) THEN
    ASM_SIMP_TAC[RING_UNIT_IN_CARRIER; DIMINDEX_2];
    ALL_TAC] THEN
  ASM_SIMP_TAC[IDELE_NORM_RING_POW] THEN MATCH_MP_TAC SQRT_POW_2 THEN
  MATCH_MP_TAC REAL_LT_IMP_LE THEN FIRST_ASSUM ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* The band of the centralizer on the lower side: its measure in a           *)
(* fundamental domain of the rational centralizer is proportional to the     *)
(* logarithm of the width. The finiteness of the bands is the FINITENESS     *)
(* half of the statement ADELE_GL2_CENTRALIZER_BAND_POS_FINITE (its          *)
(* positivity half is not used).                                             *)
(* ------------------------------------------------------------------------- *)

let ORBV_LOWER_BAND_LOG = prove
 (`!(k:A ring) (c:A^2^2) nu1 dt.
     number_field k /\ c IN gl2_elliptic_cell k /\
     haar_measure (subgroup_generated (general_linear_group(adele_ring k))
       (group_centralizer (general_linear_group(adele_ring k))
       {ring_matrix_map (adele_map k) c:orbv_ak^2^2})) (subtopology
       (general_linear_topology (adele_ring k) (adele_topology k))
       (group_centralizer (general_linear_group(adele_ring k))
       {ring_matrix_map (adele_map k) c:orbv_ak^2^2}))
                  nu1 /\
     fundamental_domain (IMAGE (ring_matrix_map (adele_map k))
       (group_centralizer (general_linear_group k) {c})) (group_mul
       (general_linear_group(adele_ring k))) nu1 dt
     ==> !a b. &0 < a /\ a <= b
               ==> (a < b
                    ==> dt INTER
                        {t | t IN (group_centralizer
                          (general_linear_group(adele_ring k))
                          {ring_matrix_map (adele_map k) c:orbv_ak^2^2}) /\ a
                          <= (idele_norm k (ring_matrix_det (adele_ring k) t))
                          /\ (idele_norm k (ring_matrix_det (adele_ring k) t))
                          <= b} IN
                        measure_finite nu1) /\
                   measure_value nu1
                    (dt INTER
                     {t | t IN (group_centralizer
                       (general_linear_group(adele_ring k)) {ring_matrix_map
                       (adele_map k) c:orbv_ak^2^2}) /\ a <= (idele_norm k
                       (ring_matrix_det (adele_ring k) t)) /\ (idele_norm k
                       (ring_matrix_det (adele_ring k) t)) <= b}) =
                   measure_value nu1
                    (dt INTER
                     {t | t IN (group_centralizer
                       (general_linear_group(adele_ring k)) {ring_matrix_map
                       (adele_map k) c:orbv_ak^2^2}) /\ &1 <= (idele_norm k
                       (ring_matrix_det (adele_ring k) t)) /\
                          (idele_norm k (ring_matrix_det (adele_ring k) t)) <=
                            exp(&1)}) *
                   log(b / a)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (n,th) -> LABEL_TAC n th)
     (zip ["nf"; "cell"; "hnu"; "fd"] (CONJUNCTS th))) THEN
  MP_TAC(SPEC `k:A ring` ORBV_ADELE_GL2_FACTS) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `c:A^2^2`] ORBV_ELLIPTIC_ADELIC_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`;
                 `ring_matrix_map (adele_map (k:A ring))
                   (c:A^2^2):orbv_ak^2^2`]
    ORBV_CENTRALIZER_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "hsub")
    (CONJUNCTS_THEN2 (LABEL_TAC "hcl") (LABEL_TAC "hab"))) THEN
  MP_TAC(SPEC `k:A ring` ORBV_IDELE_NORM_DET_FACTS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "nmul" o CONJUNCT1) THEN
  SUBGOAL_THEN
   `fundamental_domain (IMAGE (ring_matrix_map (adele_map k))
     (group_centralizer (general_linear_group k) {c})) (\a x. ring_matrix_mul
     (adele_ring k) a x) nu1
      (dt:orbv_ak^2^2->bool)`
   (LABEL_TAC "fd2") THENL
   [USE_THEN "fd" MP_TAC THEN REWRITE_TAC[GENERAL_LINEAR_GROUP; ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a b. &0 < a /\ a < b
          ==> (dt:orbv_ak^2^2->bool) INTER
              {t | a <= (idele_norm k (ring_matrix_det (adele_ring k) t)) /\
                (idele_norm k (ring_matrix_det (adele_ring k) t)) <= b} IN
                measure_finite nu1`
   (LABEL_TAC "fin0") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `c:A^2^2`; `nu1:(orbv_ak^2^2)measure_space`; `a:real`;
      `b:real`] ADELE_GL2_CENTRALIZER_BAND_POS_FINITE) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `dt:orbv_ak^2^2->bool` o CONJUNCT2) THEN
    ANTS_TAC THENL [USE_THEN "fd2" ACCEPT_TAC; SIMP_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC
   `ca:orbv_ak^2^2 = ring_matrix_map (adele_map (k:A ring)) (c:A^2^2)` THEN
  ABBREV_TAC
   `G = general_linear_group(adele_ring (k:A ring)):(orbv_ak^2^2)group` THEN
  ABBREV_TAC
   `top = general_linear_topology (adele_ring (k:A ring)) (adele_topology k)
          :(orbv_ak^2^2)topology` THEN
  ABBREV_TAC `hs = group_centralizer G {ca:orbv_ak^2^2}` THEN
  SUBGOAL_THEN `(hs:orbv_ak^2^2->bool) SUBSET group_carrier G`
   (LABEL_TAC "hsg") THENL
   [MATCH_MP_TAC SUBGROUP_OF_IMP_SUBSET THEN USE_THEN "hsub" ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `topspace top = group_carrier (G:(orbv_ak^2^2)group)`
   (LABEL_TAC "tg") THENL
   [MAP_EVERY EXPAND_TAC ["top"; "G"] THEN
    REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY];
    ALL_TAC] THEN
  SUBGOAL_THEN `(dt:orbv_ak^2^2->bool) IN measure_sets nu1`
   (LABEL_TAC "dtm") THENL
   [USE_THEN "fd"
     (ACCEPT_TAC o CONJUNCT1 o REWRITE_RULE[fundamental_domain]);
    ALL_TAC] THEN
  SUBGOAL_THEN `(dt:orbv_ak^2^2->bool) SUBSET hs` (LABEL_TAC "dth") THENL
   [MP_TAC(ISPECL
     [`subgroup_generated G (hs:orbv_ak^2^2->bool)`;
      `subtopology top (hs:orbv_ak^2^2->bool)`;
      `nu1:(orbv_ak^2^2)measure_space`] HAAR_MEASURE_BASIC_FACTS) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [USE_THEN "hnu" ACCEPT_TAC;
        MATCH_MP_TAC SECOND_COUNTABLE_SUBTOPOLOGY THEN
        FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o el 2 o CONJUNCTS) THEN
    MP_TAC(ISPECL [`G:(orbv_ak^2^2)group`; `hs:orbv_ak^2^2->bool`]
      CARRIER_SUBGROUP_GENERATED_SUBGROUP) THEN
    ANTS_TAC THENL [USE_THEN "hsub" ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC MEASURE_SETS_SUBSET_CARRIER THEN USE_THEN "dtm" ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a b. {t:orbv_ak^2^2 | t IN hs /\ a <= (idele_norm k (ring_matrix_det
     (adele_ring k) t)) /\ (idele_norm k (ring_matrix_det (adele_ring k) t))
     <= b} IN
          measure_sets nu1`
   (LABEL_TAC "bm") THENL
   [REPEAT GEN_TAC THEN
    SUBGOAL_THEN
     `!s:orbv_ak^2^2->bool.
        borel_in (subtopology top hs) s ==> s IN measure_sets nu1`
    MATCH_MP_TAC THENL
     [USE_THEN "hnu" MP_TAC THEN
      REWRITE_TAC[haar_measure; radon_measure] THEN SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `{t:orbv_ak^2^2 | t IN hs /\ a <= (idele_norm k (ring_matrix_det
       (adele_ring k) t)) /\ (idele_norm k (ring_matrix_det (adele_ring k) t))
       <= b} =
      {gx | gx IN topspace top /\ (idele_norm k (ring_matrix_det (adele_ring
        k) gx)) IN real_interval[a,b]} INTER hs`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM; IN_REAL_INTERVAL] THEN
      X_GEN_TAC `y:orbv_ak^2^2` THEN
      ASM_CASES_TAC `(y:orbv_ak^2^2) IN hs` THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `(y:orbv_ak^2^2) IN group_carrier G`
       (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "hsg" MP_TAC THEN REWRITE_TAC[SUBSET] THEN
      DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC BOREL_IN_INTER_SUBTOPOLOGY THEN
    MATCH_MP_TAC CLOSED_IMP_BOREL_IN THEN
    MATCH_MP_TAC CLOSED_IN_CONTINUOUS_MAP_PREIMAGE THEN
    EXISTS_TAC `euclideanreal` THEN
    REWRITE_TAC[GSYM REAL_CLOSED_IN; REAL_CLOSED_REAL_INTERVAL] THEN
    MP_TAC(ISPEC `k:A ring` CONTINUOUS_MAP_IDELE_NORM_DET) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a b. &0 < a /\ a < b
          ==> (dt:orbv_ak^2^2->bool) INTER
              {t | t IN hs /\ a <= (idele_norm k (ring_matrix_det (adele_ring
                k) t)) /\ (idele_norm k (ring_matrix_det (adele_ring k) t)) <=
                b} IN
              measure_finite nu1`
   (LABEL_TAC "finc") THENL
   [MAP_EVERY X_GEN_TAC [`a:real`; `b:real`] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(dt:orbv_ak^2^2->bool) INTER
      {t | t IN hs /\ a <= (idele_norm k (ring_matrix_det (adele_ring k) t))
        /\ (idele_norm k (ring_matrix_det (adele_ring k) t)) <= b} =
      dt INTER {t | a <= (idele_norm k (ring_matrix_det (adele_ring k) t)) /\
        (idele_norm k (ring_matrix_det (adele_ring k) t)) <= b}`
    SUBST1_TAC THENL
     [USE_THEN "dth" MP_TAC THEN
      REWRITE_TAC[EXTENSION; SUBSET; IN_INTER; IN_ELIM_THM] THEN
      MESON_TAC[];
      USE_THEN "fin0" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a b. &0 < a /\ a <= b
          ==> measure_value nu1
               ((dt:orbv_ak^2^2->bool) INTER
                {t | t IN hs /\ a <= (idele_norm k (ring_matrix_det
                  (adele_ring k) t)) /\ (idele_norm k (ring_matrix_det
                  (adele_ring k) t)) <= b}) =
              measure_value nu1
               (dt INTER
                {t | t IN hs /\ &1 <= (idele_norm k (ring_matrix_det
                  (adele_ring k) t)) /\ (idele_norm k (ring_matrix_det
                  (adele_ring k) t)) <= exp(&1)}) *
              log(b / a)`
   (LABEL_TAC "lg") THENL
   [ALL_TAC;
    MAP_EVERY X_GEN_TAC [`a:real`; `b:real`] THEN STRIP_TAC THEN
    CONJ_TAC THENL
     [DISCH_TAC THEN USE_THEN "finc" MATCH_MP_TAC THEN
      CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "lg" MATCH_MP_TAC THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC]]
        THEN
  MP_TAC(ISPECL
   [`nu1:(orbv_ak^2^2)measure_space`;
    `\(a:real) (b:real).
        (dt:orbv_ak^2^2->bool) INTER
        {t | t IN hs /\ a <= (idele_norm k (ring_matrix_det (adele_ring k) t))
          /\ (idele_norm k (ring_matrix_det (adele_ring k) t)) <= b}`]
    MEASURE_BAND_FUNCTION_LOG) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  MP_TAC(ISPECL
   [`dt:orbv_ak^2^2->bool`; `hs:orbv_ak^2^2->bool`;
    `\t:orbv_ak^2^2. (idele_norm k (ring_matrix_det (adele_ring k) t))`]
      ORBV_BAND_SETS) THEN
  REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "s1")
    (CONJUNCTS_THEN2 (LABEL_TAC "s2") (LABEL_TAC "s3"))) THEN
  REPEAT CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`a:real`; `b:real`] THEN DISCH_TAC THEN
    MATCH_MP_TAC MEASURE_SETS_INTER THEN CONJ_TAC THENL
     [USE_THEN "dtm" ACCEPT_TAC; USE_THEN "bm" MATCH_ACCEPT_TAC];
    MAP_EVERY X_GEN_TAC [`a:real`; `b:real`] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(dt:orbv_ak^2^2->bool) INTER
      {t | t IN hs /\ a <= (idele_norm k (ring_matrix_det (adele_ring k) t))
        /\ (idele_norm k (ring_matrix_det (adele_ring k) t)) <= b} =
      dt INTER {t | a <= (idele_norm k (ring_matrix_det (adele_ring k) t)) /\
        (idele_norm k (ring_matrix_det (adele_ring k) t)) <= b}`
    SUBST1_TAC THENL
     [USE_THEN "dth" MP_TAC THEN
      REWRITE_TAC[EXTENSION; SUBSET; IN_INTER; IN_ELIM_THM] THEN
      MESON_TAC[];
      USE_THEN "fin0" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    MAP_EVERY X_GEN_TAC [`a:real`; `b:real`; `q:real`] THEN STRIP_TAC THEN
    USE_THEN "s1" MATCH_MP_TAC THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    MAP_EVERY X_GEN_TAC [`a:real`; `b:real`] THEN STRIP_TAC THEN
    USE_THEN "s2" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    MAP_EVERY X_GEN_TAC [`a:real`; `b:real`; `a1:real`; `b1:real`] THEN
    STRIP_TAC THEN USE_THEN "s3" MATCH_MP_TAC THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:real`; `b:real`; `q:real`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `inv q:real`] ORBV_GL2_NORM_SURJ) THEN
  ASM_REWRITE_TAC[REAL_LT_INV_EQ] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:orbv_ak^2^2`
    (CONJUNCTS_THEN2 (LABEL_TAC "xg") (LABEL_TAC "xn"))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `c:A^2^2`; `nu1:(orbv_ak^2^2)measure_space`; `a:real`;
    `b:real`; `dt:orbv_ak^2^2->bool`; `x:orbv_ak^2^2`] ORBV_LOWER_BAND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; det_norm_slab] THEN
  X_GEN_TAC `y:orbv_ak^2^2` THEN
  ASM_CASES_TAC `(y:orbv_ak^2^2) IN hs` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(y:orbv_ak^2^2) IN group_carrier G` ASSUME_TAC THENL
   [USE_THEN "hsg" MP_TAC THEN REWRITE_TAC[SUBSET] THEN
    DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `group_mul G (y:orbv_ak^2^2) x IN group_carrier G`
   (fun th -> REWRITE_TAC[th]) THENL
   [MATCH_MP_TAC GROUP_MUL THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  USE_THEN "nmul" (MP_TAC o SPECL [`y:orbv_ak^2^2`; `x:orbv_ak^2^2`]) THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "xn" SUBST1_TAC THEN REWRITE_TAC[GSYM real_div] THEN
  ASM_SIMP_TAC[REAL_LE_RDIV_EQ; REAL_LE_LDIV_EQ] THEN REAL_ARITH_TAC);;
(* ------------------------------------------------------------------------- *)
(* A measure preserving group isomorphism th between the carriers h2 and h1  *)
(* of two measures transports fundamental domains (by preimages).            *)
(* ------------------------------------------------------------------------- *)

let FUNDAMENTAL_DOMAIN_PREIMAGE_ISOMORPHISM = prove
 (`!(G1:A group) (G2:B group) m1 m2 h1 h2 (th:B->A) gam1 dt1.
     h2 subgroup_of G2 /\
     measure_carrier m1 = h1 /\ measure_carrier m2 = h2 /\
     (!x. x IN h2 ==> th x IN h1) /\
     (!x x'. x IN h2 /\ x' IN h2 /\ th x = th x' ==> x = x') /\
     (!s. s IN h1 ==> ?x. x IN h2 /\ th x = s) /\
     (!x x'. x IN h2 /\ x' IN h2
             ==> th(group_mul G2 x x') = group_mul G1 (th x) (th x')) /\
     (!D. D SUBSET h1
          ==> ({x | x IN h2 /\ th x IN D} IN measure_sets m2 <=>
               D IN measure_sets m1) /\
              ({x | x IN h2 /\ th x IN D} IN measure_finite m2 <=>
               D IN measure_finite m1) /\
              measure_value m2 {x | x IN h2 /\ th x IN D} =
              measure_value m1 D) /\
     gam1 SUBSET h1 /\
     fundamental_domain gam1 (group_mul G1) m1 dt1
     ==> fundamental_domain {x | x IN h2 /\ th x IN gam1} (group_mul G2) m2
                            {x | x IN h2 /\ th x IN dt1}`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (n,th) -> LABEL_TAC n th)
     (zip ["h2s"; "c1"; "c2"; "tin"; "tinj"; "tsur"; "tmul"; "tr"; "g1h";
           "fd"] (CONJUNCTS th))) THEN
  USE_THEN "fd" (fun th ->
    MAP_EVERY (fun (n,th) -> LABEL_TAC n th)
     (zip ["d1m"; "ae1"; "ov1"]
          (CONJUNCTS(REWRITE_RULE[fundamental_domain] th)))) THEN
  SUBGOAL_THEN `(dt1:A->bool) SUBSET h1` (LABEL_TAC "d1h") THENL
   [USE_THEN "c1" (SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC MEASURE_SETS_SUBSET_CARRIER THEN USE_THEN "d1m" ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!n:A->bool. measure_null m1 n ==> n SUBSET h1`
   (LABEL_TAC "nh") THENL
   [GEN_TAC THEN REWRITE_TAC[measure_null] THEN
    DISCH_THEN(MP_TAC o MATCH_MP MEASURE_FINITE_SUBSET_CARRIER o CONJUNCT1)
      THEN
    USE_THEN "c1" SUBST1_TAC THEN DISCH_THEN ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n:A->bool. measure_null m1 n
                ==> measure_null m2 {x:B | x IN h2 /\ (th:B->A) x IN n}`
   (LABEL_TAC "nt") THENL
   [GEN_TAC THEN DISCH_THEN(LABEL_TAC "nn") THEN
    REWRITE_TAC[measure_null] THEN
    USE_THEN "tr" (MP_TAC o SPEC `n:A->bool`) THEN
    ANTS_TAC THENL
     [USE_THEN "nh" MATCH_MP_TAC THEN USE_THEN "nn" ACCEPT_TAC;
      DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
    USE_THEN "nn" MP_TAC THEN REWRITE_TAC[measure_null];
    ALL_TAC] THEN
  REWRITE_TAC[fundamental_domain] THEN REPEAT CONJ_TAC THENL
   [USE_THEN "tr" (MP_TAC o SPEC `dt1:A->bool`) THEN
    ANTS_TAC THENL [USE_THEN "d1h" ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1 th]) THEN
    USE_THEN "d1m" ACCEPT_TAC;
    USE_THEN "ae1" MP_TAC THEN REWRITE_TAC[measure_ae; IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `n1:A->bool`
      (CONJUNCTS_THEN2 (LABEL_TAC "n1n") (LABEL_TAC "n1p"))) THEN
    EXISTS_TAC `{x:B | x IN h2 /\ (th:B->A) x IN n1}` THEN
    CONJ_TAC THENL
     [USE_THEN "nt" MATCH_MP_TAC THEN USE_THEN "n1n" ACCEPT_TAC; ALL_TAC] THEN
    X_GEN_TAC `x:B` THEN REWRITE_TAC[IN_ELIM_THM] THEN
    USE_THEN "c2" SUBST1_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "xh") (LABEL_TAC "xn")) THEN
    USE_THEN "n1p" (MP_TAC o SPEC `(th:B->A) x`) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [USE_THEN "c1" SUBST1_TAC THEN USE_THEN "tin" MATCH_MP_TAC THEN
        USE_THEN "xh" ACCEPT_TAC;
        REMOVE_THEN "xn" MP_TAC THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `z1:A`
      (CONJUNCTS_THEN2 (LABEL_TAC "z1g") (LABEL_TAC "z1d"))) THEN
    USE_THEN "tsur" (MP_TAC o SPEC `z1:A`) THEN
    ANTS_TAC THENL
     [USE_THEN "g1h" MP_TAC THEN REWRITE_TAC[SUBSET] THEN
      DISCH_THEN MATCH_MP_TAC THEN USE_THEN "z1g" ACCEPT_TAC;
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `z:B`
      (CONJUNCTS_THEN2 (LABEL_TAC "zh") (LABEL_TAC "zt"))) THEN
    EXISTS_TAC `z:B` THEN
    SUBGOAL_THEN
     `(th:B->A) (group_mul G2 z x) = group_mul G1 z1 (th x)`
    SUBST1_TAC THENL
     [USE_THEN "zt" (SUBST1_TAC o SYM) THEN USE_THEN "tmul" MATCH_MP_TAC THEN
      CONJ_TAC THENL [USE_THEN "zh" ACCEPT_TAC; USE_THEN "xh" ACCEPT_TAC];
      ALL_TAC] THEN
    USE_THEN "zt" SUBST1_TAC THEN
    REPEAT CONJ_TAC THENL
     [USE_THEN "zh" ACCEPT_TAC;
      USE_THEN "z1g" ACCEPT_TAC;
      MATCH_MP_TAC IN_SUBGROUP_MUL THEN REPEAT CONJ_TAC THENL
       [USE_THEN "h2s" ACCEPT_TAC; USE_THEN "zh" ACCEPT_TAC;
        USE_THEN "xh" ACCEPT_TAC];
      USE_THEN "z1d" ACCEPT_TAC];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`z:B`; `w:B`] THEN REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 (LABEL_TAC "zh") (LABEL_TAC "zg"))
   (CONJUNCTS_THEN2 (CONJUNCTS_THEN2 (LABEL_TAC "wh") (LABEL_TAC "wg"))
     (LABEL_TAC "zw"))) THEN
  USE_THEN "ov1" (MP_TAC o SPECL [`(th:B->A) z`; `(th:B->A) w`]) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "zg" ACCEPT_TAC;
      USE_THEN "wg" ACCEPT_TAC;
      DISCH_TAC THEN USE_THEN "zw" MP_TAC THEN REWRITE_TAC[] THEN
      USE_THEN "tinj" MATCH_MP_TAC THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "nn") THEN
  MATCH_MP_TAC MEASURE_NULL_SUBSET THEN
  EXISTS_TAC
   `{x:B | x IN h2 /\
           (th:B->A) x IN IMAGE (group_mul G1 (th z)) dt1 INTER
                          IMAGE (group_mul G1 (th w)) dt1}` THEN
  CONJ_TAC THENL
   [USE_THEN "nt" MATCH_MP_TAC THEN USE_THEN "nn" ACCEPT_TAC; ALL_TAC] THEN
  REWRITE_TAC[SUBSET; IN_INTER; IN_IMAGE; IN_ELIM_THM] THEN
  X_GEN_TAC `x:B` THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `u:B` (CONJUNCTS_THEN2 (LABEL_TAC "ue")
      (CONJUNCTS_THEN2 (LABEL_TAC "uh") (LABEL_TAC "ud"))))
   (X_CHOOSE_THEN `v:B` (CONJUNCTS_THEN2 (LABEL_TAC "ve")
      (CONJUNCTS_THEN2 (LABEL_TAC "vh") (LABEL_TAC "vd"))))) THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "ue" SUBST1_TAC THEN MATCH_MP_TAC IN_SUBGROUP_MUL THEN
    REPEAT CONJ_TAC THENL
     [USE_THEN "h2s" ACCEPT_TAC; USE_THEN "zh" ACCEPT_TAC;
      USE_THEN "uh" ACCEPT_TAC];
    EXISTS_TAC `(th:B->A) u` THEN USE_THEN "ue" SUBST1_TAC THEN
    CONJ_TAC THENL
     [USE_THEN "tmul" MATCH_MP_TAC THEN CONJ_TAC THENL
       [USE_THEN "zh" ACCEPT_TAC; USE_THEN "uh" ACCEPT_TAC];
      USE_THEN "ud" ACCEPT_TAC];
    EXISTS_TAC `(th:B->A) v` THEN USE_THEN "ve" SUBST1_TAC THEN
    CONJ_TAC THENL
     [USE_THEN "tmul" MATCH_MP_TAC THEN CONJ_TAC THENL
       [USE_THEN "wh" ACCEPT_TAC; USE_THEN "vh" ACCEPT_TAC];
      USE_THEN "vd" ACCEPT_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* The map th from the adelic twisted centralizer of dA to the centralizer   *)
(* of cA that the two conjugate images define: j(th x) = y^-1 x y. It is a   *)
(* group isomorphism, and the norm of the determinant of x is the n-th power *)
(* of that of th x.                                                          *)
(* ------------------------------------------------------------------------- *)

let ORBV_UPPER_COUPLED_MAP = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) (c:A^2^2) (d:B^2^2) (y:B^2^2).
     cbd_cyclic_extension (k,l) h sg /\
     c IN gl2_elliptic_cell k /\ d IN group_carrier(general_linear_group l) /\
     y IN group_carrier(general_linear_group l) /\
     (ring_matrix_map (adele_transport (k,l) h)) (ring_matrix_map (adele_map
       k) c:orbv_ak^2^2) =
     group_mul (general_linear_group(adele_ring l)) (group_inv
       (general_linear_group(adele_ring l)) (ring_matrix_map (adele_map l)
       y:orbv_al^2^2))
       (group_mul (general_linear_group(adele_ring l))
          (sigma_norm_pow (general_linear_group(adele_ring l))
            (ring_matrix_map (adele_transport (l,l) sg)) (extension_degree
            (k,l) h) (ring_matrix_map (adele_map l) d:orbv_al^2^2))
            (ring_matrix_map (adele_map l) y:orbv_al^2^2))
     ==> ?th. (!x. x IN (sigma_centralizer (general_linear_group(adele_ring
       l)) (ring_matrix_map (adele_transport (l,l) sg)) (ring_matrix_map
       (adele_map l) d:orbv_al^2^2)) ==> th x IN (group_centralizer
       (general_linear_group(adele_ring k)) {ring_matrix_map (adele_map k)
       c:orbv_ak^2^2}) /\ (ring_matrix_map (adele_transport (k,l) h)) (th x) =
       (group_mul (general_linear_group(adele_ring l)) (group_inv
       (general_linear_group(adele_ring l)) (ring_matrix_map (adele_map l)
       y:orbv_al^2^2)) (group_mul (general_linear_group(adele_ring l)) x
       (ring_matrix_map (adele_map l) y:orbv_al^2^2)))) /\
              (!x x'. x IN (sigma_centralizer (general_linear_group(adele_ring
                l)) (ring_matrix_map (adele_transport (l,l) sg))
                (ring_matrix_map (adele_map l) d:orbv_al^2^2)) /\ x' IN
                (sigma_centralizer (general_linear_group(adele_ring l))
                (ring_matrix_map (adele_transport (l,l) sg)) (ring_matrix_map
                (adele_map l) d:orbv_al^2^2)) /\ th x = th x' ==> x = x') /\
              (!s. s IN (group_centralizer (general_linear_group(adele_ring
                k)) {ring_matrix_map (adele_map k) c:orbv_ak^2^2}) ==> ?x. x
                IN (sigma_centralizer (general_linear_group(adele_ring l))
                (ring_matrix_map (adele_transport (l,l) sg)) (ring_matrix_map
                (adele_map l) d:orbv_al^2^2)) /\ th x = s) /\
              (!x x'. x IN (sigma_centralizer (general_linear_group(adele_ring
                l)) (ring_matrix_map (adele_transport (l,l) sg))
                (ring_matrix_map (adele_map l) d:orbv_al^2^2)) /\ x' IN
                (sigma_centralizer (general_linear_group(adele_ring l))
                (ring_matrix_map (adele_transport (l,l) sg)) (ring_matrix_map
                (adele_map l) d:orbv_al^2^2))
                      ==> th(group_mul (general_linear_group(adele_ring l)) x
                        x') =
                          group_mul (general_linear_group(adele_ring k)) (th
                            x) (th x')) /\
              (!x. x IN (sigma_centralizer (general_linear_group(adele_ring
                l)) (ring_matrix_map (adele_transport (l,l) sg))
                (ring_matrix_map (adele_map l) d:orbv_al^2^2))
                   ==> (idele_norm l (ring_matrix_det (adele_ring l) x)) =
                     (idele_norm k (ring_matrix_det (adele_ring k) (th x)))
                     pow (extension_degree (k,l) h))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (n,th) -> LABEL_TAC n th)
     (zip ["cyc"; "cell"; "dg"; "yg"; "rel"]
          (let cs = CONJUNCTS th in
           [el 0 cs; el 1 cs; el 2 cs; el 3 cs; ORBV_HIDE_EQ (el 4 cs)]))) THEN
  USE_THEN "cyc" (STRIP_ASSUME_TAC o REWRITE_RULE[cbd_cyclic_extension]) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `c:A^2^2`; `d:B^2^2`;
    `y:B^2^2`] ORBV_UPPER_TORUS_ABELIAN) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "cyc" ACCEPT_TAC; USE_THEN "cell" ACCEPT_TAC;
      USE_THEN "dg" ACCEPT_TAC; USE_THEN "yg" ACCEPT_TAC;
      USE_THEN "rel" (ACCEPT_TAC o REWRITE_RULE[])];
    DISCH_THEN(LABEL_TAC "img" o CONJUNCT1)] THEN
  MP_TAC(ISPECL [`k:A ring`; `c:A^2^2`] ORBV_ELLIPTIC_ADELIC_FACTS) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `(ring_matrix_map (adele_map k) c:orbv_ak^2^2)`]
    ORBV_CENTRALIZER_FACTS) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "csub" o CONJUNCT1) THEN
  SUBGOAL_THEN
   `group_homomorphism (general_linear_group
     l,(general_linear_group(adele_ring l)))
      (ring_matrix_map (adele_map (l:B ring)):B^2^2->orbv_al^2^2)`
  MP_TAC THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP THEN
    MATCH_MP_TAC RING_MONOMORPHISM_IMP_HOMOMORPHISM THEN
    MATCH_MP_TAC RING_MONOMORPHISM_ADELE_MAP THEN FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(LABEL_TAC "ratc" o CONJUNCT1)] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`;
    `(ring_matrix_map (adele_map l) d:orbv_al^2^2)`]
    ORBV_UPPER_TORUS_FACTS) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "ratc" MATCH_MP_TAC THEN USE_THEN "dg" ACCEPT_TAC];
    DISCH_THEN(LABEL_TAC "tsub" o CONJUNCT1)] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] ADELE_BASECHANGE) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "jtm" o CONJUNCT1) THEN
  SUBGOAL_THEN `group_monomorphism ((general_linear_group(adele_ring
    k)),(general_linear_group(adele_ring l))) ((ring_matrix_map
    (adele_transport (k,l) h)):orbv_ak^2^2->orbv_al^2^2)` MP_TAC THENL
   [MATCH_MP_TAC GROUP_MONOMORPHISM_GENERAL_LINEAR_GROUP THEN
    USE_THEN "jtm" ACCEPT_TAC;
    REWRITE_TAC[group_monomorphism] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "jh") (LABEL_TAC "jinj"))] THEN
  USE_THEN "jh" (fun th ->
    let cs = CONJUNCTS(REWRITE_RULE[GROUP_HOMOMORPHISM; SUBSET;
                                    FORALL_IN_IMAGE] th) in
    LABEL_TAC "jc" (el 0 cs) THEN LABEL_TAC "jmul" (el 1 cs)) THEN
  SUBGOAL_THEN `(ring_matrix_map (adele_map l) y:orbv_al^2^2) IN group_carrier
    (general_linear_group(adele_ring l))` (LABEL_TAC "yag") THENL
   [USE_THEN "ratc" MATCH_MP_TAC THEN USE_THEN "yg" ACCEPT_TAC; ALL_TAC] THEN
  ABBREV_TAC `gk = (general_linear_group(adele_ring k)):(orbv_ak^2^2)group`
    THEN
  ABBREV_TAC `G = (general_linear_group(adele_ring l)):(orbv_al^2^2)group` THEN
  ABBREV_TAC `jm = (ring_matrix_map (adele_transport (k,l)
    h)):orbv_ak^2^2->orbv_al^2^2` THEN
  ABBREV_TAC `ya = (ring_matrix_map (adele_map l) y:orbv_al^2^2)` THEN
  ABBREV_TAC `hs = group_centralizer gk {(ring_matrix_map (adele_map k)
    c:orbv_ak^2^2)}` THEN
  ABBREV_TAC
   `ts = sigma_centralizer G (ring_matrix_map (adele_transport (l,l) sg))
     (ring_matrix_map (adele_map l) d:orbv_al^2^2)` THEN
  SUBGOAL_THEN
   `(!s:orbv_ak^2^2. s IN hs ==> s IN group_carrier gk) /\
    (!x:orbv_al^2^2. x IN ts ==> x IN group_carrier G)`
   (CONJUNCTS_THEN2 (LABEL_TAC "hsc") (LABEL_TAC "tsc")) THENL
   [CONJ_TAC THENL
     [USE_THEN "csub" (MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET);
      USE_THEN "tsub" (MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET)] THEN
    REWRITE_TAC[SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?th:orbv_al^2^2->orbv_ak^2^2.
      !x. x IN ts
          ==> th x IN hs /\
              (jm:orbv_ak^2^2->orbv_al^2^2) (th x) =
              group_mul G (group_inv G ya) (group_mul G x ya)`
   (X_CHOOSE_THEN `th:orbv_al^2^2->orbv_ak^2^2` (LABEL_TAC "t1")) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM] THEN X_GEN_TAC `x:orbv_al^2^2` THEN
    ASM_CASES_TAC `(x:orbv_al^2^2) IN ts` THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "img" (MP_TAC o SPEC
      `group_mul G (group_inv G ya) (group_mul G (x:orbv_al^2^2) ya)` o
      GEN_REWRITE_RULE I [EXTENSION]) THEN
    REWRITE_TAC[IN_IMAGE] THEN
    MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> (p <=> q) ==> r`) THEN
    CONJ_TAC THENL
     [EXISTS_TAC `x:orbv_al^2^2` THEN ASM_REWRITE_TAC[]; MESON_TAC[]];
    ALL_TAC] THEN
  EXISTS_TAC `th:orbv_al^2^2->orbv_ak^2^2` THEN
  CONJ_TAC THENL [USE_THEN "t1" ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`x1:orbv_al^2^2`; `x2:orbv_al^2^2`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "a1")
      (CONJUNCTS_THEN2 (LABEL_TAC "a2") (LABEL_TAC "e"))) THEN
    SUBGOAL_THEN
     `(x1:orbv_al^2^2) IN group_carrier G /\ x2 IN group_carrier G`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN USE_THEN "tsc" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    USE_THEN "t1" (MP_TAC o SPEC `x1:orbv_al^2^2`) THEN
    ANTS_TAC THENL
     [USE_THEN "a1" ACCEPT_TAC; DISCH_THEN(MP_TAC o CONJUNCT2)] THEN
    USE_THEN "t1" (MP_TAC o SPEC `x2:orbv_al^2^2`) THEN
    ANTS_TAC THENL
     [USE_THEN "a2" ACCEPT_TAC; DISCH_THEN(MP_TAC o CONJUNCT2)] THEN
    USE_THEN "e" SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
    GROUP_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `s:orbv_ak^2^2` THEN DISCH_THEN(LABEL_TAC "sh") THEN
    USE_THEN "img" (MP_TAC o SPEC `(jm:orbv_ak^2^2->orbv_al^2^2) s` o
      GEN_REWRITE_RULE I [EXTENSION]) THEN
    REWRITE_TAC[IN_IMAGE] THEN
    MATCH_MP_TAC(TAUT `q /\ (p ==> r) ==> (p <=> q) ==> r`) THEN
    CONJ_TAC THENL
     [EXISTS_TAC `s:orbv_ak^2^2` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:orbv_al^2^2`
      (CONJUNCTS_THEN2 (LABEL_TAC "e") (LABEL_TAC "xt"))) THEN
    EXISTS_TAC `x:orbv_al^2^2` THEN
    CONJ_TAC THENL [USE_THEN "xt" ACCEPT_TAC; ALL_TAC] THEN
    USE_THEN "jinj" MATCH_MP_TAC THEN
    USE_THEN "t1" (MP_TAC o SPEC `x:orbv_al^2^2`) THEN
    ANTS_TAC THENL [USE_THEN "xt" ACCEPT_TAC; STRIP_TAC] THEN
    REPEAT CONJ_TAC THENL
     [USE_THEN "hsc" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "hsc" MATCH_MP_TAC THEN USE_THEN "sh" ACCEPT_TAC;
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`x1:orbv_al^2^2`; `x2:orbv_al^2^2`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "a1") (LABEL_TAC "a2")) THEN
    SUBGOAL_THEN
     `(x1:orbv_al^2^2) IN group_carrier G /\ x2 IN group_carrier G`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN USE_THEN "tsc" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `group_mul G (x1:orbv_al^2^2) x2 IN ts` (LABEL_TAC "a12")
    THENL
     [MATCH_MP_TAC IN_SUBGROUP_MUL THEN REPEAT CONJ_TAC THENL
       [USE_THEN "tsub" ACCEPT_TAC; USE_THEN "a1" ACCEPT_TAC;
        USE_THEN "a2" ACCEPT_TAC];
      ALL_TAC] THEN
    USE_THEN "a1" (fun th -> USE_THEN "t1" (fun t1 ->
      CONJUNCTS_THEN2 (LABEL_TAC "h1") (LABEL_TAC "j1") (MATCH_MP t1 th))) THEN
    USE_THEN "a2" (fun th -> USE_THEN "t1" (fun t1 ->
      CONJUNCTS_THEN2 (LABEL_TAC "h2") (LABEL_TAC "j2") (MATCH_MP t1 th))) THEN
    USE_THEN "a12" (fun th -> USE_THEN "t1" (fun t1 ->
      CONJUNCTS_THEN2 (LABEL_TAC "h12") (LABEL_TAC "j12")
        (MATCH_MP t1 th))) THEN
    USE_THEN "jinj" MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
     [USE_THEN "hsc" MATCH_MP_TAC THEN USE_THEN "h12" ACCEPT_TAC;
      MATCH_MP_TAC GROUP_MUL THEN CONJ_TAC THEN USE_THEN "hsc" MATCH_MP_TAC
        THENL
       [USE_THEN "h1" ACCEPT_TAC; USE_THEN "h2" ACCEPT_TAC];
      USE_THEN "j12" SUBST1_TAC THEN
      USE_THEN "jmul" (MP_TAC o SPECL
       [`(th:orbv_al^2^2->orbv_ak^2^2) x1`;
        `(th:orbv_al^2^2->orbv_ak^2^2) x2`]) THEN
      ANTS_TAC THENL
       [CONJ_TAC THEN USE_THEN "hsc" MATCH_MP_TAC THENL
         [USE_THEN "h1" ACCEPT_TAC; USE_THEN "h2" ACCEPT_TAC];
        DISCH_THEN SUBST1_TAC] THEN
      USE_THEN "j1" SUBST1_TAC THEN USE_THEN "j2" SUBST1_TAC THEN
      GROUP_TAC];
    ALL_TAC] THEN
  X_GEN_TAC `x:orbv_al^2^2` THEN DISCH_THEN(LABEL_TAC "xt") THEN
  USE_THEN "xt" (fun th -> USE_THEN "t1" (fun t1 ->
    CONJUNCTS_THEN2 (LABEL_TAC "hx") (LABEL_TAC "jx") (MATCH_MP t1 th))) THEN
  SUBGOAL_THEN `(x:orbv_al^2^2) IN group_carrier G` (LABEL_TAC "xg") THENL
   [USE_THEN "tsc" MATCH_MP_TAC THEN USE_THEN "xt" ACCEPT_TAC; ALL_TAC] THEN
  MP_TAC(ISPEC `l:B ring` ORBV_IDELE_NORM_DET_FACTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "nmull" o CONJUNCT1) THEN
  SUBGOAL_THEN
   `&0 < idele_norm l
           (ring_matrix_det (adele_ring (l:B ring)) (ya:orbv_al^2^2))`
   (LABEL_TAC "yan") THENL
   [MATCH_MP_TAC IDELE_NORM_POS THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "yag" MP_TAC THEN EXPAND_TAC "G" THEN
      SIMP_TAC[IN_GENERAL_LINEAR_GROUP]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul G (group_inv G ya) (group_mul G (x:orbv_al^2^2) ya) IN
    group_carrier G`
   (LABEL_TAC "qg") THENL
   [MATCH_MP_TAC GROUP_MUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_INV THEN USE_THEN "yag" ACCEPT_TAC;
      MATCH_MP_TAC GROUP_MUL THEN CONJ_TAC THENL
       [USE_THEN "xg" ACCEPT_TAC; USE_THEN "yag" ACCEPT_TAC]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `idele_norm l (ring_matrix_det (adele_ring (l:B ring))
      (group_mul G (group_inv G ya) (group_mul G (x:orbv_al^2^2) ya))) =
    idele_norm l (ring_matrix_det (adele_ring l) x)`
   (LABEL_TAC "cjn") THENL
   [USE_THEN "nmull" (MP_TAC o SPECL
     [`ya:orbv_al^2^2`;
      `group_mul G (group_inv G ya) (group_mul G (x:orbv_al^2^2) ya)`]) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [USE_THEN "yag" ACCEPT_TAC; USE_THEN "qg" ACCEPT_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `group_mul G ya
        (group_mul G (group_inv G ya) (group_mul G (x:orbv_al^2^2) ya)) =
      group_mul G x ya`
    SUBST1_TAC THENL [GROUP_TAC; ALL_TAC] THEN
    USE_THEN "nmull" (MP_TAC o SPECL [`x:orbv_al^2^2`; `ya:orbv_al^2^2`]) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [USE_THEN "xg" ACCEPT_TAC; USE_THEN "yag" ACCEPT_TAC];
      DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "yan" MP_TAC THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix (adele_ring (k:A ring))
      ((th:orbv_al^2^2->orbv_ak^2^2) x) /\
    ring_unit (adele_ring k) (ring_matrix_det (adele_ring k) (th x))`
   (CONJUNCTS_THEN2 (LABEL_TAC "tm") (LABEL_TAC "tu")) THENL
   [USE_THEN "hx" (fun th -> USE_THEN "hsc" (MP_TAC o C MATCH_MP th)) THEN
    EXPAND_TAC "gk" THEN REWRITE_TAC[IN_GENERAL_LINEAR_GROUP];
    ALL_TAC] THEN
  USE_THEN "cjn" (SUBST1_TAC o SYM) THEN USE_THEN "jx" (SUBST1_TAC o SYM) THEN
  EXPAND_TAC "jm" THEN
  MP_TAC(ISPECL
   [`adele_ring (k:A ring)`; `adele_ring (l:B ring)`;
    `adele_transport (k:A ring,l:B ring) h`;
    `(th:orbv_al^2^2->orbv_ak^2^2) x`] RING_MATRIX_DET_MAP) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC RING_MONOMORPHISM_IMP_HOMOMORPHISM THEN
      USE_THEN "jtm" ACCEPT_TAC;
      USE_THEN "tm" ACCEPT_TAC];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC IDELE_NORM_BASECHANGE THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* The coupling of nu1 and nu2 as a transport of sets through the map th:    *)
(* the preimage under th of a subset of the centralizer has the same         *)
(* measurability, finiteness and measure.                                    *)
(* ------------------------------------------------------------------------- *)

let ORBV_UPPER_COUPLED_MEASURE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) (c:A^2^2) (d:B^2^2) (y:B^2^2)
    nu1 nu2 (th:orbv_al^2^2->orbv_ak^2^2).
     cbd_cyclic_extension (k,l) h sg /\
     c IN gl2_elliptic_cell k /\ d IN group_carrier(general_linear_group l) /\
     y IN group_carrier(general_linear_group l) /\
     haar_measure (subgroup_generated (general_linear_group(adele_ring k))
       (group_centralizer (general_linear_group(adele_ring k))
       {ring_matrix_map (adele_map k) c:orbv_ak^2^2})) (subtopology
       (general_linear_topology (adele_ring k) (adele_topology k))
       (group_centralizer (general_linear_group(adele_ring k))
       {ring_matrix_map (adele_map k) c:orbv_ak^2^2}))
                  nu1 /\
     haar_measure (subgroup_generated (general_linear_group(adele_ring l))
       (sigma_centralizer (general_linear_group(adele_ring l))
       (ring_matrix_map (adele_transport (l,l) sg)) (ring_matrix_map
       (adele_map l) d:orbv_al^2^2))) (subtopology (general_linear_topology
       (adele_ring l) (adele_topology l)) (sigma_centralizer
       (general_linear_group(adele_ring l)) (ring_matrix_map (adele_transport
       (l,l) sg)) (ring_matrix_map (adele_map l) d:orbv_al^2^2))) nu2 /\
     twisted_coupled (general_linear_group(adele_ring l)) (ring_matrix_map
       (adele_transport (k,l) h)) (ring_matrix_map (adele_map l)
       y:orbv_al^2^2) nu1 nu2 /\
     (!x. x IN (sigma_centralizer (general_linear_group(adele_ring l))
       (ring_matrix_map (adele_transport (l,l) sg)) (ring_matrix_map
       (adele_map l) d:orbv_al^2^2)) ==> th x IN (group_centralizer
       (general_linear_group(adele_ring k)) {ring_matrix_map (adele_map k)
       c:orbv_ak^2^2}) /\ (ring_matrix_map (adele_transport (k,l) h)) (th x) =
       (group_mul (general_linear_group(adele_ring l)) (group_inv
       (general_linear_group(adele_ring l)) (ring_matrix_map (adele_map l)
       y:orbv_al^2^2)) (group_mul (general_linear_group(adele_ring l)) x
       (ring_matrix_map (adele_map l) y:orbv_al^2^2))))
     ==> measure_carrier nu1 = (group_centralizer
       (general_linear_group(adele_ring k)) {ring_matrix_map (adele_map k)
       c:orbv_ak^2^2}) /\ measure_carrier nu2 = (sigma_centralizer
       (general_linear_group(adele_ring l)) (ring_matrix_map (adele_transport
       (l,l) sg)) (ring_matrix_map (adele_map l) d:orbv_al^2^2)) /\
         !D. D SUBSET (group_centralizer (general_linear_group(adele_ring k))
           {ring_matrix_map (adele_map k) c:orbv_ak^2^2})
             ==> ({x | x IN (sigma_centralizer
               (general_linear_group(adele_ring l)) (ring_matrix_map
               (adele_transport (l,l) sg)) (ring_matrix_map (adele_map l)
               d:orbv_al^2^2)) /\ th x IN D} IN measure_sets nu2 <=>
                  D IN measure_sets nu1) /\
                 ({x | x IN (sigma_centralizer
                   (general_linear_group(adele_ring l)) (ring_matrix_map
                   (adele_transport (l,l) sg)) (ring_matrix_map (adele_map l)
                   d:orbv_al^2^2)) /\ th x IN D} IN measure_finite nu2 <=>
                  D IN measure_finite nu1) /\
                 measure_value nu2 {x | x IN (sigma_centralizer
                   (general_linear_group(adele_ring l)) (ring_matrix_map
                   (adele_transport (l,l) sg)) (ring_matrix_map (adele_map l)
                   d:orbv_al^2^2)) /\ th x IN D} =
                 measure_value nu1 D`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (n,th) -> LABEL_TAC n th)
     (zip ["cyc"; "cell"; "dg"; "yg"; "hn1"; "hn2"; "cp"; "t1"]
          (CONJUNCTS th))) THEN
  USE_THEN "cyc" (STRIP_ASSUME_TAC o REWRITE_RULE[cbd_cyclic_extension]) THEN
  MP_TAC(ISPECL [`k:A ring`; `c:A^2^2`] ORBV_ELLIPTIC_ADELIC_FACTS) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `(ring_matrix_map (adele_map k) c:orbv_ak^2^2)`]
    ORBV_CENTRALIZER_FACTS) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "csub" o CONJUNCT1) THEN
  SUBGOAL_THEN
   `group_homomorphism (general_linear_group
     l,(general_linear_group(adele_ring l)))
      (ring_matrix_map (adele_map (l:B ring)):B^2^2->orbv_al^2^2)`
  MP_TAC THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP THEN
    MATCH_MP_TAC RING_MONOMORPHISM_IMP_HOMOMORPHISM THEN
    MATCH_MP_TAC RING_MONOMORPHISM_ADELE_MAP THEN FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(LABEL_TAC "ratc" o CONJUNCT1)] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`;
    `(ring_matrix_map (adele_map l) d:orbv_al^2^2)`]
    ORBV_UPPER_TORUS_FACTS) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "ratc" MATCH_MP_TAC THEN USE_THEN "dg" ACCEPT_TAC];
    DISCH_THEN(LABEL_TAC "tsub" o CONJUNCT1)] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] ADELE_BASECHANGE) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "jtm" o CONJUNCT1) THEN
  SUBGOAL_THEN
   `group_monomorphism ((general_linear_group(adele_ring
     k)),(general_linear_group(adele_ring l))) ((ring_matrix_map
     (adele_transport (k,l) h)):orbv_ak^2^2->orbv_al^2^2)`
  MP_TAC THENL
   [MATCH_MP_TAC GROUP_MONOMORPHISM_GENERAL_LINEAR_GROUP THEN
    USE_THEN "jtm" ACCEPT_TAC;
    REWRITE_TAC[group_monomorphism] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "jh") (LABEL_TAC "jinj"))] THEN
  USE_THEN "jh" (fun th ->
    let cs = CONJUNCTS(REWRITE_RULE[GROUP_HOMOMORPHISM; SUBSET;
                                    FORALL_IN_IMAGE] th) in
    LABEL_TAC "jc" (el 0 cs)) THEN
  SUBGOAL_THEN `(ring_matrix_map (adele_map l) y:orbv_al^2^2) IN group_carrier
    (general_linear_group(adele_ring l))` (LABEL_TAC "yag") THENL
   [USE_THEN "ratc" MATCH_MP_TAC THEN USE_THEN "yg" ACCEPT_TAC; ALL_TAC] THEN
  MP_TAC(SPEC `k:A ring` ORBV_ADELE_GL2_FACTS) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "sck" o el 3 o CONJUNCTS) THEN
  MP_TAC(ISPEC `l:B ring` ORBV_ADELE_GL2_FACTS) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "scl" o el 3 o CONJUNCTS) THEN
  USE_THEN "cp" (LABEL_TAC "cpu" o REWRITE_RULE[twisted_coupled]) THEN
  ABBREV_TAC `gk = (general_linear_group(adele_ring k)):(orbv_ak^2^2)group`
    THEN
  ABBREV_TAC `G = (general_linear_group(adele_ring l)):(orbv_al^2^2)group` THEN
  ABBREV_TAC `jm = (ring_matrix_map (adele_transport (k,l)
    h)):orbv_ak^2^2->orbv_al^2^2` THEN
  ABBREV_TAC `ya = (ring_matrix_map (adele_map l) y:orbv_al^2^2)` THEN
  ABBREV_TAC `hs = group_centralizer gk {(ring_matrix_map (adele_map k)
    c:orbv_ak^2^2)}` THEN
  ABBREV_TAC `ts = sigma_centralizer G (ring_matrix_map (adele_transport (l,l)
    sg)) (ring_matrix_map (adele_map l) d:orbv_al^2^2)` THEN
  SUBGOAL_THEN
   `(!s:orbv_ak^2^2. s IN hs ==> s IN group_carrier gk) /\
    (!x:orbv_al^2^2. x IN ts ==> x IN group_carrier G)`
   (CONJUNCTS_THEN2 (LABEL_TAC "hsc") (LABEL_TAC "tsc")) THENL
   [CONJ_TAC THENL
     [USE_THEN "csub" (MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET);
      USE_THEN "tsub" (MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET)] THEN
    REWRITE_TAC[SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `measure_carrier (nu1:(orbv_ak^2^2)measure_space) = hs`
   (LABEL_TAC "c1") THENL
   [MP_TAC(ISPECL
     [`subgroup_generated gk (hs:orbv_ak^2^2->bool)`;
      `subtopology (general_linear_topology (adele_ring k) (adele_topology k))
        (hs:orbv_ak^2^2->bool)`;
      `nu1:(orbv_ak^2^2)measure_space`] HAAR_MEASURE_BASIC_FACTS) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [USE_THEN "hn1" ACCEPT_TAC;
        MATCH_MP_TAC SECOND_COUNTABLE_SUBTOPOLOGY THEN
        USE_THEN "sck" ACCEPT_TAC];
      ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o el 2 o CONJUNCTS) THEN
    MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_SUBGROUP THEN
    USE_THEN "csub" ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `measure_carrier (nu2:(orbv_al^2^2)measure_space) = ts`
   (LABEL_TAC "c2") THENL
   [MP_TAC(ISPECL
     [`subgroup_generated G (ts:orbv_al^2^2->bool)`;
      `subtopology (general_linear_topology (adele_ring l) (adele_topology l))
        (ts:orbv_al^2^2->bool)`;
      `nu2:(orbv_al^2^2)measure_space`] HAAR_MEASURE_BASIC_FACTS) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [USE_THEN "hn2" ACCEPT_TAC;
        MATCH_MP_TAC SECOND_COUNTABLE_SUBTOPOLOGY THEN
        USE_THEN "scl" ACCEPT_TAC];
      ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o el 2 o CONJUNCTS) THEN
    MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_SUBGROUP THEN
    USE_THEN "tsub" ACCEPT_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL [USE_THEN "c1" ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [USE_THEN "c2" ACCEPT_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\t:orbv_al^2^2. group_mul G (group_inv G ya) (group_mul G t ya)`;
    `group_carrier (G:(orbv_al^2^2)group)`;
    `nu2:(orbv_al^2^2)measure_space`] PUSHFORWARD_MEASURE) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [USE_THEN "c2" SUBST1_TAC THEN X_GEN_TAC `x:orbv_al^2^2` THEN DISCH_TAC THEN
    MATCH_MP_TAC GROUP_MUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_INV THEN USE_THEN "yag" ACCEPT_TAC;
      MATCH_MP_TAC GROUP_MUL THEN CONJ_TAC THENL
       [USE_THEN "tsc" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        USE_THEN "yag" ACCEPT_TAC]];
    DISCH_THEN(fun th ->
      MAP_EVERY (fun (n,th) -> LABEL_TAC n th)
       (zip ["q2c"; "q2s"; "q2f"; "q2v"] (CONJUNCTS th)))] THEN
  MP_TAC(ISPECL
   [`jm:orbv_ak^2^2->orbv_al^2^2`; `group_carrier (G:(orbv_al^2^2)group)`;
    `nu1:(orbv_ak^2^2)measure_space`] PUSHFORWARD_MEASURE) THEN
  ANTS_TAC THENL
   [USE_THEN "c1" SUBST1_TAC THEN X_GEN_TAC `s:orbv_ak^2^2` THEN DISCH_TAC THEN
    USE_THEN "jc" MATCH_MP_TAC THEN USE_THEN "hsc" MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(fun th ->
      MAP_EVERY (fun (n,th) -> LABEL_TAC n th)
       (zip ["q1c"; "q1s"; "q1f"; "q1v"] (CONJUNCTS th)))] THEN
  USE_THEN "cpu" (MP_TAC o AP_TERM
    `measure_sets:(orbv_al^2^2)measure_space->(orbv_al^2^2->bool)->bool`) THEN
  USE_THEN "q2s" SUBST1_TAC THEN USE_THEN "q1s" SUBST1_TAC THEN
  DISCH_THEN(LABEL_TAC "es") THEN
  USE_THEN "cpu" (MP_TAC o AP_TERM
    `measure_finite:(orbv_al^2^2)measure_space->(orbv_al^2^2->bool)->bool`)
  THEN
  USE_THEN "q2f" SUBST1_TAC THEN USE_THEN "q1f" SUBST1_TAC THEN
  DISCH_THEN(LABEL_TAC "ef") THEN
  USE_THEN "cpu" (MP_TAC o AP_TERM
    `measure_value:(orbv_al^2^2)measure_space->(orbv_al^2^2->bool)->real`)
  THEN
  USE_THEN "q2v" SUBST1_TAC THEN USE_THEN "q1v" SUBST1_TAC THEN
  DISCH_THEN(LABEL_TAC "ev") THEN
  X_GEN_TAC `D:orbv_ak^2^2->bool` THEN DISCH_THEN(LABEL_TAC "dh") THEN
  SUBGOAL_THEN `!s:orbv_ak^2^2. s IN D ==> s IN hs` (LABEL_TAC "dhs") THENL
   [USE_THEN "dh" MP_TAC THEN REWRITE_TAC[SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (jm:orbv_ak^2^2->orbv_al^2^2) D SUBSET group_carrier G`
   (LABEL_TAC "tu") THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `s:orbv_ak^2^2` THEN
    DISCH_TAC THEN USE_THEN "jc" MATCH_MP_TAC THEN
    USE_THEN "hsc" MATCH_MP_TAC THEN USE_THEN "dhs" MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{s:orbv_ak^2^2 | s IN measure_carrier nu1 /\
                     (jm:orbv_ak^2^2->orbv_al^2^2) s IN IMAGE jm D} = D`
   (LABEL_TAC "se1") THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_IMAGE] THEN
    USE_THEN "c1" SUBST1_TAC THEN X_GEN_TAC `s:orbv_ak^2^2` THEN
    EQ_TAC THENL
     [DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "sh")
        (X_CHOOSE_THEN `s2:orbv_ak^2^2`
          (CONJUNCTS_THEN2 (LABEL_TAC "e") (LABEL_TAC "sd")))) THEN
      SUBGOAL_THEN `s:orbv_ak^2^2 = s2` SUBST1_TAC THENL
       [USE_THEN "jinj" MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
         [USE_THEN "hsc" MATCH_MP_TAC THEN USE_THEN "sh" ACCEPT_TAC;
          USE_THEN "hsc" MATCH_MP_TAC THEN USE_THEN "dhs" MATCH_MP_TAC THEN
          USE_THEN "sd" ACCEPT_TAC;
          USE_THEN "e" ACCEPT_TAC];
        USE_THEN "sd" ACCEPT_TAC];
      DISCH_TAC THEN CONJ_TAC THENL
       [USE_THEN "dhs" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        EXISTS_TAC `s:orbv_ak^2^2` THEN ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{x:orbv_al^2^2 |
       x IN measure_carrier nu2 /\
       group_mul G (group_inv G ya) (group_mul G x ya) IN
       IMAGE (jm:orbv_ak^2^2->orbv_al^2^2) D} =
    {x | x IN ts /\ (th:orbv_al^2^2->orbv_ak^2^2) x IN D}`
   (LABEL_TAC "se2") THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_IMAGE] THEN
    USE_THEN "c2" SUBST1_TAC THEN X_GEN_TAC `x:orbv_al^2^2` THEN
    ASM_CASES_TAC `(x:orbv_al^2^2) IN ts` THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "t1" (MP_TAC o SPEC `x:orbv_al^2^2`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "hx") (LABEL_TAC "jx")) THEN
    EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `s2:orbv_ak^2^2`
        (CONJUNCTS_THEN2 (LABEL_TAC "e") (LABEL_TAC "sd"))) THEN
      SUBGOAL_THEN `(th:orbv_al^2^2->orbv_ak^2^2) x = s2` SUBST1_TAC THENL
       [USE_THEN "jinj" MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
         [USE_THEN "hsc" MATCH_MP_TAC THEN USE_THEN "hx" ACCEPT_TAC;
          USE_THEN "hsc" MATCH_MP_TAC THEN USE_THEN "dhs" MATCH_MP_TAC THEN
          USE_THEN "sd" ACCEPT_TAC;
          USE_THEN "jx" SUBST1_TAC THEN USE_THEN "e" ACCEPT_TAC];
        USE_THEN "sd" ACCEPT_TAC];
      DISCH_TAC THEN EXISTS_TAC `(th:orbv_al^2^2->orbv_ak^2^2) x` THEN
      CONJ_TAC THENL
       [USE_THEN "jx" (ACCEPT_TAC o SYM); FIRST_ASSUM ACCEPT_TAC]];
    ALL_TAC] THEN
  USE_THEN "es" (MP_TAC o SPEC `IMAGE (jm:orbv_ak^2^2->orbv_al^2^2) D` o
    GEN_REWRITE_RULE I [EXTENSION]) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN USE_THEN "tu" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "se1" SUBST1_TAC THEN USE_THEN "se2" SUBST1_TAC THEN
  DISCH_THEN(LABEL_TAC "r1") THEN
  USE_THEN "ef" (MP_TAC o SPEC `IMAGE (jm:orbv_ak^2^2->orbv_al^2^2) D` o
    GEN_REWRITE_RULE I [EXTENSION]) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN USE_THEN "tu" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "se1" SUBST1_TAC THEN USE_THEN "se2" SUBST1_TAC THEN
  DISCH_THEN(LABEL_TAC "r2") THEN
  USE_THEN "ev" (MP_TAC o C AP_THM
    `IMAGE (jm:orbv_ak^2^2->orbv_al^2^2) D`) THEN
  REWRITE_TAC[] THEN USE_THEN "tu" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "se1" SUBST1_TAC THEN USE_THEN "se2" SUBST1_TAC THEN
  DISCH_THEN(LABEL_TAC "r3") THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "r1" ACCEPT_TAC; USE_THEN "r2" ACCEPT_TAC;
    USE_THEN "r3" ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The rational points: the elements of the adelic twisted centralizer that  *)
(* th maps to the rational centralizer of c are the images of the rational   *)
(* twisted centralizer of d (ORB_TWISTED_CENTRALIZER_FIELD of o1).           *)
(* ------------------------------------------------------------------------- *)

let ORBV_UPPER_COUPLED_RATIONAL = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) (c:A^2^2) (d:B^2^2) (y:B^2^2)
    (th:orbv_al^2^2->orbv_ak^2^2).
     cbd_cyclic_extension (k,l) h sg /\
     c IN gl2_elliptic_cell k /\ d IN group_carrier(general_linear_group l) /\
     y IN group_carrier(general_linear_group l) /\
     ring_matrix_map h c =
     group_mul (general_linear_group l) (group_inv (general_linear_group l) y)
       (group_mul (general_linear_group l)
          (sigma_norm_pow (general_linear_group l) (ring_matrix_map sg)
             (extension_degree (k,l) h) d) y) /\
     (!x. x IN (sigma_centralizer (general_linear_group(adele_ring l))
       (ring_matrix_map (adele_transport (l,l) sg)) (ring_matrix_map
       (adele_map l) d:orbv_al^2^2)) ==> th x IN (group_centralizer
       (general_linear_group(adele_ring k)) {ring_matrix_map (adele_map k)
       c:orbv_ak^2^2}) /\ (ring_matrix_map (adele_transport (k,l) h)) (th x) =
       (group_mul (general_linear_group(adele_ring l)) (group_inv
       (general_linear_group(adele_ring l)) (ring_matrix_map (adele_map l)
       y:orbv_al^2^2)) (group_mul (general_linear_group(adele_ring l)) x
       (ring_matrix_map (adele_map l) y:orbv_al^2^2))))
     ==> {x | x IN (sigma_centralizer (general_linear_group(adele_ring l))
       (ring_matrix_map (adele_transport (l,l) sg)) (ring_matrix_map
       (adele_map l) d:orbv_al^2^2)) /\ th x IN (IMAGE (ring_matrix_map
       (adele_map k)) (group_centralizer (general_linear_group k) {c}))} =
       IMAGE (ring_matrix_map (adele_map l)) (sigma_centralizer
       (general_linear_group l) (ring_matrix_map sg) d)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (n,th) -> LABEL_TAC n th)
     (zip ["cyc"; "cell"; "dg"; "yg"; "rel"; "t1"]
          (let cs = CONJUNCTS th in
           [el 0 cs; el 1 cs; el 2 cs; el 3 cs; ORBV_HIDE_EQ (el 4 cs);
            el 5 cs]))) THEN
  USE_THEN "cyc" (STRIP_ASSUME_TAC o REWRITE_RULE[cbd_cyclic_extension]) THEN
  USE_THEN "cell" (STRIP_ASSUME_TAC o
    REWRITE_RULE[gl2_elliptic_cell; IN_ELIM_THM]) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `c:A^2^2`; `d:B^2^2`;
    `y:B^2^2`] ORB_TWISTED_CENTRALIZER_FIELD) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
        NUMBER_FIELD_TOWER_LAW) THEN
      ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD];
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[gl2_regular_semisimple] THEN
      MATCH_MP_TAC GL2_ELLIPTIC_REGULAR_SEMISIMPLE THEN
      ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN
      UNDISCH_TAC `number_field (k:A ring)` THEN REWRITE_TAC[number_field] THEN
      DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN ARITH_TAC;
      USE_THEN "dg" ACCEPT_TAC;
      USE_THEN "yg" ACCEPT_TAC;
      USE_THEN "rel" (ACCEPT_TAC o REWRITE_RULE[])];
    REWRITE_TAC[GSYM sigma_centralizer; ETA_AX] THEN
    DISCH_THEN(LABEL_TAC "fld")] THEN
  SUBGOAL_THEN
   `group_homomorphism (general_linear_group
     l,(general_linear_group(adele_ring l)))
      (ring_matrix_map (adele_map (l:B ring)):B^2^2->orbv_al^2^2)`
  MP_TAC THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP THEN
    MATCH_MP_TAC RING_MONOMORPHISM_IMP_HOMOMORPHISM THEN
    MATCH_MP_TAC RING_MONOMORPHISM_ADELE_MAP THEN FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "rlc")
     (CONJUNCTS_THEN2 (K ALL_TAC)
       (CONJUNCTS_THEN2 (LABEL_TAC "rli") (LABEL_TAC "rlm"))))] THEN
  SUBGOAL_THEN
   `group_homomorphism (general_linear_group
     k,(general_linear_group(adele_ring k)))
      (ring_matrix_map (adele_map (k:A ring)):A^2^2->orbv_ak^2^2)`
  MP_TAC THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP THEN
    MATCH_MP_TAC RING_MONOMORPHISM_IMP_HOMOMORPHISM THEN
    MATCH_MP_TAC RING_MONOMORPHISM_ADELE_MAP THEN FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(LABEL_TAC "rkc" o CONJUNCT1)] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] ADELE_BASECHANGE) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "jtm")
    (LABEL_TAC "jbc" o CONJUNCT1)) THEN
  SUBGOAL_THEN
   `group_monomorphism ((general_linear_group(adele_ring
     k)),(general_linear_group(adele_ring l))) ((ring_matrix_map
     (adele_transport (k,l) h)):orbv_ak^2^2->orbv_al^2^2)`
  MP_TAC THENL
   [MATCH_MP_TAC GROUP_MONOMORPHISM_GENERAL_LINEAR_GROUP THEN
    USE_THEN "jtm" ACCEPT_TAC;
    REWRITE_TAC[group_monomorphism] THEN
    DISCH_THEN(LABEL_TAC "jinj" o CONJUNCT2)] THEN
  SUBGOAL_THEN
   `!g0:A^2^2. g0 IN group_carrier(general_linear_group k)
              ==> (ring_matrix_map (adele_transport (k,l) h)) (ring_matrix_map
                (adele_map k) g0:orbv_ak^2^2) =
                  ((ring_matrix_map (adele_map l)) (ring_matrix_map (h:A->B)
                    g0):orbv_al^2^2)`
   (LABEL_TAC "comp") THENL
   [X_GEN_TAC `g0:A^2^2` THEN REWRITE_TAC[IN_GENERAL_LINEAR_GROUP] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `\x:A. adele_map (l:B ring) ((h:A->B) x)`;
      `adele_transport (k:A ring,l:B ring) h`; `adele_map (k:A ring)`;
      `g0:A^2^2`] RING_MATRIX_MAP_MAP_COMPATIBLE) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        REWRITE_TAC[] THEN USE_THEN "jbc" ACCEPT_TAC];
      DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `\x:A. adele_map (l:B ring) ((h:A->B) x)`;
      `adele_map (l:B ring)`; `h:A->B`; `g0:A^2^2`]
      RING_MATRIX_MAP_MAP_COMPATIBLE) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; REWRITE_TAC[]];
      DISCH_THEN SUBST1_TAC] THEN
    REFL_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!s:orbv_ak^2^2. s IN (group_centralizer (general_linear_group(adele_ring
     k)) {ring_matrix_map (adele_map k) c:orbv_ak^2^2}) ==> s IN group_carrier
     (general_linear_group(adele_ring k))) /\
    (!g0:A^2^2. g0 IN group_centralizer (general_linear_group k) {c}
               ==> g0 IN group_carrier(general_linear_group k)) /\
    (!t:B^2^2. t IN (sigma_centralizer (general_linear_group l)
      (ring_matrix_map sg) d) ==> t IN group_carrier(general_linear_group l))
      /\
    (!x:orbv_al^2^2. x IN (sigma_centralizer (general_linear_group(adele_ring
      l)) (ring_matrix_map (adele_transport (l,l) sg)) (ring_matrix_map
      (adele_map l) d:orbv_al^2^2)) ==> x IN group_carrier
      (general_linear_group(adele_ring l)))`
   (CONJUNCTS_THEN2 (LABEL_TAC "hsc") (CONJUNCTS_THEN2 (LABEL_TAC "ckc")
     (CONJUNCTS_THEN2 (LABEL_TAC "tlc") (LABEL_TAC "tsc")))) THENL
   [REWRITE_TAC[group_centralizer; sigma_centralizer; IN_ELIM_THM] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(ring_matrix_map (adele_map l) y:orbv_al^2^2) IN group_carrier
    (general_linear_group(adele_ring l))` (LABEL_TAC "yag") THENL
   [USE_THEN "rlc" MATCH_MP_TAC THEN USE_THEN "yg" ACCEPT_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `d:B^2^2`]
    ORBV_UPPER_RATIONAL_TORUS_SUBSET) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "dg" ACCEPT_TAC];
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN DISCH_THEN(LABEL_TAC "rts")] THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_IMAGE] THEN
  X_GEN_TAC `x:orbv_al^2^2` THEN EQ_TAC THENL
   [DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "xt")
      (X_CHOOSE_THEN `g0:A^2^2`
        (CONJUNCTS_THEN2 (LABEL_TAC "tg") (LABEL_TAC "gc")))) THEN
    USE_THEN "fld" (MP_TAC o SPEC
      `ring_matrix_map (h:A->B) (g0:A^2^2):B^2^2` o
      GEN_REWRITE_RULE I [EXTENSION]) THEN
    REWRITE_TAC[IN_IMAGE] THEN
    MATCH_MP_TAC(TAUT `q /\ (p ==> r) ==> (p <=> q) ==> r`) THEN
    CONJ_TAC THENL
     [EXISTS_TAC `g0:A^2^2` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `t:B^2^2`
      (CONJUNCTS_THEN2 (LABEL_TAC "e") (LABEL_TAC "tt"))) THEN
    EXISTS_TAC `t:B^2^2` THEN
    CONJ_TAC THENL [ALL_TAC; USE_THEN "tt" ACCEPT_TAC] THEN
    SUBGOAL_THEN `(t:B^2^2) IN group_carrier(general_linear_group l)`
     (LABEL_TAC "tgl") THENL
     [USE_THEN "tlc" MATCH_MP_TAC THEN USE_THEN "tt" ACCEPT_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `(x:orbv_al^2^2) IN group_carrier
      (general_linear_group(adele_ring l))`
     (LABEL_TAC "xg") THENL
     [USE_THEN "tsc" MATCH_MP_TAC THEN USE_THEN "xt" ACCEPT_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `((ring_matrix_map (adele_map l)) (t:B^2^2):orbv_al^2^2) IN
      group_carrier (general_linear_group(adele_ring l))`
     (LABEL_TAC "rtg") THENL
     [USE_THEN "rlc" MATCH_MP_TAC THEN USE_THEN "tgl" ACCEPT_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `(group_mul (general_linear_group(adele_ring l)) (group_inv
      (general_linear_group(adele_ring l)) (ring_matrix_map (adele_map l)
      y:orbv_al^2^2)) (group_mul (general_linear_group(adele_ring l)) x
      (ring_matrix_map (adele_map l) y:orbv_al^2^2))) = (group_mul
      (general_linear_group(adele_ring l)) (group_inv
      (general_linear_group(adele_ring l)) (ring_matrix_map (adele_map l)
      y:orbv_al^2^2)) (group_mul (general_linear_group(adele_ring l))
      ((ring_matrix_map (adele_map l)) (t:B^2^2)) (ring_matrix_map (adele_map
      l) y:orbv_al^2^2)))` MP_TAC THENL
     [ALL_TAC; GROUP_TAC] THEN
    USE_THEN "xt" (fun th -> USE_THEN "t1" (fun t1 ->
      SUBST1_TAC(SYM(CONJUNCT2(MATCH_MP t1 th))))) THEN
    USE_THEN "tg" SUBST1_TAC THEN
    USE_THEN "comp" (MP_TAC o SPEC `g0:A^2^2`) THEN
    ANTS_TAC THENL
     [USE_THEN "ckc" MATCH_MP_TAC THEN USE_THEN "gc" ACCEPT_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "e" SUBST1_TAC THEN ASM_SIMP_TAC[GROUP_MUL; GROUP_INV];
    DISCH_THEN(X_CHOOSE_THEN `t:B^2^2`
      (CONJUNCTS_THEN2 SUBST1_TAC (LABEL_TAC "tt"))) THEN
    SUBGOAL_THEN `(t:B^2^2) IN group_carrier(general_linear_group l)`
     (LABEL_TAC "tgl") THENL
     [USE_THEN "tlc" MATCH_MP_TAC THEN USE_THEN "tt" ACCEPT_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `((ring_matrix_map (adele_map l)) (t:B^2^2):orbv_al^2^2) IN
      (sigma_centralizer (general_linear_group(adele_ring l)) (ring_matrix_map
      (adele_transport (l,l) sg)) (ring_matrix_map (adele_map l)
      d:orbv_al^2^2))`
     (LABEL_TAC "xt") THENL
     [USE_THEN "rts" MATCH_MP_TAC THEN USE_THEN "tt" ACCEPT_TAC; ALL_TAC] THEN
    CONJ_TAC THENL [USE_THEN "xt" ACCEPT_TAC; ALL_TAC] THEN
    USE_THEN "fld" (MP_TAC o SPEC
      `group_mul (general_linear_group l)
         (group_inv (general_linear_group l) y)
         (group_mul (general_linear_group l) (t:B^2^2) y)` o
      GEN_REWRITE_RULE I [EXTENSION]) THEN
    REWRITE_TAC[IN_IMAGE] THEN
    MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> (p <=> q) ==> r`) THEN
    CONJ_TAC THENL
     [EXISTS_TAC `t:B^2^2` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `g0:A^2^2`
      (CONJUNCTS_THEN2 (LABEL_TAC "e") (LABEL_TAC "gc"))) THEN
    EXISTS_TAC `g0:A^2^2` THEN
    CONJ_TAC THENL [ALL_TAC; USE_THEN "gc" ACCEPT_TAC] THEN
    USE_THEN "jinj" MATCH_MP_TAC THEN
    USE_THEN "xt" (fun th -> USE_THEN "t1" (fun t1 ->
      CONJUNCTS_THEN2 (LABEL_TAC "hx") (LABEL_TAC "jx") (MATCH_MP t1 th)))
    THEN
    REPEAT CONJ_TAC THENL
     [USE_THEN "hsc" MATCH_MP_TAC THEN USE_THEN "hx" ACCEPT_TAC;
      USE_THEN "rkc" MATCH_MP_TAC THEN USE_THEN "ckc" MATCH_MP_TAC THEN
      USE_THEN "gc" ACCEPT_TAC;
      USE_THEN "jx" SUBST1_TAC THEN
      USE_THEN "comp" (MP_TAC o SPEC `g0:A^2^2`) THEN
      ANTS_TAC THENL
       [USE_THEN "ckc" MATCH_MP_TAC THEN USE_THEN "gc" ACCEPT_TAC;
        DISCH_THEN SUBST1_TAC] THEN
      USE_THEN "e" (SUBST1_TAC o SYM) THEN CONV_TAC SYM_CONV THEN
      ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]]]);;

(* ------------------------------------------------------------------------- *)
(* The comparison of the bands: for coupled measures nu1, nu2 a fundamental  *)
(* domain dt1 of the rational centralizer (lower side) is transported to a   *)
(* fundamental domain dt2 of the rational twisted centralizer (upper side);  *)
(* the band of dt2 is finite and its measure is log(betal/alphal) /          *)
(* (n log(betak/alphak)) times the measure of the band of dt1.               *)
(* ------------------------------------------------------------------------- *)

let ORBV_UPPER_BAND_COMPARE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) (c:A^2^2) (d:B^2^2) (y:B^2^2)
    nu1 nu2 dt1 alphak betak alphal betal.
     cbd_cyclic_extension (k,l) h sg /\
     c IN gl2_elliptic_cell k /\ d IN group_carrier(general_linear_group l) /\
     y IN group_carrier(general_linear_group l) /\
     ring_matrix_map h c =
     group_mul (general_linear_group l) (group_inv (general_linear_group l) y)
       (group_mul (general_linear_group l)
          (sigma_norm_pow (general_linear_group l) (ring_matrix_map sg)
             (extension_degree (k,l) h) d) y) /\
     (ring_matrix_map (adele_transport (k,l) h)) (ring_matrix_map (adele_map
       k) c:orbv_ak^2^2) =
     group_mul (general_linear_group(adele_ring l)) (group_inv
       (general_linear_group(adele_ring l)) (ring_matrix_map (adele_map l)
       y:orbv_al^2^2))
       (group_mul (general_linear_group(adele_ring l))
          (sigma_norm_pow (general_linear_group(adele_ring l))
            (ring_matrix_map (adele_transport (l,l) sg)) (extension_degree
            (k,l) h) (ring_matrix_map (adele_map l) d:orbv_al^2^2))
            (ring_matrix_map (adele_map l) y:orbv_al^2^2)) /\
     haar_measure (subgroup_generated (general_linear_group(adele_ring k))
       (group_centralizer (general_linear_group(adele_ring k))
       {ring_matrix_map (adele_map k) c:orbv_ak^2^2})) (subtopology
       (general_linear_topology (adele_ring k) (adele_topology k))
       (group_centralizer (general_linear_group(adele_ring k))
       {ring_matrix_map (adele_map k) c:orbv_ak^2^2}))
                  nu1 /\
     haar_measure (subgroup_generated (general_linear_group(adele_ring l))
       (sigma_centralizer (general_linear_group(adele_ring l))
       (ring_matrix_map (adele_transport (l,l) sg)) (ring_matrix_map
       (adele_map l) d:orbv_al^2^2))) (subtopology (general_linear_topology
       (adele_ring l) (adele_topology l)) (sigma_centralizer
       (general_linear_group(adele_ring l)) (ring_matrix_map (adele_transport
       (l,l) sg)) (ring_matrix_map (adele_map l) d:orbv_al^2^2))) nu2 /\
     twisted_coupled (general_linear_group(adele_ring l)) (ring_matrix_map
       (adele_transport (k,l) h)) (ring_matrix_map (adele_map l)
       y:orbv_al^2^2) nu1 nu2 /\
     fundamental_domain (IMAGE (ring_matrix_map (adele_map k))
       (group_centralizer (general_linear_group k) {c})) (group_mul
       (general_linear_group(adele_ring k))) nu1 dt1 /\
     &0 < alphak /\ alphak < betak /\ &0 < alphal /\ alphal < betal
     ==> ?dt2. fundamental_domain (IMAGE (ring_matrix_map (adele_map l))
       (sigma_centralizer (general_linear_group l) (ring_matrix_map sg) d))
       (group_mul (general_linear_group(adele_ring l))) nu2
                                  dt2 /\
               dt2 INTER
               {t | t IN (sigma_centralizer (general_linear_group(adele_ring
                 l)) (ring_matrix_map (adele_transport (l,l) sg))
                 (ring_matrix_map (adele_map l) d:orbv_al^2^2)) /\ alphal <=
                 (idele_norm l (ring_matrix_det (adele_ring l) t)) /\
                 (idele_norm l (ring_matrix_det (adele_ring l) t)) <= betal} IN
               measure_finite nu2 /\
               measure_value nu2
                (dt2 INTER
                 {t | t IN (sigma_centralizer (general_linear_group(adele_ring
                   l)) (ring_matrix_map (adele_transport (l,l) sg))
                   (ring_matrix_map (adele_map l) d:orbv_al^2^2)) /\ alphal <=
                   (idele_norm l (ring_matrix_det (adele_ring l) t)) /\
                   (idele_norm l (ring_matrix_det (adele_ring l) t)) <=
                   betal}) =
               log(betal / alphal) /
               (&(extension_degree (k,l) h) * log(betak / alphak)) *
               measure_value nu1
                (dt1 INTER
                 {t | t IN (group_centralizer (general_linear_group(adele_ring
                   k)) {ring_matrix_map (adele_map k) c:orbv_ak^2^2}) /\
                   alphak <= (idele_norm k (ring_matrix_det (adele_ring k) t))
                   /\ (idele_norm k (ring_matrix_det (adele_ring k) t)) <=
                   betak})`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (n,th) -> LABEL_TAC n th)
     (zip ["cyc"; "cell"; "dg"; "yg"; "rel"; "rela"; "hn1"; "hn2"; "cp";
           "fd"; "ak0"; "akb"; "al0"; "alb"]
          (let cs = CONJUNCTS th in
           [el 0 cs; el 1 cs; el 2 cs; el 3 cs; ORBV_HIDE_EQ (el 4 cs);
            ORBV_HIDE_EQ (el 5 cs); el 6 cs; el 7 cs; el 8 cs; el 9 cs;
            el 10 cs; el 11 cs; el 12 cs; el 13 cs]))) THEN
  USE_THEN "cyc" (STRIP_ASSUME_TAC o REWRITE_RULE[cbd_cyclic_extension]) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `c:A^2^2`; `d:B^2^2`;
    `y:B^2^2`] ORBV_UPPER_COUPLED_MAP) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "cyc" ACCEPT_TAC; USE_THEN "cell" ACCEPT_TAC;
      USE_THEN "dg" ACCEPT_TAC; USE_THEN "yg" ACCEPT_TAC;
      USE_THEN "rela" (ACCEPT_TAC o REWRITE_RULE[])];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `th:orbv_al^2^2->orbv_ak^2^2`
   (CONJUNCTS_THEN2 (LABEL_TAC "t1") (CONJUNCTS_THEN2 (LABEL_TAC "tinj")
     (CONJUNCTS_THEN2 (LABEL_TAC "tsur") (CONJUNCTS_THEN2 (LABEL_TAC "tmul")
       (LABEL_TAC "tnorm")))))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `c:A^2^2`; `d:B^2^2`;
    `y:B^2^2`; `nu1:(orbv_ak^2^2)measure_space`;
    `nu2:(orbv_al^2^2)measure_space`; `th:orbv_al^2^2->orbv_ak^2^2`]
    ORBV_UPPER_COUPLED_MEASURE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "cyc" ACCEPT_TAC; USE_THEN "cell" ACCEPT_TAC;
      USE_THEN "dg" ACCEPT_TAC; USE_THEN "yg" ACCEPT_TAC;
      USE_THEN "hn1" ACCEPT_TAC; USE_THEN "hn2" ACCEPT_TAC;
      USE_THEN "cp" ACCEPT_TAC; USE_THEN "t1" ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "c1")
    (CONJUNCTS_THEN2 (LABEL_TAC "c2") (LABEL_TAC "tr"))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `c:A^2^2`; `d:B^2^2`;
    `y:B^2^2`; `th:orbv_al^2^2->orbv_ak^2^2`]
    ORBV_UPPER_COUPLED_RATIONAL) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "cyc" ACCEPT_TAC; USE_THEN "cell" ACCEPT_TAC;
      USE_THEN "dg" ACCEPT_TAC; USE_THEN "yg" ACCEPT_TAC;
      USE_THEN "rel" (ACCEPT_TAC o REWRITE_RULE[]);
      USE_THEN "t1" ACCEPT_TAC];
    DISCH_THEN(LABEL_TAC "rat")] THEN
  SUBGOAL_THEN
   `group_homomorphism (general_linear_group
     l,(general_linear_group(adele_ring l)))
      (ring_matrix_map (adele_map (l:B ring)):B^2^2->orbv_al^2^2)`
  MP_TAC THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP THEN
    MATCH_MP_TAC RING_MONOMORPHISM_IMP_HOMOMORPHISM THEN
    MATCH_MP_TAC RING_MONOMORPHISM_ADELE_MAP THEN FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(LABEL_TAC "ratc" o CONJUNCT1)] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`;
    `(ring_matrix_map (adele_map l) d:orbv_al^2^2)`]
    ORBV_UPPER_TORUS_FACTS) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "ratc" MATCH_MP_TAC THEN USE_THEN "dg" ACCEPT_TAC];
    DISCH_THEN(LABEL_TAC "tsub" o CONJUNCT1)] THEN
  MP_TAC(ISPECL [`k:A ring`; `c:A^2^2`; `nu1:(orbv_ak^2^2)measure_space`]
    ORBV_LOWER_GROUP_FACTS) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; USE_THEN "cell" ACCEPT_TAC;
      USE_THEN "hn1" ACCEPT_TAC];
    DISCH_THEN(LABEL_TAC "gch" o el 2 o CONJUNCTS)] THEN
  SUBGOAL_THEN
   `!x:orbv_al^2^2. x IN (sigma_centralizer (general_linear_group(adele_ring
     l)) (ring_matrix_map (adele_transport (l,l) sg)) (ring_matrix_map
     (adele_map l) d:orbv_al^2^2))
                    ==> (th:orbv_al^2^2->orbv_ak^2^2) x IN (group_centralizer
                      (general_linear_group(adele_ring k)) {ring_matrix_map
                      (adele_map k) c:orbv_ak^2^2})`
   (LABEL_TAC "tin") THENL
   [GEN_TAC THEN DISCH_THEN(fun th -> USE_THEN "t1" (fun t1 ->
      ACCEPT_TAC(CONJUNCT1(MATCH_MP t1 th))));
    ALL_TAC] THEN
  EXISTS_TAC
   `{x:orbv_al^2^2 | x IN (sigma_centralizer (general_linear_group(adele_ring
     l)) (ring_matrix_map (adele_transport (l,l) sg)) (ring_matrix_map
     (adele_map l) d:orbv_al^2^2)) /\
                     (th:orbv_al^2^2->orbv_ak^2^2) x IN dt1}` THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`(general_linear_group(adele_ring k)):(orbv_ak^2^2)group`;
       `(general_linear_group(adele_ring l)):(orbv_al^2^2)group`;
      `nu1:(orbv_ak^2^2)measure_space`; `nu2:(orbv_al^2^2)measure_space`;
      `(group_centralizer (general_linear_group(adele_ring k))
        {ring_matrix_map (adele_map k) c:orbv_ak^2^2})`; `(sigma_centralizer
        (general_linear_group(adele_ring l)) (ring_matrix_map (adele_transport
        (l,l) sg)) (ring_matrix_map (adele_map l) d:orbv_al^2^2))`;
        `th:orbv_al^2^2->orbv_ak^2^2`;
      `(IMAGE (ring_matrix_map (adele_map k)) (group_centralizer
        (general_linear_group k) {c})):orbv_ak^2^2->bool`;
        `dt1:orbv_ak^2^2->bool`]
      FUNDAMENTAL_DOMAIN_PREIMAGE_ISOMORPHISM) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [USE_THEN "tsub" ACCEPT_TAC; USE_THEN "c1" ACCEPT_TAC;
        USE_THEN "c2" ACCEPT_TAC; USE_THEN "tin" ACCEPT_TAC;
        USE_THEN "tinj" ACCEPT_TAC; USE_THEN "tsur" ACCEPT_TAC;
        USE_THEN "tmul" ACCEPT_TAC; USE_THEN "tr" ACCEPT_TAC;
        USE_THEN "gch" ACCEPT_TAC; USE_THEN "fd" ACCEPT_TAC];
      USE_THEN "rat" SUBST1_TAC THEN DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  ABBREV_TAC `n = extension_degree (k:A ring,l:B ring) h` THEN
  SUBGOAL_THEN `~(n = 0)` (LABEL_TAC "nnz") THENL
   [MATCH_MP_TAC PRIME_IMP_NZ THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &n` (LABEL_TAC "npos") THENL
   [REWRITE_TAC[REAL_OF_NUM_LT; LT_NZ] THEN USE_THEN "nnz" ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < betal` (LABEL_TAC "bl0") THENL
   [MATCH_MP_TAC REAL_LT_TRANS THEN EXISTS_TAC `alphal:real` THEN
    CONJ_TAC THENL [USE_THEN "al0" ACCEPT_TAC; USE_THEN "alb" ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `exp(log alphal / &n) pow n = alphal /\ exp(log betal / &n) pow n = betal`
   (CONJUNCTS_THEN2 (LABEL_TAC "apn") (LABEL_TAC "bpn")) THENL
   [REWRITE_TAC[GSYM REAL_EXP_N] THEN
    SUBGOAL_THEN
     `&n * log alphal / &n = log alphal /\ &n * log betal / &n = log betal`
     (CONJUNCTS_THEN2 SUBST1_TAC SUBST1_TAC) THENL
     [CONJ_TAC THEN MATCH_MP_TAC REAL_DIV_LMUL THEN
      MATCH_MP_TAC REAL_LT_IMP_NZ THEN USE_THEN "npos" ACCEPT_TAC;
      CONJ_TAC THEN MATCH_MP_TAC EXP_LOG THENL
       [USE_THEN "al0" ACCEPT_TAC; USE_THEN "bl0" ACCEPT_TAC]];
    ALL_TAC] THEN
  SUBGOAL_THEN `exp(log alphal / &n) < exp(log betal / &n)`
   (LABEL_TAC "apb") THENL
   [REWRITE_TAC[REAL_EXP_MONO_LT] THEN
    USE_THEN "npos" (fun th -> REWRITE_TAC[MATCH_MP REAL_LT_DIV2_EQ th]) THEN
    MATCH_MP_TAC LOG_MONO_LT_IMP THEN
    CONJ_TAC THENL [USE_THEN "al0" ACCEPT_TAC; USE_THEN "alb" ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!q. &0 <= q
        ==> (alphal <= q pow n <=> exp(log alphal / &n) <= q) /\
            (q pow n <= betal <=> q <= exp(log betal / &n))`
   (LABEL_TAC "pw") THENL
   [X_GEN_TAC `q:real` THEN DISCH_TAC THEN
    REMOVE_THEN "apn" (fun th ->
      GEN_REWRITE_TAC (LAND_CONV o LAND_CONV o LAND_CONV) [SYM th]) THEN
    REMOVE_THEN "bpn" (fun th ->
      GEN_REWRITE_TAC (RAND_CONV o LAND_CONV o RAND_CONV) [SYM th]) THEN
    CONJ_TAC THEN EQ_TAC THEN DISCH_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE2_REV THEN EXISTS_TAC `n:num` THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC REAL_POW_LE2 THEN CONJ_TAC THENL
       [REWRITE_TAC[REAL_EXP_POS_LE]; FIRST_ASSUM ACCEPT_TAC];
      MATCH_MP_TAC REAL_POW_LE2_REV THEN EXISTS_TAC `n:num` THEN
      REPEAT CONJ_TAC THENL
       [USE_THEN "nnz" ACCEPT_TAC; REWRITE_TAC[REAL_EXP_POS_LE];
        FIRST_ASSUM ACCEPT_TAC];
      MATCH_MP_TAC REAL_POW_LE2 THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `!s:orbv_ak^2^2. s IN (group_centralizer
    (general_linear_group(adele_ring k)) {ring_matrix_map (adele_map k)
    c:orbv_ak^2^2}) ==> &0 <= (idele_norm k (ring_matrix_det (adele_ring k)
    s))`
   (LABEL_TAC "cu") THENL
   [GEN_TAC THEN
    REWRITE_TAC[group_centralizer; IN_ELIM_THM; IN_GENERAL_LINEAR_GROUP] THEN
    STRIP_TAC THEN MATCH_MP_TAC REAL_LT_IMP_LE THEN
    MATCH_MP_TAC IDELE_NORM_POS THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{x:orbv_al^2^2 | x IN (sigma_centralizer (general_linear_group(adele_ring
     l)) (ring_matrix_map (adele_transport (l,l) sg)) (ring_matrix_map
     (adele_map l) d:orbv_al^2^2)) /\
                     (th:orbv_al^2^2->orbv_ak^2^2) x IN dt1} INTER
    {t | t IN (sigma_centralizer (general_linear_group(adele_ring l))
      (ring_matrix_map (adele_transport (l,l) sg)) (ring_matrix_map (adele_map
      l) d:orbv_al^2^2)) /\ alphal <= (idele_norm l (ring_matrix_det
      (adele_ring l) t)) /\ (idele_norm l (ring_matrix_det (adele_ring l) t))
      <= betal} =
    {x | x IN (sigma_centralizer (general_linear_group(adele_ring l))
      (ring_matrix_map (adele_transport (l,l) sg)) (ring_matrix_map (adele_map
      l) d:orbv_al^2^2)) /\
         th x IN dt1 INTER
                 {s | s IN (group_centralizer (general_linear_group(adele_ring
                   k)) {ring_matrix_map (adele_map k) c:orbv_ak^2^2}) /\
                   exp(log alphal / &n) <= (idele_norm k (ring_matrix_det
                   (adele_ring k) s)) /\
                      (idele_norm k (ring_matrix_det (adele_ring k) s)) <=
                        exp(log betal / &n)}}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM] THEN
    X_GEN_TAC `x:orbv_al^2^2` THEN
    ASM_CASES_TAC `(x:orbv_al^2^2) IN (sigma_centralizer
      (general_linear_group(adele_ring l)) (ring_matrix_map (adele_transport
      (l,l) sg)) (ring_matrix_map (adele_map l) d:orbv_al^2^2))` THEN
      ASM_REWRITE_TAC[] THEN
    USE_THEN "tin" (fun th ->
      FIRST_ASSUM(fun th2 -> LABEL_TAC "thc" (MATCH_MP th th2))) THEN
    USE_THEN "tnorm" (fun th ->
      FIRST_ASSUM(fun th2 -> SUBST1_TAC(MATCH_MP th th2))) THEN
    USE_THEN "thc" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "pw" (MP_TAC o SPEC
     `idele_norm k (ring_matrix_det (adele_ring (k:A ring))
        ((th:orbv_al^2^2->orbv_ak^2^2) x))`) THEN
    ANTS_TAC THENL
     [USE_THEN "cu" MATCH_MP_TAC THEN USE_THEN "thc" ACCEPT_TAC;
      DISCH_THEN(fun th -> REWRITE_TAC[th])];
    ALL_TAC] THEN
  USE_THEN "tr" (MP_TAC o SPEC
   `(dt1:orbv_ak^2^2->bool) INTER
    {s | s IN (group_centralizer (general_linear_group(adele_ring k))
      {ring_matrix_map (adele_map k) c:orbv_ak^2^2}) /\ exp(log alphal / &n)
      <= (idele_norm k (ring_matrix_det (adele_ring k) s)) /\
         (idele_norm k (ring_matrix_det (adele_ring k) s)) <= exp(log betal /
           &n)}`) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[SUBSET; IN_INTER; IN_ELIM_THM] THEN SIMP_TAC[];
    DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `c:A^2^2`; `nu1:(orbv_ak^2^2)measure_space`;
    `dt1:orbv_ak^2^2->bool`] ORBV_LOWER_BAND_LOG) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; USE_THEN "cell" ACCEPT_TAC;
      USE_THEN "hn1" ACCEPT_TAC; USE_THEN "fd" ACCEPT_TAC];
    DISCH_THEN(LABEL_TAC "lg")] THEN
  USE_THEN "lg" (MP_TAC o SPECL
   [`exp(log alphal / &n)`; `exp(log betal / &n)`]) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[REAL_EXP_POS_LT];
      MATCH_MP_TAC REAL_LT_IMP_LE THEN USE_THEN "apb" ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (fun th -> USE_THEN "apb" (LABEL_TAC "dfin" o MATCH_MP th))
    (LABEL_TAC "dval")) THEN
  USE_THEN "lg" (MP_TAC o SPECL [`alphak:real`; `betak:real`]) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [USE_THEN "ak0" ACCEPT_TAC;
      MATCH_MP_TAC REAL_LT_IMP_LE THEN USE_THEN "akb" ACCEPT_TAC];
    DISCH_THEN(LABEL_TAC "kval" o CONJUNCT2)] THEN
  CONJ_TAC THENL [USE_THEN "dfin" ACCEPT_TAC; ALL_TAC] THEN
  USE_THEN "dval" SUBST1_TAC THEN USE_THEN "kval" SUBST1_TAC THEN
  SUBGOAL_THEN
   `log(exp(log betal / &n) / exp(log alphal / &n)) =
    (log betal - log alphal) / &n`
  SUBST1_TAC THENL
   [SIMP_TAC[LOG_DIV; REAL_EXP_POS_LT; LOG_EXP] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `log(betal / alphal) = log betal - log alphal`
  SUBST1_TAC THENL
   [MATCH_MP_TAC LOG_DIV THEN
    CONJ_TAC THENL [USE_THEN "bl0" ACCEPT_TAC; USE_THEN "al0" ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < log(betak / alphak)` MP_TAC THENL
   [MATCH_MP_TAC LOG_POS_LT THEN
    USE_THEN "ak0" (fun th ->
      REWRITE_TAC[MATCH_MP REAL_LT_RDIV_EQ th; REAL_MUL_LID]) THEN
    USE_THEN "akb" ACCEPT_TAC;
    ALL_TAC] THEN
  USE_THEN "npos" MP_TAC THEN CONV_TAC REAL_FIELD);;
(* ------------------------------------------------------------------------- *)
(* Measurability of the lower orbital integral as a function of the central  *)
(* parameter (for the push-forward under the idelic norm). A general lemma   *)
(* first: products of measurable complex functions. (The restriction of the  *)
(* measure: MEASURE_MEASURABLE_RESTRICT_MEASURE of FLT/spectralcuspadj.ml.)  *)
(* ------------------------------------------------------------------------- *)

let ORBV_MEASURABLE_COMPLEX_MUL = prove
 (`!(m:A measure_space) (f:A->complex) (f':A->complex).
        measure_measurable m f /\ measure_measurable m f'
        ==> measure_measurable m (\x. f x * f' x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`m:A measure_space`;
    `\x:A. pastecart ((f:A->complex) x) ((f':A->complex) x)`;
    `\v:real^(2,2)finite_sum. fstcart v * sndcart v`]
    MEASURE_MEASURABLE_COMPOSE_CONTINUOUS) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC MEASURE_MEASURABLE_PASTECART THEN
      ASM_REWRITE_TAC[ETA_AX];
      GEN_TAC THEN MATCH_MP_TAC CONTINUOUS_COMPLEX_MUL THEN
      REWRITE_TAC[ETA_AX] THEN
      SIMP_TAC[LINEAR_CONTINUOUS_AT; LINEAR_FSTCART; LINEAR_SNDCART]];
    REWRITE_TAC[o_DEF; FSTCART_PASTECART; SNDCART_PASTECART]]);;

(* The lower orbital kernel is continuous in the central parameter and the   *)
(* group variable together (the proof of ORBV_UPPER_KERNEL_CONTINUOUS        *)
(* without the automorphism).                                                *)

let ORBV_LOWER_ORBITAL_KERNEL_CONTINUOUS = prove
 (`!(k:A ring) (ca:orbv_ak^2^2) (f:orbv_ak^2^2->complex).
      number_field k /\ ca IN group_carrier (general_linear_group(adele_ring
        k)) /\
      continuous_map ((general_linear_topology (adele_ring k) (adele_topology
        k)),euclidean) f
      ==> continuous_map (prod_topology (idele_topology k)
        (general_linear_topology (adele_ring k) (adele_topology k)),euclidean)
           (\p. f(group_mul (general_linear_group(adele_ring k)) (group_inv
             (general_linear_group(adele_ring k)) (SND p))
                    (group_mul (general_linear_group(adele_ring k))
                       (ring_matrix_mul (adele_ring k) (ring_matrix_scalar
                         (adele_ring k) (FST p)) ca)
                       (SND p))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `k:A ring` ORBV_ADELE_GL2_FACTS) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring`
    (INST_TYPE [`:2`,`:N`] ORBV_CONTINUOUS_MAP_IDELE_RING_MATRIX_SCALAR)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "sc") THEN
  ABBREV_TAC `G = (general_linear_group(adele_ring k)):(orbv_ak^2^2)group` THEN
  ABBREV_TAC `top = (general_linear_topology (adele_ring k) (adele_topology
    k)):(orbv_ak^2^2)topology` THEN
  SUBGOAL_THEN `topspace top = group_carrier (G:(orbv_ak^2^2)group)`
  ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["top"; "G"] THEN
    REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\p:orbv_ak#orbv_ak^2^2.
       (f:orbv_ak^2^2->complex)
        (group_mul G (group_inv G (SND p))
           (group_mul G
              (ring_matrix_mul (adele_ring k) (ring_matrix_scalar (adele_ring
                k) (FST p)) ca)
              (SND p)))) =
    f o (\p. group_mul G (group_inv G (SND p))
               (group_mul G
                  (group_mul G (ring_matrix_scalar (adele_ring k) (FST p)) ca)
                  (SND p)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[o_DEF] THEN EXPAND_TAC "G" THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP];
    ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
  EXISTS_TAC `top:(orbv_ak^2^2)topology` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_MAP_GROUP_INV THEN
    ASM_REWRITE_TAC[ETA_AX; CONTINUOUS_MAP_SND];
    ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
  ASM_REWRITE_TAC[ETA_AX; CONTINUOUS_MAP_SND] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
  ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST] THEN
  SUBGOAL_THEN
   `(\p:orbv_ak#orbv_ak^2^2.
       ring_matrix_scalar (adele_ring (k:A ring)) (FST p):orbv_ak^2^2) =
    ring_matrix_scalar (adele_ring k) o FST`
  SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
  EXISTS_TAC `idele_topology (k:A ring)` THEN
  ASM_REWRITE_TAC[CONTINUOUS_MAP_FST]);;


(* The lower orbital integral, times a continuous function of the central    *)
(* parameter, is measurable in the central parameter (MEASURE_MEASURABLE_    *)
(* PARAMETER_INTEGRAL with the weight inside the kernel).                    *)

let ORBV_LOWER_ORBITAL_MEASURABLE = prove
 (`!(k:A ring) nuz chi (f:orbv_ak^2^2->complex) (c:A^2^2)
    (wt:orbv_ak^2^2->real).
     number_field k /\
     haar_measure (unit_group(adele_ring k)) (idele_topology k) nuz /\
     continuous_map (idele_topology k,euclidean) chi /\
     continuous_map ((general_linear_topology (adele_ring k) (adele_topology
       k)),euclidean) f /\
     (?cs. compact_in (general_linear_topology (adele_ring k) (adele_topology
       k)) cs /\ !x. ~(x IN cs) ==> f x = Cx(&0)) /\
     c IN gl2_elliptic_cell k /\
     continuous_map ((general_linear_topology (adele_ring k) (adele_topology
       k)),euclideanreal) wt /\
     (?kw. compact_in (general_linear_topology (adele_ring k) (adele_topology
       k)) kw /\ !x. ~(x IN kw) ==> wt x = &0)
     ==> measure_measurable nuz
          (\u. chi u * measure_integral (@m. haar_measure
            (general_linear_group(adele_ring k)) (general_linear_topology
            (adele_ring k) (adele_topology k)) m) (\x. wt x % f (group_mul
            (general_linear_group(adele_ring k)) (group_inv
            (general_linear_group(adele_ring k)) x) (group_mul
            (general_linear_group(adele_ring k)) (ring_matrix_mul (adele_ring
            k) (ring_matrix_scalar (adele_ring k) u) (ring_matrix_map
            (adele_map k) c:orbv_ak^2^2)) x))))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (n,th) -> LABEL_TAC n th)
     (zip ["nf"; "hnz"; "chic"; "fc"; "fsup"; "cell"; "wc"; "wsup"]
          (CONJUNCTS th))) THEN
  MP_TAC(SPEC `k:A ring` ORBV_ADELE_GL2_FACTS) THEN
  ANTS_TAC THENL [USE_THEN "nf" ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th -> let cs = CONJUNCTS th in
    LABEL_TAC "sck" (el 3 cs) THEN LABEL_TAC "hk" (el 4 cs)) THEN
  MP_TAC(ISPECL [`k:A ring`; `c:A^2^2`] ORBV_ELLIPTIC_ADELIC_FACTS) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [USE_THEN "nf" ACCEPT_TAC; USE_THEN "cell" ACCEPT_TAC];
    DISCH_THEN(LABEL_TAC "cag" o CONJUNCT1 o CONJUNCT2)] THEN
  MP_TAC(ISPECL
   [`unit_group(adele_ring (k:A ring))`; `idele_topology (k:A ring)`;
    `nuz:(orbv_ak)measure_space`] HAAR_MEASURE_BASIC_FACTS) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [USE_THEN "hnz" ACCEPT_TAC;
      MATCH_MP_TAC SECOND_COUNTABLE_IDELE_TOPOLOGY THEN
      USE_THEN "nf" ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (n,th) -> LABEL_TAC n th)
     (zip ["zc1"; "zc2"; "zc3"; "zb"; "zk"; "zsf"] (CONJUNCTS th))) THEN
  MP_TAC(ISPECL
   [`(general_linear_group(adele_ring k)):(orbv_ak^2^2)group`;
     `(general_linear_topology (adele_ring k) (adele_topology
     k)):(orbv_ak^2^2)topology`;
    `(@m. haar_measure (general_linear_group(adele_ring k))
      (general_linear_topology (adele_ring k) (adele_topology k))
      m):(orbv_ak^2^2)measure_space`] HAAR_MEASURE_BASIC_FACTS) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [USE_THEN "hk" ACCEPT_TAC; USE_THEN "sck" ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (n,th) -> LABEL_TAC n th)
     (zip ["gc1"; "gc2"; "gc3"; "gb"; "gk"; "gsf"] (CONJUNCTS th))) THEN
  USE_THEN "wsup" (X_CHOOSE_THEN `kw:orbv_ak^2^2->bool`
    (CONJUNCTS_THEN2 (LABEL_TAC "kwc") (LABEL_TAC "kwz"))) THEN
  USE_THEN "fsup" (X_CHOOSE_THEN `cs:orbv_ak^2^2->bool`
    (CONJUNCTS_THEN2 (LABEL_TAC "csc") (LABEL_TAC "csz"))) THEN
  MP_TAC(ISPECL
   [`(general_linear_topology (adele_ring k) (adele_topology
     k)):(orbv_ak^2^2)topology`; `f:orbv_ak^2^2->complex`;
    `cs:orbv_ak^2^2->bool`] CONTINUOUS_MAP_COMPACT_SUPPORT_NORM_BOUND) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "fc" ACCEPT_TAC; USE_THEN "csc" ACCEPT_TAC;
      USE_THEN "csz" ACCEPT_TAC];
    DISCH_THEN(X_CHOOSE_THEN `bf:real` (LABEL_TAC "bf"))] THEN
  MP_TAC(ISPECL
   [`(general_linear_topology (adele_ring k) (adele_topology
     k)):(orbv_ak^2^2)topology`; `\x:orbv_ak^2^2. Cx(wt x)`;
    `kw:orbv_ak^2^2->bool`] CONTINUOUS_MAP_COMPACT_SUPPORT_NORM_BOUND) THEN
  REWRITE_TAC[COMPLEX_NORM_CX; CX_INJ] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_MAP_CX THEN ASM_REWRITE_TAC[ETA_AX];
      USE_THEN "kwc" ACCEPT_TAC;
      USE_THEN "kwz" ACCEPT_TAC];
    DISCH_THEN(X_CHOOSE_THEN `bw:real` (LABEL_TAC "bw"))] THEN
  MP_TAC(ISPECL [`k:A ring`; `(ring_matrix_map (adele_map k) c:orbv_ak^2^2)`;
    `f:orbv_ak^2^2->complex`]
    ORBV_LOWER_ORBITAL_KERNEL_CONTINUOUS) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "nf" ACCEPT_TAC; USE_THEN "cag" ACCEPT_TAC;
      USE_THEN "fc" ACCEPT_TAC];
    DISCH_THEN(LABEL_TAC "kc")] THEN
  MP_TAC(ISPECL
   [`idele_topology (k:A ring)`; `(general_linear_topology (adele_ring k)
     (adele_topology k)):(orbv_ak^2^2)topology`;
    `nuz:(orbv_ak)measure_space`; `(@m. haar_measure
      (general_linear_group(adele_ring k)) (general_linear_topology
      (adele_ring k) (adele_topology k)) m):(orbv_ak^2^2)measure_space`;
    `\x:orbv_ak^2^2. Cx(&1)`;
    `\p:orbv_ak#orbv_ak^2^2.
        (f:orbv_ak^2^2->complex) (group_mul (general_linear_group(adele_ring
          k)) (group_inv (general_linear_group(adele_ring k)) (SND p))
          (group_mul (general_linear_group(adele_ring k)) (ring_matrix_mul
          (adele_ring k) (ring_matrix_scalar (adele_ring k) (FST p))
          (ring_matrix_map (adele_map k) c:orbv_ak^2^2)) (SND p))) * Cx(wt
          (SND p))`;
    `kw:orbv_ak^2^2->bool`; `&1`; `abs bf * abs bw`]
    MEASURE_MEASURABLE_PARAMETER_INTEGRAL) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC LOCALLY_COMPACT_SPACE_IDELE_TOPOLOGY THEN
      USE_THEN "nf" ACCEPT_TAC;
      MATCH_MP_TAC HAUSDORFF_SPACE_IDELE_TOPOLOGY THEN
      USE_THEN "nf" ACCEPT_TAC;
      MATCH_MP_TAC SECOND_COUNTABLE_IDELE_TOPOLOGY THEN
      USE_THEN "nf" ACCEPT_TAC;
      USE_THEN "sck" ACCEPT_TAC;
      USE_THEN "zsf" ACCEPT_TAC;
      USE_THEN "gsf" ACCEPT_TAC;
      USE_THEN "zc1" ACCEPT_TAC;
      USE_THEN "gc1" ACCEPT_TAC;
      USE_THEN "zb" ACCEPT_TAC;
      USE_THEN "gb" ACCEPT_TAC;
      USE_THEN "zk" ACCEPT_TAC;
      REWRITE_TAC[BOREL_MEASURABLE_MAP_CONST; TOPSPACE_EUCLIDEAN; IN_UNIV];
      REWRITE_TAC[COMPLEX_NORM_CX; REAL_ABS_NUM; REAL_LE_REFL];
      MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL THEN CONJ_TAC THENL
       [USE_THEN "kc" ACCEPT_TAC;
        MATCH_MP_TAC CONTINUOUS_MAP_CX THEN
        REWRITE_TAC[CONTINUOUS_MAP_OF_SND] THEN DISJ2_TAC THEN
        USE_THEN "wc" ACCEPT_TAC];
      REPEAT STRIP_TAC THEN REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX] THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC[NORM_POS_LE; REAL_ABS_POS]
        THEN
      CONJ_TAC THEN MATCH_MP_TAC(REAL_ARITH `a <= b ==> a <= abs b`) THENL
       [USE_THEN "bf" MATCH_ACCEPT_TAC; USE_THEN "bw" MATCH_ACCEPT_TAC];
      USE_THEN "gk" MATCH_MP_TAC THEN USE_THEN "kwc" ACCEPT_TAC;
      REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `(wt:orbv_ak^2^2->real) z = &0` SUBST1_TAC THENL
       [USE_THEN "kwz" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        REWRITE_TAC[COMPLEX_MUL_RZERO]]];
    DISCH_THEN(LABEL_TAC "jm")] THEN
  REWRITE_TAC[prove
   (`!(a:real) (v:complex). a % v = Cx(&1) * (v * Cx a)`,
    REWRITE_TAC[COMPLEX_CMUL; COMPLEX_MUL_LID] THEN
    MATCH_ACCEPT_TAC COMPLEX_MUL_SYM)] THEN
  MATCH_MP_TAC ORBV_MEASURABLE_COMPLEX_MUL THEN CONJ_TAC THENL
   [REWRITE_TAC[ETA_AX] THEN
    MATCH_MP_TAC BOREL_MEASURABLE_MAP_IMP_MEASURE_MEASURABLE THEN
    EXISTS_TAC `idele_topology (k:A ring)` THEN REPEAT CONJ_TAC THENL
     [USE_THEN "zc1" ACCEPT_TAC;
      USE_THEN "zb" ACCEPT_TAC;
      MATCH_MP_TAC CONTINUOUS_IMP_BOREL_MEASURABLE_MAP THEN
      USE_THEN "chic" ACCEPT_TAC];
    USE_THEN "jm" ACCEPT_TAC]);;
(* ------------------------------------------------------------------------- *)
(* The comparison of the terms of one class (ORB_CLASS_COMPARISON, with the  *)
(* hypothesis cbd_arch_kind). First: a continuous weight >= 0 with compact   *)
(* support and unit integrals where the kernel does not vanish is a twisted  *)
(* section function.                                                         *)
(* ------------------------------------------------------------------------- *)

let ORBV_TWISTED_SECTION_FN_OF_WEIGHT = prove
 (`!(G:A group) top (s:A->A) d nu (psi:A->complex) (w:A->real) kw.
     hausdorff_space top /\ (!x. &0 <= w x) /\
     continuous_map (top,euclideanreal) w /\
     compact_in top kw /\ (!x. ~(x IN kw) ==> w x = &0) /\
     (!x. x IN group_carrier G /\
          ~(psi(group_mul G (group_inv G x) (group_mul G d (s x))) = Cx(&0))
          ==> measure_real_integral nu (\t. w(group_mul G t x)) = &1)
     ==> twisted_section_fn_on G top s d nu psi w`,
  REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[twisted_section_fn_on; COMPLEX_VEC_0] THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_IMP_BOREL_MEASURABLE_MAP THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC CLOSED_COMPACT_IN THEN EXISTS_TAC `kw:A->bool` THEN
    ASM_REWRITE_TAC[CLOSED_IN_CLOSURE_OF] THEN
    MATCH_MP_TAC CLOSURE_OF_MINIMAL THEN
    ASM_SIMP_TAC[COMPACT_IN_IMP_CLOSED_IN] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    UNDISCH_TAC `!x:A. ~(x IN kw) ==> (w:A->real) x = &0` THEN MESON_TAC[]]);;

(* The constant is cst = log(betal/alphal) / (n log(betak/alphak)) * r * lam *)
(* with n the degree, r the constant of ORB_ADELIC_MATCHING and lam the      *)
(* constant of ORBV_NORM_PUSHFORWARD for the domain om of                    *)
(* ORBV_UPPER_DOMAIN_P1: none of them depends on the class. Statements of    *)
(* other files used: ORB_ADELIC_MATCHING, ORB_ADELIC_COUPLED_EXISTS,         *)
(* ORB_TWISTED_COMPACT, ORB_TWISTED_CENTRALIZER_ADELE,                       *)
(* ORB_TWISTED_CENTRALIZER_FIELD, ADELE_GL2_CENTRALIZER_HAAR_EXISTS,         *)
(* ADELE_GL2_CENTRALIZER_BAND_POS_FINITE (of the last one only the           *)
(* finiteness of the bands is used, not their positivity).                   *)


let ORB_CLASS_COMPARISON = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) alphak betak s0k nuzk omegak
  alphal betal s0l nuzl omegal xil.
   cbd_cyclic_extension (k,l) h sg /\
   cbd_measure_data k alphak betak s0k nuzk omegak /\
   cbd_measure_data l alphal betal s0l nuzl omegal /\
   hecke_character l xil /\
   (!z. ring_unit (adele_ring l) z ==> xil(adele_transport (l,l) sg z) = xil
     z) /\
   real_infinite_places l = {} /\
   cbd_arch_kind (k,l) h
   ==> ?cst. &0 < cst /\
      !s1 ph f chi0 (c:A^2^2) (d:B^2^2) dc dl.
      FINITE s1 /\
   (!p. p IN s1 ==> prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}))
     /\
   (!p q. prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
      ~(p IN s1) /\ q IN prime_fibre (k,l) h p
      ==> ramification_index (ring_of_integers k,ring_of_integers l) h q =
        1) /\
      are_matching_at (k,l) h sg s1 ph f /\
      continuous_map (general_linear_topology (adele_ring l) (adele_topology
        l),euclidean) (ph) /\
   (?c. compact_in (general_linear_topology (adele_ring l) (adele_topology
     l)) c /\
      !x. ~(x IN c) ==> (ph) x = Cx(&0)) /\
      continuous_map (general_linear_topology (adele_ring k) (adele_topology
        k),euclidean) (f) /\
   (?c. compact_in (general_linear_topology (adele_ring k) (adele_topology
     k)) c /\
      !x. ~(x IN c) ==> (f) x = Cx(&0)) /\
      chi0 IN cbd_norm_characters (k,l) h xil /\
      c IN gl2_elliptic_cell k /\ d IN group_carrier(general_linear_group
        l:(B^2^2)group) /\ is_norm_rep (k,l) h sg c d /\
      dc SUBSET det_norm_slab k alphak betak /\
   fundamental_domain (IMAGE (ring_matrix_map (adele_map k))
     (group_centralizer (general_linear_group k:(A^2^2)group) {c})) (\a x.
     ring_matrix_mul (adele_ring k) a x)
     (restrict_measure (@m. haar_measure (general_linear_group(adele_ring k))
      (general_linear_topology (adele_ring k) (adele_topology k)) m)
        (det_norm_slab k alphak betak)) (dc) /\
      dl SUBSET det_norm_slab l alphal betal /\
   fundamental_domain (IMAGE (ring_matrix_map (adele_map l))
      {x | ?b t. ring_unit l b /\ t IN {t | t IN group_carrier
        (general_linear_group l:(B^2^2)group) /\
      group_mul (general_linear_group l:(B^2^2)group) (group_mul
        (general_linear_group l:(B^2^2)group) t (d)) (group_inv
        (general_linear_group l:(B^2^2)group) ((ring_matrix_map
        sg:B^2^2->B^2^2) t)) = d} /\
      x = ring_matrix_mul l (ring_matrix_scalar l (b)) (t)}) (\a x.
        ring_matrix_mul (adele_ring l) a x)
     (restrict_measure (@m. haar_measure (general_linear_group(adele_ring l))
      (general_linear_topology (adele_ring l) (adele_topology l)) m)
        (det_norm_slab l alphal betal)) (dl)
      ==> measure_integral (restrict_measure (@m. haar_measure
        (general_linear_group(adele_ring l))
      (general_linear_topology (adele_ring l) (adele_topology l)) m) (dl))
     (\x. measure_integral nuzl
      (\z. xil z * ph(ring_matrix_mul (adele_ring l)
      (ring_matrix_mul (adele_ring l) (group_inv
        (general_linear_group(adele_ring l):(orbv_al^2^2)group) x)
        (ring_matrix_map (adele_map l) (d):(orbv_al^2^2)))
      (sigma_adelic_act l sg (ring_matrix_mul (adele_ring l)
        (ring_matrix_scalar (adele_ring l) (z)) (x)))))) =
      Cx cst *
      measure_integral (restrict_measure (@m. haar_measure
        (general_linear_group(adele_ring k))
      (general_linear_topology (adele_ring k) (adele_topology k)) m) (dc))
     (\x. measure_integral (restrict_measure nuzk (IMAGE (idelic_norm (k,l)
       h) {y | ring_unit (adele_ring l) y}))
      (\z. chi0 z * f(ring_matrix_mul (adele_ring k)
      (ring_matrix_mul (adele_ring k) (group_inv
        (general_linear_group(adele_ring k):(orbv_ak^2^2)group) x)
        (ring_matrix_map (adele_map k) (c):(orbv_ak^2^2)))
      (ring_matrix_mul (adele_ring k) (ring_matrix_scalar (adele_ring k)
        (z)) (x)))))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (n,th) -> LABEL_TAC n th)
     (zip ["cyc"; "mdk"; "mdl"; "hx"; "xinv"; "rinf"; "ark"]
          (CONJUNCTS th))) THEN
  USE_THEN "cyc" (STRIP_ASSUME_TAC o REWRITE_RULE[cbd_cyclic_extension]) THEN
  USE_THEN "mdk" (fun th ->
    let cs = CONJUNCTS(REWRITE_RULE[cbd_measure_data;
                                    is_slab_fundamental_domain] th) in
    LABEL_TAC "ak0" (el 0 cs) THEN LABEL_TAC "akb" (el 1 cs) THEN
    LABEL_TAC "hnk" (el 4 cs)) THEN
  USE_THEN "mdl" (fun th ->
    let cs = CONJUNCTS(REWRITE_RULE[cbd_measure_data;
                                    is_slab_fundamental_domain] th) in
    LABEL_TAC "al0" (el 0 cs) THEN LABEL_TAC "alb" (el 1 cs) THEN
    LABEL_TAC "hnl" (el 4 cs)) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`]
    ORBV_UPPER_DOMAIN_P1) THEN
  ANTS_TAC THENL [USE_THEN "cyc" ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `om:orbv_al->bool`
   (CONJUNCTS_THEN2 (LABEL_TAC "omb") (CONJUNCTS_THEN2 (LABEL_TAC "ome")
     (CONJUNCTS_THEN2 (LABEL_TAC "omu") (CONJUNCTS_THEN2 (LABEL_TAC "omx")
       (LABEL_TAC "omc")))))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`;
    `nuzk:(orbv_ak)measure_space`; `nuzl:(orbv_al)measure_space`;
    `om:orbv_al->bool`] ORBV_NORM_PUSHFORWARD) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "cyc" ACCEPT_TAC; USE_THEN "hnk" ACCEPT_TAC;
      USE_THEN "hnl" ACCEPT_TAC; USE_THEN "omb" ACCEPT_TAC;
      USE_THEN "omx" ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `lam:real`
    (CONJUNCTS_THEN2 (LABEL_TAC "lam0") (LABEL_TAC "push"))) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`]
    ORB_ADELIC_MATCHING) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [USE_THEN "cyc" ACCEPT_TAC; USE_THEN "rinf" ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:real`
    (CONJUNCTS_THEN2 (LABEL_TAC "r0") (LABEL_TAC "mat"))) THEN
  SUBGOAL_THEN `&0 < &(extension_degree (k:A ring,l:B ring) h)`
   (LABEL_TAC "npos") THENL
   [REWRITE_TAC[REAL_OF_NUM_LT; LT_NZ] THEN MATCH_MP_TAC PRIME_IMP_NZ THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < log(betak / alphak) /\ &0 < log(betal / alphal)`
   (CONJUNCTS_THEN2 (LABEL_TAC "lk") (LABEL_TAC "ll")) THENL
   [CONJ_TAC THEN MATCH_MP_TAC LOG_POS_LT THENL
     [USE_THEN "ak0" (fun th ->
        REWRITE_TAC[MATCH_MP REAL_LT_RDIV_EQ th; REAL_MUL_LID]) THEN
      USE_THEN "akb" ACCEPT_TAC;
      USE_THEN "al0" (fun th ->
        REWRITE_TAC[MATCH_MP REAL_LT_RDIV_EQ th; REAL_MUL_LID]) THEN
      USE_THEN "alb" ACCEPT_TAC];
    ALL_TAC] THEN
  EXISTS_TAC
   `(log(betal / alphal) /
     (&(extension_degree (k:A ring,l:B ring) h) * log(betak / alphak)) * r) *
    lam` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN
    CONJ_TAC THENL [ALL_TAC; USE_THEN "lam0" ACCEPT_TAC] THEN
    MATCH_MP_TAC REAL_LT_MUL THEN
    CONJ_TAC THENL [ALL_TAC; USE_THEN "r0" ACCEPT_TAC] THEN
    MATCH_MP_TAC REAL_LT_DIV THEN
    CONJ_TAC THENL [USE_THEN "ll" ACCEPT_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LT_MUL THEN
    CONJ_TAC THENL [USE_THEN "npos" ACCEPT_TAC; USE_THEN "lk" ACCEPT_TAC];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC
   [`s1:(A->bool)->bool`; `ph:orbv_al^2^2->complex`;
    `f:orbv_ak^2^2->complex`; `chi0:orbv_ak->complex`; `c:A^2^2`; `d:B^2^2`;
    `dc:orbv_ak^2^2->bool`; `dl:orbv_al^2^2->bool`] THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (n,th) -> LABEL_TAC n th)
     (zip ["s1f"; "s1p"; "s1r"; "match"; "phc"; "phs"; "fc"; "fs"; "chi";
           "cell"; "dg"; "nrep"; "dcs"; "fdc"; "dls"; "fdl"]
          (CONJUNCTS th))) THEN
  SUBGOAL_THEN
   `hecke_character k (chi0:orbv_ak->complex) /\
    (!z. ring_unit (adele_ring l) z
         ==> chi0 (idelic_norm (k,l) h z) = (xil:orbv_al->complex) z)`
   (CONJUNCTS_THEN2 (LABEL_TAC "chih") (LABEL_TAC "chin")) THENL
   [USE_THEN "chi" MP_TAC THEN
    REWRITE_TAC[cbd_norm_characters; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  USE_THEN "chih" (LABEL_TAC "chic" o CONJUNCT2 o CONJUNCT2 o
    REWRITE_RULE[hecke_character]) THEN
  MP_TAC(ISPECL [`k:A ring`; `c:A^2^2`] ADELE_GL2_CENTRALIZER_HAAR_EXISTS) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; USE_THEN "cell" ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `nu1:(orbv_ak^2^2)measure_space`
    (LABEL_TAC "hn1")) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `c:A^2^2`; `d:B^2^2`]
    ORBV_UPPER_NORM_REP_ADELIC) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "cyc" ACCEPT_TAC; USE_THEN "cell" ACCEPT_TAC;
      USE_THEN "dg" ACCEPT_TAC; USE_THEN "nrep" ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:B^2^2`
   (CONJUNCTS_THEN2 (LABEL_TAC "yg")
     (CONJUNCTS_THEN2 (LABEL_TAC "rel" o ORBV_HIDE_EQ)
       (LABEL_TAC "rela" o ORBV_HIDE_EQ)))) THEN
  MP_TAC(ISPECL [`k:A ring`; `c:A^2^2`] ORBV_ELLIPTIC_ADELIC_FACTS) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; USE_THEN "cell" ACCEPT_TAC];
    DISCH_THEN(LABEL_TAC "cag" o CONJUNCT1 o CONJUNCT2)] THEN
  SUBGOAL_THEN
   `group_homomorphism (general_linear_group
     l,(general_linear_group(adele_ring l)))
      (ring_matrix_map (adele_map (l:B ring)):B^2^2->orbv_al^2^2)`
  MP_TAC THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP THEN
    MATCH_MP_TAC RING_MONOMORPHISM_IMP_HOMOMORPHISM THEN
    MATCH_MP_TAC RING_MONOMORPHISM_ADELE_MAP THEN FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(LABEL_TAC "ratc" o CONJUNCT1)] THEN
  SUBGOAL_THEN `(ring_matrix_map (adele_map l) d:orbv_al^2^2) IN group_carrier
    (general_linear_group(adele_ring l))` (LABEL_TAC "dag") THENL
   [USE_THEN "ratc" MATCH_MP_TAC THEN USE_THEN "dg" ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!u. ring_unit (adele_ring k) u
        ==> group_centralizer (general_linear_group(adele_ring k))
          {ring_matrix_mul (adele_ring k) (ring_matrix_scalar (adele_ring k) u)
                                     (ring_matrix_map (adele_map k)
                                       c:orbv_ak^2^2)} = (group_centralizer
                                       (general_linear_group(adele_ring k))
                                       {ring_matrix_map (adele_map k)
                                       c:orbv_ak^2^2})`
   (LABEL_TAC "ceq") THENL
   [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC ORBV_CENTRALIZER_SCALAR THEN
    CONJ_TAC THENL [USE_THEN "cag" ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`;
    `(ring_matrix_map (adele_map l) d:orbv_al^2^2)`]
    ORBV_UPPER_TORUS_FACTS) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "dag" ACCEPT_TAC];
    DISCH_THEN(LABEL_TAC "teq" o CONJUNCT2 o CONJUNCT2)] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    IDELIC_NORM_UNIT_CLAUSES) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "nu" o CONJUNCT1) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`]
    ORBV_UPPER_SCALAR_FACTS) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "scu" o CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
  MP_TAC(REWRITE_RULE[GSYM sigma_centralizer; ETA_AX] (ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `c:A^2^2`; `d:B^2^2`;
    `y:B^2^2`; `ring_1 (adele_ring (l:B ring))`;
    `nu1:(orbv_ak^2^2)measure_space`] ORB_ADELIC_COUPLED_EXISTS)) THEN
  USE_THEN "teq" (fun th -> REWRITE_TAC
   [MATCH_MP th (ISPEC `adele_ring (l:B ring)` RING_UNIT_1)]) THEN
  USE_THEN "ceq" (fun th -> USE_THEN "nu" (fun nu -> REWRITE_TAC
   [MATCH_MP th
     (MATCH_MP nu (ISPEC `adele_ring (l:B ring)` RING_UNIT_1))])) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "cyc" ACCEPT_TAC; USE_THEN "cell" ACCEPT_TAC;
      USE_THEN "dg" ACCEPT_TAC; USE_THEN "yg" ACCEPT_TAC;
      USE_THEN "rel" (ACCEPT_TAC o REWRITE_RULE[]);
      REWRITE_TAC[RING_UNIT_1];
      USE_THEN "hn1" ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `nu2:(orbv_al^2^2)measure_space`
    (CONJUNCTS_THEN2 (LABEL_TAC "hn2") (LABEL_TAC "cp"))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alphak:real`; `betak:real`; `nuzk:(orbv_ak)measure_space`;
    `IMAGE (idelic_norm (k:A ring,l:B ring) h)
           {y | ring_unit (adele_ring l) y}`;
    `chi0:orbv_ak->complex`; `f:orbv_ak^2^2->complex`; `c:A^2^2`;
    `dc:orbv_ak^2^2->bool`; `nu1:(orbv_ak^2^2)measure_space`]
    ORBV_LOWER) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "hnk" ACCEPT_TAC;
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
        IDELIC_NORM_IMAGE_OPEN) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      REWRITE_TAC[UNIT_GROUP] THEN DISCH_THEN ACCEPT_TAC;
      USE_THEN "chic" ACCEPT_TAC;
      USE_THEN "fc" ACCEPT_TAC;
      USE_THEN "fs" ACCEPT_TAC;
      USE_THEN "cell" ACCEPT_TAC;
      USE_THEN "dcs" ACCEPT_TAC;
      USE_THEN "fdc" ACCEPT_TAC;
      USE_THEN "hn1" ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `dt1:orbv_ak^2^2->bool`
   (X_CHOOSE_THEN `wt1:orbv_ak^2^2->real`
     (CONJUNCTS_THEN2 (LABEL_TAC "fd1") (CONJUNCTS_THEN2 (LABEL_TAC "sec1")
       (CONJUNCTS_THEN2 (LABEL_TAC "w1c") (CONJUNCTS_THEN2 (LABEL_TAC "w1s")
         (LABEL_TAC "low" o ORBV_HIDE_EQ))))))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `c:A^2^2`; `d:B^2^2`;
    `y:B^2^2`; `nu1:(orbv_ak^2^2)measure_space`;
    `nu2:(orbv_al^2^2)measure_space`; `dt1:orbv_ak^2^2->bool`;
    `alphak:real`; `betak:real`; `alphal:real`; `betal:real`]
    ORBV_UPPER_BAND_COMPARE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "cyc" ACCEPT_TAC; USE_THEN "cell" ACCEPT_TAC;
      USE_THEN "dg" ACCEPT_TAC; USE_THEN "yg" ACCEPT_TAC;
      USE_THEN "rel" (ACCEPT_TAC o REWRITE_RULE[]);
      USE_THEN "rela" (ACCEPT_TAC o REWRITE_RULE[]);
      USE_THEN "hn1" ACCEPT_TAC; USE_THEN "hn2" ACCEPT_TAC;
      USE_THEN "cp" ACCEPT_TAC; USE_THEN "fd1" ACCEPT_TAC;
      USE_THEN "ak0" ACCEPT_TAC; USE_THEN "akb" ACCEPT_TAC;
      USE_THEN "al0" ACCEPT_TAC; USE_THEN "alb" ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `dt2:orbv_al^2^2->bool`
   (CONJUNCTS_THEN2 (LABEL_TAC "fd2") (CONJUNCTS_THEN2 (LABEL_TAC "bfin")
     (LABEL_TAC "bval" o ORBV_HIDE_EQ)))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`;
    `nuzl:(orbv_al)measure_space`; `xil:orbv_al->complex`; `alphal:real`;
    `betal:real`; `om:orbv_al->bool`; `c:A^2^2`; `d:B^2^2`;
    `ph:orbv_al^2^2->complex`; `dl:orbv_al^2^2->bool`;
    `nu2:(orbv_al^2^2)measure_space`; `dt2:orbv_al^2^2->bool`]
    ORBV_UPPER_FOLDED) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "cyc" ACCEPT_TAC; USE_THEN "rinf" ACCEPT_TAC;
      USE_THEN "ark" ACCEPT_TAC; USE_THEN "hnl" ACCEPT_TAC;
      USE_THEN "hx" ACCEPT_TAC; USE_THEN "omb" ACCEPT_TAC;
      USE_THEN "ome" ACCEPT_TAC; USE_THEN "omu" ACCEPT_TAC;
      X_GEN_TAC `cs:orbv_al^2^2->bool` THEN DISCH_TAC THEN
      USE_THEN "omc" MATCH_MP_TAC THEN
      CONJ_TAC THENL [USE_THEN "dg" ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC];
      USE_THEN "cell" ACCEPT_TAC; USE_THEN "dg" ACCEPT_TAC;
      USE_THEN "nrep" ACCEPT_TAC; USE_THEN "phc" ACCEPT_TAC;
      USE_THEN "phs" ACCEPT_TAC; USE_THEN "dls" ACCEPT_TAC;
      USE_THEN "fdl" MP_TAC THEN
      REWRITE_TAC[GSYM sigma_centralizer; ETA_AX];
      USE_THEN "hn2" ACCEPT_TAC; USE_THEN "fd2" ACCEPT_TAC;
      USE_THEN "bfin" ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `wt2:orbv_al^2^2->real`
   (CONJUNCTS_THEN2 (LABEL_TAC "w2pos") (CONJUNCTS_THEN2 (LABEL_TAC "w2c")
     (CONJUNCTS_THEN2 (LABEL_TAC "w2s") (CONJUNCTS_THEN2 (LABEL_TAC "w2one")
       (LABEL_TAC "up" o ORBV_HIDE_EQ)))))) THEN
  SUBGOAL_THEN `!z:orbv_al. z IN om ==> ring_unit (adele_ring l) z`
   (LABEL_TAC "omun") THENL
   [MP_TAC(ISPECL [`idele_topology (l:B ring)`; `om:orbv_al->bool`]
      BOREL_IN_SUBSET_TOPSPACE) THEN
    ANTS_TAC THENL [USE_THEN "omb" ACCEPT_TAC; ALL_TAC] THEN
    MP_TAC(ISPEC `l:B ring` TOPSPACE_IDELE_TOPOLOGY) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPEC `l:B ring` ORBV_ADELE_GL2_FACTS) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "hausl" o el 2 o CONJUNCTS) THEN
  USE_THEN "w2s" (X_CHOOSE_THEN `kw2:orbv_al^2^2->bool`
    (CONJUNCTS_THEN2 (LABEL_TAC "k2c") (LABEL_TAC "k2z"))) THEN
  SUBGOAL_THEN
   `!z:orbv_al.
      z IN om
      ==> measure_integral (@m. haar_measure (general_linear_group(adele_ring
        l)) (general_linear_topology (adele_ring l) (adele_topology l)) m)
           (\x. wt2 x % (ph:orbv_al^2^2->complex) (group_mul
             (general_linear_group(adele_ring l)) (group_inv
             (general_linear_group(adele_ring l)) x) (group_mul
             (general_linear_group(adele_ring l)) (ring_matrix_mul (adele_ring
             l) (ring_matrix_scalar (adele_ring l) (adele_transport (l,l) sg
             z)) (ring_matrix_map (adele_map l) d:orbv_al^2^2))
             ((ring_matrix_map (adele_transport (l,l) sg)) x)))) =
          Cx r *
          measure_integral (@m. haar_measure (general_linear_group(adele_ring
            k)) (general_linear_topology (adele_ring k) (adele_topology k)) m)
           (\x. wt1 x % (f:orbv_ak^2^2->complex) (group_mul
             (general_linear_group(adele_ring k)) (group_inv
             (general_linear_group(adele_ring k)) x) (group_mul
             (general_linear_group(adele_ring k)) (ring_matrix_mul (adele_ring
             k) (ring_matrix_scalar (adele_ring k) ((idelic_norm (k,l) h) z))
             (ring_matrix_map (adele_map k) c:orbv_ak^2^2)) x)))`
   (LABEL_TAC "mz") THENL
   [X_GEN_TAC `z:orbv_al` THEN DISCH_THEN(LABEL_TAC "zo") THEN
    SUBGOAL_THEN `ring_unit (adele_ring l) (z:orbv_al)` (LABEL_TAC "zu") THENL
     [USE_THEN "omun" MATCH_MP_TAC THEN USE_THEN "zo" ACCEPT_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_unit (adele_ring l) (adele_transport (l:B ring,l) sg z)`
     (LABEL_TAC "wu") THENL
     [USE_THEN "scu" MATCH_MP_TAC THEN USE_THEN "zu" ACCEPT_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `idelic_norm (k:A ring,l:B ring) h (adele_transport (l,l) sg z) =
      idelic_norm (k,l) h z`
     (LABEL_TAC "nw") THENL
     [MATCH_MP_TAC IDELIC_NORM_GALOIS_CONJUGATE THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_unit (adele_ring k) (idelic_norm (k:A ring,l:B ring) h
      z)`
     (LABEL_TAC "nzu") THENL
     [USE_THEN "nu" MATCH_MP_TAC THEN USE_THEN "zu" ACCEPT_TAC; ALL_TAC] THEN
    USE_THEN "mat" (MP_TAC o SPECL
     [`s1:(A->bool)->bool`; `ph:orbv_al^2^2->complex`;
      `f:orbv_ak^2^2->complex`; `c:A^2^2`; `d:B^2^2`; `y:B^2^2`;
      `adele_transport (l:B ring,l) sg (z:orbv_al)`;
      `nu1:(orbv_ak^2^2)measure_space`; `nu2:(orbv_al^2^2)measure_space`;
      `measure_integral (@m. haar_measure (general_linear_group(adele_ring k))
        (general_linear_topology (adele_ring k) (adele_topology k)) m)
        (\x. wt1 x % (f:orbv_ak^2^2->complex) (group_mul
          (general_linear_group(adele_ring k)) (group_inv
          (general_linear_group(adele_ring k)) x) (group_mul
          (general_linear_group(adele_ring k)) (ring_matrix_mul (adele_ring k)
          (ring_matrix_scalar (adele_ring k) ((idelic_norm (k,l) h)
          (z:orbv_al))) (ring_matrix_map (adele_map k) c:orbv_ak^2^2)) x)))`;
      `measure_integral (@m. haar_measure (general_linear_group(adele_ring l))
        (general_linear_topology (adele_ring l) (adele_topology l)) m)
        (\x. wt2 x % (ph:orbv_al^2^2->complex) (group_mul
          (general_linear_group(adele_ring l)) (group_inv
          (general_linear_group(adele_ring l)) x) (group_mul
          (general_linear_group(adele_ring l)) (ring_matrix_mul (adele_ring l)
          (ring_matrix_scalar (adele_ring l) (adele_transport (l,l) sg z))
          (ring_matrix_map (adele_map l) d:orbv_al^2^2)) ((ring_matrix_map
          (adele_transport (l,l) sg)) x))))`]) THEN
    REWRITE_TAC[GSYM sigma_centralizer; ETA_AX] THEN
    USE_THEN "nw" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "wu" (fun th -> USE_THEN "teq" (fun teq ->
      REWRITE_TAC[MATCH_MP teq th])) THEN
    USE_THEN "nzu" (fun th -> USE_THEN "ceq" (fun ceq ->
      REWRITE_TAC[MATCH_MP ceq th])) THEN
    DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
     [USE_THEN "s1f" ACCEPT_TAC;
      USE_THEN "s1p" ACCEPT_TAC;
      USE_THEN "s1r" ACCEPT_TAC;
      USE_THEN "match" ACCEPT_TAC;
      USE_THEN "cell" ACCEPT_TAC;
      USE_THEN "dg" ACCEPT_TAC;
      USE_THEN "yg" ACCEPT_TAC;
      USE_THEN "rel" (ACCEPT_TAC o REWRITE_RULE[]);
      USE_THEN "wu" ACCEPT_TAC;
      USE_THEN "hn1" ACCEPT_TAC;
      USE_THEN "hn2" ACCEPT_TAC;
      USE_THEN "cp" ACCEPT_TAC;
      REWRITE_TAC[is_twisted_orbital_integral_on] THEN
      EXISTS_TAC `wt2:orbv_al^2^2->real` THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC ORBV_TWISTED_SECTION_FN_OF_WEIGHT THEN
      EXISTS_TAC `kw2:orbv_al^2^2->bool` THEN REPEAT CONJ_TAC THENL
       [USE_THEN "hausl" ACCEPT_TAC;
        USE_THEN "w2pos" ACCEPT_TAC;
        USE_THEN "w2c" ACCEPT_TAC;
        USE_THEN "k2c" ACCEPT_TAC;
        USE_THEN "k2z" ACCEPT_TAC;
        X_GEN_TAC `x:orbv_al^2^2` THEN STRIP_TAC THEN
        USE_THEN "w2one" MATCH_MP_TAC THEN EXISTS_TAC `z:orbv_al` THEN
        REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
      REWRITE_TAC[is_orbital_integral_on] THEN
      EXISTS_TAC `wt1:orbv_ak^2^2->real` THEN REWRITE_TAC[] THEN
      USE_THEN "sec1" MATCH_MP_TAC THEN USE_THEN "nzu" ACCEPT_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`unit_group(adele_ring (l:B ring))`; `idele_topology (l:B ring)`;
    `nuzl:(orbv_al)measure_space`] HAAR_MEASURE_BASIC_FACTS) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [USE_THEN "hnl" ACCEPT_TAC;
      MATCH_MP_TAC SECOND_COUNTABLE_IDELE_TOPOLOGY THEN
      FIRST_ASSUM ACCEPT_TAC];
    DISCH_THEN(LABEL_TAC "lb" o el 3 o CONJUNCTS)] THEN
  MP_TAC(ISPECL
   [`unit_group(adele_ring (k:A ring))`; `idele_topology (k:A ring)`;
    `nuzk:(orbv_ak)measure_space`] HAAR_MEASURE_BASIC_FACTS) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [USE_THEN "hnk" ACCEPT_TAC;
      MATCH_MP_TAC SECOND_COUNTABLE_IDELE_TOPOLOGY THEN
      FIRST_ASSUM ACCEPT_TAC];
    DISCH_THEN(LABEL_TAC "kb" o el 3 o CONJUNCTS)] THEN
  SUBGOAL_THEN `(om:orbv_al->bool) IN measure_sets nuzl`
   (LABEL_TAC "omm") THENL
   [USE_THEN "lb" MATCH_MP_TAC THEN USE_THEN "omb" ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_measurable
     (restrict_measure nuzk (IMAGE (idelic_norm (k,l) h) {y:orbv_al |
       ring_unit (adele_ring l) y}))
     (\z. (chi0:orbv_ak->complex) z *
          measure_integral (@m. haar_measure (general_linear_group(adele_ring
            k)) (general_linear_topology (adele_ring k) (adele_topology k)) m)
           (\x. wt1 x % (f:orbv_ak^2^2->complex) (group_mul
             (general_linear_group(adele_ring k)) (group_inv
             (general_linear_group(adele_ring k)) x) (group_mul
             (general_linear_group(adele_ring k)) (ring_matrix_mul (adele_ring
             k) (ring_matrix_scalar (adele_ring k) z) (ring_matrix_map
             (adele_map k) c:orbv_ak^2^2)) x))))`
   (LABEL_TAC "f1m") THENL
   [MATCH_MP_TAC MEASURE_MEASURABLE_RESTRICT_MEASURE THEN CONJ_TAC THENL
     [USE_THEN "kb" MATCH_MP_TAC THEN MATCH_MP_TAC OPEN_IMP_BOREL_IN THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
        IDELIC_NORM_IMAGE_OPEN) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      REWRITE_TAC[UNIT_GROUP] THEN DISCH_THEN ACCEPT_TAC;
      MATCH_MP_TAC ORBV_LOWER_ORBITAL_MEASURABLE THEN
      REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC; USE_THEN "hnk" ACCEPT_TAC;
        USE_THEN "chic" ACCEPT_TAC; USE_THEN "fc" ACCEPT_TAC;
        USE_THEN "fs" ACCEPT_TAC; USE_THEN "cell" ACCEPT_TAC;
        USE_THEN "w1c" ACCEPT_TAC; USE_THEN "w1s" ACCEPT_TAC]];
    ALL_TAC] THEN
  USE_THEN "push" (MP_TAC o SPEC
   `\z. (chi0:orbv_ak->complex) z *
        measure_integral (@m. haar_measure (general_linear_group(adele_ring
          k)) (general_linear_topology (adele_ring k) (adele_topology k)) m)
         (\x. wt1 x % (f:orbv_ak^2^2->complex) (group_mul
           (general_linear_group(adele_ring k)) (group_inv
           (general_linear_group(adele_ring k)) x) (group_mul
           (general_linear_group(adele_ring k)) (ring_matrix_mul (adele_ring
           k) (ring_matrix_scalar (adele_ring k) z) (ring_matrix_map
           (adele_map k) c:orbv_ak^2^2)) x)))`) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [USE_THEN "f1m" ACCEPT_TAC; DISCH_THEN(LABEL_TAC "pf")] THEN
  USE_THEN "up" (SUBST1_TAC o REWRITE_RULE[]) THEN
  USE_THEN "bval" (SUBST1_TAC o REWRITE_RULE[]) THEN
  USE_THEN "low" (SUBST1_TAC o REWRITE_RULE[]) THEN
  SUBGOAL_THEN
   `measure_integral (restrict_measure nuzl om)
     (\z. (xil:orbv_al->complex) z *
          measure_integral (@m. haar_measure (general_linear_group(adele_ring
            l)) (general_linear_topology (adele_ring l) (adele_topology l)) m)
           (\x. (ph:orbv_al^2^2->complex) (group_mul
             (general_linear_group(adele_ring l)) (group_inv
             (general_linear_group(adele_ring l)) x) (group_mul
             (general_linear_group(adele_ring l)) (ring_matrix_mul (adele_ring
             l) (ring_matrix_scalar (adele_ring l) (adele_transport (l,l) sg
             z)) (ring_matrix_map (adele_map l) d:orbv_al^2^2))
             ((ring_matrix_map (adele_transport (l,l) sg)) x))) * Cx(wt2 x))) =
    measure_integral (restrict_measure nuzl om)
     (\z. Cx r *
          (chi0 ((idelic_norm (k,l) h) z) *
           measure_integral (@m. haar_measure (general_linear_group(adele_ring
             k)) (general_linear_topology (adele_ring k) (adele_topology k)) m)
            (\x. wt1 x % (f:orbv_ak^2^2->complex) (group_mul
              (general_linear_group(adele_ring k)) (group_inv
              (general_linear_group(adele_ring k)) x) (group_mul
              (general_linear_group(adele_ring k)) (ring_matrix_mul
              (adele_ring k) (ring_matrix_scalar (adele_ring k) ((idelic_norm
              (k,l) h) z)) (ring_matrix_map (adele_map k) c:orbv_ak^2^2))
              x)))))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC(MESON[MEASURE_INTEGRAL_EQ_ON]
     `!m (f:A->real^N) f'.
        (!x. x IN measure_carrier m ==> f x = f' x)
        ==> measure_integral m f = measure_integral m f'`) THEN
    USE_THEN "omm" (fun th ->
      REWRITE_TAC[CONJUNCT1(MATCH_MP RESTRICT_MEASURE th)]) THEN
    X_GEN_TAC `z:orbv_al` THEN DISCH_THEN(LABEL_TAC "zo") THEN
    REWRITE_TAC[] THEN
    REWRITE_TAC[prove
     (`!(v:complex) (a:real). v * Cx a = a % v`,
      REWRITE_TAC[COMPLEX_CMUL] THEN MATCH_ACCEPT_TAC COMPLEX_MUL_SYM)] THEN
    USE_THEN "zo" (fun th -> USE_THEN "mz" (fun mz ->
      SUBST1_TAC(MATCH_MP mz th))) THEN
    USE_THEN "zo" (fun th -> USE_THEN "omun" (fun ou ->
      USE_THEN "chin" (fun cn ->
        SUBST1_TAC(MATCH_MP cn (MATCH_MP ou th))))) THEN
    REWRITE_TAC[COMPLEX_MUL_AC];
    ALL_TAC] THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
   [MEASURE_INTEGRAL_COMPLEX_LMUL_GEN] THEN
  USE_THEN "pf" SUBST1_TAC THEN
  ABBREV_TAC
   `ig = measure_integral
          (restrict_measure nuzk (IMAGE (idelic_norm (k,l) h) {y:orbv_al |
            ring_unit (adele_ring l) y}))
          (\z. (chi0:orbv_ak->complex) z *
               measure_integral (@m. haar_measure
                 (general_linear_group(adele_ring k)) (general_linear_topology
                 (adele_ring k) (adele_topology k)) m)
                (\x. wt1 x % (f:orbv_ak^2^2->complex) (group_mul
                  (general_linear_group(adele_ring k)) (group_inv
                  (general_linear_group(adele_ring k)) x) (group_mul
                  (general_linear_group(adele_ring k)) (ring_matrix_mul
                  (adele_ring k) (ring_matrix_scalar (adele_ring k) z)
                  (ring_matrix_map (adele_map k) c:orbv_ak^2^2)) x))))` THEN
  ABBREV_TAC
   `bk = measure_value nu1
          ((dt1:orbv_ak^2^2->bool) INTER
           {t | t IN (group_centralizer (general_linear_group(adele_ring k))
             {ring_matrix_map (adele_map k) c:orbv_ak^2^2}) /\ alphak <=
             (idele_norm k (ring_matrix_det (adele_ring k) t)) /\ (idele_norm
             k (ring_matrix_det (adele_ring k) t)) <= betak})` THEN
  REWRITE_TAC[CX_MUL; COMPLEX_MUL_AC]);;


(* ------------------------------------------------------------------------- *)
(* End of the file: the type abbreviations of this file are removed, the     *)
(* interface and type_invention_error are restored.                          *)
(* ------------------------------------------------------------------------- *)

remove_type_abbrev "orbv_ak";;
remove_type_abbrev "orbv_al";;
the_interface := cbd_orb_volume_saved_interface;;
type_invention_error := cbd_orb_volume_saved_tie;;
