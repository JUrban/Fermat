(* ========================================================================= *)
(* Langlands-Tunnell at 3, the dihedral form by a theta series: the average  *)
(* over the idele classes of norm 1 of a quadratic extension m / k, which    *)
(* stands for a Haar integral over the ideles of norm 1 modulo the elements  *)
(* of norm 1.                                                                *)
(*                                                                           *)
(* Setting: k and m number fields on one type, m of degree 2 over k (the     *)
(* inclusion is I), s the conjugation of m over k, J(k) and J(m) the         *)
(* ideles, |y| = idele_norm m y, Nm = idelic_norm (k,m) I, j =               *)
(* adele_transport (k,m) I, q(y) = idele_conj_ratio m s y = y / s(y), H1 =   *)
(* the ideles u of m with Nm u = 1, m1 = the c in m^x of norm 1 over k, mu   *)
(* a Haar measure of J(m), d a fundamental domain of the principal ideles,   *)
(* B = the y in d with 1 <= |y| <= 2. From FLT/thetadatum.ml:                *)
(*     theta_class_average m s mu d J = the integral over B of J(q(y)),      *)
(*     theta_class_function (k,m) J: J is continuous on H1 (subspace of      *)
(*     the idele topology) and J(c u) = J(u) for c in m1.                    *)
(*                                                                           *)
(* The statements, for a class function J:                                   *)
(* THETA_CLASS_AVERAGE_INTEGRABLE                                            *)
(*     y |-> J(q(y)) is integrable on B.                                     *)
(* THETA_CLASS_AVERAGE_TRANSLATE                                             *)
(*     The average of u |-> J(u u0) is the average of J, for u0 in H1.       *)
(* THETA_CLASS_AVERAGE_CHARACTER                                             *)
(*     The average of a Hecke character of m of finite order that is not     *)
(*     fixed by s is 0.                                                      *)
(* THETA_CLASS_AVERAGE_BOUND                                                 *)
(*     If |J| <= b on H1, the norm of the average is at most mu(B) * b.      *)
(* THETA_CLASS_AVERAGE_POS                                                   *)
(*     If J is real and not negative on H1 and J(1) > 0, the average is      *)
(*     real and positive.                                                    *)
(*                                                                           *)
(* Further theorems (prefix THAV_):                                          *)
(* Lemma A                                                                   *)
(*     THAV_QUADRATIC_IDELE_BAND_INTEGRAL_TRANSLATE: a measurable function   *)
(*     on J(m) that is invariant under the principal ideles and under        *)
(*     j(J(k)) has the same integral over a norm band of d after the         *)
(*     translation by any idele (no bound is needed: with "integrable        *)
(*     before iff after"). It comes from THAV_IDELE_BAND_INTEGRAL_TRANSLATE  *)
(*     (a number field; the function is invariant under one idele that has   *)
(*     the norm of the translating idele), THAV_IDELE_BAND_INTEGRAL_         *)
(*     TRANSLATE_NORM_ONE and the abstract forms THAV_FUNDAMENTAL_DOMAIN_    *)
(*     INTEGRAL_TRANSLATE, _INTER_INTEGRAL_TRANSLATE, _INTER_INTEGRAL_       *)
(*     TRANSLATE_GEN (abelian group, left invariant measure, fundamental     *)
(*     domain of a countable subgroup).                                      *)
(* Class functions                                                           *)
(*     THAV_CLASS_FUNCTION_CONST, _ADD, _SUB, _CMUL, _MUL, _VSUM,            *)
(*     _TRANSLATE, _HECKE_CHARACTER (a Hecke character of m is a class       *)
(*     function), _BOUNDED, _CONJ_RATIO (J o q is continuous on J(m) and     *)
(*     invariant under the principal ideles and under the j(z) that are      *)
(*     ideles of m).                                                         *)
(* The average                                                               *)
(*     THAV_CLASS_AVERAGE_EQ (it depends only on J on H1), _ADD, _SUB,       *)
(*     _CMUL, _VSUM, _CONST, _TRANSLATE_LEFT (u0 on the left), _CONJ_RATIO_  *)
(*     TRANSLATE (A1 for u0 = q(y0)), _EIGEN (if J(u u0) = a J(u) on H1      *)
(*     with a <> 1, the average is 0), _REAL, _NONNEG, _DOMINATED_           *)
(*     CONVERGENCE (bounded pointwise convergence on H1 passes to the        *)
(*     averages), _BAND (B has finite positive measure).                     *)
(*                                                                           *)
(* Route of the proofs. B has finite positive measure: IDELE_FUNDAMENTAL_    *)
(* DOMAIN_NORM_BAND_POS_FINITE (FLT/idelefundomain.ml). A class              *)
(* function is bounded: H1 = m1 W with W compact (IDELIC_NORM_ONE_COMPACT_   *)
(* COVER). J o q is continuous (IDELE_CONJ_RATIO_CONTINUOUS,                 *)
(* _NORM_ONE), hence measurable for the Radon measure mu, and bounded:       *)
(* INTEGRABLE and BOUND. Lemma A: for an idele w of norm 1 the function      *)
(* 1[band] * f is invariant under the principal ideles, y -> w y preserves   *)
(* mu, w d is a fundamental domain (FUNDAMENTAL_DOMAIN_LEFT_COSET, FLT/      *)
(* FLT/fundomain.ml), and the integral of an invariant measurable function   *)
(* is the same over two fundamental domains: FUNDAMENTAL_DOMAIN_REAL_        *)
(* INTEGRAL_EQ (FLT/haarquotient.ml) for nonnegative real functions;         *)
(* the passage to vector valued functions is that of the local lemmas        *)
(* fdreal, fdvec, transint of IDELE_CLASS_CHARACTER_INTEGRAL_FUNDAMENTAL_    *)
(* DOMAIN_EQ_0 there. A translation by any y0 is reduced to norm 1 by the    *)
(* image j(z) of an idele z = Nm(v0) of k with |j(z)| = |y0|: j(Nm v0) =     *)
(* v0 s(v0) (IDELIC_NORM_QUADRATIC) is an idele of m because s acts          *)
(* on the ideles (ADELE_GALOIS_ACTION, FLT/adele_galois.ml). That j          *)
(* maps every idele of k to an idele of m (ADELE_BASECHANGE, FLT/            *)
(* first_inequality.ml) is not used: this file does not load that one.       *)
(* TRANSLATE: u0 = q(y0) c with c in m1 (IDELIC_NORM_ONE_CONJ_RATIO), so     *)
(* J(q(y) u0) = J(q(y y0)), and Lemma A for J o q. CHARACTER: chi(u q(y)) =  *)
(* chi(q(y)) chi(u) and chi(q(y)) <> 1 for the y of the                      *)
(* hypothesis. POS: the set V of the y with 1 < |y| < 2 and Re J(q(y)) >     *)
(* Re J(1) / 2 is open, not empty (it has a point j(z), where q is 1) and    *)
(* stable under the principal ideles; an invariant set that meets d in a     *)
(* null set is null, and V is not (HAAR_MEASURE_OPEN_POS, FLT/               *)
(* haarmeasure.ml); so the integral is at least mu(d INTER V) Re J(1) / 2.   *)
(*                                                                           *)
(* The first section has the general lemmas (measure spaces, fundamental     *)
(* domains, ideles of a number field); they do not mention the theta         *)
(* notions and do not use FLT/quadideles.ml. Loading: the five needs        *)
(* lines below in this order (FLT/measureconv.ml is there                    *)
(* for MEASURE_DOMINATED_CONVERGENCE only); the file sets its numeral        *)
(* priorities and restores the interface at its end; thav_adele is a type    *)
(* abbreviation (the adeles of a field on the type A) for this file only.    *)
(* ========================================================================= *)
(* Pruned for this repository: 43 of the 58 theorems of this file are kept.  *)

(* ------------------------------------------------------------------------- *)
(* The needs lines run with type_invention_error off: many files switch it   *)
(* on for their own text and leave it on, and some library files below do    *)
(* not load with it. The value on entry is put back.                         *)
(* ------------------------------------------------------------------------- *)

let thetaaverage_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/idelefundomain.ml";;
type_invention_error := false;;
needs "FLT/haarquotient.ml";;
type_invention_error := false;;
needs "FLT/thetadatum.ml";;
type_invention_error := false;;
needs "FLT/measureconv.ml";;
type_invention_error := false;;
needs "FLT/quadideles.ml";;
type_invention_error := thetaaverage_saved_tie;;

let thetaaverage_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* The type of an adele of a field on the type A (an abbreviation for this   *)
(* file only: it is removed at the end).                                     *)
(* ------------------------------------------------------------------------- *)

new_type_abbrev("thav_adele",
 `:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->bool)`);;

(* ========================================================================= *)
(* General lemmas.                                                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Integrals over a restricted measure: as integrals of the zero extension,  *)
(* over an intersection, and of functions that agree on the set.             *)
(* ------------------------------------------------------------------------- *)

let THAV_MEASURE_INTEGRAL_RESTRICT = prove
 (`!(m:A measure_space) (e:A->bool) (g:A->real^N).
        e IN measure_sets m
        ==> (measure_integrable (restrict_measure m e) g <=>
             measure_integrable m (\x. if x IN e then g x else vec 0)) /\
            measure_integral (restrict_measure m e) g =
            measure_integral m (\x. if x IN e then g x else vec 0)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[measure_integrable; measure_integral] THEN
  ASM_SIMP_TAC[COND_COMPONENT; VEC_COMPONENT;
               MEASURE_REAL_INTEGRAL_RESTRICT]);;

let THAV_MEASURE_INTEGRAL_RESTRICT_INTER = prove
 (`!(m:A measure_space) (d:A->bool) (e:A->bool) (g:A->real^N).
        d IN measure_sets m /\ e IN measure_sets m
        ==> (measure_integrable (restrict_measure m (d INTER e)) g <=>
             measure_integrable (restrict_measure m d)
               (\x. if x IN e then g x else vec 0)) /\
            measure_integral (restrict_measure m (d INTER e)) g =
            measure_integral (restrict_measure m d)
              (\x. if x IN e then g x else vec 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[THAV_MEASURE_INTEGRAL_RESTRICT; MEASURE_SETS_INTER] THEN
  SUBGOAL_THEN
   `(\x. if x IN d INTER e then (g:A->real^N) x else vec 0) =
    (\x. if x IN d then (if x IN e then g x else vec 0) else vec 0)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; IN_INTER] THEN X_GEN_TAC `x:A` THEN
    ASM_CASES_TAC `(x:A) IN d` THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[]]);;

let THAV_MEASURE_INTEGRABLE_RESTRICT_EQ = prove
 (`!(m:A measure_space) (e:A->bool) (f:A->real^N) g.
        e IN measure_sets m /\ (!x. x IN e ==> f x = g x)
        ==> (measure_integrable (restrict_measure m e) f <=>
             measure_integrable (restrict_measure m e) g)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`restrict_measure m (e:A->bool)`; `f:A->real^N`;
                 `g:A->real^N`] MEASURE_INTEGRAL_EQ_ON) THEN
  ASM_SIMP_TAC[RESTRICT_MEASURE]);;

let THAV_MEASURE_INTEGRAL_RESTRICT_EQ = prove
 (`!(m:A measure_space) (e:A->bool) (f:A->real^N) g.
        e IN measure_sets m /\ (!x. x IN e ==> f x = g x)
        ==> measure_integral (restrict_measure m e) f =
            measure_integral (restrict_measure m e) g`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`restrict_measure m (e:A->bool)`; `f:A->real^N`;
                 `g:A->real^N`] MEASURE_INTEGRAL_EQ_ON) THEN
  ASM_SIMP_TAC[RESTRICT_MEASURE]);;

(* ------------------------------------------------------------------------- *)
(* Measurability of a zero extension, and of a continuous function for a     *)
(* Radon measure.                                                            *)
(* ------------------------------------------------------------------------- *)

let THAV_MEASURE_MEASURABLE_CASES_ZERO = prove
 (`!(m:A measure_space) (e:A->bool) (f:A->real^N).
        e IN measure_sets m /\ measure_measurable m f
        ==> measure_measurable m (\x. if x IN e then f x else vec 0)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[MEASURE_MEASURABLE_COMPONENTWISE; COND_COMPONENT;
              VEC_COMPONENT] THEN
  MAP_EVERY X_GEN_TAC [`i:num`; `t:real`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`m:A measure_space`; `e:A->bool`;
                 `\x. (f:A->real^N) x$i`]
    MEASURE_MEASURABLE_REAL_CASES_ZERO) THEN
  ASM_REWRITE_TAC[MEASURE_MEASURABLE_REAL] THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I
    [MEASURE_MEASURABLE_COMPONENTWISE]) THEN
  ASM_SIMP_TAC[]);;

let THAV_RADON_MEASURE_MEASURABLE_CONTINUOUS = prove
 (`!(top:A topology) (m:A measure_space) (f:A->real^N).
        radon_measure top m /\ continuous_map (top,euclidean) f
        ==> measure_measurable m f`,
  REPEAT GEN_TAC THEN REWRITE_TAC[radon_measure] THEN STRIP_TAC THEN
  REWRITE_TAC[measure_measurable] THEN
  X_GEN_TAC `u:real^N->bool` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [CONTINUOUS_MAP]) THEN
  DISCH_THEN(MP_TAC o SPEC `u:real^N->bool` o CONJUNCT2) THEN
  ASM_REWRITE_TAC[GSYM OPEN_IN] THEN DISCH_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  MATCH_MP_TAC OPEN_IMP_BOREL_IN THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A bounded measurable function is integrable over a set of finite measure, *)
(* and the norm of the integral of a complex function is at most the bound   *)
(* times the measure (MEASURE_INTEGRAL_NORM_BOUND, FLT/automorphic.ml,       *)
(* has the factor 2).                                                        *)
(* ------------------------------------------------------------------------- *)

let THAV_MEASURE_INTEGRABLE_RESTRICT_BOUNDED = prove
 (`!(m:A measure_space) (e:A->bool) (f:A->real^N) b.
        e IN measure_finite m /\ measure_measurable m f /\
        (!x. x IN e ==> norm(f x) <= b)
        ==> measure_integrable (restrict_measure m e) f`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(e:A->bool) IN measure_sets m` ASSUME_TAC THENL
   [ASM_MESON_TAC[MEASURE_FINITE_IMP_SETS]; ALL_TAC] THEN
  REWRITE_TAC[measure_integrable] THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_RESTRICT] THEN
  ONCE_REWRITE_TAC[MEASURE_REAL_INTEGRABLE_ABS_EQ] THEN
  SUBGOAL_THEN
   `measure_measurable m
      (lift o (\x. if x IN e then (f:A->real^N) x$i else &0))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MEASURE_MEASURABLE_REAL_CASES_ZERO THEN
    ASM_REWRITE_TAC[MEASURE_MEASURABLE_REAL] THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I
      [MEASURE_MEASURABLE_COMPONENTWISE]) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`m:A measure_space`;
    `\x. abs(if x IN e then (f:A->real^N) x$i else &0)`;
    `\x:A. if x IN e then (b:real) else &0`]
   MEASURE_REAL_INTEGRABLE_POS_MONO) THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_INDICATOR_CONST] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`m:A measure_space`;
      `\x. if x IN e then (f:A->real^N) x$i else &0`]
     MEASURE_MEASURABLE_REAL_ABS) THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN REWRITE_TAC[REAL_ABS_POS] THEN
    COND_CASES_TAC THEN REWRITE_TAC[REAL_ABS_NUM; REAL_LE_REFL] THEN
    TRANS_TAC REAL_LE_TRANS `norm((f:A->real^N) x)` THEN
    ASM_SIMP_TAC[COMPONENT_LE_NORM]]);;

let THAV_MEASURE_INTEGRAL_NORM_BOUND_SHARP = prove
 (`!(m:A measure_space) (h:A->complex) b.
        measure_carrier m IN measure_finite m /\ measure_integrable m h /\
        (!x. x IN measure_carrier m ==> norm(h x) <= b)
        ==> norm(measure_integral m h) <=
            b * measure_value m (measure_carrier m)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `c = measure_integral m (h:A->complex)` THEN
  SUBGOAL_THEN `?a. norm(a:complex) = &1 /\ a * c = Cx(norm c)`
  STRIP_ASSUME_TAC THENL
   [ASM_CASES_TAC `c = Cx(&0)` THENL
     [EXISTS_TAC `Cx(&1)` THEN
      ASM_REWRITE_TAC[COMPLEX_NORM_CX; COMPLEX_MUL_RZERO; REAL_ABS_NUM];
      EXISTS_TAC `cnj c / Cx(norm(c:complex))` THEN
      REWRITE_TAC[COMPLEX_NORM_DIV; COMPLEX_NORM_CNJ; COMPLEX_NORM_CX;
                  REAL_ABS_NORM] THEN
      ASM_SIMP_TAC[REAL_DIV_REFL; COMPLEX_NORM_ZERO] THEN
      REWRITE_TAC[complex_div;
        COMPLEX_RING `(a * b) * c:complex = (a * c) * b`] THEN
      REWRITE_TAC[COMPLEX_MUL_CNJ; GSYM CX_POW; GSYM CX_INV; GSYM CX_MUL;
                  CX_INJ] THEN
      ASM_SIMP_TAC[COMPLEX_NORM_ZERO; REAL_POW_2;
        REAL_FIELD `!x:real. ~(x = &0) ==> (x * x) * inv x = x`]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`m:A measure_space`; `h:A->complex`; `a:complex`]
    MEASURE_INTEGRAL_COMPLEX_LMUL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`m:A measure_space`; `\x:A. a * (h:A->complex) x`; `1`]
    MEASURE_INTEGRAL_COMPONENT) THEN
  ASM_REWRITE_TAC[DIMINDEX_2; ARITH] THEN
  REWRITE_TAC[GSYM RE_DEF; RE_CX] THEN STRIP_TAC THEN
  FIRST_X_ASSUM SUBST1_TAC THEN
  MP_TAC(ISPECL [`m:A measure_space`; `b:real`]
    MEASURE_REAL_INTEGRAL_CONST) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
  MATCH_MP_TAC MEASURE_REAL_INTEGRAL_LE_AE THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MEASURE_AE_TRIVIAL THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  TRANS_TAC REAL_LE_TRANS `norm(a * (h:A->complex) x)` THEN CONJ_TAC THENL
   [MESON_TAC[COMPLEX_NORM_GE_RE_IM; REAL_ABS_LE; REAL_LE_TRANS];
    ASM_SIMP_TAC[COMPLEX_NORM_MUL; REAL_MUL_LID]]);;

let THAV_MEASURE_INTEGRAL_RESTRICT_NORM_BOUND = prove
 (`!(m:A measure_space) (e:A->bool) (h:A->complex) b.
        e IN measure_finite m /\
        measure_integrable (restrict_measure m e) h /\
        (!x. x IN e ==> norm(h x) <= b)
        ==> norm(measure_integral (restrict_measure m e) h) <=
            measure_value m e * b`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(e:A->bool) IN measure_sets m` ASSUME_TAC THENL
   [ASM_MESON_TAC[MEASURE_FINITE_IMP_SETS]; ALL_TAC] THEN
  MP_TAC(ISPECL [`restrict_measure m (e:A->bool)`; `h:A->complex`;
                 `b:real`] THAV_MEASURE_INTEGRAL_NORM_BOUND_SHARP) THEN
  ASM_SIMP_TAC[RESTRICT_MEASURE; IN_ELIM_THM; SUBSET_REFL] THEN
  REWRITE_TAC[REAL_MUL_SYM]);;

(* ------------------------------------------------------------------------- *)
(* The integral of a measurable invariant function is the same over any two  *)
(* fundamental domains of a countable group acting by measure preserving     *)
(* maps. FUNDAMENTAL_DOMAIN_REAL_INTEGRAL_EQ (FLT/haarquotient.ml) is        *)
(* this for nonnegative real functions; here for real functions of any sign  *)
(* and for vector valued functions (the local lemmas fdreal and fdvec of     *)
(* IDELE_CLASS_CHARACTER_INTEGRAL_FUNDAMENTAL_DOMAIN_EQ_0 there, with their  *)
(* proofs).                                                                  *)
(* ------------------------------------------------------------------------- *)

let THAV_FUNDAMENTAL_DOMAIN_REAL_INTEGRAL_EQ_SIGNED = prove
 (`!(H:B group) (act:B->A->A) (m:A measure_space) s t (f:A->real).
        group_action H (measure_carrier m) act /\
        COUNTABLE(group_carrier H) /\
        (!z. z IN group_carrier H
             ==> pushforward_measure (act z) (measure_carrier m) m = m) /\
        fundamental_domain (group_carrier H) act m s /\
        fundamental_domain (group_carrier H) act m t /\
        measure_measurable m (lift o f) /\
        (!z x. z IN group_carrier H /\ x IN measure_carrier m
               ==> f(act z x) = f x)
        ==> (measure_real_integrable (restrict_measure m s) f <=>
             measure_real_integrable (restrict_measure m t) f) /\
            measure_real_integral (restrict_measure m s) f =
            measure_real_integral (restrict_measure m t) f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`H:B group`; `act:B->A->A`; `m:A measure_space`;
    `s:A->bool`; `t:A->bool`; `\x:A. max (--(f:A->real) x) (&0)`]
    FUNDAMENTAL_DOMAIN_REAL_INTEGRAL_EQ) THEN
  MP_TAC(ISPECL [`H:B group`; `act:B->A->A`; `m:A measure_space`;
    `s:A->bool`; `t:A->bool`; `\x:A. max ((f:A->real) x) (&0)`]
    FUNDAMENTAL_DOMAIN_REAL_INTEGRAL_EQ) THEN
  ASM_SIMP_TAC[MEASURE_MEASURABLE_REAL_MAX; MEASURE_MEASURABLE_REAL_NEG;
               MEASURE_MEASURABLE_REAL_CONST; ETA_AX;
               REAL_ARITH `&0 <= max (x:real) (&0)`] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o GSYM) THEN
  DISCH_THEN(STRIP_ASSUME_TAC o GSYM) THEN
  SUBGOAL_THEN
   `!e. e IN measure_sets m
        ==> ((measure_real_integrable (restrict_measure m e) (f:A->real) <=>
              measure_real_integrable (restrict_measure m e)
                (\x. max (f x) (&0)) /\
              measure_real_integrable (restrict_measure m e)
                (\x. max (--f x) (&0))) /\
             (measure_real_integrable (restrict_measure m e) f
              ==> measure_real_integral (restrict_measure m e) f =
                  measure_real_integral (restrict_measure m e)
                    (\x. max (f x) (&0)) -
                  measure_real_integral (restrict_measure m e)
                    (\x. max (--f x) (&0))))`
  ASSUME_TAC THENL
   [X_GEN_TAC `e:A->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN
      `measure_measurable (restrict_measure m e) (lift o (f:A->real))`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[MEASURE_MEASURABLE_RESTRICT;
                   MEASURE_MEASURABLE_REAL_CASES_ZERO];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`restrict_measure m (e:A->bool)`; `f:A->real`]
      MEASURE_REAL_INTEGRAL_POSNEG) THEN
    MP_TAC(ISPECL [`restrict_measure m (e:A->bool)`; `f:A->real`;
      `\x:A. max ((f:A->real) x) (&0)`; `\x:A. max (--(f:A->real) x) (&0)`]
      MEASURE_REAL_INTEGRAL_DIFF_POS) THEN
    ASM_REWRITE_TAC[REAL_ARITH `&0 <= max (x:real) (&0)`;
      REAL_ARITH `x:real = max x (&0) - max (--x) (&0)`] THEN
    SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
    `(s:A->bool) IN measure_sets m /\ (t:A->bool) IN measure_sets m`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[fundamental_domain]; ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_real_integrable (restrict_measure m s) (f:A->real) <=>
    measure_real_integrable (restrict_measure m t) f`
  ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC
    `measure_real_integrable (restrict_measure m t) (f:A->real)` THENL
   [ASM_SMT_TAC[]; ASM_REWRITE_TAC[measure_real_integral]]);;

let THAV_FUNDAMENTAL_DOMAIN_INTEGRAL_EQ = prove
 (`!(H:B group) (act:B->A->A) (m:A measure_space) s t (f:A->real^N).
        group_action H (measure_carrier m) act /\
        COUNTABLE(group_carrier H) /\
        (!z. z IN group_carrier H
             ==> pushforward_measure (act z) (measure_carrier m) m = m) /\
        fundamental_domain (group_carrier H) act m s /\
        fundamental_domain (group_carrier H) act m t /\
        measure_measurable m f /\
        (!z x. z IN group_carrier H /\ x IN measure_carrier m
               ==> f(act z x) = f x)
        ==> (measure_integrable (restrict_measure m s) f <=>
             measure_integrable (restrict_measure m t) f) /\
            measure_integral (restrict_measure m s) f =
            measure_integral (restrict_measure m t) f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!i. 1 <= i /\ i <= dimindex(:N)
        ==> (measure_real_integrable (restrict_measure m s)
               (\x. (f:A->real^N) x$i) <=>
             measure_real_integrable (restrict_measure m t)
               (\x. f x$i)) /\
            measure_real_integral (restrict_measure m s) (\x. f x$i) =
            measure_real_integral (restrict_measure m t) (\x. f x$i)`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC THAV_FUNDAMENTAL_DOMAIN_REAL_INTEGRAL_EQ_SIGNED THEN
    EXISTS_TAC `H:B group` THEN EXISTS_TAC `act:B->A->A` THEN
    ASM_SIMP_TAC[] THEN REWRITE_TAC[MEASURE_MEASURABLE_REAL] THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I
      [MEASURE_MEASURABLE_COMPONENTWISE]) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_integrable (restrict_measure m s) (f:A->real^N) <=>
    measure_integrable (restrict_measure m t) f`
  ASSUME_TAC THENL
   [REWRITE_TAC[measure_integrable] THEN ASM_SMT_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC
    `measure_integrable (restrict_measure m t) (f:A->real^N)` THENL
   [ASM_SIMP_TAC[measure_integral; CART_EQ; LAMBDA_BETA];
    ASM_REWRITE_TAC[measure_integral]]);;

(* ------------------------------------------------------------------------- *)
(* The substitution x -> t x in an integral over a measurable set, for a     *)
(* left invariant measure (the local lemma transint of the same theorem).    *)
(* ------------------------------------------------------------------------- *)

let THAV_LEFT_INVARIANT_MEASURE_INTEGRAL_RESTRICT = prove
 (`!(G:A group) (m:A measure_space) s t (h:A->real^N).
        left_invariant_measure G m /\ s IN measure_sets m /\
        t IN group_carrier G /\
        {x | x IN group_carrier G /\ group_mul G t x IN s} IN measure_sets m
        ==> (measure_integrable (restrict_measure m s) h <=>
             measure_integrable
              (restrict_measure m
                 {x | x IN group_carrier G /\ group_mul G t x IN s})
              (\x. h(group_mul G t x))) /\
            measure_integral (restrict_measure m s) h =
            measure_integral
             (restrict_measure m
                {x | x IN group_carrier G /\ group_mul G t x IN s})
             (\x. h(group_mul G t x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [left_invariant_measure]) THEN
  SUBGOAL_THEN
   `!k:A->real.
      (measure_real_integrable (restrict_measure m s) k <=>
       measure_real_integrable
        (restrict_measure m
           {x | x IN group_carrier G /\ group_mul G t x IN s})
        (\x. k(group_mul G t x))) /\
      measure_real_integral (restrict_measure m s) k =
      measure_real_integral
       (restrict_measure m
          {x | x IN group_carrier G /\ group_mul G t x IN s})
       (\x. k(group_mul G t x))`
  ASSUME_TAC THENL
   [GEN_TAC THEN ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_RESTRICT] THEN
    MP_TAC(ISPECL [`G:A group`; `m:A measure_space`; `t:A`;
      `\y:A. if y IN s then (k:A->real) y else &0`]
      LEFT_INVARIANT_MEASURE_REAL_INTEGRAL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN (SUBST1_TAC o SYM)) THEN
    MATCH_MP_TAC MEASURE_REAL_INTEGRAL_EQ_ON THEN
    ASM_SIMP_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_integrable (restrict_measure m s) (h:A->real^N) <=>
    measure_integrable
     (restrict_measure m
        {x | x IN group_carrier G /\ group_mul G t x IN s})
     (\x. h(group_mul G t x))`
  ASSUME_TAC THENL
   [REWRITE_TAC[measure_integrable] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC
   `measure_integrable
     (restrict_measure m
        {x | x IN group_carrier G /\ group_mul G t x IN s})
     (\x. (h:A->real^N)(group_mul G t x))` THENL
   [ASM_SIMP_TAC[measure_integral; CART_EQ; LAMBDA_BETA];
    ASM_REWRITE_TAC[measure_integral]]);;

(* ------------------------------------------------------------------------- *)
(* For a left invariant measure on an abelian group and a fundamental domain *)
(* d of a countable subgroup gam: the integral over d of a measurable        *)
(* function invariant under gam does not change under a translation. The     *)
(* same over the part of d in a measurable set e that is stable under gam    *)
(* and under the translation (written on the right, as in the uses).         *)
(* ------------------------------------------------------------------------- *)

let THAV_FUNDAMENTAL_DOMAIN_INTEGRAL_TRANSLATE = prove
 (`!(G:A group) (m:A measure_space) gam d (f:A->real^N) t.
        abelian_group G /\ left_invariant_measure G m /\
        gam subgroup_of G /\ COUNTABLE gam /\
        fundamental_domain gam (group_mul G) m d /\
        measure_measurable m f /\
        (!z x. z IN gam /\ x IN group_carrier G
               ==> f(group_mul G z x) = f x) /\
        t IN group_carrier G
        ==> (measure_integrable (restrict_measure m d)
               (\x. f(group_mul G t x)) <=>
             measure_integrable (restrict_measure m d) f) /\
            measure_integral (restrict_measure m d)
               (\x. f(group_mul G t x)) =
            measure_integral (restrict_measure m d) f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [left_invariant_measure]) THEN
  SUBGOAL_THEN `gam SUBSET group_carrier(G:A group)` ASSUME_TAC THENL
   [ASM_MESON_TAC[subgroup_of]; ALL_TAC] THEN
  SUBGOAL_THEN `(d:A->bool) IN measure_sets m` ASSUME_TAC THENL
   [ASM_SMT_TAC[fundamental_domain]; ALL_TAC] THEN
  SUBGOAL_THEN `(d:A->bool) SUBSET group_carrier G` ASSUME_TAC THENL
   [ASM_MESON_TAC[MEASURE_SETS_SUBSET_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `fundamental_domain gam (group_mul G) m (left_coset G (t:A) d)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FUNDAMENTAL_DOMAIN_LEFT_COSET THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `left_coset G (t:A) d IN measure_sets m` ASSUME_TAC THENL
   [ASM_SMT_TAC[fundamental_domain]; ALL_TAC] THEN
  SUBGOAL_THEN
   `{x | x IN group_carrier G /\ group_mul G t x IN left_coset G (t:A) d} =
    d`
  ASSUME_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `x:A` THEN
    ASM_CASES_TAC `(x:A) IN group_carrier G` THENL
     [ALL_TAC; ASM SET_TAC[]] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`G:A group`; `d:A->bool`; `group_mul G t x:A`;
                   `group_inv G t:A`] IN_LEFT_COSET_INV) THEN
    ASM_SIMP_TAC[GROUP_INV; GROUP_MUL; GROUP_INV_INV; GROUP_MUL_ASSOC;
                 GROUP_MUL_LINV; GROUP_MUL_LID];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `m:A measure_space`; `left_coset G (t:A) d`;
                 `t:A`; `f:A->real^N`]
    THAV_LEFT_INVARIANT_MEASURE_INTEGRAL_RESTRICT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN (SUBST1_TAC o SYM)) THEN
  MATCH_MP_TAC(INST_TYPE [`:A`,`:B`] THAV_FUNDAMENTAL_DOMAIN_INTEGRAL_EQ) THEN
  MAP_EVERY EXISTS_TAC
   [`subgroup_generated G (gam:A->bool)`; `group_mul G:A->A->A`] THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               GROUP_ACTION_SUBGROUP_TRANSLATION] THEN
  ASM_SMT_TAC[SUBSET]);;

let THAV_FUNDAMENTAL_DOMAIN_INTER_INTEGRAL_TRANSLATE = prove
 (`!(G:A group) (m:A measure_space) gam d e (f:A->real^N) t.
        abelian_group G /\ left_invariant_measure G m /\
        gam subgroup_of G /\ COUNTABLE gam /\
        fundamental_domain gam (group_mul G) m d /\
        measure_measurable m f /\
        (!z x. z IN gam /\ x IN group_carrier G
               ==> f(group_mul G z x) = f x) /\
        e IN measure_sets m /\
        (!z x. z IN gam /\ x IN group_carrier G
               ==> (group_mul G z x IN e <=> x IN e)) /\
        t IN group_carrier G /\
        (!x. x IN group_carrier G ==> (group_mul G t x IN e <=> x IN e))
        ==> (measure_integrable (restrict_measure m (d INTER e))
               (\x. f(group_mul G x t)) <=>
             measure_integrable (restrict_measure m (d INTER e)) f) /\
            measure_integral (restrict_measure m (d INTER e))
               (\x. f(group_mul G x t)) =
            measure_integral (restrict_measure m (d INTER e)) f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [left_invariant_measure]) THEN
  SUBGOAL_THEN `(d:A->bool) IN measure_sets m` ASSUME_TAC THENL
   [ASM_SMT_TAC[fundamental_domain]; ALL_TAC] THEN
  SUBGOAL_THEN `(d:A->bool) SUBSET group_carrier G` ASSUME_TAC THENL
   [ASM_MESON_TAC[MEASURE_SETS_SUBSET_CARRIER]; ALL_TAC] THEN
  ASM_SIMP_TAC[THAV_MEASURE_INTEGRAL_RESTRICT_INTER] THEN
  MP_TAC(ISPECL
   [`restrict_measure m (d:A->bool)`;
    `\x:A. if x IN e then (f:A->real^N)(group_mul G x t) else vec 0`;
    `\x:A. if group_mul G t x IN e
           then (f:A->real^N)(group_mul G t x) else vec 0`]
   MEASURE_INTEGRAL_EQ_ON) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RESTRICT_MEASURE] THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(x:A) IN group_carrier G` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN `group_mul G x t:A = group_mul G t x`
     (fun th -> REWRITE_TAC[th]) THEN
    FIRST_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [abelian_group]) THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC)] THEN
  MP_TAC(ISPECL
   [`G:A group`; `m:A measure_space`; `gam:A->bool`; `d:A->bool`;
    `\x:A. if x IN e then (f:A->real^N) x else vec 0`; `t:A`]
   THAV_FUNDAMENTAL_DOMAIN_INTEGRAL_TRANSLATE) THEN
  ASM_SIMP_TAC[THAV_MEASURE_MEASURABLE_CASES_ZERO]);;

(* ------------------------------------------------------------------------- *)
(* Lemma A in its abstract form: if moreover f is invariant under an element *)
(* v and e is stable under t / v, the integral of f over d INTER e does not  *)
(* change under the translation by t.                                        *)
(* ------------------------------------------------------------------------- *)

let THAV_FUNDAMENTAL_DOMAIN_INTER_INTEGRAL_TRANSLATE_GEN = prove
 (`!(G:A group) (m:A measure_space) gam d e (f:A->real^N) t v.
        abelian_group G /\ left_invariant_measure G m /\
        gam subgroup_of G /\ COUNTABLE gam /\
        fundamental_domain gam (group_mul G) m d /\
        measure_measurable m f /\
        (!z x. z IN gam /\ x IN group_carrier G
               ==> f(group_mul G z x) = f x) /\
        e IN measure_sets m /\
        (!z x. z IN gam /\ x IN group_carrier G
               ==> (group_mul G z x IN e <=> x IN e)) /\
        t IN group_carrier G /\ v IN group_carrier G /\
        (!x. x IN group_carrier G ==> f(group_mul G v x) = f x) /\
        (!x. x IN group_carrier G
             ==> (group_mul G (group_mul G t (group_inv G v)) x IN e <=>
                  x IN e))
        ==> (measure_integrable (restrict_measure m (d INTER e))
               (\x. f(group_mul G x t)) <=>
             measure_integrable (restrict_measure m (d INTER e)) f) /\
            measure_integral (restrict_measure m (d INTER e))
               (\x. f(group_mul G x t)) =
            measure_integral (restrict_measure m (d INTER e)) f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [left_invariant_measure]) THEN
  SUBGOAL_THEN `(d:A->bool) IN measure_sets m` ASSUME_TAC THENL
   [ASM_SMT_TAC[fundamental_domain]; ALL_TAC] THEN
  SUBGOAL_THEN `(d:A->bool) SUBSET group_carrier G` ASSUME_TAC THENL
   [ASM_MESON_TAC[MEASURE_SETS_SUBSET_CARRIER]; ALL_TAC] THEN
  ABBREV_TAC `w:A = group_mul G t (group_inv G v)` THEN
  SUBGOAL_THEN `(w:A) IN group_carrier G` ASSUME_TAC THENL
   [EXPAND_TAC "w" THEN ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`restrict_measure m ((d:A->bool) INTER e)`;
    `\x:A. (f:A->real^N)(group_mul G x t)`;
    `\x:A. (f:A->real^N)(group_mul G x w)`]
   MEASURE_INTEGRAL_EQ_ON) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RESTRICT_MEASURE; MEASURE_SETS_INTER] THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(x:A) IN group_carrier G` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `group_mul G x t:A = group_mul G v (group_mul G x w)`
    SUBST1_TAC THENL
     [ALL_TAC; ASM_SIMP_TAC[GROUP_MUL]] THEN
    TRANS_TAC EQ_TRANS `group_mul G (group_mul G x w) v:A` THEN
    CONJ_TAC THENL
     [EXPAND_TAC "w" THEN
      ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_MUL; GROUP_INV;
                   GROUP_MUL_LINV; GROUP_MUL_RID];
      FIRST_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [abelian_group]) THEN
      ASM_SIMP_TAC[GROUP_MUL]];
    DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC)] THEN
  MATCH_MP_TAC THAV_FUNDAMENTAL_DOMAIN_INTER_INTEGRAL_TRANSLATE THEN
  EXISTS_TAC `gam:A->bool` THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* An invariant set that meets a fundamental domain in a null set is null.   *)
(* ------------------------------------------------------------------------- *)

let THAV_FUNDAMENTAL_DOMAIN_INTER_NULL = prove
 (`!(G:A group) (m:A measure_space) gam d s.
        left_invariant_measure G m /\ gam subgroup_of G /\ COUNTABLE gam /\
        fundamental_domain gam (group_mul G) m d /\
        s SUBSET group_carrier G /\
        (!z x. z IN gam /\ x IN s ==> group_mul G z x IN s) /\
        measure_null m (d INTER s)
        ==> measure_null m s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [left_invariant_measure]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subgroup_of]) THEN
  SUBGOAL_THEN
   `?en:num->A. (!i. en i IN gam) /\ (!z. z IN gam ==> ?i. en i = z)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPEC `gam:A->bool` COUNTABLE_AS_IMAGE) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[MEMBER_NOT_EMPTY]; ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `en:num->A` THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[IN_IMAGE; IN_UNIV] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o
    GEN_REWRITE_RULE I [fundamental_domain]) THEN
  REWRITE_TAC[measure_ae] THEN
  DISCH_THEN(X_CHOOSE_THEN `n0:A->bool` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC MEASURE_NULL_SUBSET THEN
  EXISTS_TAC
   `(n0:A->bool) UNION
    UNIONS {left_coset G (group_inv G ((en:num->A) i)) (d INTER s) |
            i IN (:num)}` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC MEASURE_NULL_UNION THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MEASURE_NULL_COUNTABLE_UNIONS THEN X_GEN_TAC `i:num` THEN
    SUBGOAL_THEN `(en:num->A) i IN group_carrier G` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`G:A group`; `m:A measure_space`;
                   `group_inv G ((en:num->A) i)`; `(d:A->bool) INTER s`]
      LEFT_INVARIANT_MEASURE_TRANSLATE) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[GROUP_INV] THEN ASM SET_TAC[]; ALL_TAC] THEN
    STRIP_TAC THEN UNDISCH_TAC `measure_null m ((d:A->bool) INTER s)` THEN
    REWRITE_TAC[measure_null] THEN ASM_SIMP_TAC[];
    REWRITE_TAC[SUBSET; IN_UNION; IN_UNIONS; IN_ELIM_THM] THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    ASM_CASES_TAC `(x:A) IN n0` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(x:A) IN group_carrier G` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:A` o
      check (fun th -> free_in `n0:A->bool` (concl th))) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `?i. (en:num->A) i = z` (X_CHOOSE_TAC `i:num`) THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    EXISTS_TAC
     `left_coset G (group_inv G ((en:num->A) i)) ((d:A->bool) INTER s)` THEN
    CONJ_TAC THENL [EXISTS_TAC `i:num` THEN REWRITE_TAC[IN_UNIV]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`G:A group`; `(d:A->bool) INTER s`; `x:A`; `z:A`]
      IN_LEFT_COSET_INV) THEN
    ANTS_TAC THENL [ASM SET_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[IN_INTER]]);;

(* ------------------------------------------------------------------------- *)
(* Ideles of a number field: the principal ideles are ideles of norm 1; the  *)
(* norm of 1 and of an inverse; the norm bands are measurable and stable     *)
(* under the ideles of norm 1; the Galois group acts on the ideles.          *)
(* ------------------------------------------------------------------------- *)

let THAV_PRINCIPAL_IDELES_UNIT_NORM = prove
 (`!(k:A ring) c.
        number_field k /\ c IN principal_ideles k
        ==> ring_unit (adele_ring k) c /\ idele_norm k c = &1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MP_TAC(SPEC `k:A ring` PRINCIPAL_IDELES_SUBGROUP) THEN
    ASM_REWRITE_TAC[subgroup_of; SUBSET; UNIT_GROUP; IN_ELIM_THM] THEN
    ASM_MESON_TAC[];
    UNDISCH_TAC `c IN principal_ideles (k:A ring)` THEN
    REWRITE_TAC[principal_ideles; IN_IMAGE; IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC IDELE_NORM_ADELE_MAP THEN
    ASM_MESON_TAC[FIELD_UNIT; NUMBER_FIELD_IMP_FIELD]]);;

let THAV_ADELE_MAP_UNIT = prove
 (`!(k:A ring) c.
        number_field k /\ ring_unit k c
        ==> adele_map k c IN principal_ideles k /\
            ring_unit (adele_ring k) (adele_map k c)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [REWRITE_TAC[principal_ideles; IN_IMAGE; IN_ELIM_THM] THEN
    ASM_MESON_TAC[];
    ASM_MESON_TAC[THAV_PRINCIPAL_IDELES_UNIT_NORM]]);;

let THAV_IDELE_NORM_1 = prove
 (`!k:A ring.
        number_field k ==> idele_norm k (ring_1(adele_ring k)) = &1`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_1(adele_ring (k:A ring))`;
                 `ring_1(adele_ring (k:A ring))`] IDELE_NORM_MUL) THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_1(adele_ring (k:A ring))`]
    IDELE_NORM_POS) THEN
  ASM_SIMP_TAC[RING_UNIT_1; RING_MUL_LID; RING_1] THEN
  CONV_TAC REAL_FIELD);;

let THAV_IDELE_NORM_INV = prove
 (`!(k:A ring) x.
        number_field k /\ ring_unit (adele_ring k) x
        ==> idele_norm k (ring_inv (adele_ring k) x) = inv(idele_norm k x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_inv (adele_ring (k:A ring)) x`;
                 `x:thav_adele`] IDELE_NORM_MUL) THEN
  MP_TAC(SPEC_ALL IDELE_NORM_POS) THEN
  ASM_SIMP_TAC[RING_UNIT_INV; RING_MUL_LINV; THAV_IDELE_NORM_1] THEN
  CONV_TAC REAL_FIELD);;

let THAV_IDELE_NORM_BAND_MEASURABLE = prove
 (`!(k:A ring) mu a b.
        number_field k /\
        haar_measure (unit_group(adele_ring k)) (idele_topology k) mu
        ==> {x | ring_unit (adele_ring k) x /\
                 a <= idele_norm k x /\ idele_norm k x <= b}
            IN measure_sets mu`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `{x | ring_unit (adele_ring (k:A ring)) x /\
         a <= idele_norm k x /\ idele_norm k x <= b} =
    {x | x IN group_carrier(unit_group(adele_ring k)) /\
         idele_norm k x IN real_interval[a,b]}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; UNIT_GROUP; IN_ELIM_THM; IN_REAL_INTERVAL];
    ALL_TAC] THEN
  MATCH_MP_TAC HAAR_MEASURE_PREIMAGE_BOREL THEN
  EXISTS_TAC `idele_topology(k:A ring)` THEN EXISTS_TAC `euclideanreal` THEN
  ASM_SIMP_TAC[CONTINUOUS_MAP_IDELE_NORM; ETA_AX] THEN
  MATCH_MP_TAC CLOSED_IMP_BOREL_IN THEN
  REWRITE_TAC[GSYM REAL_CLOSED_IN; REAL_CLOSED_REAL_INTERVAL]);;

let THAV_IDELE_NORM_BAND_TRANSLATE = prove
 (`!(k:A ring) w x a b.
        number_field k /\
        ring_unit (adele_ring k) w /\ idele_norm k w = &1 /\
        ring_unit (adele_ring k) x
        ==> (ring_mul (adele_ring k) w x IN
             {y | ring_unit (adele_ring k) y /\
                  a <= idele_norm k y /\ idele_norm k y <= b} <=>
             x IN {y | ring_unit (adele_ring k) y /\
                       a <= idele_norm k y /\ idele_norm k y <= b})`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
  ASM_SIMP_TAC[RING_UNIT_MUL; IDELE_NORM_MUL; REAL_MUL_LID]);;

let THAV_ADELE_GALOIS_UNIT = prove
 (`!(k:A ring) (l:B ring) h f y.
        number_field l /\ f IN group_carrier(galois_group (k,l) h) /\
        ring_unit (adele_ring l) y
        ==> ring_unit (adele_ring l) (adele_transport (l,l) f y)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] ADELE_GALOIS_ACTION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `f:B->B` o CONJUNCT2) THEN
  ASM_REWRITE_TAC[ring_automorphism] THEN
  DISCH_THEN(MP_TAC o MATCH_MP RING_ISOMORPHISM_IMP_HOMOMORPHISM o
             CONJUNCT1) THEN
  DISCH_TAC THEN MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN
  EXISTS_TAC `adele_ring (l:B ring)` THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Lemma A for a number field: if moreover the function is invariant under   *)
(* an idele v with the norm of y0, the integral over the band does not       *)
(* change under the translation by y0.                                       *)
(* ------------------------------------------------------------------------- *)

let THAV_IDELE_BAND_INTEGRAL_TRANSLATE = prove
 (`!(k:A ring) mu d
    (f:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->real^N)
    y0 v a b.
        number_field k /\
        haar_measure (unit_group(adele_ring k)) (idele_topology k) mu /\
        fundamental_domain (principal_ideles k) (ring_mul (adele_ring k))
                           mu d /\
        measure_measurable mu f /\
        (!c y. c IN principal_ideles k /\ ring_unit (adele_ring k) y
               ==> f(ring_mul (adele_ring k) c y) = f y) /\
        ring_unit (adele_ring k) y0 /\ ring_unit (adele_ring k) v /\
        idele_norm k v = idele_norm k y0 /\
        (!y. ring_unit (adele_ring k) y
             ==> f(ring_mul (adele_ring k) v y) = f y)
        ==> (measure_integrable
              (restrict_measure mu
                (d INTER {y | ring_unit (adele_ring k) y /\
                              a <= idele_norm k y /\ idele_norm k y <= b}))
              (\y. f(ring_mul (adele_ring k) y y0)) <=>
             measure_integrable
              (restrict_measure mu
                (d INTER {y | ring_unit (adele_ring k) y /\
                              a <= idele_norm k y /\ idele_norm k y <= b}))
              f) /\
            measure_integral
              (restrict_measure mu
                (d INTER {y | ring_unit (adele_ring k) y /\
                              a <= idele_norm k y /\ idele_norm k y <= b}))
              (\y. f(ring_mul (adele_ring k) y y0)) =
            measure_integral
              (restrict_measure mu
                (d INTER {y | ring_unit (adele_ring k) y /\
                              a <= idele_norm k y /\ idele_norm k y <= b}))
              f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
  MATCH_MP_TAC(REWRITE_RULE[UNIT_GROUP; IN_ELIM_THM]
   (ISPEC `unit_group(adele_ring (k:A ring))`
      THAV_FUNDAMENTAL_DOMAIN_INTER_INTEGRAL_TRANSLATE_GEN)) THEN
  EXISTS_TAC `principal_ideles (k:A ring)` THEN
  EXISTS_TAC (mk_var("v",type_of `ring_1(adele_ring (k:A ring))`)) THEN
  ASM_SIMP_TAC[ABELIAN_UNIT_GROUP; PRINCIPAL_IDELES_SUBGROUP;
               COUNTABLE_PRINCIPAL_IDELES;
               THAV_IDELE_NORM_BAND_MEASURABLE] THEN
  CONJ_TAC THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC THAV_IDELE_NORM_BAND_TRANSLATE THEN
  ASM_SIMP_TAC[THAV_PRINCIPAL_IDELES_UNIT_NORM; RING_UNIT_MUL;
               RING_UNIT_INV; IDELE_NORM_MUL; THAV_IDELE_NORM_INV] THEN
  MATCH_MP_TAC REAL_MUL_RINV THEN
  MP_TAC(ISPECL [`k:A ring`;
                 mk_var("y0",type_of `ring_1(adele_ring (k:A ring))`)]
    IDELE_NORM_POS) THEN
  ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC);;

(* ========================================================================= *)
(* The ideles of a quadratic extension (with the statements of               *)
(* FLT/quadideles.ml).                                                       *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Every positive real is the norm of the image in the ideles of m of an     *)
(* idele z of k: z = the norm of an idele v0 of m, whose image is v0 times   *)
(* its conjugate (IDELIC_NORM_QUADRATIC).                                    *)
(* ------------------------------------------------------------------------- *)

let THAV_QUADRATIC_IDELE_NORM_SCALE = prove
 (`!(k:A ring) (m:A ring) r.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ &0 < r
        ==> ?z. ring_unit (adele_ring k) z /\
                ring_unit (adele_ring m) (adele_transport (k,m) I z) /\
                idele_norm m (adele_transport (k,m) I z) = r`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`] NUMBER_FIELD_QUADRATIC_GALOIS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:A->A` STRIP_ASSUME_TAC o CONJUNCT1 o
             CONJUNCT2) THEN
  MP_TAC(ISPECL [`m:A ring`; `sqrt r`]
    EXISTS_IDELE_NORM_EQ_AND_SND_EQ_ONE) THEN
  ASM_SIMP_TAC[SQRT_POS_LT] THEN
  DISCH_THEN(X_CHOOSE_THEN
    (mk_var("v0",type_of `ring_1(adele_ring (m:A ring))`))
    STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `idelic_norm (k:A ring,m:A ring) I v0` THEN
  SUBGOAL_THEN
   `ring_unit (adele_ring (k:A ring)) (idelic_norm (k,m:A ring) I v0)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `I:A->A`]
      GROUP_HOMOMORPHISM_IDELIC_NORM) THEN
    ASM_REWRITE_TAC[GROUP_HOMOMORPHISM; UNIT_GROUP; SUBSET; FORALL_IN_IMAGE;
                    IN_ELIM_THM] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(SPECL [`k:A ring`; `m:A ring`; `s:A->A`;
                  mk_var("v0",type_of `ring_1(adele_ring (m:A ring))`)]
      IDELIC_NORM_QUADRATIC) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC RING_UNIT_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC THAV_ADELE_GALOIS_UNIT THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `I:A->A`] THEN ASM_REWRITE_TAC[];
    MP_TAC(SPECL [`k:A ring`; `m:A ring`;
                  `idelic_norm (k:A ring,m:A ring) I v0`]
      IDELE_NORM_BASECHANGE_QUADRATIC) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `I:A->A`;
                   mk_var("v0",type_of `ring_1(adele_ring (m:A ring))`)]
      IDELE_NORM_IDELIC_NORM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC SQRT_POW_2 THEN ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Lemma A: a measurable function on the ideles of m that is invariant       *)
(* under the principal ideles and under the ideles of k has the same         *)
(* integral over a norm band of a fundamental domain after any translation.  *)
(* The invariance under the image of z is asked only where the image is an   *)
(* idele of m (it always is: ADELE_BASECHANGE,                               *)
(* FLT/first_inequality.ml, a file that this one does not load).             *)
(* ------------------------------------------------------------------------- *)

let THAV_QUADRATIC_IDELE_BAND_INTEGRAL_TRANSLATE = prove
 (`!(k:A ring) (m:A ring) mu d
    (f:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->real^N)
    y0 a b.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\
        haar_measure (unit_group(adele_ring m)) (idele_topology m) mu /\
        fundamental_domain (principal_ideles m) (ring_mul (adele_ring m))
                           mu d /\
        measure_measurable mu f /\
        (!c y. c IN principal_ideles m /\ ring_unit (adele_ring m) y
               ==> f(ring_mul (adele_ring m) c y) = f y) /\
        (!z y. ring_unit (adele_ring k) z /\
               ring_unit (adele_ring m) (adele_transport (k,m) I z) /\
               ring_unit (adele_ring m) y
               ==> f(ring_mul (adele_ring m) (adele_transport (k,m) I z) y) =
                   f y) /\
        ring_unit (adele_ring m) y0
        ==> (measure_integrable
              (restrict_measure mu
                (d INTER {y | ring_unit (adele_ring m) y /\
                              a <= idele_norm m y /\ idele_norm m y <= b}))
              (\y. f(ring_mul (adele_ring m) y y0)) <=>
             measure_integrable
              (restrict_measure mu
                (d INTER {y | ring_unit (adele_ring m) y /\
                              a <= idele_norm m y /\ idele_norm m y <= b}))
              f) /\
            measure_integral
              (restrict_measure mu
                (d INTER {y | ring_unit (adele_ring m) y /\
                              a <= idele_norm m y /\ idele_norm m y <= b}))
              (\y. f(ring_mul (adele_ring m) y y0)) =
            measure_integral
              (restrict_measure mu
                (d INTER {y | ring_unit (adele_ring m) y /\
                              a <= idele_norm m y /\ idele_norm m y <= b}))
              f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `idele_norm (m:A ring) y0`]
    THAV_QUADRATIC_IDELE_NORM_SCALE) THEN
  ASM_SIMP_TAC[IDELE_NORM_POS] THEN
  DISCH_THEN(X_CHOOSE_THEN
    (mk_var("z0",type_of `ring_1(adele_ring (k:A ring))`))
    STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC THAV_IDELE_BAND_INTEGRAL_TRANSLATE THEN
  EXISTS_TAC `adele_transport (k:A ring,m:A ring) I z0` THEN
  ASM_SIMP_TAC[]);;

(* ========================================================================= *)
(* Class functions.                                                          *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* A class function J composed with q = idele_conj_ratio m s is continuous   *)
(* on the ideles of m and invariant under the principal ideles and under the *)
(* ideles of k; J is bounded on the ideles of norm 1.                        *)
(* ------------------------------------------------------------------------- *)

let THAV_CLASS_FUNCTION_CONJ_RATIO = prove
 (`!(k:A ring) (m:A ring) s J.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\
        s IN group_carrier(galois_group (k,m) I) /\
        ~(!x. x IN ring_carrier m ==> s x = x) /\
        theta_class_function (k,m) J
        ==> continuous_map (idele_topology m,euclidean)
                           (\y. J(idele_conj_ratio m s y)) /\
            (!c y. c IN principal_ideles m /\ ring_unit (adele_ring m) y
                   ==> J(idele_conj_ratio m s
                           (ring_mul (adele_ring m) c y)) =
                       J(idele_conj_ratio m s y)) /\
            (!z y. ring_unit (adele_ring k) z /\
                   ring_unit (adele_ring m) (adele_transport (k,m) I z) /\
                   ring_unit (adele_ring m) y
                   ==> J(idele_conj_ratio m s
                          (ring_mul (adele_ring m)
                             (adele_transport (k,m) I z) y)) =
                       J(idele_conj_ratio m s y))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[theta_class_function] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`; `s:A->A`]
    IDELE_CONJ_RATIO_NORM_ONE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "q1") THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`; `s:A->A`] IDELE_CONJ_RATIO_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "qmul") THEN
  REPEAT CONJ_TAC THENL
   [SUBGOAL_THEN
     `(\y. (J:thav_adele->complex)(idele_conj_ratio (m:A ring) s y)) =
      J o idele_conj_ratio m s`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC
     `subtopology (idele_topology (m:A ring))
        {u | ring_unit (adele_ring m) u /\
             idelic_norm (k:A ring,m) I u = ring_1(adele_ring k)}` THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_INTO_SUBTOPOLOGY THEN
    ASM_SIMP_TAC[TOPSPACE_IDELE_TOPOLOGY; SUBSET; FORALL_IN_IMAGE;
                 IN_ELIM_THM] THEN
    MATCH_MP_TAC IDELE_CONJ_RATIO_CONTINUOUS THEN
    EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`c:thav_adele`; `y:thav_adele`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_unit (adele_ring (m:A ring)) c` ASSUME_TAC THENL
     [ASM_SMT_TAC[THAV_PRINCIPAL_IDELES_UNIT_NORM]; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    UNDISCH_TAC `c IN principal_ideles (m:A ring)` THEN
    REWRITE_TAC[principal_ideles; IN_IMAGE; IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `c0:A` STRIP_ASSUME_TAC) THEN
    MP_TAC(SPECL [`k:A ring`; `m:A ring`; `s:A->A`; `c0:A`]
      IDELE_CONJ_RATIO_PRINCIPAL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `c1:A` STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`z:thav_adele`; `y:thav_adele`] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`k:A ring`; `m:A ring`; `s:A->A`; `z:thav_adele`]
      IDELE_CONJ_RATIO_BASECHANGE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RING_MUL_LID; RING_UNIT_IN_CARRIER]]);;

let THAV_CLASS_FUNCTION_BOUNDED = prove
 (`!(k:A ring) (m:A ring) J.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ theta_class_function (k,m) J
        ==> ?b. !u. ring_unit (adele_ring m) u /\
                    idelic_norm (k,m) I u = ring_1(adele_ring k)
                    ==> norm(J u) <= b`,
  REPEAT GEN_TAC THEN REWRITE_TAC[theta_class_function] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`] IDELIC_NORM_ONE_COMPACT_COVER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `W:thav_adele->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "w1") (LABEL_TAC "cover")))) THEN
  SUBGOAL_THEN `compact_in euclidean (IMAGE (J:thav_adele->complex) W)`
  MP_TAC THENL
   [MATCH_MP_TAC IMAGE_COMPACT_IN THEN
    EXISTS_TAC
     `subtopology (idele_topology (m:A ring))
        {u | ring_unit (adele_ring m) u /\
             idelic_norm (k:A ring,m) I u = ring_1(adele_ring k)}` THEN
    ASM_REWRITE_TAC[COMPACT_IN_SUBTOPOLOGY; SUBSET; IN_ELIM_THM];
    ALL_TAC] THEN
  REWRITE_TAC[COMPACT_IN_EUCLIDEAN] THEN
  DISCH_THEN(MP_TAC o MATCH_MP COMPACT_IMP_BOUNDED) THEN
  REWRITE_TAC[BOUNDED_POS; FORALL_IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `b:real` THEN X_GEN_TAC `u:thav_adele` THEN STRIP_TAC THEN
  REMOVE_THEN "cover" (MP_TAC o SPEC `u:thav_adele`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:A`
   (X_CHOOSE_THEN `w:thav_adele` STRIP_ASSUME_TAC)) THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Constants, sums, differences, multiples, products, finite sums and        *)
(* translates of class functions are class functions; a Hecke character of m *)
(* is one.                                                                   *)
(* ------------------------------------------------------------------------- *)

let THAV_CLASS_FUNCTION_SUB = prove
 (`!(k:A ring) (m:A ring) J1 J2.
        theta_class_function (k,m) J1 /\ theta_class_function (k,m) J2
        ==> theta_class_function (k,m) (\u. J1 u - J2 u)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[theta_class_function] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[CONTINUOUS_MAP_VECTOR_SUB]);;

let THAV_CLASS_FUNCTION_CMUL = prove
 (`!(k:A ring) (m:A ring) a J.
        theta_class_function (k,m) J
        ==> theta_class_function (k,m) (\u. a * J u)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[theta_class_function] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[CONTINUOUS_MAP_COMPLEX_LMUL]);;

let THAV_CLASS_FUNCTION_MUL = prove
 (`!(k:A ring) (m:A ring) J1 J2.
        theta_class_function (k,m) J1 /\ theta_class_function (k,m) J2
        ==> theta_class_function (k,m) (\u. J1 u * J2 u)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[theta_class_function] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[CONTINUOUS_MAP_COMPLEX_MUL]);;

let THAV_CLASS_FUNCTION_HECKE_CHARACTER = prove
 (`!(k:A ring) (m:A ring) chi.
        number_field m /\ hecke_character m chi
        ==> theta_class_function (k,m) chi`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[HECKE_CHARACTER; UNIT_GROUP; IN_ELIM_THM;
              theta_class_function] THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_MAP_FROM_SUBTOPOLOGY THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`c:A`; `u:thav_adele`] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`m:A ring`; `c:A`] THAV_ADELE_MAP_UNIT) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[COMPLEX_MUL_LID]]);;

(* ========================================================================= *)
(* The class average.                                                        *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The band of the average has finite positive measure; the integrand is     *)
(* measurable.                                                               *)
(* ------------------------------------------------------------------------- *)

let THAV_CLASS_AVERAGE_BAND = prove
 (`!(m:A ring) mu d.
        number_field m /\
        haar_measure (unit_group (adele_ring m)) (idele_topology m) mu /\
        fundamental_domain (principal_ideles m) (ring_mul (adele_ring m))
                           mu d
        ==> d INTER {y | ring_unit (adele_ring m) y /\
                         &1 <= idele_norm m y /\ idele_norm m y <= &2}
            IN measure_finite mu /\
            d INTER {y | ring_unit (adele_ring m) y /\
                         &1 <= idele_norm m y /\ idele_norm m y <= &2}
            IN measure_sets mu /\
            &0 < measure_value mu
                  (d INTER {y | ring_unit (adele_ring m) y /\
                                &1 <= idele_norm m y /\
                                idele_norm m y <= &2}) /\
            measure_carrier
              (restrict_measure mu
                (d INTER {y | ring_unit (adele_ring m) y /\
                              &1 <= idele_norm m y /\
                              idele_norm m y <= &2})) =
            d INTER {y | ring_unit (adele_ring m) y /\
                         &1 <= idele_norm m y /\ idele_norm m y <= &2}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`m:A ring`; `mu:thav_adele measure_space`;
                 `d:thav_adele->bool`; `&1:real`; `&2:real`]
    IDELE_FUNDAMENTAL_DOMAIN_NORM_BAND_POS_FINITE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [ASM_MESON_TAC[MEASURE_FINITE_IMP_SETS]; SIMP_TAC[RESTRICT_MEASURE]]);;

let THAV_CLASS_FUNCTION_CONJ_RATIO_MEASURABLE = prove
 (`!(k:A ring) (m:A ring) s mu J.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\
        s IN group_carrier(galois_group (k,m) I) /\
        ~(!x. x IN ring_carrier m ==> s x = x) /\
        haar_measure (unit_group (adele_ring m)) (idele_topology m) mu /\
        theta_class_function (k,m) J
        ==> measure_measurable mu (\y. J(idele_conj_ratio m s y))`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC THAV_RADON_MEASURE_MEASURABLE_CONTINUOUS THEN
  EXISTS_TAC `idele_topology (m:A ring)` THEN CONJ_TAC THENL
   [ASM_MESON_TAC[haar_measure]; ALL_TAC] THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`; `s:A->A`; `J:thav_adele->complex`]
    THAV_CLASS_FUNCTION_CONJ_RATIO) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* THETA_CLASS_AVERAGE_INTEGRABLE.                                           *)
(* ------------------------------------------------------------------------- *)

let THETA_CLASS_AVERAGE_INTEGRABLE = prove
 (`!(k:A ring) (m:A ring) s mu d J.
   number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
   extension_degree (k,m) I = 2 /\
   s IN group_carrier(galois_group (k,m) I) /\
   ~(!x. x IN ring_carrier m ==> s x = x) /\
   haar_measure (unit_group (adele_ring m)) (idele_topology m) mu /\
   fundamental_domain (principal_ideles m) (ring_mul (adele_ring m)) mu d /\
   theta_class_function (k,m) J
   ==> measure_integrable
        (restrict_measure mu
          (d INTER {y | ring_unit (adele_ring m) y /\
                        &1 <= idele_norm m y /\ idele_norm m y <= &2}))
        (\y. J(idele_conj_ratio m s y))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`; `J:thav_adele->complex`]
    THAV_CLASS_FUNCTION_BOUNDED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `b:real`) THEN
  MATCH_MP_TAC THAV_MEASURE_INTEGRABLE_RESTRICT_BOUNDED THEN
  EXISTS_TAC `b:real` THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[THAV_CLASS_AVERAGE_BAND];
    MATCH_MP_TAC THAV_CLASS_FUNCTION_CONJ_RATIO_MEASURABLE THEN
    EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `y:thav_adele` THEN REWRITE_TAC[IN_INTER; IN_ELIM_THM] THEN
    STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    MATCH_MP_TAC IDELE_CONJ_RATIO_NORM_ONE THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The average depends only on the values on the ideles of norm 1; it is     *)
(* additive and complex linear on the class functions; the average of a      *)
(* constant.                                                                 *)
(* ------------------------------------------------------------------------- *)

let THAV_CLASS_AVERAGE_EQ = prove
 (`!(k:A ring) (m:A ring) s mu d J1 J2.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\
        s IN group_carrier(galois_group (k,m) I) /\
        ~(!x. x IN ring_carrier m ==> s x = x) /\
        haar_measure (unit_group (adele_ring m)) (idele_topology m) mu /\
        fundamental_domain (principal_ideles m) (ring_mul (adele_ring m))
                           mu d /\
        (!u. ring_unit (adele_ring m) u /\
             idelic_norm (k,m) I u = ring_1(adele_ring k)
             ==> J1 u = J2 u)
        ==> theta_class_average m s mu d J1 =
            theta_class_average m s mu d J2`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[theta_class_average] THEN
  MATCH_MP_TAC THAV_MEASURE_INTEGRAL_RESTRICT_EQ THEN CONJ_TAC THENL
   [ASM_SMT_TAC[THAV_CLASS_AVERAGE_BAND]; ALL_TAC] THEN
  X_GEN_TAC `y:thav_adele` THEN REWRITE_TAC[IN_INTER; IN_ELIM_THM] THEN
  STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  MATCH_MP_TAC IDELE_CONJ_RATIO_NORM_ONE THEN ASM_REWRITE_TAC[]);;

let THAV_CLASS_AVERAGE_SUB = prove
 (`!(k:A ring) (m:A ring) s mu d J1 J2.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\
        s IN group_carrier(galois_group (k,m) I) /\
        ~(!x. x IN ring_carrier m ==> s x = x) /\
        haar_measure (unit_group (adele_ring m)) (idele_topology m) mu /\
        fundamental_domain (principal_ideles m) (ring_mul (adele_ring m))
                           mu d /\
        theta_class_function (k,m) J1 /\ theta_class_function (k,m) J2
        ==> theta_class_average m s mu d (\u. J1 u - J2 u) =
            theta_class_average m s mu d J1 -
            theta_class_average m s mu d J2`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[theta_class_average] THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`; `s:A->A`;
                `mu:thav_adele measure_space`; `d:thav_adele->bool`;
                `J2:thav_adele->complex`]
    THETA_CLASS_AVERAGE_INTEGRABLE) THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`; `s:A->A`;
                `mu:thav_adele measure_space`; `d:thav_adele->bool`;
                `J1:thav_adele->complex`]
    THETA_CLASS_AVERAGE_INTEGRABLE) THEN
  ASM_REWRITE_TAC[IMP_IMP] THEN
  DISCH_THEN(MP_TAC o MATCH_MP MEASURE_INTEGRAL_SUB) THEN
  REWRITE_TAC[] THEN SIMP_TAC[]);;

let THAV_CLASS_AVERAGE_CMUL = prove
 (`!(k:A ring) (m:A ring) s mu d a J.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\
        s IN group_carrier(galois_group (k,m) I) /\
        ~(!x. x IN ring_carrier m ==> s x = x) /\
        haar_measure (unit_group (adele_ring m)) (idele_topology m) mu /\
        fundamental_domain (principal_ideles m) (ring_mul (adele_ring m))
                           mu d /\
        theta_class_function (k,m) J
        ==> theta_class_average m s mu d (\u. a * J u) =
            a * theta_class_average m s mu d J`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[theta_class_average] THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`; `s:A->A`;
                `mu:thav_adele measure_space`; `d:thav_adele->bool`;
                `J:thav_adele->complex`]
    THETA_CLASS_AVERAGE_INTEGRABLE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `a:complex` o
    MATCH_MP MEASURE_INTEGRAL_COMPLEX_LMUL) THEN
  REWRITE_TAC[] THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* THETA_CLASS_AVERAGE_TRANSLATE (corollary A1), the same with u0 on the     *)
(* left, and the case u0 = y0 / s(y0).                                       *)
(* ------------------------------------------------------------------------- *)

let THETA_CLASS_AVERAGE_TRANSLATE = prove
 (`!(k:A ring) (m:A ring) s mu d J u0.
   number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
   extension_degree (k,m) I = 2 /\
   s IN group_carrier(galois_group (k,m) I) /\
   ~(!x. x IN ring_carrier m ==> s x = x) /\
   haar_measure (unit_group (adele_ring m)) (idele_topology m) mu /\
   fundamental_domain (principal_ideles m) (ring_mul (adele_ring m)) mu d /\
   theta_class_function (k,m) J /\
   ring_unit (adele_ring m) u0 /\
   idelic_norm (k,m) I u0 = ring_1(adele_ring k)
   ==> theta_class_average m s mu d (\u. J(ring_mul (adele_ring m) u u0)) =
       theta_class_average m s mu d J`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[theta_class_average] THEN
  FIRST_ASSUM(LABEL_TAC "inv" o CONJUNCT2 o
    GEN_REWRITE_RULE I [theta_class_function]) THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`; `s:A->A`; `J:thav_adele->complex`]
    THAV_CLASS_FUNCTION_CONJ_RATIO) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`; `s:A->A`;
                `mu:thav_adele measure_space`; `J:thav_adele->complex`]
    THAV_CLASS_FUNCTION_CONJ_RATIO_MEASURABLE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`; `s:A->A`]
    IDELE_CONJ_RATIO_NORM_ONE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "q1") THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`; `s:A->A`] IDELE_CONJ_RATIO_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "qmul") THEN
  MP_TAC(SPECL [`m:A ring`; `mu:thav_adele measure_space`;
                `d:thav_adele->bool`] THAV_CLASS_AVERAGE_BAND) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`; `s:A->A`; `u0:thav_adele`]
    IDELIC_NORM_ONE_CONJ_RATIO) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `y0:thav_adele` (X_CHOOSE_THEN `c:A`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC))))) THEN
  MP_TAC(ISPECL
   [`restrict_measure (mu:thav_adele measure_space)
       (d INTER {y | ring_unit (adele_ring (m:A ring)) y /\
                     &1 <= idele_norm m y /\ idele_norm m y <= &2})`;
    `\y. (J:thav_adele->complex)
           (ring_mul (adele_ring (m:A ring)) (idele_conj_ratio m s y)
              (ring_mul (adele_ring m) (idele_conj_ratio m s y0)
                                       (adele_map m c)))`;
    `\y. (J:thav_adele->complex)
           (idele_conj_ratio (m:A ring) s (ring_mul (adele_ring m) y y0))`]
   MEASURE_INTEGRAL_EQ_ON) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[IN_INTER; IN_ELIM_THM] THEN
    X_GEN_TAC `y:thav_adele` THEN STRIP_TAC THEN
    MP_TAC(SPECL [`m:A ring`; `c:A`] THAV_ADELE_MAP_UNIT) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_mul (adele_ring (m:A ring)) (idele_conj_ratio m s y)
        (ring_mul (adele_ring m) (idele_conj_ratio m s y0) (adele_map m c)) =
      ring_mul (adele_ring m) (adele_map m c)
        (idele_conj_ratio m s (ring_mul (adele_ring m) y y0))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[] THEN
      SUBGOAL_THEN
       `idele_conj_ratio (m:A ring) s y IN ring_carrier(adele_ring m) /\
        idele_conj_ratio m s y0 IN ring_carrier(adele_ring m) /\
        adele_map m c IN ring_carrier(adele_ring m)`
      STRIP_ASSUME_TAC THENL
       [ASM_SIMP_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
      TRANS_TAC EQ_TRANS
       `ring_mul (adele_ring (m:A ring))
          (ring_mul (adele_ring m) (idele_conj_ratio m s y)
                                   (idele_conj_ratio m s y0))
          (adele_map m c)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RING_MUL_ASSOC THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC RING_MUL_SYM THEN ASM_SIMP_TAC[RING_MUL]];
      USE_THEN "inv" MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_UNIT_MUL]];
    DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `m:A ring`; `mu:thav_adele measure_space`;
    `d:thav_adele->bool`;
    `\y. (J:thav_adele->complex)(idele_conj_ratio (m:A ring) s y)`;
    `y0:thav_adele`; `&1:real`; `&2:real`]
   THAV_QUADRATIC_IDELE_BAND_INTEGRAL_TRANSLATE) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A class function that a translation multiplies by a constant other than 1 *)
(* has average 0; THETA_CLASS_AVERAGE_CHARACTER (corollary A2).              *)
(* ------------------------------------------------------------------------- *)

let THAV_CLASS_AVERAGE_EIGEN = prove
 (`!(k:A ring) (m:A ring) s mu d J u0 a.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\
        s IN group_carrier(galois_group (k,m) I) /\
        ~(!x. x IN ring_carrier m ==> s x = x) /\
        haar_measure (unit_group (adele_ring m)) (idele_topology m) mu /\
        fundamental_domain (principal_ideles m) (ring_mul (adele_ring m))
                           mu d /\
        theta_class_function (k,m) J /\
        ring_unit (adele_ring m) u0 /\
        idelic_norm (k,m) I u0 = ring_1(adele_ring k) /\
        (!u. ring_unit (adele_ring m) u /\
             idelic_norm (k,m) I u = ring_1(adele_ring k)
             ==> J(ring_mul (adele_ring m) u u0) = a * J u) /\
        ~(a = Cx(&1))
        ==> theta_class_average m s mu d J = Cx(&0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`; `s:A->A`;
                `mu:thav_adele measure_space`; `d:thav_adele->bool`;
                `J:thav_adele->complex`; `u0:thav_adele`]
    THETA_CLASS_AVERAGE_TRANSLATE) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`; `s:A->A`;
                `mu:thav_adele measure_space`; `d:thav_adele->bool`;
                `\u. (J:thav_adele->complex)
                       (ring_mul (adele_ring (m:A ring)) u u0)`;
                `\u. a * (J:thav_adele->complex) u`]
    THAV_CLASS_AVERAGE_EQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`; `s:A->A`;
                `mu:thav_adele measure_space`; `d:thav_adele->bool`;
                `a:complex`; `J:thav_adele->complex`]
    THAV_CLASS_AVERAGE_CMUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  UNDISCH_TAC `~(a = Cx(&1))` THEN CONV_TAC COMPLEX_FIELD);;

let THETA_CLASS_AVERAGE_CHARACTER = prove
 (`!(k:A ring) (m:A ring) chi s mu d.
   number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
   extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
   finite_order_hecke_character m chi /\
   s IN group_carrier(galois_group (k,m) I) /\
   ~(!x. x IN ring_carrier m ==> s x = x) /\
   haar_measure (unit_group (adele_ring m)) (idele_topology m) mu /\
   fundamental_domain (principal_ideles m) (ring_mul (adele_ring m)) mu d /\
   (?y. ring_unit (adele_ring m) y /\
        ~(chi(adele_transport (m,m) s y) = chi y))
   ==> theta_class_average m s mu d chi = Cx(&0)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `hecke_character (m:A ring) chi` ASSUME_TAC THENL
   [ASM_SMT_TAC[finite_order_hecke_character]; ALL_TAC] THEN
  SUBGOAL_THEN `theta_class_function (k:A ring,m:A ring) chi`
  ASSUME_TAC THENL
   [MATCH_MP_TAC THAV_CLASS_FUNCTION_HECKE_CHARACTER THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[UNIT_GROUP; IN_ELIM_THM] o
    GEN_REWRITE_RULE I [HECKE_CHARACTER]) THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`; `s:A->A`]
    IDELE_CONJ_RATIO_NORM_ONE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "q1") THEN
  SUBGOAL_THEN
   `ring_unit (adele_ring (m:A ring)) (adele_transport (m,m) s y)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC THAV_ADELE_GALOIS_UNIT THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `I:A->A`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul (adele_ring (m:A ring)) (idele_conj_ratio m s y)
             (adele_transport (m,m) s y) = y`
  (LABEL_TAC "uy") THENL
   [REWRITE_TAC[idele_conj_ratio] THEN
    ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_UNIT_IN_CARRIER; RING_UNIT_INV;
                 RING_MUL_LINV; RING_MUL_RID];
    ALL_TAC] THEN
  ABBREV_TAC `u0:thav_adele = idele_conj_ratio (m:A ring) s y` THEN
  SUBGOAL_THEN
   `ring_unit (adele_ring (m:A ring)) u0 /\
    idelic_norm (k:A ring,m) I u0 = ring_1(adele_ring k)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "u0" THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~(chi(u0:thav_adele) = Cx(&1))` ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC
     `~(chi(adele_transport (m:A ring,m) s y) = (chi y:complex))` THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(chi(y:thav_adele):complex) =
      chi(u0:thav_adele) * chi(adele_transport (m:A ring,m) s y)`
    MP_TAC THENL
     [USE_THEN "uy" (fun th ->
        GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM th]) THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[COMPLEX_MUL_LID] THEN MESON_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC THAV_CLASS_AVERAGE_EIGEN THEN
  MAP_EVERY EXISTS_TAC
   [`k:A ring`; `u0:thav_adele`; `(chi:thav_adele->complex) u0`] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `u:thav_adele` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[] THEN REWRITE_TAC[COMPLEX_MUL_SYM]);;

(* ------------------------------------------------------------------------- *)
(* THETA_CLASS_AVERAGE_BOUND (corollary A3).                                 *)
(* ------------------------------------------------------------------------- *)

let THETA_CLASS_AVERAGE_BOUND = prove
 (`!(k:A ring) (m:A ring) s mu d J b.
   number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
   extension_degree (k,m) I = 2 /\
   s IN group_carrier(galois_group (k,m) I) /\
   ~(!x. x IN ring_carrier m ==> s x = x) /\
   haar_measure (unit_group (adele_ring m)) (idele_topology m) mu /\
   fundamental_domain (principal_ideles m) (ring_mul (adele_ring m)) mu d /\
   theta_class_function (k,m) J /\
   (!u. ring_unit (adele_ring m) u /\
        idelic_norm (k,m) I u = ring_1(adele_ring k)
        ==> norm(J u) <= b)
   ==> norm(theta_class_average m s mu d J) <=
       measure_value mu
        (d INTER {y | ring_unit (adele_ring m) y /\
                      &1 <= idele_norm m y /\ idele_norm m y <= &2}) * b`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[theta_class_average] THEN
  MATCH_MP_TAC THAV_MEASURE_INTEGRAL_RESTRICT_NORM_BOUND THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[THAV_CLASS_AVERAGE_BAND];
    MATCH_MP_TAC THETA_CLASS_AVERAGE_INTEGRABLE THEN
    EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `y:thav_adele` THEN REWRITE_TAC[IN_INTER; IN_ELIM_THM] THEN
    STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    MATCH_MP_TAC IDELE_CONJ_RATIO_NORM_ONE THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Real and nonnegative class functions; THETA_CLASS_AVERAGE_POS (corollary  *)
(* A4).                                                                      *)
(* ------------------------------------------------------------------------- *)

let THETA_CLASS_AVERAGE_POS = prove
 (`!(k:A ring) (m:A ring) s mu d J.
   number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
   extension_degree (k,m) I = 2 /\
   s IN group_carrier(galois_group (k,m) I) /\
   ~(!x. x IN ring_carrier m ==> s x = x) /\
   haar_measure (unit_group (adele_ring m)) (idele_topology m) mu /\
   fundamental_domain (principal_ideles m) (ring_mul (adele_ring m)) mu d /\
   theta_class_function (k,m) J /\
   (!u. ring_unit (adele_ring m) u /\
        idelic_norm (k,m) I u = ring_1(adele_ring k)
        ==> real(J u) /\ &0 <= Re(J u)) /\
   &0 < Re(J(ring_1 (adele_ring m)))
   ==> real(theta_class_average m s mu d J) /\
       &0 < Re(theta_class_average m s mu d J)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[theta_class_average] THEN
  FIRST_X_ASSUM(LABEL_TAC "pos" o REWRITE_RULE[real] o check
   (fun th -> is_forall(concl th) &&
              is_imp(snd(dest_forall(concl th))))) THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`; `s:A->A`; `J:thav_adele->complex`]
    THAV_CLASS_FUNCTION_CONJ_RATIO) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cont")
   (CONJUNCTS_THEN2 (LABEL_TAC "pinv") (K ALL_TAC))) THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`; `s:A->A`]
    IDELE_CONJ_RATIO_NORM_ONE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "q1") THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`; `s:A->A`;
                `mu:thav_adele measure_space`; `d:thav_adele->bool`;
                `J:thav_adele->complex`]
    THETA_CLASS_AVERAGE_INTEGRABLE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "int") THEN
  MP_TAC(SPECL [`m:A ring`; `mu:thav_adele measure_space`;
                `d:thav_adele->bool`] THAV_CLASS_AVERAGE_BAND) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [radon_measure]) THEN
  SUBGOAL_THEN `(d:thav_adele->bool) IN measure_sets mu` ASSUME_TAC THENL
   [ASM_SMT_TAC[fundamental_domain]; ALL_TAC] THEN
  ABBREV_TAC
   `bd = d INTER {y | ring_unit (adele_ring (m:A ring)) y /\
                      &1 <= idele_norm m y /\ idele_norm m y <= &2}` THEN
  (* The components of the integral *)
  MP_TAC(ISPECL
   [`restrict_measure (mu:thav_adele measure_space) bd`;
    `\y. (J:thav_adele->complex)(idele_conj_ratio (m:A ring) s y)`; `1`]
   MEASURE_INTEGRAL_COMPONENT) THEN
  MP_TAC(ISPECL
   [`restrict_measure (mu:thav_adele measure_space) bd`;
    `\y. (J:thav_adele->complex)(idele_conj_ratio (m:A ring) s y)`; `2`]
   MEASURE_INTEGRAL_COMPONENT) THEN
  ASM_REWRITE_TAC[DIMINDEX_2; ARITH; GSYM RE_DEF; GSYM IM_DEF; real] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "iim") SUBST1_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ire") SUBST1_TAC) THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`restrict_measure (mu:thav_adele measure_space) bd`;
      `\y. Im((J:thav_adele->complex)(idele_conj_ratio (m:A ring) s y))`;
      `\y:thav_adele. &0`] MEASURE_REAL_INTEGRAL_EQ_ON) THEN
    ASM_REWRITE_TAC[MEASURE_REAL_INTEGRAL_ZERO] THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    EXPAND_TAC "bd" THEN REWRITE_TAC[IN_INTER; IN_ELIM_THM] THEN
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  (* The open set where the integrand is large *)
  ABBREV_TAC
   `c = Re((J:thav_adele->complex)(ring_1(adele_ring (m:A ring)))) / &2`
  THEN
  SUBGOAL_THEN `&0 < c` ASSUME_TAC THENL
   [EXPAND_TAC "c" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC
   `V = {y | ring_unit (adele_ring (m:A ring)) y /\
             &1 < idele_norm m y /\ idele_norm m y < &2 /\
             c < Re((J:thav_adele->complex)(idele_conj_ratio m s y))}` THEN
  SUBGOAL_THEN `open_in (idele_topology (m:A ring)) V` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `V = {y | y IN topspace(idele_topology (m:A ring)) /\
               idele_norm m y IN real_interval(&1,&2)} INTER
          {y | y IN topspace(idele_topology m) /\
               (J:thav_adele->complex)(idele_conj_ratio m s y) IN
               {z | Re z > c}}`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[TOPSPACE_IDELE_TOPOLOGY] THEN EXPAND_TAC "V" THEN
      REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM; IN_REAL_INTERVAL;
                  real_gt] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC OPEN_IN_INTER THEN CONJ_TAC THEN
    MATCH_MP_TAC OPEN_IN_CONTINUOUS_MAP_PREIMAGE THENL
     [EXISTS_TAC `euclideanreal` THEN
      ASM_SIMP_TAC[CONTINUOUS_MAP_IDELE_NORM; ETA_AX; GSYM REAL_OPEN_IN;
                   REAL_OPEN_REAL_INTERVAL];
      EXISTS_TAC `euclidean:complex topology` THEN
      ASM_REWRITE_TAC[GSYM OPEN_IN; OPEN_HALFSPACE_RE_GT]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(V:thav_adele->bool = {})` ASSUME_TAC THENL
   [MP_TAC(SPECL [`k:A ring`; `m:A ring`; `&3 / &2`]
      THAV_QUADRATIC_IDELE_NORM_SCALE) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
    DISCH_THEN(X_CHOOSE_THEN `z1:thav_adele` STRIP_ASSUME_TAC) THEN
    REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
    EXISTS_TAC `adele_transport (k:A ring,m:A ring) I z1` THEN
    EXPAND_TAC "V" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    MP_TAC(SPECL [`k:A ring`; `m:A ring`; `s:A->A`; `z1:thav_adele`]
      IDELE_CONJ_RATIO_BASECHANGE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN
    EXPAND_TAC "c" THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(V:thav_adele->bool) SUBSET
    {y | ring_unit (adele_ring (m:A ring)) y /\
         &1 <= idele_norm m y /\ idele_norm m y <= &2} /\
    V SUBSET {y | ring_unit (adele_ring m) y}`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "V" THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~measure_null mu (V:thav_adele->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC HAAR_MEASURE_OPEN_POS THEN
    MAP_EVERY EXISTS_TAC
     [`unit_group(adele_ring (m:A ring))`; `idele_topology (m:A ring)`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~measure_null mu ((d:thav_adele->bool) INTER V)`
  ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC `~measure_null mu (V:thav_adele->bool)` THEN
    REWRITE_TAC[] THEN
    MATCH_MP_TAC THAV_FUNDAMENTAL_DOMAIN_INTER_NULL THEN
    MAP_EVERY EXISTS_TAC
     [`unit_group(adele_ring (m:A ring))`; `principal_ideles (m:A ring)`;
      `d:thav_adele->bool`] THEN
    ASM_SIMP_TAC[PRINCIPAL_IDELES_SUBGROUP; COUNTABLE_PRINCIPAL_IDELES;
                 UNIT_GROUP] THEN
    MAP_EVERY X_GEN_TAC [`z:thav_adele`; `x:thav_adele`] THEN
    EXPAND_TAC "V" THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`m:A ring`; `z:thav_adele`]
      THAV_PRINCIPAL_IDELES_UNIT_NORM) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_UNIT_MUL; IDELE_NORM_MUL; REAL_MUL_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(d:thav_adele->bool) INTER V IN measure_finite mu /\
    d INTER V SUBSET bd`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `q /\ (q ==> p) ==> p /\ q`) THEN CONJ_TAC THENL
     [EXPAND_TAC "bd" THEN ASM SET_TAC[]; DISCH_TAC] THEN
    MATCH_MP_TAC MEASURE_FINITE_SUBSET THEN
    EXISTS_TAC `bd:thav_adele->bool` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MEASURE_SETS_INTER THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN MATCH_MP_TAC OPEN_IMP_BOREL_IN THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < measure_value mu ((d:thav_adele->bool) INTER V)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH `&0 <= x /\ ~(x = &0) ==> &0 < x`) THEN
    REWRITE_TAC[MEASURE_VALUE_POS] THEN
    UNDISCH_TAC `~measure_null mu ((d:thav_adele->bool) INTER V)` THEN
    ASM_REWRITE_TAC[measure_null];
    ALL_TAC] THEN
  (* The lower bound of the integral *)
  MATCH_MP_TAC REAL_LTE_TRANS THEN
  EXISTS_TAC `c * measure_value mu ((d:thav_adele->bool) INTER V)` THEN
  ASM_SIMP_TAC[REAL_LT_MUL] THEN
  MP_TAC(ISPECL
   [`restrict_measure (mu:thav_adele measure_space) bd`;
    `(d:thav_adele->bool) INTER V`; `c:real`]
   MEASURE_REAL_INTEGRAL_INDICATOR_CONST) THEN
  ASM_SIMP_TAC[RESTRICT_MEASURE; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
  MATCH_MP_TAC MEASURE_REAL_INTEGRAL_LE_AE THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MEASURE_AE_TRIVIAL THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `x:thav_adele` THEN DISCH_TAC THEN
  SUBGOAL_THEN `ring_unit (adele_ring (m:A ring)) x` ASSUME_TAC THENL
   [UNDISCH_TAC `(x:thav_adele) IN bd` THEN EXPAND_TAC "bd" THEN
    REWRITE_TAC[IN_INTER; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  COND_CASES_TAC THENL
   [UNDISCH_TAC `(x:thav_adele) IN d INTER V` THEN EXPAND_TAC "V" THEN
    REWRITE_TAC[IN_INTER; IN_ELIM_THM] THEN
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Dominated convergence for the average: class functions with a common      *)
(* bound that converge pointwise on the ideles of norm 1                     *)
(* (MEASURE_DOMINATED_CONVERGENCE, FLT/measureconv.ml).                      *)
(* ------------------------------------------------------------------------- *)

remove_type_abbrev "thav_adele";;

the_interface := thetaaverage_saved_interface;;
