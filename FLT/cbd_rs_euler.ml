(* ========================================================================= *)
(* Langlands-Tunnell at 3, the Rankin-Selberg inequality: the local sum of   *)
(* the Rankin-Selberg series and the complex Euler factorization of          *)
(* integrals over the ideles. No definition of FLT/cbd_defs.ml occurs        *)
(* in this file. The unordered products are in                               *)
(* Multivariate/family_sums.ml.                                              *)
(*                                                                           *)
(* PART 1, GENERAL STATEMENTS (nothing of this proof):                       *)
(*   MEASURE_INTEGRABLE_COMPLEX   a complex function is integrable for a     *)
(*                                measure space iff its real and imaginary   *)
(*                                parts are                                  *)
(*   MEASURE_INTEGRAL_RE_IM       real and imaginary part of the integral    *)
(*   MEASURE_REAL_INTEGRABLE_NORM the norm of an integrable complex function *)
(*                                is integrable                              *)
(*   PRODUCT_ADD_1_GE_SUM         1 + sum s f <= product s (1 + f), f >= 0,  *)
(* and                                                                       *)
(* three lemmas CBDRSP_MEASURE_.. that are copies of lemmas of files         *)
(* outside the closure, or small combinations.                               *)
(*                                                                           *)
(* PART 2, the local sum. For sequences with u 0 = 1, u 1 = a,               *)
(* u(r + 1) = a u r - d u(r - 1) and v with (b,e):                           *)
(*   SERIES_HECKE_RECURRENCE_PRODUCT   if the series of u r * v r * x^r has  *)
(*       the sum s, then Q(x) s = 1 - d e x^2 with the polynomial Q of       *)
(*       degree 4 that is the denominator of the Rankin-Selberg factor       *)
(*       (from copies of four lemmas of FLT/mf_rslocal.ml)                   *)
(*   EULER_FACTOR_4_SERIES   for a = al1 + be1, d = al1 be1, b = al2 + be2,  *)
(*       e = al2 be2 with parameters of norm <= 1 and norm x < 1 the series  *)
(*       converges, with sum (1 - al1 be1 al2 be2 x^2) over the product of   *)
(*       the four factors 1 - al_i be_j x. (norm(u r) <= r + 1 from          *)
(*       u(r + 1) = al1 u r + be1^(r + 1); comparison with 4 r^2 norm x^r,   *)
(*       SUMMABLE_POW_MUL_GP of Multivariate/qseries.ml.)                    *)
(*                                                                           *)
(* PART 3, the Euler factorization:                                          *)
(*   UNIT_IDELES_OUTSIDE_INTEGRAL_MUL_CPRODUCT_VALUATION   the complex form  *)
(*       of UNIT_IDELES_OUTSIDE_INTEGRAL_MUL_PRODUCT_VALUATION (FLT/         *)
(*       idelespart3.ml): for a complex function h on the ideles that is     *)
(*       invariant under the uniformizer ideles of a finite set t of primes  *)
(*       outside b and finitely supported complex phv q, the integral over   *)
(*       the units outside b UNION t of h x times the product over t of      *)
(*       phv q (v_q x) is the integral of h over the units outside b times   *)
(*       the product of the sums of the phv q. Proof: one prime at a time,   *)
(*       from the real theorem for real and imaginary parts.                 *)
(*   S_PART_MEASURE_INTEGRAL_MUL_FAMILY_PRODUCT   for f integrable for the   *)
(*       S-part measure and complex phv q (q a nonzero prime outside the     *)
(*       finite set s) with phv q 0 = 1, norms summable over the integers    *)
(*       and bounded finite products of these sums: the function             *)
(*       f(S-part of a) times the product of phv q (v_q a) over the primes   *)
(*       q outside s with v_q a <> 0 is integrable, the unordered product z  *)
(*       of the two-sided sums of the phv q exists, and the integral is the  *)
(*       S-part integral of f times z.                                       *)
(* Proof of the last: the majorant is integrable by the real theorem         *)
(* S_PART_MEASURE_INTEGRAL_MUL_FINPROD_SUP at the norms. Along an            *)
(* exhaustion un n of the primes outside s and with the factors truncated    *)
(* to abs i <= lev n, the approximants are integrable with integral the      *)
(* S-part integral times the product over un n of the truncated sums (the    *)
(* finite theorem); they are dominated by the majorant and at each idele     *)
(* eventually equal to the integrand, so the integrand is measurable         *)
(* (MEASURE_MEASURABLE_POINTWISE_LIMIT, FLT/measurel2hilbert.ml),            *)
(* integrable, and the integrals converge (MEASURE_DOMINATED_CONVERGENCE,    *)
(* FLT/measureconv.ml). The levels lev n >= n are chosen so that the         *)
(* truncated products are within 1/(n + 1) of the products of the full       *)
(* sums, which tend to z (FAMILY_PRODUCTS_SEQUENTIALLY); z exists by         *)
(* FAMILY_PRODUCTS_ABSCONV, since the sum over a finite set of the           *)
(* norm(sum - 1) is at most the product of the sums of norms minus 1.        *)
(*                                                                           *)
(* Loading: FLT/idelespart3.ml first (the big chain), then                   *)
(* FLT/measurel2hilbert.ml (with FLT/measureconv.ml; two files               *)
(* whose other needs are inside that chain), Multivariate/zeta.ml,           *)
(* Multivariate/qseries.ml and Multivariate/family_sums.ml. The numeral      *)
(* priority is pinned after the needs lines and the interface is             *)
(* restored at the end.                                                      *)
(* ========================================================================= *)

let cbd_rs_euler_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/idelespart3.ml";;
type_invention_error := false;;
needs "FLT/measurel2hilbert.ml";;
type_invention_error := false;;
needs "Multivariate/zeta.ml";;
type_invention_error := false;;
needs "Multivariate/qseries.ml";;
type_invention_error := false;;
needs "Multivariate/family_sums.ml";;
type_invention_error := true;;

let cbd_rs_euler_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* PART 1, GENERAL STATEMENTS. Complex-valued integrals on a measure space   *)
(* in terms of their real and imaginary parts, the norm of an integrable     *)
(* complex function, and an inequality between sums and products.            *)
(* ------------------------------------------------------------------------- *)

let MEASURE_INTEGRABLE_COMPLEX = prove
 (`!(m:A measure_space) (f:A->complex).
        measure_integrable m f <=>
        measure_real_integrable m (\x. Re(f x)) /\
        measure_real_integrable m (\x. Im(f x))`,
  REWRITE_TAC[measure_integrable; DIMINDEX_2; FORALL_2; RE_DEF; IM_DEF]);;

let MEASURE_INTEGRAL_RE_IM = prove
 (`!(m:A measure_space) (f:A->complex).
        measure_integrable m f
        ==> Re(measure_integral m f) =
            measure_real_integral m (\x. Re(f x)) /\
            Im(measure_integral m f) =
            measure_real_integral m (\x. Im(f x))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[RE_DEF; IM_DEF] THEN
  ASM_SIMP_TAC[MEASURE_INTEGRAL_COMPONENT; DIMINDEX_2; ARITH]);;

(* The next lemma is MEASURE_INTEGRABLE_IMP_MEASURABLE of                    *)
(* FLT/cuspunfold.ml, which is outside the closure of this file.             *)

let CBDRSP_MEASURE_INTEGRABLE_IMP_MEASURABLE = prove
 (`!(m:A measure_space) (f:A->real^N).
        measure_integrable m f ==> measure_measurable m f`,
  REWRITE_TAC[measure_integrable; MEASURE_MEASURABLE_COMPONENTWISE] THEN
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP MEASURE_REAL_INTEGRABLE_IMP_MEASURABLE) THEN
  REWRITE_TAC[MEASURE_MEASURABLE_REAL] THEN
  DISCH_THEN(MP_TAC o SPEC `t:real`) THEN REWRITE_TAC[]);;

let MEASURE_REAL_INTEGRABLE_NORM = prove
 (`!(m:A measure_space) (f:A->complex).
        measure_integrable m f
        ==> measure_real_integrable m (\x. norm(f x))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [MEASURE_INTEGRABLE_COMPLEX]) THEN
  MP_TAC(ISPECL
   [`m:A measure_space`; `\x:A. norm((f:A->complex) x)`;
    `\x:A. abs(Re((f:A->complex) x)) + abs(Im(f x))`]
   MEASURE_REAL_INTEGRABLE_POS_MONO) THEN
  REWRITE_TAC[NORM_POS_LE; COMPLEX_NORM_LE_RE_IM] THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN CONJ_TAC THENL
   [SUBGOAL_THEN
     `lift o (\x:A. norm((f:A->complex) x)) = (lift o norm) o f`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC MEASURE_MEASURABLE_COMPOSE_CONTINUOUS THEN
    REWRITE_TAC[CONTINUOUS_AT_LIFT_NORM] THEN
    MATCH_MP_TAC CBDRSP_MEASURE_INTEGRABLE_IMP_MEASURABLE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_real_integrable m (\x:A. abs(Re((f:A->complex) x))) /\
    measure_real_integrable m (\x:A. abs(Im((f:A->complex) x)))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC
       `measure_real_integrable m (\x:A. Re((f:A->complex) x))`;
      UNDISCH_TAC
       `measure_real_integrable m (\x:A. Im((f:A->complex) x))`] THEN
    GEN_REWRITE_TAC LAND_CONV [MEASURE_REAL_INTEGRABLE_ABS_EQ] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`m:A measure_space`; `\x:A. abs(Re((f:A->complex) x))`;
    `\x:A. abs(Im((f:A->complex) x))`] MEASURE_REAL_INTEGRAL_ADD) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

(* The next lemma is MEASURE_INTEGRABLE_DOMINATED of FLT/torusfe.ml,         *)
(* which is outside the closure of this file.                                *)

let CBDRSP_MEASURE_INTEGRABLE_DOMINATED = prove
 (`!(m:A measure_space) (f:A->real^N) h.
        measure_measurable m f /\ measure_real_integrable m h /\
        (!x. x IN measure_carrier m ==> norm(f x) <= h x)
        ==> measure_integrable m f`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[measure_integrable] THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  MATCH_MP_TAC MEASURE_REAL_INTEGRABLE_COMPONENT_NORM THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [SUBGOAL_THEN `lift o (\x. (f:A->real^N) x$i) = (\y. lift(y$i)) o f`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC MEASURE_MEASURABLE_COMPOSE_CONTINUOUS THEN
    ASM_SIMP_TAC[CONTINUOUS_AT_LIFT_COMPONENT];
    SUBGOAL_THEN `measure_measurable m (lift o (\x. norm((f:A->real^N) x)))`
    ASSUME_TAC THENL
     [SUBGOAL_THEN `lift o (\x. norm((f:A->real^N) x)) = (lift o norm) o f`
      SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC MEASURE_MEASURABLE_COMPOSE_CONTINUOUS THEN
      ASM_REWRITE_TAC[CONTINUOUS_AT_LIFT_NORM];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`m:A measure_space`; `\x. norm((f:A->real^N) x)`;
                   `h:A->real`] MEASURE_REAL_INTEGRABLE_POS_MONO) THEN
    ASM_SIMP_TAC[NORM_POS_LE]]);;

let CBDRSP_MEASURE_INTEGRAL_ADD_LMUL = prove
 (`!(m:A measure_space) (f1:A->complex) f2 c.
        measure_integrable m f1 /\ measure_integrable m f2
        ==> measure_integrable m (\x. f1 x + c * f2 x) /\
            measure_integral m (\x. f1 x + c * f2 x) =
            measure_integral m f1 + c * measure_integral m f2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`m:A measure_space`; `f2:A->complex`; `c:complex`]
    MEASURE_INTEGRAL_COMPLEX_LMUL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`m:A measure_space`; `f1:A->complex`;
                 `\x:A. c * (f2:A->complex) x`] MEASURE_INTEGRAL_ADD) THEN
  ASM_REWRITE_TAC[]);;

let PRODUCT_ADD_1_GE_SUM = prove
 (`!(f:A->real) s.
        FINITE s /\ (!x. x IN s ==> &0 <= f x)
        ==> &1 + sum s f <= product s (\x. &1 + f x)`,
  GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[SUM_CLAUSES; PRODUCT_CLAUSES; FORALL_IN_INSERT; REAL_ADD_RID;
           REAL_LE_REFL] THEN
  MAP_EVERY X_GEN_TAC [`a:A`; `s:A->bool`] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 <= sum s (f:A->real)` ASSUME_TAC THENL
   [MATCH_MP_TAC SUM_POS_LE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `(&1 + (f:A->real) a) * (&1 + sum s f)` THEN CONJ_TAC THENL
   [MP_TAC(SPECL [`(f:A->real) a`; `sum s (f:A->real)`] REAL_LE_MUL) THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
    ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* PART 2, the algebra. The product of two sequences with second-order       *)
(* recurrences satisfies a fourth-order recurrence, and its generating       *)
(* function is rational. The first four lemmas are copies of PRODREC_STEP,   *)
(* SUMS_SHIFT1, GENFUN_REC4 and GENFUN_PRODREC of FLT/mf_rslocal.ml          *)
(* (which is outside the closure of this file), with other variable names.   *)
(* ------------------------------------------------------------------------- *)

let CBDRSP_PRODREC_STEP = prove
 (`!(u:num->complex) (v:num->complex) a b e e' r.
        (!r. u(r + 2) = a * u(r + 1) - e * u r) /\
        (!r. v(r + 2) = b * v(r + 1) - e' * v r)
        ==> u(r + 4) * v(r + 4) =
            (a * b) * (u(r + 3) * v(r + 3)) -
            (e' * a pow 2 + e * b pow 2 - Cx(&2) * e * e') *
            (u(r + 2) * v(r + 2)) +
            (e * e' * a * b) * (u(r + 1) * v(r + 1)) -
            (e pow 2 * e' pow 2) * (u r * v r)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY (fun t ->
    MP_TAC(SPEC t (ASSUME
      `!r. (u:num->complex)(r + 2) = a * u(r + 1) - e * u r`)) THEN
    MP_TAC(SPEC t (ASSUME
      `!r. (v:num->complex)(r + 2) = b * v(r + 1) - e' * v r`)))
   [`r:num`; `r + 1`; `r + 2`] THEN
  REWRITE_TAC[ARITH_RULE `(r + 1) + 2 = r + 3 /\ (r + 1) + 1 = r + 2 /\
                          (r + 2) + 2 = r + 4 /\ (r + 2) + 1 = r + 3`] THEN
  REPEAT(DISCH_THEN SUBST1_TAC) THEN CONV_TAC COMPLEX_RING);;

let CBDRSP_SUMS_SHIFT1 = prove
 (`!(f:num->complex) l.
        (f sums l) (from 0) ==> ((\r. f(r + 1)) sums (l - f 0)) (from 0)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[SUMS_REINDEX; ADD_CLAUSES] THEN
  MP_TAC(ISPECL [`f:num->complex`; `l:complex`; `0`; `1`] SUMS_OFFSET) THEN
  ASM_REWRITE_TAC[ARITH; VSUM_SING_NUMSEG]);;

let CBDRSP_GENFUN_REC4 = prove
 (`!(w:num->complex) c1 c2 c3 c4 t sm.
        (!r. w(r + 4) =
             c1 * w(r + 3) - c2 * w(r + 2) + c3 * w(r + 1) - c4 * w r) /\
        ((\r. w r * t pow r) sums sm) (from 0)
        ==> (Cx(&1) - c1 * t + c2 * t pow 2 - c3 * t pow 3 + c4 * t pow 4) *
            sm =
            w 0 + (w 1 - c1 * w 0) * t +
            (w 2 - c1 * w 1 + c2 * w 0) * t pow 2 +
            (w 3 - c1 * w 2 + c2 * w 1 - c3 * w 0) * t pow 3`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `wt = \r. (w:num->complex) r * t pow r` THEN
  SUBGOAL_THEN `((wt:num->complex) sums sm) (from 0)` ASSUME_TAC THENL
   [EXPAND_TAC "wt" THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `((\r. (wt:num->complex)(r + 1)) sums (sm - wt 0)) (from 0) /\
    ((\r. wt(r + 2)) sums (sm - wt 0 - wt 1)) (from 0) /\
    ((\r. wt(r + 3)) sums (sm - wt 0 - wt 1 - wt 2)) (from 0) /\
    ((\r. wt(r + 4)) sums (sm - wt 0 - wt 1 - wt 2 - wt 3)) (from 0)`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN
     `((\r. (wt:num->complex)(r + 1)) sums (sm - wt 0)) (from 0)`
    ASSUME_TAC THENL [ASM_SIMP_TAC[CBDRSP_SUMS_SHIFT1]; ALL_TAC] THEN
    SUBGOAL_THEN
     `((\r. (wt:num->complex)(r + 2)) sums (sm - wt 0 - wt 1)) (from 0)`
    ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP CBDRSP_SUMS_SHIFT1) THEN
      REWRITE_TAC[GSYM ADD_ASSOC] THEN CONV_TAC NUM_REDUCE_CONV THEN
      REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `((\r. (wt:num->complex)(r + 3)) sums (sm - wt 0 - wt 1 - wt 2))
      (from 0)`
    ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP CBDRSP_SUMS_SHIFT1) THEN
      REWRITE_TAC[GSYM ADD_ASSOC] THEN CONV_TAC NUM_REDUCE_CONV THEN
      REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP CBDRSP_SUMS_SHIFT1) THEN
    REWRITE_TAC[GSYM ADD_ASSOC] THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `sm - wt 0 - wt 1 - wt 2 - wt 3 =
    ((c1 * t) * (sm - wt 0 - wt 1 - wt 2) -
     (c2 * t pow 2) * (sm - wt 0 - wt 1)) +
    ((c3 * t pow 3) * (sm - (wt:num->complex) 0) - (c4 * t pow 4) * sm)`
  MP_TAC THENL
   [MATCH_MP_TAC SERIES_UNIQUE THEN
    MAP_EVERY EXISTS_TAC [`\r. (wt:num->complex)(r + 4)`; `from 0`] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SUMS_EQ THEN
    EXISTS_TAC
     `\r. ((c1 * t) * (wt:num->complex)(r + 3) -
           (c2 * t pow 2) * wt(r + 2)) +
          ((c3 * t pow 3) * wt(r + 1) - (c4 * t pow 4) * wt r)` THEN
    CONJ_TAC THENL
     [X_GEN_TAC `r:num` THEN DISCH_TAC THEN EXPAND_TAC "wt" THEN
      ASM_REWRITE_TAC[COMPLEX_POW_ADD] THEN CONV_TAC COMPLEX_RING;
      ALL_TAC] THEN
    MATCH_MP_TAC SERIES_ADD THEN CONJ_TAC THEN
    MATCH_MP_TAC SERIES_SUB THEN CONJ_TAC THEN
    MATCH_MP_TAC SERIES_COMPLEX_LMUL THEN ASM_REWRITE_TAC[ETA_AX];
    EXPAND_TAC "wt" THEN CONV_TAC COMPLEX_RING]);;

let CBDRSP_GENFUN_PRODREC = prove
 (`!(u:num->complex) (v:num->complex) a b e e' t sm.
        (!r. u(r + 2) = a * u(r + 1) - e * u r) /\
        (!r. v(r + 2) = b * v(r + 1) - e' * v r) /\
        u 0 = Cx(&1) /\ u 1 = a /\ v 0 = Cx(&1) /\ v 1 = b /\
        ((\r. (u r * v r) * t pow r) sums sm) (from 0)
        ==> (Cx(&1) - (a * b) * t +
             (e' * a pow 2 + e * b pow 2 - Cx(&2) * e * e') * t pow 2 -
             (e * e' * a * b) * t pow 3 + (e pow 2 * e' pow 2) * t pow 4) *
            sm = Cx(&1) - (e * e') * t pow 2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\r. (u:num->complex) r * v r`; `a * b:complex`;
    `e' * a pow 2 + e * b pow 2 - Cx(&2) * e * e'`;
    `e * e' * a * b:complex`;
    `(e:complex) pow 2 * e' pow 2`; `t:complex`; `sm:complex`]
   CBDRSP_GENFUN_REC4) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [GEN_TAC THEN MATCH_MP_TAC CBDRSP_PRODREC_STEP THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPEC `0` (ASSUME
    `!r. (u:num->complex)(r + 2) = a * u(r + 1) - e * u r`)) THEN
  MP_TAC(SPEC `1` (ASSUME
    `!r. (u:num->complex)(r + 2) = a * u(r + 1) - e * u r`)) THEN
  MP_TAC(SPEC `0` (ASSUME
    `!r. (v:num->complex)(r + 2) = b * v(r + 1) - e' * v r`)) THEN
  MP_TAC(SPEC `1` (ASSUME
    `!r. (v:num->complex)(r + 2) = b * v(r + 1) - e' * v r`)) THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_ADD_CONV) THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC COMPLEX_RING);;

let SERIES_HECKE_RECURRENCE_PRODUCT = prove
 (`!u v a d b e x s.
        u 0 = Cx(&1) /\ u 1 = a /\
        (!r. 1 <= r ==> u(r + 1) = a * u r - d * u(r - 1)) /\
        v 0 = Cx(&1) /\ v 1 = b /\
        (!r. 1 <= r ==> v(r + 1) = b * v r - e * v(r - 1)) /\
        ((\r. u r * v r * x pow r) sums s) (from 0)
        ==> (Cx(&1) - a * b * x +
             (a pow 2 * e + b pow 2 * d - Cx(&2) * d * e) * x pow 2 -
             a * b * d * e * x pow 3 + d pow 2 * e pow 2 * x pow 4) * s =
            Cx(&1) - d * e * x pow 2`,
  let lemma = prove
   (`!(u:num->complex) a d.
        (!r. 1 <= r ==> u(r + 1) = a * u r - d * u(r - 1))
        ==> !r. u(r + 2) = a * u(r + 1) - d * u r`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN X_GEN_TAC `r:num` THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `r + 1`) THEN
    REWRITE_TAC[ARITH_RULE `1 <= r + 1`; ARITH_RULE `(r + 1) + 1 = r + 2`;
                ADD_SUB]) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`u:num->complex`; `v:num->complex`; `a:complex`;
                 `b:complex`; `d:complex`; `e:complex`; `x:complex`;
                 `s:complex`] CBDRSP_GENFUN_PRODREC) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[GSYM COMPLEX_MUL_ASSOC] THEN CONJ_TAC THEN
    MATCH_MP_TAC lemma THEN ASM_REWRITE_TAC[];
    CONV_TAC COMPLEX_RING]);;

(* ------------------------------------------------------------------------- *)
(* PART 2 with convergence: for parameters of norm at most 1 the terms u r   *)
(* are bounded by r + 1, the series converges for norm x < 1, and its sum    *)
(* is the Euler factor of degree 4 with its numerator.                       *)
(* ------------------------------------------------------------------------- *)

let EULER_FACTOR_4_SERIES = prove
 (`!u v al1 be1 al2 be2 x.
        norm al1 <= &1 /\ norm be1 <= &1 /\
        norm al2 <= &1 /\ norm be2 <= &1 /\
        norm x < &1 /\
        u 0 = Cx(&1) /\ u 1 = (al1 + be1) /\
        (!r. 1 <= r
             ==> u(r + 1) = (al1 + be1) * u r - (al1 * be1) * u(r - 1)) /\
        v 0 = Cx(&1) /\ v 1 = (al2 + be2) /\
        (!r. 1 <= r
             ==> v(r + 1) = (al2 + be2) * v r - (al2 * be2) * v(r - 1))
        ==> ((\r. u r * v r * x pow r) sums
             (Cx(&1) - al1 * be1 * al2 * be2 * x pow 2) /
             ((Cx(&1) - al1 * al2 * x) * (Cx(&1) - al1 * be2 * x) *
              (Cx(&1) - be1 * al2 * x) * (Cx(&1) - be1 * be2 * x)))
            (from 0)`,
  let lemma1 = prove
   (`!(u:num->complex) al be.
        u 0 = Cx(&1) /\ u 1 = al + be /\
        (!r. 1 <= r ==> u(r + 1) = (al + be) * u r - (al * be) * u(r - 1))
        ==> !r. u(r + 1) = al * u r + be pow (r + 1)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN INDUCT_TAC THENL
     [ASM_REWRITE_TAC[ADD_CLAUSES; COMPLEX_POW_1] THEN
      CONV_TAC COMPLEX_RING;
      FIRST_X_ASSUM(MP_TAC o SPEC `SUC r`) THEN
      REWRITE_TAC[ARITH_RULE `1 <= SUC r`; SUC_SUB1] THEN
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[ADD1] THEN
      ASM_REWRITE_TAC[COMPLEX_POW_ADD; COMPLEX_POW_1] THEN
      CONV_TAC COMPLEX_RING]) in
  let lemma2 = prove
   (`!(u:num->complex) al be.
        norm al <= &1 /\ norm be <= &1 /\
        u 0 = Cx(&1) /\ u 1 = al + be /\
        (!r. 1 <= r ==> u(r + 1) = (al + be) * u r - (al * be) * u(r - 1))
        ==> !r. norm(u r) <= &r + &1`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`u:num->complex`; `al:complex`; `be:complex`] lemma1) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN INDUCT_TAC THENL
     [ASM_REWRITE_TAC[COMPLEX_NORM_CX] THEN REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[ADD1; GSYM REAL_OF_NUM_ADD] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC
     `norm(al * (u:num->complex) r) + norm((be:complex) pow (r + 1))` THEN
    REWRITE_TAC[NORM_TRIANGLE] THEN
    REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_POW] THEN
    SUBGOAL_THEN
     `norm(al:complex) * norm((u:num->complex) r) <= &1 * (&r + &1) /\
      norm(be:complex) pow (r + 1) <= &1`
    MP_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[NORM_POS_LE];
        MATCH_MP_TAC REAL_POW_1_LE THEN ASM_REWRITE_TAC[NORM_POS_LE]];
      REAL_ARITH_TAC]) in
  let lemma3 = prove
   (`!(a:real) (b:real) (c:real).
        &0 <= a /\ a <= &1 /\ &0 <= b /\ b <= &1 /\ &0 <= c /\ c < &1
        ==> a * b * c < &1`,
    REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LET_TRANS THEN
    EXISTS_TAC `&1 * &1 * c` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_LE_REFL]];
      ASM_REAL_ARITH_TAC])
  and lemma4 = prove
   (`!w. norm w < &1 ==> ~(Cx(&1) - w = Cx(&0))`,
    GEN_TAC THEN REWRITE_TAC[COMPLEX_SUB_0] THEN
    GEN_REWRITE_TAC I [GSYM CONTRAPOS_THM] THEN REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[COMPLEX_NORM_CX; REAL_ABS_NUM; REAL_LT_REFL]) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(!r. norm((u:num->complex) r) <= &r + &1) /\
    (!r. norm((v:num->complex) r) <= &r + &1)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC lemma2 THENL
     [MAP_EVERY EXISTS_TAC [`al1:complex`; `be1:complex`];
      MAP_EVERY EXISTS_TAC [`al2:complex`; `be2:complex`]] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `summable (from 0) (\r. (u:num->complex) r * v r * x pow r)`
  MP_TAC THENL
   [MATCH_MP_TAC SERIES_COMPARISON_COMPLEX THEN
    EXISTS_TAC `\n. Cx(&4) * Cx(&n) pow 2 * Cx(norm(x:complex)) pow n` THEN
    REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC SUMMABLE_COMPLEX_LMUL THEN
      MATCH_MP_TAC SUMMABLE_POW_MUL_GP THEN
      ASM_REWRITE_TAC[COMPLEX_NORM_CX; REAL_ABS_NORM];
      X_GEN_TAC `n:num` THEN DISCH_TAC THEN
      REWRITE_TAC[GSYM CX_POW; GSYM CX_MUL; REAL_CX; RE_CX] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN
      CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN
      SIMP_TAC[REAL_POW_LE; REAL_POS; NORM_POS_LE];
      EXISTS_TAC `1` THEN X_GEN_TAC `n:num` THEN STRIP_TAC THEN
      REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_POW; COMPLEX_NORM_CX;
                  REAL_ABS_NUM; REAL_ABS_NORM] THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `(&n + &1) * (&n + &1) * norm(x:complex) pow n` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[NORM_POS_LE] THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC REAL_LE_MUL THEN
          SIMP_TAC[NORM_POS_LE; REAL_POW_LE];
          MATCH_MP_TAC REAL_LE_RMUL THEN
          ASM_SIMP_TAC[REAL_POW_LE; NORM_POS_LE]];
        ALL_TAC] THEN
      SUBGOAL_THEN `&1 <= &n` ASSUME_TAC THENL
       [REWRITE_TAC[REAL_OF_NUM_LE] THEN ASM_ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
      SIMP_TAC[REAL_POW_LE; NORM_POS_LE] THEN
      MP_TAC(SPECL [`&3 * &n + &1`; `&n - &1`] REAL_LE_MUL) THEN
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM SUMS_INFSUM] THEN
  ABBREV_TAC
   `sm = infsum (from 0) (\r. (u:num->complex) r * v r * x pow r)` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `(Cx(&1) - al1 * be1 * al2 * be2 * x pow 2) /
    ((Cx(&1) - al1 * al2 * x) * (Cx(&1) - al1 * be2 * x) *
     (Cx(&1) - be1 * al2 * x) * (Cx(&1) - be1 * be2 * x)) = sm`
   (fun th -> ASM_REWRITE_TAC[th]) THEN
  MP_TAC(ISPECL
   [`u:num->complex`; `v:num->complex`; `al1 + be1:complex`;
    `al1 * be1:complex`; `al2 + be2:complex`; `al2 * be2:complex`;
    `x:complex`; `sm:complex`] SERIES_HECKE_RECURRENCE_PRODUCT) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(COMPLEX_FIELD
   `~(dn = Cx(&0)) /\ p = dn /\ n = n'
    ==> p * sm = n ==> n' / dn = sm`) THEN
  REWRITE_TAC[COMPLEX_ENTIRE; DE_MORGAN_THM] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC lemma4 THEN REWRITE_TAC[COMPLEX_NORM_MUL] THEN
    MATCH_MP_TAC lemma3 THEN ASM_REWRITE_TAC[NORM_POS_LE];
    MATCH_MP_TAC lemma4 THEN REWRITE_TAC[COMPLEX_NORM_MUL] THEN
    MATCH_MP_TAC lemma3 THEN ASM_REWRITE_TAC[NORM_POS_LE];
    MATCH_MP_TAC lemma4 THEN REWRITE_TAC[COMPLEX_NORM_MUL] THEN
    MATCH_MP_TAC lemma3 THEN ASM_REWRITE_TAC[NORM_POS_LE];
    MATCH_MP_TAC lemma4 THEN REWRITE_TAC[COMPLEX_NORM_MUL] THEN
    MATCH_MP_TAC lemma3 THEN ASM_REWRITE_TAC[NORM_POS_LE];
    CONV_TAC COMPLEX_RING;
    CONV_TAC COMPLEX_RING]);;

(* ------------------------------------------------------------------------- *)
(* PART 3. The complex form of                                               *)
(* UNIT_IDELES_OUTSIDE_INTEGRAL_MUL_PRODUCT_VALUATION                        *)
(* (FLT/idelespart3.ml), first for one prime: a real function ph of          *)
(* the valuation at q (from the real theorem for the real and the imaginary  *)
(* part of h), then a complex one (from the real and imaginary part of ps).  *)
(* ------------------------------------------------------------------------- *)

let CBDRSP_SINGLE_REAL = prove
 (`!(k:A ring)
    (m:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))measure_space)
    (h:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
    (ph:int->real) (b:(A->bool)->bool) (q:A->bool).
        number_field k /\
        haar_measure (unit_group(adele_ring k)) (idele_topology k) m /\
        measure_integrable m
          (\x. if x IN unit_ideles_outside k b then h x else Cx(&0)) /\
        prime_ideal (ring_of_integers k) q /\ ~(q = {ring_0 k}) /\
        ~(q IN b) /\ FINITE {n | ~(ph n = &0)} /\
        (!x. ring_unit (adele_ring k) x
             ==> h(ring_mul (adele_ring k) (uniformizer_idele k q) x) = h x)
        ==> measure_integrable m
              (\x. if x IN unit_ideles_outside k (q INSERT b)
                   then h x * Cx(ph(finite_adele_valuation
                                     (ring_of_integers k) q (SND x)))
                   else Cx(&0)) /\
            measure_integral m
              (\x. if x IN unit_ideles_outside k (q INSERT b)
                   then h x * Cx(ph(finite_adele_valuation
                                     (ring_of_integers k) q (SND x)))
                   else Cx(&0)) =
            measure_integral m
              (\x. if x IN unit_ideles_outside k b then h x else Cx(&0)) *
            Cx(sum {n | ~(ph n = &0)} ph)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `measure_real_integrable m
      (\x. if x IN unit_ideles_outside (k:A ring) b then Re(h x) else &0) /\
    measure_real_integrable m
      (\x. if x IN unit_ideles_outside (k:A ring) b then Im(h x) else &0)`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [MEASURE_INTEGRABLE_COMPLEX]) THEN
    REWRITE_TAC[COND_RAND; RE_CX; IM_CX];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `m:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))measure_space`;
    `\x. Re((h:((A->complex)->complex)#
               ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex) x)`;
    `\(p:A->bool). (ph:int->real)`; `b:(A->bool)->bool`]
   UNIT_IDELES_OUTSIDE_INTEGRAL_MUL_PRODUCT_VALUATION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `{q:A->bool}`) THEN
  REWRITE_TAC[FINITE_SING; FORALL_IN_INSERT; NOT_IN_EMPTY; PRODUCT_SING] THEN
  ASM_SIMP_TAC[] THEN
  REWRITE_TAC[SET_RULE `b UNION {q:A->bool} = q INSERT b`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `m:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))measure_space`;
    `\x. Im((h:((A->complex)->complex)#
               ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex) x)`;
    `\(p:A->bool). (ph:int->real)`; `b:(A->bool)->bool`]
   UNIT_IDELES_OUTSIDE_INTEGRAL_MUL_PRODUCT_VALUATION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `{q:A->bool}`) THEN
  REWRITE_TAC[FINITE_SING; FORALL_IN_INSERT; NOT_IN_EMPTY; PRODUCT_SING] THEN
  ASM_SIMP_TAC[] THEN
  REWRITE_TAC[SET_RULE `b UNION {q:A->bool} = q INSERT b`] THEN
  STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [REWRITE_TAC[MEASURE_INTEGRABLE_COMPLEX; COND_RAND; RE_MUL_CX;
                IM_MUL_CX; RE_CX; IM_CX] THEN
    ASM_REWRITE_TAC[];
    DISCH_TAC] THEN
  REWRITE_TAC[COMPLEX_EQ; RE_MUL_CX; IM_MUL_CX] THEN
  ASM_SIMP_TAC[MEASURE_INTEGRAL_RE_IM] THEN
  REWRITE_TAC[COND_RAND; RE_MUL_CX; IM_MUL_CX; RE_CX; IM_CX] THEN
  ASM_REWRITE_TAC[]);;

let CBDRSP_SINGLE = prove
 (`!(k:A ring)
    (m:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))measure_space)
    (h:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
    (ps:int->complex) (b:(A->bool)->bool) (q:A->bool).
        number_field k /\
        haar_measure (unit_group(adele_ring k)) (idele_topology k) m /\
        measure_integrable m
          (\x. if x IN unit_ideles_outside k b then h x else Cx(&0)) /\
        prime_ideal (ring_of_integers k) q /\ ~(q = {ring_0 k}) /\
        ~(q IN b) /\ FINITE {n | ~(ps n = Cx(&0))} /\
        (!x. ring_unit (adele_ring k) x
             ==> h(ring_mul (adele_ring k) (uniformizer_idele k q) x) = h x)
        ==> measure_integrable m
              (\x. if x IN unit_ideles_outside k (q INSERT b)
                   then h x * ps(finite_adele_valuation
                                  (ring_of_integers k) q (SND x))
                   else Cx(&0)) /\
            measure_integral m
              (\x. if x IN unit_ideles_outside k (q INSERT b)
                   then h x * ps(finite_adele_valuation
                                  (ring_of_integers k) q (SND x))
                   else Cx(&0)) =
            measure_integral m
              (\x. if x IN unit_ideles_outside k b then h x else Cx(&0)) *
            vsum {n | ~(ps n = Cx(&0))} ps`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `FINITE {n | ~(Re((ps:int->complex) n) = &0)} /\
    FINITE {n | ~(Im((ps:int->complex) n) = &0)}`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `{n | ~((ps:int->complex) n = Cx(&0))}` THEN
    ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    MESON_TAC[RE_CX; IM_CX];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `m:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))measure_space`;
    `h:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`;
    `\n. Re((ps:int->complex) n)`; `b:(A->bool)->bool`; `q:A->bool`]
   CBDRSP_SINGLE_REAL) THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `m:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))measure_space`;
    `h:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`;
    `\n. Im((ps:int->complex) n)`; `b:(A->bool)->bool`; `q:A->bool`]
   CBDRSP_SINGLE_REAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "im")) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "re")) THEN
  SUBGOAL_THEN
   `(\x. if x IN unit_ideles_outside (k:A ring) (q INSERT b)
         then h x * (ps:int->complex)(finite_adele_valuation
                                 (ring_of_integers k) q (SND x))
         else Cx(&0)) =
    (\x. (if x IN unit_ideles_outside k (q INSERT b)
          then h x * Cx(Re(ps(finite_adele_valuation
                                 (ring_of_integers k) q (SND x))))
          else Cx(&0)) +
         ii * (if x IN unit_ideles_outside k (q INSERT b)
               then h x * Cx(Im(ps(finite_adele_valuation
                                      (ring_of_integers k) q (SND x))))
               else Cx(&0)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN COND_CASES_TAC THEN
    REWRITE_TAC[COMPLEX_MUL_RZERO; COMPLEX_ADD_RID] THEN
    MP_TAC(SPEC
     `(ps:int->complex)(finite_adele_valuation
        (ring_of_integers (k:A ring)) q
        (SND(x:((A->complex)->complex)#
               ((A->bool)->(num->A->bool)#(num->A->bool)->bool))))`
     COMPLEX_EXPAND) THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`m:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))measure_space`;
    `\x. if x IN unit_ideles_outside (k:A ring) (q INSERT b)
         then h x * Cx(Re((ps:int->complex)(finite_adele_valuation
                                 (ring_of_integers k) q (SND x))))
         else Cx(&0)`;
    `\x. if x IN unit_ideles_outside (k:A ring) (q INSERT b)
         then h x * Cx(Im((ps:int->complex)(finite_adele_valuation
                                 (ring_of_integers k) q (SND x))))
         else Cx(&0)`;
    `ii`] CBDRSP_MEASURE_INTEGRAL_ADD_LMUL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[COMPLEX_RING
   `a * Cx x + ii * a * Cx y = a * (Cx x + ii * Cx y)`] THEN
  AP_TERM_TAC THEN
  GEN_REWRITE_TAC RAND_CONV [COMPLEX_EXPAND] THEN
  ASM_SIMP_TAC[RE_VSUM; IM_VSUM] THEN
  BINOP_TAC THENL [ALL_TAC; AP_TERM_TAC] THEN AP_TERM_TAC THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC SUM_SUPERSET THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
  MESON_TAC[RE_CX; IM_CX]);;

(* ------------------------------------------------------------------------- *)
(* The complex form for a finite set t of primes, by induction on t.         *)
(* ------------------------------------------------------------------------- *)

let UNIT_IDELES_OUTSIDE_INTEGRAL_MUL_CPRODUCT_VALUATION = prove
 (`!(k:A ring)
    (m:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))measure_space)
    (h:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
    (phv:(A->bool)->int->complex) (b:(A->bool)->bool).
        number_field k /\
        haar_measure (unit_group(adele_ring k)) (idele_topology k) m /\
        measure_integrable m
          (\x. if x IN unit_ideles_outside k b then h x else Cx(&0))
        ==> !t. FINITE t /\
                (!q. q IN t
                     ==> prime_ideal (ring_of_integers k) q /\
                         ~(q = {ring_0 k}) /\ ~(q IN b) /\
                         FINITE {n | ~(phv q n = Cx(&0))} /\
                         !x. ring_unit (adele_ring k) x
                             ==> h(ring_mul (adele_ring k)
                                    (uniformizer_idele k q) x) = h x)
                ==> measure_integrable m
                      (\x. if x IN unit_ideles_outside k (b UNION t)
                           then h x *
                                cproduct t
                                 (\q. phv q (finite_adele_valuation
                                        (ring_of_integers k) q (SND x)))
                           else Cx(&0)) /\
                    measure_integral m
                      (\x. if x IN unit_ideles_outside k (b UNION t)
                           then h x *
                                cproduct t
                                 (\q. phv q (finite_adele_valuation
                                        (ring_of_integers k) q (SND x)))
                           else Cx(&0)) =
                    measure_integral m
                      (\x. if x IN unit_ideles_outside k b
                           then h x else Cx(&0)) *
                    cproduct t (\q. vsum {n | ~(phv q n = Cx(&0))} (phv q))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[IMP_CONJ] THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  CONJ_TAC THENL
   [REWRITE_TAC[UNION_EMPTY; CPRODUCT_CLAUSES; COMPLEX_MUL_RID] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`p:A->bool`; `t:(A->bool)->bool`] THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
  DISCH_THEN(fun ih ->
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC (LABEL_TAC "tprop")) THEN
    MP_TAC ih) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `p:A->bool`] UNIFORMIZER_IDELE_VALUATION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "uval"))) THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `m:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))measure_space`;
    `\x. (h:((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex) x *
         cproduct t
          (\q. (phv:(A->bool)->int->complex) q
                 (finite_adele_valuation (ring_of_integers (k:A ring)) q
                    (SND x)))`;
    `(phv:(A->bool)->int->complex) p`; `b UNION t:(A->bool)->bool`;
    `p:A->bool`] CBDRSP_SINGLE) THEN
  ASM_REWRITE_TAC[IN_UNION] THEN ANTS_TAC THENL
   [X_GEN_TAC `x:((A->complex)->complex)#
                 ((A->bool)->(num->A->bool)#(num->A->bool)->bool)` THEN
    DISCH_TAC THEN BINOP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC CPRODUCT_EQ THEN X_GEN_TAC `r:A->bool` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN AP_TERM_TAC THEN
    SUBGOAL_THEN `~(r:A->bool = p)` ASSUME_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `~((p:A->bool) IN t)` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REMOVE_THEN "tprop" (MP_TAC o SPEC `r:A->bool`) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `uniformizer_idele (k:A ring) p`;
      `x:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
      `r:A->bool`] IDELE_FINITE_VALUATION_MUL_INV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
    REMOVE_THEN "uval" (MP_TAC o SPEC `r:A->bool`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[INT_ADD_LID];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  SUBGOAL_THEN
   `(\x. if x IN unit_ideles_outside (k:A ring) (b UNION (p INSERT t))
         then h x *
              cproduct (p INSERT t)
               (\q. (phv:(A->bool)->int->complex) q
                      (finite_adele_valuation (ring_of_integers k) q
                         (SND x)))
         else Cx(&0)) =
    (\x. if x IN unit_ideles_outside k (p INSERT (b UNION t))
         then (h x *
               cproduct t
                (\q. phv q (finite_adele_valuation (ring_of_integers k) q
                              (SND x)))) *
              phv p (finite_adele_valuation (ring_of_integers k) p (SND x))
         else Cx(&0))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN
    REWRITE_TAC[SET_RULE
     `b UNION (p INSERT t) = (p:A->bool) INSERT (b UNION t)`] THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN
    ASM_SIMP_TAC[CPRODUCT_CLAUSES] THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[CPRODUCT_CLAUSES] THEN
  REWRITE_TAC[COMPLEX_RING `(a * c) * v:complex = a * v * c`]);;

(* ------------------------------------------------------------------------- *)
(* The complex form of S_PART_MEASURE_REAL_INTEGRAL_PART (FLT/               *)
(* idelespart3.ml): the integral of f for the S-part measure is the          *)
(* integral over the units outside s of f composed with the S-part map.      *)
(* ------------------------------------------------------------------------- *)

let CBDRSP_S_PART_MEASURE_INTEGRAL_PART = prove
 (`!(k:A ring) (s:(A->bool)->bool)
    (m:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))measure_space)
    (f:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex).
        number_field k /\
        haar_measure (unit_group(adele_ring k)) (idele_topology k) m
        ==> (measure_integrable (s_part_measure k s m) f <=>
             measure_integrable m
               (\x. if x IN unit_ideles_outside k s
                    then f(idele_part_at k s x) else Cx(&0))) /\
            measure_integral (s_part_measure k s m) f =
            measure_integral m
              (\x. if x IN unit_ideles_outside k s
                   then f(idele_part_at k s x) else Cx(&0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s:(A->bool)->bool`;
    `m:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))measure_space`;
    `\x. Re((f:((A->complex)->complex)#
               ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex) x)`]
   S_PART_MEASURE_REAL_INTEGRAL_PART) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s:(A->bool)->bool`;
    `m:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))measure_space`;
    `\x. Im((f:((A->complex)->complex)#
               ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex) x)`]
   S_PART_MEASURE_REAL_INTEGRAL_PART) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "iim") (LABEL_TAC "vim")) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ire") (LABEL_TAC "vre")) THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [REWRITE_TAC[MEASURE_INTEGRABLE_COMPLEX; COND_RAND; RE_CX; IM_CX] THEN
    ASM_REWRITE_TAC[];
    DISCH_TAC] THEN
  ASM_CASES_TAC
   `measure_integrable (s_part_measure (k:A ring) s m)
      (f:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)`
  THENL
   [FIRST_X_ASSUM(MP_TAC o check (is_iff o concl)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    REWRITE_TAC[COMPLEX_EQ] THEN ASM_SIMP_TAC[MEASURE_INTEGRAL_RE_IM] THEN
    REWRITE_TAC[COND_RAND; RE_CX; IM_CX] THEN ASM_REWRITE_TAC[];
    FIRST_X_ASSUM(MP_TAC o check (is_iff o concl)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[measure_integral]]);;

(* ------------------------------------------------------------------------- *)
(* Two-sided series: a function ps on the integers whose norms are summable  *)
(* over n >= 0 and over -n, n >= 1, is a summable family (Multivariate/      *)
(* family_sums.ml); its two-sided sum is the limit of the sums over          *)
(* abs i <= t, and if ps 0 = 1 the distance of the sum from 1 is at most     *)
(* the sum of the norms minus 1.                                             *)
(* ------------------------------------------------------------------------- *)

let CBDRSP_TWO_SIDED = prove
 (`!(ps:int->complex).
        real_summable (from 0) (\n. norm(ps(&n))) /\
        real_summable (from 1) (\n. norm(ps(--(&n))))
        ==> family_summable (:int) ps /\
            infsum (from 0) (\n. ps(&n)) + infsum (from 1) (\n. ps(--(&n))) =
            family_sum (:int) ps /\
            real_infsum (from 0) (\n. norm(ps(&n))) +
            real_infsum (from 1) (\n. norm(ps(--(&n)))) =
            drop(family_sum (:int) (\n. lift(norm(ps n))))`,
  GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `family_summable (:int) (ps:int->complex)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ps:int->complex`; `0`; `1`] FAMILY_SUMMABLE_INT) THEN
    MP_TAC(ASSUME
     `real_summable (from 0) (\n. norm((ps:int->complex)(&n)))`) THEN
    MP_TAC(ASSUME
     `real_summable (from 1) (\n. norm((ps:int->complex)(--(&n))))`) THEN
    REWRITE_TAC[REAL_SUMMABLE; o_DEF] THEN SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC FAMILY_SUM_INT THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPEC `\n:int. lift(norm((ps:int->complex) n))` FAMILY_SUM_INT) THEN
  ASM_REWRITE_TAC[FAMILY_SUMMABLE_NORM] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[DROP_ADD] THEN BINOP_TAC THEN
  ASM_SIMP_TAC[REAL_INFSUM; o_DEF]);;

let CBDRSP_TWO_SIDED_LIM = prove
 (`!(ps:int->complex).
        real_summable (from 0) (\n. norm(ps(&n))) /\
        real_summable (from 1) (\n. norm(ps(--(&n))))
        ==> ((\t. vsum {i | abs i <= &t} ps) -->
             infsum (from 0) (\n. ps(&n)) + infsum (from 1) (\n. ps(--(&n))))
            sequentially`,
  GEN_TAC THEN
  DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP CBDRSP_TWO_SIDED) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I
   [GSYM FAMILY_SUMS_FAMILY_SUM]) THEN
  DISCH_THEN(MP_TAC o MATCH_MP FAMILY_SUMS_IMP_SYMMETRIC_SUMS) THEN
  REWRITE_TAC[symmetric_sums; IN_UNIV]);;

let CBDRSP_TWO_SIDED_BOUND = prove
 (`!(ps:int->complex).
        real_summable (from 0) (\n. norm(ps(&n))) /\
        real_summable (from 1) (\n. norm(ps(--(&n)))) /\
        ps(&0) = Cx(&1)
        ==> norm((infsum (from 0) (\n. ps(&n)) +
                  infsum (from 1) (\n. ps(--(&n)))) - Cx(&1)) <=
            (real_infsum (from 0) (\n. norm(ps(&n))) +
             real_infsum (from 1) (\n. norm(ps(--(&n))))) - &1`,
  GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `ps:int->complex` CBDRSP_TWO_SIDED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`(:int)`; `ps:int->complex`; `&0:int`]
    FAMILY_SUM_DELETE) THEN
  MP_TAC(ISPECL [`(:int)`; `\n:int. lift(norm((ps:int->complex) n))`;
                 `&0:int`] FAMILY_SUM_DELETE) THEN
  ASM_REWRITE_TAC[IN_UNIV; FAMILY_SUMMABLE_NORM] THEN
  DISCH_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC
   `drop(family_sum ((:int) DELETE &0)
          (\n. lift(norm((ps:int->complex) n))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC FAMILY_SUM_NORM THEN
    ASM_REWRITE_TAC[FAMILY_SUMMABLE_DELETE];
    ASM_REWRITE_TAC[DROP_SUB; LIFT_DROP; COMPLEX_NORM_CX; REAL_ABS_NUM;
                    REAL_LE_REFL]]);;

(* ------------------------------------------------------------------------- *)
(* The truncation of ps to abs n <= t has finite support, and the sum over   *)
(* its support is the sum of ps over abs i <= t.                             *)
(* ------------------------------------------------------------------------- *)

let CBDRSP_TRUNCATION_SUM = prove
 (`!(ps:int->complex) t.
        FINITE {n | ~((if abs n <= &t then ps n else Cx(&0)) = Cx(&0))} /\
        vsum {n | ~((if abs n <= &t then ps n else Cx(&0)) = Cx(&0))}
             (\n. if abs n <= &t then ps n else Cx(&0)) =
        vsum {i | abs i <= &t} ps`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `{n | ~((if abs n <= &t then (ps:int->complex) n else Cx(&0)) = Cx(&0))}
    SUBSET {i:int | abs i <= &t}`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN GEN_TAC THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{i:int | abs i <= &t}` THEN
    ASM_REWRITE_TAC[FINITE_INT_ABS_LE];
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC
   `vsum {i:int | abs i <= &t}
         (\n. if abs n <= &t then (ps:int->complex) n else Cx(&0))` THEN
  CONJ_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC VSUM_SUPERSET THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[IN_ELIM_THM; COMPLEX_VEC_0] THEN GEN_TAC THEN
    REWRITE_TAC[] THEN CONV_TAC TAUT;
    MATCH_MP_TAC VSUM_EQ THEN SIMP_TAC[IN_ELIM_THM]]);;

(* ------------------------------------------------------------------------- *)
(* For a unit idele x the set of the nonzero primes outside s at which x is  *)
(* not a unit is finite, and x is a unit outside s UNION u exactly when      *)
(* this set is inside u.                                                     *)
(* ------------------------------------------------------------------------- *)

let CBDRSP_UNIT_IDELES_OUTSIDE_SUPPORT = prove
 (`!(k:A ring) (s:(A->bool)->bool)
    (x:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)).
        number_field k /\ ring_unit (adele_ring k) x
        ==> FINITE {q | prime_ideal (ring_of_integers k) q /\
                        ~(q = {ring_0 k}) /\ ~(q IN s) /\
                        ~(finite_adele_valuation (ring_of_integers k) q
                            (SND x) = &0)} /\
            !u. x IN unit_ideles_outside k (s UNION u) <=>
                {q | prime_ideal (ring_of_integers k) q /\
                     ~(q = {ring_0 k}) /\ ~(q IN s) /\
                     ~(finite_adele_valuation (ring_of_integers k) q
                         (SND x) = &0)} SUBSET u`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `x:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`]
   UNIT_IDELES_OUTSIDE_COVER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t0:(A->bool)->bool` STRIP_ASSUME_TAC) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `t0:(A->bool)->bool` THEN
    ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    X_GEN_TAC `q:A->bool` THEN STRIP_TAC THEN
    UNDISCH_TAC `x IN unit_ideles_outside (k:A ring) t0` THEN
    ASM_SIMP_TAC[UNIT_IDELES_OUTSIDE] THEN
    DISCH_THEN(MP_TAC o SPEC `q:A->bool`) THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `u:(A->bool)->bool` THEN ASM_SIMP_TAC[UNIT_IDELES_OUTSIDE] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_UNION] THEN MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The approximants of the integrand at a unit idele x: over a finite set u  *)
(* of primes outside s and with the factors truncated to abs n <= t. If the  *)
(* primes at which x is not a unit are in u and its valuations there are at  *)
(* most t in absolute value, the approximant is the integrand; in any case   *)
(* its norm is at most the majorant.                                         *)
(* ------------------------------------------------------------------------- *)

let CBDRSP_APPROX_EQ = prove
 (`!(k:A ring) (s:(A->bool)->bool)
    (f:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
    (phv:(A->bool)->int->complex) (u:(A->bool)->bool) (t:num)
    (x:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)).
        number_field k /\ ring_unit (adele_ring k) x /\
        (!q. prime_ideal (ring_of_integers k) q /\ ~(q = {ring_0 k}) /\
             ~(q IN s)
             ==> phv q (&0) = Cx(&1)) /\
        (!q. q IN u
             ==> prime_ideal (ring_of_integers k) q /\ ~(q = {ring_0 k}) /\
                 ~(q IN s)) /\
        {q | prime_ideal (ring_of_integers k) q /\ ~(q = {ring_0 k}) /\
             ~(q IN s) /\
             ~(finite_adele_valuation (ring_of_integers k) q (SND x) = &0)}
        SUBSET u /\
        (!q. q IN {q | prime_ideal (ring_of_integers k) q /\
                       ~(q = {ring_0 k}) /\ ~(q IN s) /\
                       ~(finite_adele_valuation (ring_of_integers k) q
                           (SND x) = &0)}
             ==> abs(finite_adele_valuation (ring_of_integers k) q (SND x))
                 <= &t)
        ==> (if x IN unit_ideles_outside k (s UNION u)
             then f(idele_part_at k s x) *
                  cproduct u
                   (\q. if abs(finite_adele_valuation (ring_of_integers k) q
                                 (SND x)) <= &t
                        then phv q (finite_adele_valuation
                                     (ring_of_integers k) q (SND x))
                        else Cx(&0))
             else Cx(&0)) =
            f(idele_part_at k s x) *
            cproduct {q | prime_ideal (ring_of_integers k) q /\
                          ~(q = {ring_0 k}) /\ ~(q IN s) /\
                          ~(finite_adele_valuation (ring_of_integers k) q
                              (SND x) = &0)}
                     (\q. phv q (finite_adele_valuation
                                  (ring_of_integers k) q (SND x)))`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s:(A->bool)->bool`;
    `x:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`]
   CBDRSP_UNIT_IDELES_OUTSIDE_SUPPORT) THEN
  ABBREV_TAC
   `w = {q | prime_ideal (ring_of_integers (k:A ring)) q /\
             ~(q = {ring_0 k}) /\ ~(q IN s) /\
             ~(finite_adele_valuation (ring_of_integers k) q
                 (SND(x:((A->complex)->complex)#
                ((A->bool)->(num->A->bool)#(num->A->bool)->bool))) = &0)}` THEN
  DISCH_THEN(fun th -> STRIP_TAC THEN MP_TAC th) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT2 th]) THEN
  ASM_REWRITE_TAC[] THEN AP_TERM_TAC THEN
  SUBGOAL_THEN
   `!q. prime_ideal (ring_of_integers (k:A ring)) q /\ ~(q = {ring_0 k}) /\
        ~(q IN s) /\ ~(q IN w)
        ==> finite_adele_valuation (ring_of_integers k) q
              (SND(x:((A->complex)->complex)#
                     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))) = &0`
  (LABEL_TAC "w2") THENL
   [EXPAND_TAC "w" THEN REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC
   `cproduct w
     (\q. if abs(finite_adele_valuation (ring_of_integers (k:A ring)) q
                   (SND(x:((A->complex)->complex)#
                      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)))) <= &t
          then (phv:(A->bool)->int->complex) q
                 (finite_adele_valuation (ring_of_integers k) q (SND x))
          else Cx(&0))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CPRODUCT_SUPERSET THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `q:A->bool` THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `prime_ideal (ring_of_integers (k:A ring)) q /\ ~(q = {ring_0 k}) /\
      ~(q IN s)`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    REMOVE_THEN "w2" (MP_TAC o SPEC `q:A->bool`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[INT_ABS_NUM; INT_OF_NUM_LE; LE_0] THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC CPRODUCT_EQ THEN ASM_SIMP_TAC[]]);;

let CBDRSP_APPROX_BOUND = prove
 (`!(k:A ring) (s:(A->bool)->bool)
    (f:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
    (phv:(A->bool)->int->complex) (u:(A->bool)->bool) (t:num)
    (x:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)).
        number_field k /\ ring_unit (adele_ring k) x /\
        (!q. prime_ideal (ring_of_integers k) q /\ ~(q = {ring_0 k}) /\
             ~(q IN s)
             ==> phv q (&0) = Cx(&1)) /\
        FINITE u /\
        (!q. q IN u
             ==> prime_ideal (ring_of_integers k) q /\ ~(q = {ring_0 k}) /\
                 ~(q IN s))
        ==> norm(if x IN unit_ideles_outside k (s UNION u)
                 then f(idele_part_at k s x) *
                      cproduct u
                       (\q. if abs(finite_adele_valuation
                                     (ring_of_integers k) q (SND x)) <= &t
                            then phv q (finite_adele_valuation
                                         (ring_of_integers k) q (SND x))
                            else Cx(&0))
                 else Cx(&0)) <=
            norm(f(idele_part_at k s x)) *
            product {q | prime_ideal (ring_of_integers k) q /\
                         ~(q = {ring_0 k}) /\ ~(q IN s) /\
                         ~(finite_adele_valuation (ring_of_integers k) q
                             (SND x) = &0)}
                    (\q. norm(phv q (finite_adele_valuation
                                      (ring_of_integers k) q (SND x))))`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s:(A->bool)->bool`;
    `x:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`]
   CBDRSP_UNIT_IDELES_OUTSIDE_SUPPORT) THEN
  ABBREV_TAC
   `w = {q | prime_ideal (ring_of_integers (k:A ring)) q /\
             ~(q = {ring_0 k}) /\ ~(q IN s) /\
             ~(finite_adele_valuation (ring_of_integers k) q
                 (SND(x:((A->complex)->complex)#
                ((A->bool)->(num->A->bool)#(num->A->bool)->bool))) = &0)}` THEN
  DISCH_THEN(fun th -> STRIP_TAC THEN MP_TAC th) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (fun th -> REWRITE_TAC[th])) THEN
  SUBGOAL_THEN
   `!q. prime_ideal (ring_of_integers (k:A ring)) q /\ ~(q = {ring_0 k}) /\
        ~(q IN s) /\ ~(q IN w)
        ==> finite_adele_valuation (ring_of_integers k) q
              (SND(x:((A->complex)->complex)#
                     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))) = &0`
  (LABEL_TAC "w2") THENL
   [EXPAND_TAC "w" THEN REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  COND_CASES_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[COMPLEX_NORM_0] THEN MATCH_MP_TAC REAL_LE_MUL THEN
    REWRITE_TAC[NORM_POS_LE] THEN MATCH_MP_TAC PRODUCT_POS_LE THEN
    ASM_REWRITE_TAC[NORM_POS_LE]] THEN
  REWRITE_TAC[COMPLEX_NORM_MUL] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
  REWRITE_TAC[NORM_POS_LE] THEN ASM_SIMP_TAC[NORM_CPRODUCT] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC
   `product w
     (\q. norm(if abs(finite_adele_valuation (ring_of_integers (k:A ring)) q
                        (SND(x:((A->complex)->complex)#
                      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)))) <= &t
               then (phv:(A->bool)->int->complex) q
                      (finite_adele_valuation (ring_of_integers k) q (SND x))
               else Cx(&0)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_EQ_IMP_LE THEN MATCH_MP_TAC PRODUCT_SUPERSET THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `q:A->bool` THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `prime_ideal (ring_of_integers (k:A ring)) q /\ ~(q = {ring_0 k}) /\
      ~(q IN s)`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    REMOVE_THEN "w2" (MP_TAC o SPEC `q:A->bool`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[INT_ABS_NUM; INT_OF_NUM_LE; LE_0] THEN
    ASM_SIMP_TAC[COMPLEX_NORM_CX; REAL_ABS_NUM];
    MATCH_MP_TAC PRODUCT_LE THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `q:A->bool` THEN DISCH_TAC THEN REWRITE_TAC[NORM_POS_LE] THEN
    COND_CASES_TAC THEN
    REWRITE_TAC[REAL_LE_REFL; COMPLEX_NORM_0; NORM_POS_LE]]);;

(* ------------------------------------------------------------------------- *)
(* Families of two-sided series with first term 1: if the finite products    *)
(* of the sums of the norms are bounded, the sums minus 1 are a summable     *)
(* family (so their unordered product exists), and along any exhaustion      *)
(* un of the index set there are truncation levels lev n >= n such that the  *)
(* products over un n of the sums truncated to abs i <= lev n tend to the    *)
(* unordered product.                                                        *)
(* ------------------------------------------------------------------------- *)

let CBDRSP_TWO_SIDED_FAMILY_SUMMABLE = prove
 (`!(t:B->bool) (phv:B->int->complex) b.
        (!q. q IN t
             ==> phv q (&0) = Cx(&1) /\
                 real_summable (from 0) (\n. norm(phv q (&n))) /\
                 real_summable (from 1) (\n. norm(phv q (--(&n))))) /\
        (!u. FINITE u /\ u SUBSET t
             ==> product u
                  (\q. real_infsum (from 0) (\n. norm(phv q (&n))) +
                       real_infsum (from 1) (\n. norm(phv q (--(&n)))))
                 <= b)
        ==> family_summable t
             (\q. (infsum (from 0) (\n. phv q (&n)) +
                   infsum (from 1) (\n. phv q (--(&n)))) - Cx(&1))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "hyp") (LABEL_TAC "bnd")) THEN
  SUBGOAL_THEN
   `!q. q IN t
        ==> norm((infsum (from 0) (\n. (phv:B->int->complex) q (&n)) +
                  infsum (from 1) (\n. phv q (--(&n)))) - Cx(&1)) <=
            (real_infsum (from 0) (\n. norm(phv q (&n))) +
             real_infsum (from 1) (\n. norm(phv q (--(&n))))) - &1`
  (LABEL_TAC "nb") THENL
   [X_GEN_TAC `q:B` THEN DISCH_TAC THEN
    MATCH_MP_TAC CBDRSP_TWO_SIDED_BOUND THEN
    REMOVE_THEN "hyp" (MP_TAC o SPEC `q:B`) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[FAMILY_SUMMABLE_BOUNDED] THEN EXISTS_TAC `b:real` THEN
  X_GEN_TAC `u:B->bool` THEN STRIP_TAC THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC
   `sum u (\q. (real_infsum (from 0)
                 (\n. norm((phv:B->int->complex) q (&n))) +
                real_infsum (from 1) (\n. norm(phv q (--(&n))))) - &1)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_LE THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `q:B` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    USE_THEN "nb" MATCH_MP_TAC THEN UNDISCH_TAC `(q:B) IN u` THEN
    UNDISCH_TAC `(u:B->bool) SUBSET t` THEN SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\q. (real_infsum (from 0)
           (\n. norm((phv:B->int->complex) q (&n))) +
          real_infsum (from 1) (\n. norm(phv q (--(&n))))) - &1`;
    `u:B->bool`] PRODUCT_ADD_1_GE_SUM) THEN
  REWRITE_TAC[REAL_ARITH `&1 + (x - &1) = x`] THEN ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [X_GEN_TAC `q:B` THEN DISCH_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC
     `norm((infsum (from 0) (\n. (phv:B->int->complex) q (&n)) +
            infsum (from 1) (\n. phv q (--(&n)))) - Cx(&1))` THEN
    REWRITE_TAC[NORM_POS_LE] THEN
    USE_THEN "nb" MATCH_MP_TAC THEN UNDISCH_TAC `(q:B) IN u` THEN
    UNDISCH_TAC `(u:B->bool) SUBSET t` THEN SET_TAC[];
    ALL_TAC] THEN
  DISCH_TAC THEN
  MATCH_MP_TAC(REAL_ARITH `!p. &1 + x <= p /\ p <= b ==> x <= b`) THEN
  EXISTS_TAC
   `product u
     (\q. real_infsum (from 0) (\n. norm((phv:B->int->complex) q (&n))) +
          real_infsum (from 1) (\n. norm(phv q (--(&n)))))` THEN
  CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    REMOVE_THEN "bnd" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let CBDRSP_TRUNCATION_LEVELS = prove
 (`!(t:B->bool) (phv:B->int->complex) (un:num->B->bool) z.
        (!q. q IN t
             ==> real_summable (from 0) (\n. norm(phv q (&n))) /\
                 real_summable (from 1) (\n. norm(phv q (--(&n))))) /\
        ((\q. infsum (from 0) (\n. phv q (&n)) +
              infsum (from 1) (\n. phv q (--(&n)))) family_products z) t /\
        (!n. FINITE(un n) /\ un n SUBSET t /\ un n SUBSET un(n + 1)) /\
        (!q. q IN t ==> ?n. q IN un n)
        ==> ?lev. (!n. n <= lev n) /\
                  ((\n. cproduct (un n)
                         (\q. vsum {i | abs i <= &(lev n)} (phv q))) --> z)
                  sequentially`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "hyp")
   (CONJUNCTS_THEN2 (LABEL_TAC "z")
     (CONJUNCTS_THEN2 (LABEL_TAC "un") (LABEL_TAC "cov")))) THEN
  SUBGOAL_THEN
   `!n. ?l. n <= l /\
            dist(cproduct (un n)
                  (\q. vsum {i | abs i <= &l} ((phv:B->int->complex) q)),
                 cproduct (un n)
                  (\q. infsum (from 0) (\n. phv q (&n)) +
                       infsum (from 1) (\n. phv q (--(&n))))) <
            inv(&n + &1)`
  MP_TAC THENL
   [X_GEN_TAC `n:num` THEN
    MP_TAC(ISPECL
     [`sequentially`;
      `\(q:B) (l:num). vsum {i:int | abs i <= &l} ((phv:B->int->complex) q)`;
      `\q:B. infsum (from 0) (\n. (phv:B->int->complex) q (&n)) +
             infsum (from 1) (\n. phv q (--(&n)))`;
      `(un:num->B->bool) n`] LIM_CPRODUCT) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [USE_THEN "un" (fun th -> REWRITE_TAC[th]); ALL_TAC] THEN
      X_GEN_TAC `q:B` THEN DISCH_TAC THEN
      MATCH_MP_TAC CBDRSP_TWO_SIDED_LIM THEN
      USE_THEN "hyp" MATCH_MP_TAC THEN
      USE_THEN "un" (MP_TAC o SPEC `n:num`) THEN
      UNDISCH_TAC `(q:B) IN un (n:num)` THEN SET_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[LIM_SEQUENTIALLY] THEN
    DISCH_THEN(MP_TAC o SPEC `inv(&n + &1)`) THEN
    REWRITE_TAC[REAL_LT_INV_EQ; REAL_ARITH `&0 < &n + &1`] THEN
    DISCH_THEN(X_CHOOSE_TAC `l0:num`) THEN EXISTS_TAC `l0 + n:num` THEN
    REWRITE_TAC[LE_ADDR] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC[LE_ADD];
    ALL_TAC] THEN
  REWRITE_TAC[SKOLEM_THM; FORALL_AND_THM] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `lev:num->num` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "levd")) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`t:B->bool`;
    `\q:B. infsum (from 0) (\n. (phv:B->int->complex) q (&n)) +
           infsum (from 1) (\n. phv q (--(&n)))`;
    `z:complex`; `un:num->B->bool`] FAMILY_PRODUCTS_SEQUENTIALLY) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[LIM_SEQUENTIALLY] THEN DISCH_TAC THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `e / &2`) THEN ASM_REWRITE_TAC[REAL_HALF] THEN
  DISCH_THEN(X_CHOOSE_TAC `n1:num`) THEN
  MP_TAC(SPEC `e / &2` REAL_ARCH_INV) THEN ASM_REWRITE_TAC[REAL_HALF] THEN
  DISCH_THEN(X_CHOOSE_THEN `n2:num` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `n1 + n2:num` THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  MATCH_MP_TAC(NORM_ARITH
   `!y:complex. dist(x,y) < e / &2 /\ dist(y,z) < e / &2
                ==> dist(x,z) < e`) THEN
  EXISTS_TAC
   `cproduct ((un:num->B->bool) n)
     (\q. infsum (from 0) (\n. (phv:B->int->complex) q (&n)) +
          infsum (from 1) (\n. phv q (--(&n))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LT_TRANS THEN EXISTS_TAC `inv(&n + &1)` THEN
    CONJ_TAC THENL
     [USE_THEN "levd" (fun th -> REWRITE_TAC[th]);
      MATCH_MP_TAC REAL_LT_TRANS THEN EXISTS_TAC `inv(&n2)` THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LT_INV2 THEN
      REWRITE_TAC[REAL_OF_NUM_ADD; REAL_OF_NUM_LT] THEN ASM_ARITH_TAC];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* PART 3, the main theorem: the complex Euler factorization of              *)
(* integrals over the ideles.                                                *)
(* ------------------------------------------------------------------------- *)

let S_PART_MEASURE_INTEGRAL_MUL_FAMILY_PRODUCT = prove
 (`!(k:A ring)
    (m:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))measure_space)
    (s:(A->bool)->bool)
    (f:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
    (phv:(A->bool)->int->complex).
        number_field k /\
        haar_measure (unit_group(adele_ring k)) (idele_topology k) m /\
        FINITE s /\
        (!q. q IN s
             ==> prime_ideal (ring_of_integers k) q /\ ~(q = {ring_0 k})) /\
        measure_integrable (s_part_measure k s m) f /\
        (!q. prime_ideal (ring_of_integers k) q /\ ~(q = {ring_0 k}) /\
             ~(q IN s)
             ==> phv q (&0) = Cx(&1) /\
                 real_summable (from 0) (\n. norm(phv q (&n))) /\
                 real_summable (from 1) (\n. norm(phv q (--(&n))))) /\
        (?b. !u. FINITE u /\
                 (!q. q IN u
                      ==> prime_ideal (ring_of_integers k) q /\
                          ~(q = {ring_0 k}) /\ ~(q IN s))
                 ==> product u
                      (\q. (real_infsum (from 0) (\n. norm(phv q (&n))) +
                            real_infsum (from 1)
                             (\n. norm(phv q (--(&n)))))) <= b)
        ==> measure_integrable m
              (\a. f(idele_part_at k s a) *
                   cproduct
                    {q | prime_ideal (ring_of_integers k) q /\
                         ~(q = {ring_0 k}) /\ ~(q IN s) /\
                         ~(finite_adele_valuation (ring_of_integers k) q
                             (SND a) = &0)}
                    (\q. phv q (finite_adele_valuation
                                 (ring_of_integers k) q (SND a)))) /\
            ?z. ((\q. (infsum (from 0) (\n. phv q (&n)) +
                       infsum (from 1) (\n. phv q (--(&n)))))
                 family_products z)
                {q | prime_ideal (ring_of_integers k) q /\
                     ~(q = {ring_0 k}) /\ ~(q IN s)} /\
                measure_integral m
                  (\a. f(idele_part_at k s a) *
                       cproduct
                        {q | prime_ideal (ring_of_integers k) q /\
                             ~(q = {ring_0 k}) /\ ~(q IN s) /\
                             ~(finite_adele_valuation (ring_of_integers k) q
                                 (SND a) = &0)}
                        (\q. phv q (finite_adele_valuation
                                     (ring_of_integers k) q (SND a)))) =
                measure_integral (s_part_measure k s m) f * z`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (n,t) -> LABEL_TAC n t)
     (zip ["nf"; "haar"; "fins"; "sprime"; "fint"; "hyp"; "bnd"]
          (CONJUNCTS th))) THEN
  REMOVE_THEN "bnd" (X_CHOOSE_THEN `b:real` (LABEL_TAC "bnd")) THEN
  SUBGOAL_THEN
   `measure_carrier (m:(((A->complex)->complex)#
              ((A->bool)->(num->A->bool)#(num->A->bool)->bool))measure_space) =
    {x | ring_unit (adele_ring (k:A ring)) x}`
  (LABEL_TAC "car") THENL
   [SUBGOAL_THEN
     `left_invariant_measure (unit_group(adele_ring (k:A ring)))
        (m:(((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool))measure_space)`
    MP_TAC THENL
     [USE_THEN "haar" MP_TAC THEN SIMP_TAC[haar_measure];
      SIMP_TAC[left_invariant_measure; UNIT_GROUP]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!q. prime_ideal (ring_of_integers (k:A ring)) q /\ ~(q = {ring_0 k}) /\
        ~(q IN s)
        ==> (phv:(A->bool)->int->complex) q (&0) = Cx(&1)`
  (LABEL_TAC "ph0") THENL
   [GEN_TAC THEN DISCH_TAC THEN
    USE_THEN "hyp" (MP_TAC o SPEC `q:A->bool`) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?z. ((\q. infsum (from 0) (\n. (phv:(A->bool)->int->complex) q (&n)) +
              infsum (from 1) (\n. phv q (--(&n)))) family_products z)
        {q | prime_ideal (ring_of_integers (k:A ring)) q /\
             ~(q = {ring_0 k}) /\ ~(q IN s)}`
  (X_CHOOSE_THEN `z:complex` (LABEL_TAC "z")) THENL
   [MP_TAC(ISPECL
     [`{q | prime_ideal (ring_of_integers (k:A ring)) q /\
            ~(q = {ring_0 k}) /\ ~(q IN s)}`;
      `\q. infsum (from 0) (\n. (phv:(A->bool)->int->complex) q (&n)) +
           infsum (from 1) (\n. phv q (--(&n)))`]
     FAMILY_PRODUCTS_ABSCONV) THEN
    REWRITE_TAC[] THEN
    ANTS_TAC THENL [ALL_TAC; SMT_TAC[]] THEN
    MATCH_MP_TAC CBDRSP_TWO_SIDED_FAMILY_SUMMABLE THEN
    EXISTS_TAC `b:real` THEN REWRITE_TAC[IN_ELIM_THM; SUBSET] THEN
    CONJ_TAC THENL
     [USE_THEN "hyp" ACCEPT_TAC; USE_THEN "bnd" ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_real_integrable m
     (\a. norm((f:((A->complex)->complex)#
                  ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
                 (idele_part_at k s a)) *
          product
           {q | prime_ideal (ring_of_integers (k:A ring)) q /\
                ~(q = {ring_0 k}) /\ ~(q IN s) /\
                ~(finite_adele_valuation (ring_of_integers k) q
                    (SND a) = &0)}
           (\q. norm((phv:(A->bool)->int->complex) q
                       (finite_adele_valuation
                         (ring_of_integers k) q (SND a)))))`
  (LABEL_TAC "mj") THENL
   [MP_TAC(ISPECL
     [`k:A ring`;
      `m:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))measure_space`;
      `s:(A->bool)->bool`;
      `\a. norm((f:((A->complex)->complex)#
                ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex) a)`;
      `\(q:A->bool) (n:int). norm((phv:(A->bool)->int->complex) q n)`]
     S_PART_MEASURE_INTEGRAL_MUL_FINPROD_SUP) THEN
    REWRITE_TAC[NORM_POS_LE] THEN ANTS_TAC THENL
     [ALL_TAC; SIMP_TAC[]] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC MEASURE_REAL_INTEGRABLE_NORM THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `q:A->bool` THEN STRIP_TAC THEN
      REMOVE_THEN "hyp" (MP_TAC o SPEC `q:A->bool`) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[COMPLEX_NORM_CX; REAL_ABS_NUM];
      EXISTS_TAC `b:real` THEN USE_THEN "bnd" ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?en:num->(A->bool).
        !q. prime_ideal (ring_of_integers (k:A ring)) q /\
            ~(q = {ring_0 k})
            ==> ?i. q = en i`
  (X_CHOOSE_THEN `en:num->(A->bool)` (LABEL_TAC "en")) THENL
   [MP_TAC(ISPEC
     `{q | prime_ideal (ring_of_integers (k:A ring)) q /\
           ~(q = {ring_0 k})}`
     COUNTABLE_AS_IMAGE_SUBSET) THEN
    ASM_SIMP_TAC[COUNTABLE_NONZERO_PRIME_IDEALS] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_IMAGE; IN_UNIV] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?un:num->(A->bool)->bool.
        (!n. FINITE(un n)) /\
        (!n q. q IN un n
               ==> prime_ideal (ring_of_integers (k:A ring)) q /\
                   ~(q = {ring_0 k}) /\ ~(q IN s)) /\
        (!n. un n SUBSET un(n + 1)) /\
        (!q. prime_ideal (ring_of_integers k) q /\ ~(q = {ring_0 k}) /\
             ~(q IN s)
             ==> ?n. q IN un n)`
  (X_CHOOSE_THEN `un:num->(A->bool)->bool`
    (CONJUNCTS_THEN2 (LABEL_TAC "ufin")
      (CONJUNCTS_THEN2 (LABEL_TAC "uok")
        (CONJUNCTS_THEN2 (LABEL_TAC "ustep") (LABEL_TAC "ucov")))))
  THENL
   [EXISTS_TAC
     `\n. {q | (prime_ideal (ring_of_integers (k:A ring)) q /\
                ~(q = {ring_0 k}) /\ ~(q IN s)) /\
               ?i. i <= n /\ q = (en:num->(A->bool)) i}` THEN
    REWRITE_TAC[IN_ELIM_THM; SUBSET] THEN REPEAT CONJ_TAC THENL
     [X_GEN_TAC `n:num` THEN MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `IMAGE (en:num->(A->bool)) (0..n)` THEN
      SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG] THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_IMAGE; IN_NUMSEG; LE_0] THEN
      MESON_TAC[];
      SIMP_TAC[];
      MESON_TAC[ARITH_RULE `i <= n ==> i <= n + 1`];
      X_GEN_TAC `q:A->bool` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      REMOVE_THEN "en" (MP_TAC o SPEC `q:A->bool`) THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[LE_REFL]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i j. i <= j ==> (un:num->(A->bool)->bool) i SUBSET un j`
  (LABEL_TAC "umono") THENL
   [MATCH_MP_TAC TRANSITIVE_STEPWISE_LE THEN
    ASM_REWRITE_TAC[ADD1; SUBSET_REFL] THEN SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s:(A->bool)->bool`;
    `m:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))measure_space`;
    `f:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`]
   CBDRSP_S_PART_MEASURE_INTEGRAL_PART) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "bint")
   (LABEL_TAC "bval" o SYM)) THEN
  SUBGOAL_THEN
   `!q x. prime_ideal (ring_of_integers (k:A ring)) q /\ ~(q = {ring_0 k}) /\
          ~(q IN s) /\ ring_unit (adele_ring k) x
          ==> (f:((A->complex)->complex)#
                 ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
                (idele_part_at k s
                  (ring_mul (adele_ring k) (uniformizer_idele k q) x)) =
              f(idele_part_at k s x)`
  (LABEL_TAC "inv") THENL
   [REPEAT STRIP_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC IDELE_PART_AT_UNIFORMIZER_MUL THEN
    ASM_SIMP_TAC[RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(n:num) (t:num).
          measure_integrable m
           (\x. if x IN unit_ideles_outside (k:A ring) (s UNION un n)
                then (f:((A->complex)->complex)#
                     ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
                       (idele_part_at k s x) *
                     cproduct (un n)
                      (\q. if abs(finite_adele_valuation
                                    (ring_of_integers k) q (SND x)) <= &t
                           then (phv:(A->bool)->int->complex) q
                                  (finite_adele_valuation
                                    (ring_of_integers k) q (SND x))
                           else Cx(&0))
                else Cx(&0)) /\
          measure_integral m
           (\x. if x IN unit_ideles_outside (k:A ring) (s UNION un n)
                then f(idele_part_at k s x) *
                     cproduct (un n)
                      (\q. if abs(finite_adele_valuation
                                    (ring_of_integers k) q (SND x)) <= &t
                           then phv q
                                  (finite_adele_valuation
                                    (ring_of_integers k) q (SND x))
                           else Cx(&0))
                else Cx(&0)) =
          measure_integral (s_part_measure k s m) f *
          cproduct (un n) (\q. vsum {i | abs i <= &t} (phv q))`
  (LABEL_TAC "fin8") THENL
   [REPEAT GEN_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`;
      `m:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))measure_space`;
      `\x. (f:((A->complex)->complex)#
              ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
             (idele_part_at (k:A ring) s x)`;
      `\(q:A->bool) (n:int).
          if abs n <= &t then (phv:(A->bool)->int->complex) q n
          else Cx(&0)`;
      `s:(A->bool)->bool`]
     UNIT_IDELES_OUTSIDE_INTEGRAL_MUL_CPRODUCT_VALUATION) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `(un:num->(A->bool)->bool) n`) THEN
    ASM_REWRITE_TAC[CBDRSP_TRUNCATION_SUM; ETA_AX] THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    X_GEN_TAC `q:A->bool` THEN DISCH_TAC THEN
    USE_THEN "uok" (fun th ->
      FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP th)) THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:((A->complex)->complex)#
                         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)` THEN
    DISCH_TAC THEN USE_THEN "inv" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`{q | prime_ideal (ring_of_integers (k:A ring)) q /\
          ~(q = {ring_0 k}) /\ ~(q IN s)}`;
    `phv:(A->bool)->int->complex`; `un:num->(A->bool)->bool`;
    `z:complex`] CBDRSP_TRUNCATION_LEVELS) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM; SUBSET] THEN REPEAT CONJ_TAC THENL
     [X_GEN_TAC `q:A->bool` THEN DISCH_TAC THEN
      USE_THEN "hyp" (MP_TAC o SPEC `q:A->bool`) THEN ASM_SIMP_TAC[];
      USE_THEN "z" ACCEPT_TAC;
      X_GEN_TAC `n:num` THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "ustep" (MP_TAC o SPEC `n:num`) THEN
      REWRITE_TAC[SUBSET];
      USE_THEN "ucov" ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `lev:num->num`
   (CONJUNCTS_THEN2 (LABEL_TAC "levge") (LABEL_TAC "rlim"))) THEN
  SUBGOAL_THEN
   `!x. ring_unit (adele_ring (k:A ring)) x
        ==> ?n0. !n:num. n0 <= n
                     ==> (if x IN unit_ideles_outside k (s UNION un n)
                          then (f:((A->complex)->complex)#
                     ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
                                 (idele_part_at k s x) *
                               cproduct (un n)
                                (\q. if abs(finite_adele_valuation
                                              (ring_of_integers k) q (SND x))
                                        <= &(lev n)
                                     then (phv:(A->bool)->int->complex) q
                                            (finite_adele_valuation
                                              (ring_of_integers k) q (SND x))
                                     else Cx(&0))
                          else Cx(&0)) =
                         f(idele_part_at k s x) *
                         cproduct
                          {q | prime_ideal (ring_of_integers k) q /\
                               ~(q = {ring_0 k}) /\ ~(q IN s) /\
                               ~(finite_adele_valuation (ring_of_integers k) q
                                   (SND x) = &0)}
                          (\q. phv q (finite_adele_valuation
                                       (ring_of_integers k) q (SND x)))`
  (LABEL_TAC "ev") THENL
   [X_GEN_TAC `x:((A->complex)->complex)#
                 ((A->bool)->(num->A->bool)#(num->A->bool)->bool)` THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `s:(A->bool)->bool`;
      `x:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`]
     CBDRSP_UNIT_IDELES_OUTSIDE_SUPPORT) THEN
    ASM_REWRITE_TAC[] THEN
    ABBREV_TAC
     `w = {q | prime_ideal (ring_of_integers (k:A ring)) q /\
               ~(q = {ring_0 k}) /\ ~(q IN s) /\
               ~(finite_adele_valuation (ring_of_integers k) q
                   (SND(x:((A->complex)->complex)#
                ((A->bool)->(num->A->bool)#(num->A->bool)->bool))) = &0)}` THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    MP_TAC(ISPECL [`un:num->(A->bool)->bool`; `w:(A->bool)->bool`]
      FINITE_SUBSET_INCREASING_SEQUENCE) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [EXPAND_TAC "w" THEN REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC `a:A->bool` THEN STRIP_TAC THEN
      USE_THEN "ucov" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      DISCH_THEN(X_CHOOSE_TAC `n1:num`)] THEN
    MP_TAC(ISPEC
     `IMAGE (\q. finite_adele_valuation (ring_of_integers (k:A ring)) q
                   (SND(x:((A->complex)->complex)#
                         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)))) w`
     FINITE_INT_BOUNDED) THEN
    ASM_SIMP_TAC[FINITE_IMAGE; FORALL_IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_TAC `n2:num`) THEN
    EXISTS_TAC `n1 + n2:num` THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    EXPAND_TAC "w" THEN MATCH_MP_TAC CBDRSP_APPROX_EQ THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
      X_GEN_TAC `q:A->bool` THEN DISCH_TAC THEN
      MATCH_MP_TAC INT_LE_TRANS THEN EXISTS_TAC `&n2:int` THEN
      ASM_SIMP_TAC[INT_OF_NUM_LE] THEN
      MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `n:num` THEN
      ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_integrable m
     (\a. (f:((A->complex)->complex)#
             ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
            (idele_part_at k s a) *
          cproduct
           {q | prime_ideal (ring_of_integers (k:A ring)) q /\
                ~(q = {ring_0 k}) /\ ~(q IN s) /\
                ~(finite_adele_valuation (ring_of_integers k) q
                    (SND a) = &0)}
           (\q. (phv:(A->bool)->int->complex) q
                  (finite_adele_valuation (ring_of_integers k) q (SND a))))`
  (LABEL_TAC "gint") THENL
   [MATCH_MP_TAC CBDRSP_MEASURE_INTEGRABLE_DOMINATED THEN
    EXISTS_TAC
     `\a. norm((f:((A->complex)->complex)#
                  ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
                 (idele_part_at k s a)) *
          product
           {q | prime_ideal (ring_of_integers (k:A ring)) q /\
                ~(q = {ring_0 k}) /\ ~(q IN s) /\
                ~(finite_adele_valuation (ring_of_integers k) q
                    (SND a) = &0)}
           (\q. norm((phv:(A->bool)->int->complex) q
                       (finite_adele_valuation
                         (ring_of_integers k) q (SND a))))` THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
     [MATCH_MP_TAC MEASURE_MEASURABLE_POINTWISE_LIMIT THEN
      EXISTS_TAC
       `\(n:num) x.
              if x IN unit_ideles_outside (k:A ring) (s UNION un n)
              then (f:((A->complex)->complex)#
                     ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
                     (idele_part_at k s x) *
                   cproduct (un n)
                    (\q. if abs(finite_adele_valuation
                                  (ring_of_integers k) q (SND x))
                            <= &((lev:num->num) n)
                         then (phv:(A->bool)->int->complex) q
                                (finite_adele_valuation
                                  (ring_of_integers k) q (SND x))
                         else Cx(&0))
              else Cx(&0)` THEN
      ASM_REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
       [GEN_TAC THEN
        MATCH_MP_TAC CBDRSP_MEASURE_INTEGRABLE_IMP_MEASURABLE THEN
        USE_THEN "fin8" (fun th -> REWRITE_TAC[th]);
        X_GEN_TAC `x:((A->complex)->complex)#
                     ((A->bool)->(num->A->bool)#(num->A->bool)->bool)` THEN
        DISCH_TAC THEN MATCH_MP_TAC LIM_EVENTUALLY THEN
        REWRITE_TAC[EVENTUALLY_SEQUENTIALLY] THEN
        USE_THEN "ev" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      X_GEN_TAC `x:((A->complex)->complex)#
                   ((A->bool)->(num->A->bool)#(num->A->bool)->bool)` THEN
      DISCH_TAC THEN REWRITE_TAC[COMPLEX_NORM_MUL] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[NORM_POS_LE] THEN
      MP_TAC(ISPECL
       [`k:A ring`; `s:(A->bool)->bool`;
        `x:((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`]
       CBDRSP_UNIT_IDELES_OUTSIDE_SUPPORT) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
      ASM_SIMP_TAC[NORM_CPRODUCT; REAL_LE_REFL]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`m:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))measure_space`;
    `\(n:num) x.
           if x IN unit_ideles_outside (k:A ring) (s UNION un n)
           then (f:((A->complex)->complex)#
                   ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
                  (idele_part_at k s x) *
                cproduct (un n)
                 (\q. if abs(finite_adele_valuation
                               (ring_of_integers k) q (SND x))
                         <= &((lev:num->num) n)
                      then (phv:(A->bool)->int->complex) q
                             (finite_adele_valuation
                               (ring_of_integers k) q (SND x))
                      else Cx(&0))
           else Cx(&0)`;
    `\a. (f:((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
           (idele_part_at k s a) *
         cproduct
          {q | prime_ideal (ring_of_integers (k:A ring)) q /\
               ~(q = {ring_0 k}) /\ ~(q IN s) /\
               ~(finite_adele_valuation (ring_of_integers k) q
                   (SND a) = &0)}
          (\q. (phv:(A->bool)->int->complex) q
                 (finite_adele_valuation (ring_of_integers k) q (SND a)))`;
    `\a. norm((f:((A->complex)->complex)#
                 ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
                (idele_part_at k s a)) *
         product
          {q | prime_ideal (ring_of_integers (k:A ring)) q /\
               ~(q = {ring_0 k}) /\ ~(q IN s) /\
               ~(finite_adele_valuation (ring_of_integers k) q
                   (SND a) = &0)}
          (\q. norm((phv:(A->bool)->int->complex) q
                      (finite_adele_valuation
                        (ring_of_integers k) q (SND a))))`]
   MEASURE_DOMINATED_CONVERGENCE) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [GEN_TAC THEN USE_THEN "fin8" (fun th -> REWRITE_TAC[th]);
      USE_THEN "gint" ACCEPT_TAC;
      USE_THEN "mj" ACCEPT_TAC;
      GEN_TAC THEN MATCH_MP_TAC MEASURE_AE_TRIVIAL THEN
      ASM_REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC `x:((A->complex)->complex)#
                   ((A->bool)->(num->A->bool)#(num->A->bool)->bool)` THEN
      DISCH_TAC THEN MATCH_MP_TAC CBDRSP_APPROX_BOUND THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC MEASURE_AE_TRIVIAL THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC `x:((A->complex)->complex)#
                   ((A->bool)->(num->A->bool)#(num->A->bool)->bool)` THEN
      DISCH_TAC THEN MATCH_MP_TAC LIM_EVENTUALLY THEN
      REWRITE_TAC[EVENTUALLY_SEQUENTIALLY] THEN
      USE_THEN "ev" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  USE_THEN "fin8" (fun th -> REWRITE_TAC[th]) THEN DISCH_TAC THEN
  CONJ_TAC THENL [USE_THEN "gint" ACCEPT_TAC; ALL_TAC] THEN
  EXISTS_TAC `z:complex` THEN
  CONJ_TAC THENL [USE_THEN "z" ACCEPT_TAC; ALL_TAC] THEN
  MATCH_MP_TAC(ISPEC `sequentially` LIM_UNIQUE) THEN
  EXISTS_TAC
   `\n. measure_integral (s_part_measure (k:A ring) s m)
          (f:((A->complex)->complex)#
             ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex) *
        cproduct ((un:num->(A->bool)->bool) n)
         (\q. vsum {i | abs i <= &((lev:num->num) n)}
                   ((phv:(A->bool)->int->complex) q))` THEN
  REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY] THEN CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC LIM_COMPLEX_LMUL THEN USE_THEN "rlim" ACCEPT_TAC]);;

the_interface := cbd_rs_euler_saved_interface;;
type_invention_error := cbd_rs_euler_saved_tie;;
