(* ========================================================================= *)
(* Langlands-Tunnell at 3, the Rankin-Selberg inequality: the Eisenstein     *)
(* series cbd_rs_eis of a pair of Gaussian tensors on GL2 of the adeles of a *)
(* number field k near the exponent 1, on a finite union of translates of a  *)
(* Siegel set.                                                               *)
(*                                                                           *)
(*   RS_EIS_BOUND_POLAR       the character is 1 on the ideles: for          *)
(*                            1 < x <= 2 the Eisenstein series minus         *)
(*                            vp * |det gx|^(x-1) / (2x - 2) is at most      *)
(*                            bd * (adelic height of gx)^r on the Siegel     *)
(*                            union, with vp, bd, r independent of gx, x.    *)
(*   RS_EIS_BOUND_NONTRIVIAL  the character is not 1 at some idele: the      *)
(*                            Eisenstein series itself is at most            *)
(*                            bd * (adelic height of gx)^r.                  *)
(*                                                                           *)
(* Route (Tate's splitting of the integral over a fundamental domain dom of  *)
(* the principal ideles at idele norm 1).                                    *)
(*  1. Iwasawa coordinates (RSEB_IWASAWA_FORM, RSEB_IWASAWA_COORDS): every   *)
(*     gx in GL2 of the adeles is N(x0) diag(u1,u2) v with v in the maximal  *)
(*     compact subgroup; then |det gx| = |u1| |u2| and the adelic height is  *)
(*     |u1| / |u2| (ADELE_GL2_IWASAWA, ADELIC_HEIGHT_UPPER_TRIANGULAR_MUL).  *)
(*  2. In these coordinates the theta series at the idele t is the lattice   *)
(*     sum of a pair of Gaussian tensors at (a1 t u1, (a1 x0 + a2) t u2)     *)
(*     (RSEB_THETA_COORD, with the statement of FLT/cbd_rs_lattice.ml        *)
(*     on the action of the maximal compact subgroup).                       *)
(*  3. For 1 < |t| the theta series is small (RS_THETA_BOUND_LARGE, exponent *)
(*     5). For |t| <= 1 the Poisson formula for a                            *)
(*     pair with the terms at (0,0) split off on both sides                  *)
(*     gives the main term vq / (|t|^2 |u1| |u2|), vq real and independent   *)
(*     of the cosets, up to 1 and the dual sum; the dual sum is bounded by   *)
(*     the Fourier majorant and the two lattice sum bounds of                *)
(*     FLT/cbd_rs_lattice.ml                                                 *)
(*     (RSEB_DUAL_BOUND, RSEB_POISSON_SMALL, RSEB_THETA_SMALL).              *)
(*  4. The integral over dom splits accordingly (RSEB_SPLIT): the main term  *)
(*     integrates to vq / (|u1| |u2|) times the integral of                  *)
(*     et(t) |t|^(2x-2) over the part |t| <= 1 of dom, the rest is bounded   *)
(*     by integrals of functions of the idele norm (the norm integral        *)
(*     formula EXISTS_IDELE_FUNDAMENTAL_DOMAIN_NORM_INTEGRAL_EQ_MUL with     *)
(*     the two real integrals of Part 1). This is RSEB_MAIN: a bound         *)
(*     bm * mm^10 when |u1|, |u2| and their inverses are at most mm.         *)
(*  5. On a Siegel union the height is bounded below and |det| is bounded    *)
(*     above and below, so mm can be taken a constant times the height       *)
(*     (RSEB_SIEGEL_COORDS, RSEB_SIEGEL_MAIN).                               *)
(*  6. Trivial character: the integral of |t|^(2x-2) over |t| <= 1 is        *)
(*     vo / (2x - 2). Character not trivial at an idele u: the Eisenstein    *)
(*     series at diag(u,u) gx is cnj(et u) times the one at gx               *)
(*     (RS_EIS_CENTRE); comparing the main lemma at 1 and at                 *)
(*     diag(u,u) bounds the polar term uniformly in x (RSEB_CENTRE_TRICK,    *)
(*     RSEB_POLAR_BOUNDED). No classification of the characters of the       *)
(*     ideles of norm 1 is used.                                             *)
(*                                                                           *)
(* The statements on lattice sums and Poisson summation for pairs of         *)
(* Gaussian tensors are theorems of FLT/cbd_rs_lattice.ml. The file          *)
(* uses RS_THETA_BOUND_LARGE, RS_EIS_INTEGRABLE, RS_EIS_CENTRE               *)
(* (FLT/cbd_rs_eisenstein.ml).                                               *)
(*                                                                           *)
(* Loading: the needs lines below, in this order (FLT/thetasum.ml            *)
(* first); the file pins the numeral priorities after them and restores the  *)
(* interface at its end.                                                     *)
(* ========================================================================= *)

let cbd_rs_eisbound_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/thetasum.ml";;
type_invention_error := false;;
needs "FLT/idelefundomain.ml";;
type_invention_error := false;;
needs "FLT/spectralcarrier.ml";;
type_invention_error := false;;
needs "FLT/cbd_rs_defs.ml";;
type_invention_error := false;;
needs "FLT/cuspspectral.ml";;
type_invention_error := false;;
needs "FLT/adelic_height_compact.ml";;
type_invention_error := false;;
needs "FLT/siegelvolume.ml";;
type_invention_error := false;;
needs "FLT/cbd_rs_lattice.ml";;
(* RS_THETA_BOUND_LARGE, RS_EIS_INTEGRABLE, RS_EIS_CENTRE.                   *)
type_invention_error := false;;
needs "FLT/cbd_rs_eisenstein.ml";;
type_invention_error := true;;

let cbd_rs_eisbound_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* ========================================================================= *)
(* PART 1. GENERAL LEMMAS.                                                   *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Integrals of complex functions against a measure: integrability by        *)
(* domination, the bound of the integral by twice the integral of a real     *)
(* majorant, products of measurable functions, continuous functions on a     *)
(* measurable subset of a space with a Radon measure.                        *)
(* ------------------------------------------------------------------------- *)

let MEASURE_INTEGRABLE_COMPLEX_DOMINATED = prove
 (`!(m:A measure_space) (f:A->complex) (h:A->real).
        measure_measurable m f /\ measure_real_integrable m h /\
        (!x. x IN measure_carrier m ==> norm(f x) <= h x)
        ==> measure_integrable m f`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[measure_integrable] THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  ONCE_REWRITE_TAC[MEASURE_REAL_INTEGRABLE_ABS_EQ] THEN
  SUBGOAL_THEN `measure_measurable m (lift o (\x. (f:A->complex) x$i))`
  ASSUME_TAC THENL
   [UNDISCH_TAC `measure_measurable m (f:A->complex)` THEN
    REWRITE_TAC[MEASURE_MEASURABLE_REAL; MEASURE_MEASURABLE_COMPONENTWISE] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`m:A measure_space`; `\x:A. abs((f:A->complex) x$i)`;
                 `h:A->real`] MEASURE_REAL_INTEGRABLE_POS_MONO) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC MEASURE_MEASURABLE_REAL_ABS THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN REWRITE_TAC[REAL_ABS_POS] THEN
    TRANS_TAC REAL_LE_TRANS `norm((f:A->complex) x)` THEN
    ASM_SIMP_TAC[COMPONENT_LE_NORM]]);;

let MEASURE_INTEGRAL_COMPLEX_NORM_LE = prove
 (`!(m:A measure_space) (f:A->complex) (h:A->real).
        measure_integrable m f /\ measure_real_integrable m h /\
        (!x. x IN measure_carrier m ==> norm(f x) <= h x)
        ==> norm(measure_integral m f) <= &2 * measure_real_integral m h`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!i. 1 <= i /\ i <= 2
                    ==> abs(measure_integral m (f:A->complex)$i) <=
                        measure_real_integral m h` ASSUME_TAC THENL
   [X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`m:A measure_space`; `f:A->complex`; `i:num`]
      MEASURE_INTEGRAL_COMPONENT) THEN
    ASM_REWRITE_TAC[DIMINDEX_2] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`m:A measure_space`; `h:A->real`;
                   `\x:A. (f:A->complex) x$i`] MEASURE_REAL_INTEGRAL_SUB) THEN
    MP_TAC(ISPECL [`m:A measure_space`; `h:A->real`;
                   `\x:A. (f:A->complex) x$i`] MEASURE_REAL_INTEGRAL_ADD) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`m:A measure_space`;
      `\x:A. (h:A->real) x - (f:A->complex) x$i`]
          MEASURE_REAL_INTEGRAL_POS_LE) THEN
    MP_TAC(ISPECL [`m:A measure_space`;
      `\x:A. (h:A->real) x + (f:A->complex) x$i`]
          MEASURE_REAL_INTEGRAL_POS_LE) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `!x:A. x IN measure_carrier m
                        ==> abs((f:A->complex) x$i) <= h x` ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN TRANS_TAC REAL_LE_TRANS `norm((f:A->complex) x)`
      THEN ASM_SIMP_TAC[COMPONENT_LE_NORM];
      ALL_TAC] THEN
    ANTS_TAC THENL
     [REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `x:A`) THEN
      ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
      DISCH_TAC] THEN
    ANTS_TAC THENL
     [REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `x:A`) THEN
      ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
      DISCH_TAC] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS
   `abs(Re(measure_integral m (f:A->complex))) +
    abs(Im(measure_integral m f))` THEN
  REWRITE_TAC[COMPLEX_NORM_LE_RE_IM; RE_DEF; IM_DEF] THEN
  MATCH_MP_TAC(REAL_ARITH `(a:real) <= h /\ b <= h ==> a + b <= &2 * h`) THEN
  ASM_SIMP_TAC[ARITH]);;

let MEASURE_MEASURABLE_COMPLEX_MUL = prove
 (`!(m:A measure_space) (f:A->complex) (h:A->complex).
        measure_measurable m f /\ measure_measurable m h
        ==> measure_measurable m (\x. f x * h x)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\x:A. (f:A->complex) x * (h:A->complex) x) =
    (\z:real^(2,2)finite_sum. fstcart z * sndcart z) o
    (\x. pastecart (f x) (h x))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; FSTCART_PASTECART; SNDCART_PASTECART];
    ALL_TAC] THEN
  MATCH_MP_TAC MEASURE_MEASURABLE_COMPOSE_CONTINUOUS THEN
  ASM_SIMP_TAC[MEASURE_MEASURABLE_PASTECART] THEN GEN_TAC THEN
  MATCH_MP_TAC CONTINUOUS_COMPLEX_MUL THEN
  SIMP_TAC[ETA_AX; LINEAR_CONTINUOUS_AT; LINEAR_FSTCART; LINEAR_SNDCART]);;

let MEASURE_MEASURABLE_RESTRICT_CONTINUOUS_MAP = prove
 (`!(top:A topology) (m:A measure_space) (s:A->bool) (f:A->real^N).
        radon_measure top m /\ s IN measure_sets m /\
        continuous_map (top,euclidean) f
        ==> measure_measurable (restrict_measure m s) f`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[measure_measurable; RESTRICT_MEASURE; IN_ELIM_THM] THEN
  X_GEN_TAC `u:real^N->bool` THEN DISCH_TAC THEN
  CONJ_TAC THENL [ALL_TAC; SET_TAC[]] THEN
  SUBGOAL_THEN
   `{x:A | x IN s /\ (f:A->real^N) x IN u} =
    s INTER {x | x IN topspace top /\ f x IN u}`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`m:A measure_space`; `s:A->bool`]
      MEASURE_SETS_SUBSET_CARRIER) THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(SUBST1_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [radon_measure]) THEN
    SET_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC MEASURE_SETS_INTER THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT1 o CONJUNCT2 o
    GEN_REWRITE_RULE I [radon_measure]) THEN
  MATCH_MP_TAC OPEN_IMP_BOREL_IN THEN
  MATCH_MP_TAC OPEN_IN_CONTINUOUS_MAP_PREIMAGE THEN
  EXISTS_TAC `euclidean:(real^N)topology` THEN
  ASM_REWRITE_TAC[GSYM OPEN_IN]);;

let RSEB_MEASURABLE_CX = prove
 (`!(m:A measure_space) (h:A->real).
        measure_measurable m (lift o h)
        ==> measure_measurable m (\x. Cx(h x))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\x:A. Cx((h:A->real) x)) = (\x:real^1. Cx(drop x)) o (lift o h)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; LIFT_DROP]; ALL_TAC] THEN
  MATCH_MP_TAC MEASURE_MEASURABLE_COMPOSE_CONTINUOUS THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:real^1` THEN
  MP_TAC(ISPECL [`at (y:real^1)`; `\x:real^1. x`] CONTINUOUS_CX_DROP) THEN
  REWRITE_TAC[CONTINUOUS_AT_ID]);;

(* The integral of fa - cq * f2 is bounded by twice the integral of a real   *)
(* majorant cl * hl + cs * hs.                                               *)

let MEASURE_INTEGRAL_COMPLEX_SUB_NORM_LE = prove
 (`!(m:A measure_space) (fa:A->complex) (f2:A->complex) (cq:complex)
    (hl:A->real) (hs:A->real) cl cs.
        measure_integrable m fa /\ measure_integrable m f2 /\
        measure_real_integrable m hl /\ measure_real_integrable m hs /\
        (!x. x IN measure_carrier m
             ==> norm(fa x - cq * f2 x) <= cl * hl x + cs * hs x)
        ==> norm(measure_integral m fa - cq * measure_integral m f2) <=
            &2 * (cl * measure_real_integral m hl +
                  cs * measure_real_integral m hs)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`m:A measure_space`; `f2:A->complex`; `cq:complex`]
    MEASURE_INTEGRAL_COMPLEX_LMUL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`m:A measure_space`; `fa:A->complex`;
                 `\x:A. (cq:complex) * (f2:A->complex) x`]
    MEASURE_INTEGRAL_SUB) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`m:A measure_space`; `hl:A->real`; `cl:real`]
    MEASURE_REAL_INTEGRAL_LMUL) THEN
  MP_TAC(ISPECL [`m:A measure_space`; `hs:A->real`; `cs:real`]
    MEASURE_REAL_INTEGRAL_LMUL) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`m:A measure_space`; `\x:A. (cl:real) * (hl:A->real) x`;
                 `\x:A. (cs:real) * (hs:A->real) x`]
    MEASURE_REAL_INTEGRAL_ADD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`m:A measure_space`;
                 `\x:A. (fa:A->complex) x - (cq:complex) * (f2:A->complex) x`;
                 `\x:A. (cl:real) * (hl:A->real) x +
                        (cs:real) * (hs:A->real) x`]
    MEASURE_INTEGRAL_COMPLEX_NORM_LE) THEN
  ASM_REWRITE_TAC[]);;

let RSEB_INTEGRAL_EQ_ON = prove
 (`!(m:A measure_space) (f:A->real^N) h.
        (!x. x IN measure_carrier m ==> f x = h x)
        ==> measure_integral m f = measure_integral m h`,
  MESON_TAC[MEASURE_INTEGRAL_EQ_ON]);;

(* ------------------------------------------------------------------------- *)
(* Two integrals over the positive reals against dy / y: of y^a cut off at   *)
(* y <= 1 (value 1 / a for a > 0, by the fundamental theorem of calculus on  *)
(* [0,1] with the derivative taken in the interior only) and of              *)
(* y / (1 + y^2) (integrable: the integrand is 1 / (1 + y^2)).               *)
(* ------------------------------------------------------------------------- *)

let HAS_REAL_INTEGRAL_RPOW_CUTOFF_INV = prove
 (`!a. &0 < a
       ==> ((\y. (if y <= &1 then y rpow a else &0) * inv y)
            has_real_integral inv a) {y | &0 < y}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\y:real. inv a * y rpow a`; `\y:real. y rpow (a - &1)`; `&0`; `&1`]
   REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS_INTERIOR) THEN
  REWRITE_TAC[REAL_POS] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC REAL_CONTINUOUS_ON_LMUL THEN
      MATCH_MP_TAC REAL_CONTINUOUS_ON_RPOW THEN
      ASM_SIMP_TAC[REAL_LT_IMP_LE];
      X_GEN_TAC `y:real` THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`y:real`; `a:real`] HAS_REAL_DERIVATIVE_RPOW) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o BETA_RULE o SPEC `inv a:real` o
        MATCH_MP HAS_REAL_DERIVATIVE_LMUL_ATREAL) THEN
      MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      UNDISCH_TAC `&0 < a` THEN CONV_TAC REAL_FIELD];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RPOW_ONE; RPOW_ZERO; REAL_LT_IMP_NZ; REAL_MUL_RID;
               REAL_MUL_RZERO; REAL_SUB_RZERO] THEN
  DISCH_TAC THEN
  ONCE_REWRITE_TAC[GSYM HAS_REAL_INTEGRAL_RESTRICT_UNIV] THEN
  MATCH_MP_TAC HAS_REAL_INTEGRAL_SPIKE THEN
  EXISTS_TAC
   `\y. if y IN real_interval[&0,&1] then y rpow (a - &1) else &0` THEN
  EXISTS_TAC `{&0}` THEN
  ASM_REWRITE_TAC[REAL_NEGLIGIBLE_SING; HAS_REAL_INTEGRAL_RESTRICT_UNIV] THEN
  X_GEN_TAC `y:real` THEN
  REWRITE_TAC[IN_DIFF; IN_UNIV; IN_SING; IN_ELIM_THM; IN_REAL_INTERVAL] THEN
  DISCH_TAC THEN ASM_CASES_TAC `&0 < y` THEN ASM_REWRITE_TAC[] THENL
   [ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[REAL_MUL_LZERO] THEN
    ASM_SIMP_TAC[RPOW_SUB; RPOW_POW; REAL_POW_1; real_div];
    COND_CASES_TAC THEN REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC]);;

let RSEB_INTEGRABLE_MAJORANT = prove
 (`(\y. (y * inv(&1 + y pow 2)) * inv y) real_integrable_on {y | &0 < y}`,
  MATCH_MP_TAC REAL_INTEGRABLE_EQ THEN
  EXISTS_TAC `\y:real. inv(&1 + y pow 2)` THEN CONJ_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN CONV_TAC REAL_FIELD;
    MATCH_MP_TAC REAL_INTEGRABLE_ON_SUBINTERVAL_GEN THEN
    EXISTS_TAC `(:real)` THEN
    REWRITE_TAC[SUBSET_UNIV; is_realinterval; IN_ELIM_THM] THEN
    CONJ_TAC THENL
     [MESON_TAC[HAS_REAL_INTEGRAL_INV_ONE_PLUS_SQUARE;
                HAS_REAL_INTEGRAL_INTEGRABLE];
      REAL_ARITH_TAC]]);;

(* ========================================================================= *)
(* PART 2. THE EISENSTEIN SERIES NEAR THE EXPONENT 1.                        *)
(* ========================================================================= *)

new_type_abbrev("rseb_adele",
 `:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->bool)`);;
new_type_abbrev("rseb_fadele",
 `:(A->bool)->(num->A->bool)#(num->A->bool)->bool`);;

(* Two tactics: membership in the carrier of a ring for an expression built  *)
(* with the ring operations, and nonnegativity of an expression built with   *)
(* sums, products and powers (the conditional rewriting of SIMP_TAC does not *)
(* reach deep enough for the terms of this file).                            *)

let RSEB_CARRIER_TAC =
  REPEAT(FIRST [MATCH_MP_TAC RING_MUL; MATCH_MP_TAC RING_ADD;
                MATCH_MP_TAC RING_NEG; MATCH_MP_TAC RING_SUB; CONJ_TAC]) THEN
  ASM_SIMP_TAC[RING_0; RING_1; RING_INV; RING_UNIT_IN_CARRIER;
               APSB_ADELE_MAP_CARRIER];;

let RSEB_NONNEG_TAC =
  REPEAT(FIRST [MATCH_MP_TAC REAL_LE_ADD; MATCH_MP_TAC REAL_LE_MUL;
                MATCH_MP_TAC REAL_POW_LE;
                GEN_REWRITE_TAC I [REAL_LE_INV_EQ]; CONJ_TAC]) THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_POS; REAL_ABS_POS; NORM_POS_LE;
               IDELE_NORM_POS];;

(* ------------------------------------------------------------------------- *)
(* The two integrals of functions of the idele norm over a fundamental       *)
(* domain of the principal ideles that the splitting needs.                  *)
(* ------------------------------------------------------------------------- *)

let RSEB_NORM_INTEGRALS = prove
 (`!(k:A ring) (mi:rseb_adele measure_space) (dom:rseb_adele->bool).
        number_field k /\
        haar_measure (unit_group(adele_ring k)) (idele_topology k) mi /\
        fundamental_domain (principal_ideles k) (ring_mul (adele_ring k))
                           mi dom
        ==> ?vo. &0 < vo /\
                 measure_real_integrable (restrict_measure mi dom)
                   (\t. idele_norm k t * inv(&1 + idele_norm k t pow 2)) /\
                 &0 <= measure_real_integral (restrict_measure mi dom)
                   (\t. idele_norm k t * inv(&1 + idele_norm k t pow 2)) /\
                 (!a. &0 < a
                      ==> measure_real_integrable (restrict_measure mi dom)
                            (\t. if idele_norm k t <= &1
                                 then idele_norm k t rpow a else &0) /\
                          measure_real_integral (restrict_measure mi dom)
                            (\t. if idele_norm k t <= &1
                                 then idele_norm k t rpow a else &0) =
                          vo * inv a)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `mi:rseb_adele measure_space`; `dom:rseb_adele->bool`]
   EXISTS_IDELE_FUNDAMENTAL_DOMAIN_NORM_INTEGRAL_EQ_MUL) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `vo:real` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "nif")) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `!y. &0 < y ==> &0 <= y * inv(&1 + y pow 2)` ASSUME_TAC THENL
   [X_GEN_TAC `y:real` THEN DISCH_TAC THEN
    MATCH_MP_TAC REAL_LE_MUL THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_LE_INV_EQ] THEN
    MATCH_MP_TAC REAL_LE_ADD THEN
    REWRITE_TAC[REAL_POS; REAL_LE_POW_2];
    ALL_TAC] THEN
  REWRITE_TAC[CONJ_ASSOC] THEN CONJ_TAC THENL
   [REMOVE_THEN "nif" (MP_TAC o SPEC `\y:real. y * inv(&1 + y pow 2)`) THEN
    ASM_REWRITE_TAC[RSEB_INTEGRABLE_MAJORANT] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (fun th -> REWRITE_TAC[th])) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_MUL THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
    MATCH_MP_TAC REAL_INTEGRAL_POS THEN
    REWRITE_TAC[RSEB_INTEGRABLE_MAJORANT; IN_ELIM_THM] THEN
    X_GEN_TAC `y:real` THEN DISCH_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN
    ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LT_IMP_LE];
    X_GEN_TAC `a:real` THEN DISCH_TAC THEN
    REMOVE_THEN "nif" (MP_TAC o SPEC
     `\y:real. if y <= &1 then y rpow a else &0`) THEN
    REWRITE_TAC[] THEN
    MP_TAC(SPEC `a:real` HAS_REAL_INTEGRAL_RPOW_CUTOFF_INV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [X_GEN_TAC `y:real` THEN DISCH_TAC THEN COND_CASES_TAC THEN
        ASM_SIMP_TAC[RPOW_POS_LE; REAL_LT_IMP_LE; REAL_LE_REFL];
        ASM_MESON_TAC[HAS_REAL_INTEGRAL_INTEGRABLE]];
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (fun th -> REWRITE_TAC[th])) THEN
      ASM_REWRITE_TAC[] THEN AP_TERM_TAC THEN
      MATCH_MP_TAC REAL_INTEGRAL_UNIQUE THEN ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* Real inequalities for the two halves of the domain: y is the idele norm   *)
(* of the variable of integration, x the exponent.                           *)
(* ------------------------------------------------------------------------- *)

let RSEB_INV_LE_MAJORANT = prove
 (`!y. &1 < y ==> inv y <= &2 * (y * inv(&1 + y pow 2))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `&0 < y /\ &0 < &1 + y pow 2 /\ &1 + y pow 2 <= &2 * y pow 2`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[REAL_POW_2] THEN
    MP_TAC(ISPECL [`&1`; `y:real`; `&1`; `y:real`] REAL_LE_MUL2) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `inv y = (&1 + y pow 2) * (inv y * inv(&1 + y pow 2)) /\
    &2 * (y * inv(&1 + y pow 2)) =
    (&2 * y pow 2) * (inv y * inv(&1 + y pow 2))`
   (CONJUNCTS_THEN SUBST1_TAC)
  THENL
   [UNDISCH_TAC `&0 < y` THEN UNDISCH_TAC `&0 < &1 + y pow 2` THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC REAL_LE_MUL THEN
  ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LT_IMP_LE]);;

let RSEB_LARGE_REAL = prove
 (`!x y n al0.
        x <= &2 /\ &1 < y /\ &0 <= al0 /\ n <= al0 * y rpow (-- &5)
        ==> n * y rpow (&2 * x) <= (&2 * al0) * (y * inv(&1 + y pow 2))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < y` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `(al0 * y rpow (-- &5)) * y rpow (&2 * x)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN
    ASM_SIMP_TAC[RPOW_POS_LE; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM REAL_MUL_ASSOC; GSYM RPOW_ADD] THEN
  TRANS_TAC REAL_LE_TRANS `al0 * y rpow (-- &1)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RPOW_MONO_LE THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[RPOW_NEG; RPOW_POW; REAL_POW_1] THEN
  TRANS_TAC REAL_LE_TRANS `al0 * (&2 * (y * inv(&1 + y pow 2)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[RSEB_INV_LE_MAJORANT];
    REAL_ARITH_TAC]);;

let RSEB_SMALL_REAL = prove
 (`!x y n as0.
        &1 < x /\ &0 < y /\ y <= &1 /\ &0 <= as0 /\ n <= as0 * inv y
        ==> y rpow (&2 * x) * n <= as0 * y rpow (&1)`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC REAL_LE_TRANS `y rpow (&2 * x) * (as0 * inv y)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_SIMP_TAC[RPOW_POS_LE; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `y rpow (&2 * x) * (as0 * inv y) = as0 * y rpow (&2 * x - &1)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[RPOW_SUB; RPOW_POW; REAL_POW_1; real_div] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC RPOW_MONO_INV THEN ASM_REAL_ARITH_TAC);;

let RSEB_RPOW_SHIFT = prove
 (`!x y q. &0 < y
           ==> q * y rpow (&2 * x - &2) =
               y rpow (&2 * x) * (q * inv(y pow 2))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RPOW_SUB; RPOW_POW; real_div] THEN
  REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The splitting of the integral over the fundamental domain at norm 1.      *)
(* th is the theta series as a function of the idele t; where 1 < |t| it is  *)
(* small (al0 * |t|^-5), where |t| <= 1 it is q / |t|^2 up to as0 / |t|.     *)
(* Then the integral of th * et * |t|^(2x) is Cx q times the integral of     *)
(* et * |t|^(2x-2) over the part |t| <= 1, up to a bounded remainder.        *)
(* ------------------------------------------------------------------------- *)

let RSEB_SPLIT = prove
 (`!(k:A ring) (mi:rseb_adele measure_space) (dom:rseb_adele->bool)
    (et:rseb_adele->complex) (th:rseb_adele->complex) vo x q al0 as0.
        number_field k /\
        haar_measure (unit_group(adele_ring k)) (idele_topology k) mi /\
        fundamental_domain (principal_ideles k) (ring_mul (adele_ring k))
                           mi dom /\
        hecke_character k et /\ has_modulus k et (&0) /\
        measure_real_integrable (restrict_measure mi dom)
          (\t. idele_norm k t * inv(&1 + idele_norm k t pow 2)) /\
        (!a. &0 < a
             ==> measure_real_integrable (restrict_measure mi dom)
                   (\t. if idele_norm k t <= &1
                        then idele_norm k t rpow a else &0) /\
                 measure_real_integral (restrict_measure mi dom)
                   (\t. if idele_norm k t <= &1
                        then idele_norm k t rpow a else &0) =
                 vo * inv a) /\
        &1 < x /\ x <= &2 /\ &0 <= al0 /\ &0 <= as0 /\
        measure_integrable (restrict_measure mi dom)
          (\t. th t * et t * Cx(idele_norm k t rpow (&2 * x))) /\
        (!t. ring_unit (adele_ring k) t /\ &1 < idele_norm k t
             ==> norm(th t) <= al0 * idele_norm k t rpow (-- &5)) /\
        (!t. ring_unit (adele_ring k) t /\ idele_norm k t <= &1
             ==> norm(th t - Cx(q * inv(idele_norm k t pow 2))) <=
                 as0 * inv(idele_norm k t))
        ==> norm(measure_integral (restrict_measure mi dom)
                   (\t. th t * et t * Cx(idele_norm k t rpow (&2 * x))) -
                 Cx q *
                 measure_integral (restrict_measure mi dom)
                   (\t. et t *
                        Cx(if idele_norm k t <= &1
                           then idele_norm k t rpow (&2 * x - &2) else &0)))
            <= &2 * ((&2 * al0) *
                     measure_real_integral (restrict_measure mi dom)
                       (\t. idele_norm k t * inv(&1 + idele_norm k t pow 2)) +
                     as0 * vo)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(dom:rseb_adele->bool) IN measure_sets mi` ASSUME_TAC THENL
   [ASM_SMT_TAC[fundamental_domain]; ALL_TAC] THEN
  SUBGOAL_THEN `radon_measure (idele_topology (k:A ring)) mi` ASSUME_TAC THENL
   [ASM_SMT_TAC[haar_measure]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!t:rseb_adele. t IN dom
        ==> ring_unit (adele_ring (k:A ring)) t /\ &0 < idele_norm k t /\
            norm((et:rseb_adele->complex) t) = &1`
  (LABEL_TAC "dm") THENL
   [X_GEN_TAC `t:rseb_adele` THEN DISCH_TAC THEN
    SUBGOAL_THEN `ring_unit (adele_ring (k:A ring)) (t:rseb_adele)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`mi:rseb_adele measure_space`; `dom:rseb_adele->bool`]
        MEASURE_SETS_SUBSET_CARRIER) THEN
      ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(SUBST1_TAC o CONJUNCT1 o
        GEN_REWRITE_RULE I [radon_measure]) THEN
      ASM_SIMP_TAC[TOPSPACE_IDELE_TOPOLOGY; SUBSET; IN_ELIM_THM] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[IDELE_NORM_POS] THEN
    UNDISCH_TAC `has_modulus (k:A ring) et (&0)` THEN
    REWRITE_TAC[has_modulus; RPOW_0] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC `&1`) THEN
  FIRST_ASSUM(MP_TAC o SPEC `&2 * x - &2`) THEN
  REWRITE_TAC[REAL_LT_01; REAL_INV_1; REAL_MUL_RID] THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
  MATCH_MP_TAC MEASURE_INTEGRAL_COMPLEX_SUB_NORM_LE THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC MEASURE_INTEGRABLE_COMPLEX_DOMINATED THEN
    EXISTS_TAC
     `\t:rseb_adele. if idele_norm (k:A ring) t <= &1
                     then idele_norm k t rpow (&2 * x - &2) else &0` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC MEASURE_MEASURABLE_COMPLEX_MUL THEN CONJ_TAC THENL
       [REWRITE_TAC[ETA_AX] THEN
        MATCH_MP_TAC MEASURE_MEASURABLE_RESTRICT_CONTINUOUS_MAP THEN
        EXISTS_TAC `idele_topology (k:A ring)` THEN ASM_REWRITE_TAC[] THEN
        ASM_SMT_TAC[hecke_character];
        MATCH_MP_TAC RSEB_MEASURABLE_CX THEN
        MATCH_MP_TAC MEASURE_REAL_INTEGRABLE_IMP_MEASURABLE THEN
        ASM_REWRITE_TAC[]];
      ASM_SIMP_TAC[RESTRICT_MEASURE] THEN X_GEN_TAC `t:rseb_adele` THEN
      DISCH_TAC THEN REMOVE_THEN "dm" (MP_TAC o SPEC `t:rseb_adele`) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX] THEN
      ASM_REWRITE_TAC[REAL_MUL_LID] THEN
      MATCH_MP_TAC(REAL_ARITH `&0 <= z ==> abs z <= z`) THEN
      COND_CASES_TAC THEN
      ASM_SIMP_TAC[RPOW_POS_LE; REAL_LT_IMP_LE; REAL_LE_REFL]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RESTRICT_MEASURE] THEN X_GEN_TAC `t:rseb_adele` THEN
  DISCH_TAC THEN
  REMOVE_THEN "dm" (MP_TAC o SPEC `t:rseb_adele`) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_CASES_TAC `idele_norm (k:A ring) (t:rseb_adele) <= &1` THEN
  ASM_REWRITE_TAC[] THENL
   [SUBGOAL_THEN
     `(th:rseb_adele->complex) t * et t *
      Cx(idele_norm (k:A ring) t rpow (&2 * x)) -
      Cx q * et t * Cx(idele_norm k t rpow (&2 * x - &2)) =
      (et t * Cx(idele_norm k t rpow (&2 * x))) *
      (th t - Cx(q * inv(idele_norm k t pow 2)))`
    SUBST1_TAC THENL
     [MP_TAC(SPECL [`x:real`; `idele_norm (k:A ring) (t:rseb_adele)`;
                    `q:real`] RSEB_RPOW_SHIFT) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o AP_TERM `Cx`) THEN REWRITE_TAC[CX_MUL] THEN
      CONV_TAC COMPLEX_RING;
      ALL_TAC] THEN
    REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX] THEN
    ASM_REWRITE_TAC[REAL_MUL_LID] THEN
    SUBGOAL_THEN
     `abs(idele_norm (k:A ring) (t:rseb_adele) rpow (&2 * x)) =
      idele_norm k t rpow (&2 * x)`
    SUBST1_TAC THENL
     [REWRITE_TAC[REAL_ABS_REFL] THEN MATCH_MP_TAC RPOW_POS_LE THEN
      ASM_SIMP_TAC[REAL_LT_IMP_LE];
      ALL_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH
     `&0 <= a /\ p <= b ==> p <= a + b`) THEN
    CONJ_TAC THENL
     [REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
      ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_LE_INV_EQ; REAL_POS] THEN
      MATCH_MP_TAC REAL_LE_ADD THEN REWRITE_TAC[REAL_POS; REAL_LE_POW_2];
      MATCH_MP_TAC RSEB_SMALL_REAL THEN ASM_SIMP_TAC[]];
    REWRITE_TAC[COMPLEX_MUL_RZERO; COMPLEX_SUB_RZERO; REAL_MUL_RZERO;
                REAL_ADD_RID] THEN
    REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX] THEN
    ASM_REWRITE_TAC[REAL_MUL_LID] THEN
    SUBGOAL_THEN
     `abs(idele_norm (k:A ring) (t:rseb_adele) rpow (&2 * x)) =
      idele_norm k t rpow (&2 * x)`
    SUBST1_TAC THENL
     [REWRITE_TAC[REAL_ABS_REFL] THEN MATCH_MP_TAC RPOW_POS_LE THEN
      ASM_SIMP_TAC[REAL_LT_IMP_LE];
      ALL_TAC] THEN
    MATCH_MP_TAC RSEB_LARGE_REAL THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Algebra of the Iwasawa coordinates: the product N(x0) diag(u1,u2), the    *)
(* row vector (a1,a2) times N(x0) diag(u1,u2) v scaled by t, the image of 0  *)
(* in the adeles, the idele norm of an inverse.                              *)
(* ------------------------------------------------------------------------- *)

let RSEB_BOREL_MAT = prove
 (`!(r:B ring) x0 u1 u2.
        x0 IN ring_carrier r /\ u1 IN ring_carrier r /\ u2 IN ring_carrier r
        ==> ring_matrix_mul r
              (ring_mat2 (ring_1 r) x0 (ring_0 r) (ring_1 r))
              (ring_mat2 u1 (ring_0 r) (ring_0 r) u2) =
            ring_mat2 u1 (ring_mul r x0 u2) (ring_0 r) u2`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_1; RING_0] THEN
  REWRITE_TAC[RING_MAT2_EQ] THEN REPEAT CONJ_TAC THEN RING_TAC);;

let RSEB_IWASAWA_ROWS = prove
 (`!(r:B ring) t a1 a2 x0 u1 u2 va vb vc vd.
        t IN ring_carrier r /\ a1 IN ring_carrier r /\ a2 IN ring_carrier r /\
        x0 IN ring_carrier r /\ u1 IN ring_carrier r /\
        u2 IN ring_carrier r /\ va IN ring_carrier r /\
        vb IN ring_carrier r /\ vc IN ring_carrier r /\ vd IN ring_carrier r
        ==> ring_mul r t
             (ring_add r
               (ring_mul r a1
                 ((ring_matrix_mul r
                    (ring_matrix_mul r
                      (ring_mat2 (ring_1 r) x0 (ring_0 r) (ring_1 r))
                      (ring_mat2 u1 (ring_0 r) (ring_0 r) u2))
                    (ring_mat2 va vb vc vd))$1$1))
               (ring_mul r a2
                 ((ring_matrix_mul r
                    (ring_matrix_mul r
                      (ring_mat2 (ring_1 r) x0 (ring_0 r) (ring_1 r))
                      (ring_mat2 u1 (ring_0 r) (ring_0 r) u2))
                    (ring_mat2 va vb vc vd))$2$1))) =
            ring_add r
             (ring_mul r (ring_mul r a1 (ring_mul r t u1)) va)
             (ring_mul r
               (ring_mul r (ring_add r (ring_mul r a1 x0) a2)
                           (ring_mul r t u2)) vc) /\
            ring_mul r t
             (ring_add r
               (ring_mul r a1
                 ((ring_matrix_mul r
                    (ring_matrix_mul r
                      (ring_mat2 (ring_1 r) x0 (ring_0 r) (ring_1 r))
                      (ring_mat2 u1 (ring_0 r) (ring_0 r) u2))
                    (ring_mat2 va vb vc vd))$1$2))
               (ring_mul r a2
                 ((ring_matrix_mul r
                    (ring_matrix_mul r
                      (ring_mat2 (ring_1 r) x0 (ring_0 r) (ring_1 r))
                      (ring_mat2 u1 (ring_0 r) (ring_0 r) u2))
                    (ring_mat2 va vb vc vd))$2$2))) =
            ring_add r
             (ring_mul r (ring_mul r a1 (ring_mul r t u1)) vb)
             (ring_mul r
               (ring_mul r (ring_add r (ring_mul r a1 x0) a2)
                           (ring_mul r t u2)) vd)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RSEB_BOREL_MAT; RING_MATRIX_MUL_MAT2; RING_MUL; RING_0; RING_1;
               RING_MAT2_COMPONENT] THEN
  CONJ_TAC THEN RING_TAC);;

let RSEB_ADELE_MAP_0 = prove
 (`!k:A ring. number_field k
              ==> adele_map k (ring_0 k) = ring_0(adele_ring k)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_0 THEN
  ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM;
               RING_MONOMORPHISM_ADELE_MAP]);;

let RSEB_IDELE_NORM_INV = prove
 (`!(k:A ring) (u:rseb_adele).
        number_field k /\ ring_unit (adele_ring k) u
        ==> idele_norm k (ring_inv (adele_ring k) u) = inv(idele_norm k u)`,
  REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC REAL_MUL_RINV_UNIQ THEN
  MP_TAC(ISPECL [`k:A ring`; `u:rseb_adele`;
                 `ring_inv (adele_ring (k:A ring)) (u:rseb_adele)`]
    IDELE_NORM_MUL) THEN
  ASM_SIMP_TAC[RING_UNIT_INV; RING_MUL_RINV; THSM_IDELE_NORM_1] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN REFL_TAC);;

(* ------------------------------------------------------------------------- *)
(* Two lemmas on finite sums over sets of pairs: a set on which the second   *)
(* component is constant is summed over its first components, and a sum is   *)
(* bounded through its fibres over the second component.                     *)
(* ------------------------------------------------------------------------- *)

let RSEB_SUM_FST_FIBRE = prove
 (`!(s:A#B->bool) (f:A->real) y b.
        (!p. p IN s ==> SND p = y) /\
        sum (IMAGE FST s) f <= b
        ==> sum s (\p. f(FST p)) <= b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`FST:A#B->A`; `f:A->real`; `s:A#B->bool`] SUM_IMAGE) THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `!p:A#B. p IN s ==> SND p = (y:B)` THEN
    REWRITE_TAC[FORALL_PAIR_THM; FST; SND; PAIR_EQ] THEN MESON_TAC[];
    REWRITE_TAC[o_DEF] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN ASM_REWRITE_TAC[]]);;

let RSEB_SUM_GROUP_SND_LE = prove
 (`!(s:A#B->bool) (gg:A#B->real) (h:B->real) b1 b2.
        FINITE s /\ &0 <= b1 /\
        (!y. y IN IMAGE SND s
             ==> sum {p | p IN s /\ SND p = y} gg <= b1 * h y) /\
        sum (IMAGE SND s) h <= b2
        ==> sum s gg <= b1 * b2`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`SND:A#B->B`; `gg:A#B->real`; `s:A#B->bool`]
    SUM_IMAGE_GEN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  TRANS_TAC REAL_LE_TRANS `sum (IMAGE (SND:A#B->B) s) (\y. b1 * h y)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_LE THEN ASM_SIMP_TAC[FINITE_IMAGE];
    REWRITE_TAC[SUM_LMUL] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The dual side of the Poisson formula for a pair: the sum over the pairs   *)
(* (b1,b2) of elements of k that are not both 0 of                           *)
(*   ft1((b1 - b2 x0) / u1) * ft2(b2 / u2)                                   *)
(* is bounded through majorants mj1, mj2 of ft1, ft2 whose lattice sums are  *)
(* controlled (the three bounds are those of FLT/cbd_rs_lattice.ml).         *)
(* ------------------------------------------------------------------------- *)

let RSEB_DUAL_BOUND = prove
 (`!(k:A ring) (ft1:rseb_adele->complex) (ft2:rseb_adele->complex)
    (mj1:rseb_adele->real) (mj2:rseb_adele->real) ba bw bc.
        number_field k /\ &0 <= bw /\
        (!w. &0 <= mj1 w) /\ (!w. &0 <= mj2 w) /\
        (!w. w IN ring_carrier(adele_ring k) ==> norm(ft1 w) <= mj1 w) /\
        (!w. w IN ring_carrier(adele_ring k) ==> norm(ft2 w) <= mj2 w) /\
        (!u t. ring_unit (adele_ring k) u /\ FINITE t /\
               t SUBSET ring_carrier k /\ ~(ring_0 k IN t)
               ==> sum t (\a. mj1(ring_mul (adele_ring k) (adele_map k a) u))
                   <= ba * inv(idele_norm k u)) /\
        (!x u t. x IN ring_carrier(adele_ring k) /\
                 ring_unit (adele_ring k) u /\ FINITE t /\
                 t SUBSET ring_carrier k
                 ==> sum t (\a. mj1(ring_mul (adele_ring k)
                                 (ring_add (adele_ring k) (adele_map k a) x)
                                 u))
                     <= bw * (&1 + inv(idele_norm k u))) /\
        (!u t. ring_unit (adele_ring k) u /\ FINITE t /\
               t SUBSET ring_carrier k /\ ~(ring_0 k IN t)
               ==> sum t (\a. mj2(ring_mul (adele_ring k) (adele_map k a) u))
                   <= bc * inv(idele_norm k u))
        ==> !x0 u1 u2 s.
              x0 IN ring_carrier(adele_ring k) /\
              ring_unit (adele_ring k) u1 /\ ring_unit (adele_ring k) u2 /\
              FINITE s /\
              s SUBSET (ring_carrier k CROSS ring_carrier k) DELETE
                       (ring_0 k,ring_0 k)
              ==> sum s (\(b1,b2).
                     norm(ft1(ring_mul (adele_ring k)
                               (ring_sub (adele_ring k) (adele_map k b1)
                                  (ring_mul (adele_ring k)
                                     (adele_map k b2) x0))
                               (ring_inv (adele_ring k) u1)) *
                          ft2(ring_mul (adele_ring k) (adele_map k b2)
                               (ring_inv (adele_ring k) u2))))
                  <= (ba * mj2(ring_0(adele_ring k))) * idele_norm k u1 +
                     (bw * bc) *
                     (idele_norm k u2 * (&1 + idele_norm k u1))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (fst(chop_list 6 ths)) THEN
    LABEL_TAC "la" (el 6 ths) THEN LABEL_TAC "lb" (el 7 ths) THEN
    LABEL_TAC "lc" (el 8 ths)) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[LAMBDA_PAIR] THEN
  ABBREV_TAC `ui1 = ring_inv (adele_ring (k:A ring)) (u1:rseb_adele)` THEN
  ABBREV_TAC `ui2 = ring_inv (adele_ring (k:A ring)) (u2:rseb_adele)` THEN
  SUBGOAL_THEN
   `ring_unit (adele_ring (k:A ring)) (ui1:rseb_adele) /\
    ring_unit (adele_ring k) (ui2:rseb_adele) /\
    inv(idele_norm k ui1) = idele_norm k u1 /\
    inv(idele_norm k ui2) = idele_norm k u2`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["ui1"; "ui2"] THEN
    ASM_SIMP_TAC[RING_UNIT_INV; RSEB_IDELE_NORM_INV; REAL_INV_INV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a:A. a IN ring_carrier k
          ==> adele_map k a IN ring_carrier(adele_ring k)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[APSB_ADELE_MAP_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!p:A#A. p IN s
            ==> FST p IN ring_carrier k /\ SND p IN ring_carrier k /\
                ~(p = (ring_0 k,ring_0 k))`
  (LABEL_TAC "sf") THENL
   [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
    REWRITE_TAC[IN_DELETE; FORALL_PAIR_THM; IN_CROSS; FST; SND] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `s = {p:A#A | p IN s /\ SND p = ring_0 k} UNION
        {p | p IN s /\ ~(SND p = ring_0 k)}`
   (fun th -> GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [th])
  THENL
   [REWRITE_TAC[EXTENSION; IN_UNION; IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) SUM_UNION o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_RESTRICT] THEN
    REWRITE_TAC[DISJOINT; EXTENSION; IN_INTER; IN_ELIM_THM; NOT_IN_EMPTY] THEN
    MESON_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH
   `x <= a * u * z /\ y <= (b * (&1 + u)) * (c * v)
    ==> x + y <= (a * z) * u + (b * c) * (v * (&1 + u))`) THEN
  CONJ_TAC THENL
   [TRANS_TAC REAL_LE_TRANS
     `sum {p:A#A | p IN s /\ SND p = ring_0 (k:A ring)}
          (\p. (mj1:rseb_adele->real)
                 (ring_mul (adele_ring k) (adele_map k (FST p)) ui1) *
               (mj2:rseb_adele->real) (ring_0(adele_ring k)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SUM_LE THEN ASM_SIMP_TAC[FINITE_RESTRICT] THEN
      REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `p:A#A` THEN STRIP_TAC THEN
      USE_THEN "sf" (MP_TAC o SPEC `p:A#A`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      ASM_SIMP_TAC[RSEB_ADELE_MAP_0; RING_MUL_LZERO; RING_SUB_RZERO;
                   RING_UNIT_IN_CARRIER] THEN
      REWRITE_TAC[COMPLEX_NORM_MUL] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
      REWRITE_TAC[NORM_POS_LE] THEN CONJ_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_SIMP_TAC[RING_MUL; RING_0; RING_UNIT_IN_CARRIER];
      ALL_TAC] THEN
    REWRITE_TAC[SUM_RMUL; REAL_MUL_ASSOC] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`{p:A#A | p IN s /\ SND p = ring_0 (k:A ring)}`;
      `\a:A. (mj1:rseb_adele->real)
               (ring_mul (adele_ring k) (adele_map k a) ui1)`;
      `ring_0 (k:A ring)`;
      `ba * idele_norm (k:A ring) (u1:rseb_adele)`]
     RSEB_SUM_FST_FIBRE) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
    SIMP_TAC[] THEN
    REMOVE_THEN "la" (MP_TAC o SPECL
     [`ui1:rseb_adele`;
      `IMAGE FST {p:A#A | p IN s /\ SND p = ring_0 (k:A ring)}`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[FINITE_IMAGE; FINITE_RESTRICT] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_IMAGE; IN_ELIM_THM] THEN
    CONJ_TAC THENL [ASM_SMT_TAC[]; ASM_SMT_TAC[PAIR]];
    ALL_TAC] THEN
  MATCH_MP_TAC RSEB_SUM_GROUP_SND_LE THEN
  EXISTS_TAC
   `\y:A. (mj2:rseb_adele->real)
           (ring_mul (adele_ring k) (adele_map k y) ui2)` THEN
  ASM_SIMP_TAC[FINITE_RESTRICT] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_ADD THEN REWRITE_TAC[REAL_POS] THEN
    ASM_SIMP_TAC[IDELE_NORM_POS; REAL_LT_IMP_LE];
    X_GEN_TAC `y:A` THEN REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `q:A#A`
     (CONJUNCTS_THEN2 SUBST_ALL_TAC STRIP_ASSUME_TAC)) THEN
    USE_THEN "sf" (MP_TAC o SPEC `q:A#A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    ABBREV_TAC `y:A = SND(q:A#A)` THEN
    TRANS_TAC REAL_LE_TRANS
     `sum {p:A#A | (p IN s /\ ~(SND p = ring_0 (k:A ring))) /\ SND p = y}
          (\p. (mj1:rseb_adele->real)
                 (ring_mul (adele_ring k)
                    (ring_add (adele_ring k) (adele_map k (FST p))
                       (ring_neg (adele_ring k)
                          (ring_mul (adele_ring k) (adele_map k y) x0)))
                    ui1) *
               (mj2:rseb_adele->real)
                 (ring_mul (adele_ring k) (adele_map k y) ui2))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SUM_LE THEN CONJ_TAC THENL
       [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `s:A#A->bool` THEN
        ASM_REWRITE_TAC[] THEN SET_TAC[];
        ALL_TAC] THEN
      REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `p:A#A` THEN STRIP_TAC THEN
      USE_THEN "sf" (MP_TAC o SPEC `p:A#A`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      ASM_REWRITE_TAC[ring_sub; COMPLEX_NORM_MUL] THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC[NORM_POS_LE] THEN
      CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN RSEB_CARRIER_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[SUM_RMUL] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`{p:A#A | (p IN s /\ ~(SND p = ring_0 (k:A ring))) /\ SND p = y}`;
      `\a:A. (mj1:rseb_adele->real)
               (ring_mul (adele_ring k)
                  (ring_add (adele_ring k) (adele_map k a)
                     (ring_neg (adele_ring k)
                        (ring_mul (adele_ring k) (adele_map k y) x0)))
                  ui1)`;
      `y:A`;
      `bw * (&1 + idele_norm (k:A ring) (u1:rseb_adele))`]
     RSEB_SUM_FST_FIBRE) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
    SIMP_TAC[] THEN
    REMOVE_THEN "lb" (MP_TAC o SPECL
     [`ring_neg (adele_ring (k:A ring))
         (ring_mul (adele_ring k) (adele_map k (y:A)) (x0:rseb_adele))`;
      `ui1:rseb_adele`;
      `IMAGE FST
        {p:A#A | (p IN s /\ ~(SND p = ring_0 (k:A ring))) /\ SND p = y}`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[RING_NEG; RING_MUL] THEN CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_IMAGE THEN MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `s:A#A->bool` THEN ASM_REWRITE_TAC[] THEN SET_TAC[];
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
      ASM_SMT_TAC[]];
    REMOVE_THEN "lc" (MP_TAC o SPECL
     [`ui2:rseb_adele`;
      `IMAGE SND {p:A#A | p IN s /\ ~(SND p = ring_0 (k:A ring))}`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[FINITE_IMAGE; FINITE_RESTRICT] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_IMAGE; IN_ELIM_THM] THEN
    CONJ_TAC THENL [ASM_SMT_TAC[]; MESON_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The Poisson formula of FLT/cbd_rs_lattice.ml for a pair of                *)
(* Schwartz-Bruhat functions, with the terms at (0,0) split off on both      *)
(* sides: the sum over                                                       *)
(* the pairs that are not (0,0) is the main term                             *)
(*   vol^-2 * (integral of f1) * (integral of f2) / (|u1| |u2|)              *)
(* up to 1 (the term of the sum at (0,0)) and the dual sum.                  *)
(* ------------------------------------------------------------------------- *)

let RSEB_FT_ZERO = prove
 (`!(k:A ring) (m:rseb_adele measure_space) (psi:rseb_adele->complex)
    (f:rseb_adele->complex).
        number_field k /\
        haar_measure (ring_additive_group(adele_ring k))
                     (adele_topology k) m /\
        adelic_additive_character k psi
        ==> measure_integral m
              (\v. psi(ring_neg (adele_ring k)
                        (ring_mul (adele_ring k) v (ring_0(adele_ring k)))) *
                   f v) =
            measure_integral m f`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`m:rseb_adele measure_space`;
    `\v:rseb_adele. (psi:rseb_adele->complex)
        (ring_neg (adele_ring (k:A ring))
           (ring_mul (adele_ring k) v (ring_0(adele_ring k)))) *
        (f:rseb_adele->complex) v`;
    `f:rseb_adele->complex`] MEASURE_INTEGRAL_EQ_ON) THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  SUBGOAL_THEN
   `measure_carrier (m:rseb_adele measure_space) =
    ring_carrier(adele_ring (k:A ring))`
  SUBST1_TAC THENL
   [UNDISCH_TAC
     `haar_measure (ring_additive_group(adele_ring (k:A ring)))
                   (adele_topology k) (m:rseb_adele measure_space)` THEN
    SIMP_TAC[haar_measure; left_invariant_measure; RING_ADDITIVE_GROUP];
    ALL_TAC] THEN
  X_GEN_TAC `v:rseb_adele` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  ASM_SIMP_TAC[RING_MUL_RZERO; RING_NEG_0] THEN
  UNDISCH_TAC `adelic_additive_character (k:A ring) psi` THEN
  SIMP_TAC[adelic_additive_character; COMPLEX_MUL_LID]);;

let RSEB_POISSON_ALGEBRA = prove
 (`!sa0 sa sb0 sb cv ci (jz:complex) z0.
        sa = cv * ci * sb /\ sa0 = sa - z0 /\ sb0 = sb - jz
        ==> sa0 = cv * ci * sb0 + cv * ci * jz - z0`,
  REPEAT GEN_TAC THEN CONV_TAC COMPLEX_RING);;

let RSEB_POISSON_NORM = prove
 (`!cv cr sb0 (j1:complex) j2 z0 bnd.
        &0 <= cr /\ norm z0 <= &1 /\ norm sb0 <= bnd
        ==> norm((cv * Cx cr * sb0 + cv * Cx cr * j1 * j2 - z0) -
                 (cv * j1 * j2) * Cx cr) <=
            &1 + norm cv * cr * bnd`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(cv * Cx cr * sb0 + cv * Cx cr * j1 * j2 - z0) - (cv * j1 * j2) * Cx cr =
    cv * Cx cr * sb0 - z0`
  SUBST1_TAC THENL [CONV_TAC COMPLEX_RING; ALL_TAC] THEN
  MATCH_MP_TAC(NORM_ARITH
   `norm a <= x /\ norm b <= &1 ==> norm(a - b) <= &1 + x`) THEN
  ASM_REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX] THEN
  ASM_SIMP_TAC[real_abs] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
  REWRITE_TAC[NORM_POS_LE] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
  ASM_REWRITE_TAC[]);;

let RSEB_POISSON_SMALL = prove
 (`!(k:A ring) (w:num->A) (m:rseb_adele measure_space)
    (psi:rseb_adele->complex) (f1:rseb_adele->complex)
    (f2:rseb_adele->complex) (mj1:rseb_adele->real) (mj2:rseb_adele->real)
    ba bw bc.
        number_field k /\
        free_basis (integer_ring,ring_of_integers k) (ring_of_int k)
                   (extension_degree (subfield_generated k {},k) I) w /\
        haar_measure (ring_additive_group(adele_ring k))
                     (adele_topology k) m /\
        adelic_additive_character k psi /\
        ~(!x. x IN ring_carrier(adele_ring k) ==> psi x = Cx(&1)) /\
        f1 IN adelic_schwartz_bruhat k /\ f2 IN adelic_schwartz_bruhat k /\
        norm(f1(ring_0(adele_ring k)) * f2(ring_0(adele_ring k))) <= &1 /\
        &0 <= bw /\ (!z. &0 <= mj1 z) /\ (!z. &0 <= mj2 z) /\
        (!z. z IN ring_carrier(adele_ring k)
             ==> norm(measure_integral m
                       (\v. psi(ring_neg (adele_ring k)
                                 (ring_mul (adele_ring k) v z)) * f1 v))
                 <= mj1 z) /\
        (!z. z IN ring_carrier(adele_ring k)
             ==> norm(measure_integral m
                       (\v. psi(ring_neg (adele_ring k)
                                 (ring_mul (adele_ring k) v z)) * f2 v))
                 <= mj2 z) /\
        (!u t. ring_unit (adele_ring k) u /\ FINITE t /\
               t SUBSET ring_carrier k /\ ~(ring_0 k IN t)
               ==> sum t (\a. mj1(ring_mul (adele_ring k) (adele_map k a) u))
                   <= ba * inv(idele_norm k u)) /\
        (!x u t. x IN ring_carrier(adele_ring k) /\
                 ring_unit (adele_ring k) u /\ FINITE t /\
                 t SUBSET ring_carrier k
                 ==> sum t (\a. mj1(ring_mul (adele_ring k)
                                 (ring_add (adele_ring k) (adele_map k a) x)
                                 u))
                     <= bw * (&1 + inv(idele_norm k u))) /\
        (!u t. ring_unit (adele_ring k) u /\ FINITE t /\
               t SUBSET ring_carrier k /\ ~(ring_0 k IN t)
               ==> sum t (\a. mj2(ring_mul (adele_ring k) (adele_map k a) u))
                   <= bc * inv(idele_norm k u))
        ==> !x0 u1 u2.
              x0 IN ring_carrier(adele_ring k) /\
              ring_unit (adele_ring k) u1 /\ ring_unit (adele_ring k) u2
              ==> norm(family_sum
                        ((ring_carrier k CROSS ring_carrier k) DELETE
                         (ring_0 k,ring_0 k))
                        (\(a1,a2).
                           f1(ring_mul (adele_ring k) (adele_map k a1) u1) *
                           f2(ring_mul (adele_ring k)
                               (ring_add (adele_ring k)
                                  (ring_mul (adele_ring k) (adele_map k a1) x0)
                                  (adele_map k a2)) u2)) -
                       (inv(Cx(measure_value m (adelic_box k w))) pow 2 *
                        measure_integral m f1 * measure_integral m f2) *
                       Cx(inv(idele_norm k u1 * idele_norm k u2)))
                  <= &1 +
                     norm(inv(Cx(measure_value m (adelic_box k w))) pow 2) *
                     inv(idele_norm k u1 * idele_norm k u2) *
                     ((ba * mj2(ring_0(adele_ring k))) * idele_norm k u1 +
                      (bw * bc) *
                      (idele_norm k u2 * (&1 + idele_norm k u1)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (fst(chop_list 13 ths)) THEN
    LABEL_TAC "la" (el 13 ths) THEN LABEL_TAC "lb" (el 14 ths) THEN
    LABEL_TAC "lc" (el 15 ths)) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `w:num->A`; `m:rseb_adele measure_space`;
    `psi:rseb_adele->complex`; `f1:rseb_adele->complex`;
    `f2:rseb_adele->complex`; `x0:rseb_adele`; `u1:rseb_adele`;
    `u2:rseb_adele`] ADELIC_SCHWARTZ_BRUHAT_POISSON_SUMMATION_PAIR) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[LAMBDA_PAIR] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "sa")
   (CONJUNCTS_THEN2 (LABEL_TAC "sb") (LABEL_TAC "pe"))) THEN
  USE_THEN "sa" (MP_TAC o SPEC `(ring_0 (k:A ring),ring_0 k)` o
    MATCH_MP (REWRITE_RULE[IMP_CONJ] FAMILY_SUM_DELETE)) THEN
  USE_THEN "sb" (MP_TAC o SPEC `(ring_0 (k:A ring),ring_0 k)` o
    MATCH_MP (REWRITE_RULE[IMP_CONJ] FAMILY_SUM_DELETE)) THEN
  REWRITE_TAC[IN_CROSS; RING_0; FST; SND] THEN
  SUBGOAL_THEN
   `(u1:rseb_adele) IN ring_carrier(adele_ring (k:A ring)) /\
    (u2:rseb_adele) IN ring_carrier(adele_ring k) /\
    ring_inv (adele_ring k) u1 IN ring_carrier(adele_ring k) /\
    ring_inv (adele_ring k) u2 IN ring_carrier(adele_ring k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV; RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul (adele_ring (k:A ring)) (adele_map k (ring_0 k))
             (u1:rseb_adele) = ring_0(adele_ring k) /\
    ring_mul (adele_ring k)
      (ring_add (adele_ring k)
         (ring_mul (adele_ring k) (adele_map k (ring_0 k)) (x0:rseb_adele))
         (adele_map k (ring_0 k))) (u2:rseb_adele) = ring_0(adele_ring k) /\
    ring_mul (adele_ring k)
      (ring_sub (adele_ring k) (adele_map k (ring_0 k))
         (ring_mul (adele_ring k) (adele_map k (ring_0 k)) x0))
      (ring_inv (adele_ring k) u1) = ring_0(adele_ring k) /\
    ring_mul (adele_ring k) (adele_map k (ring_0 k))
             (ring_inv (adele_ring k) u2) = ring_0(adele_ring k) /\
    (!f:rseb_adele->complex.
        measure_integral (m:rseb_adele measure_space)
          (\v. (psi:rseb_adele->complex)
                 (ring_neg (adele_ring k)
                    (ring_mul (adele_ring k) v (ring_0(adele_ring k)))) *
               f v) =
        measure_integral m f)`
   (fun th -> REWRITE_TAC[th])
  THENL
   [ASM_SIMP_TAC[RSEB_ADELE_MAP_0; RING_MUL_LZERO; RING_ADD_LZERO; RING_0;
                 RING_SUB_RZERO] THEN
    GEN_TAC THEN MATCH_MP_TAC RSEB_FT_ZERO THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "eb") THEN DISCH_THEN(LABEL_TAC "ea") THEN
  REMOVE_THEN "pe" (fun pe -> REMOVE_THEN "ea" (fun ea ->
    REMOVE_THEN "eb" (fun eb ->
      SUBST1_TAC(MATCH_MP RSEB_POISSON_ALGEBRA (CONJ pe (CONJ ea eb)))))) THEN
  REWRITE_TAC[GSYM CX_INV] THEN
  MATCH_MP_TAC RSEB_POISSON_NORM THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[REAL_LE_INV_EQ] THEN MATCH_MP_TAC REAL_LE_MUL THEN
    ASM_SIMP_TAC[IDELE_NORM_POS; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  MATCH_MP_TAC FAMILY_SUM_NORM_LE THEN X_GEN_TAC `t:A#A->bool` THEN
  STRIP_TAC THEN REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `\z:rseb_adele. measure_integral (m:rseb_adele measure_space)
        (\v. (psi:rseb_adele->complex)
               (ring_neg (adele_ring (k:A ring))
                  (ring_mul (adele_ring k) v z)) *
             (f1:rseb_adele->complex) v)`;
    `\z:rseb_adele. measure_integral (m:rseb_adele measure_space)
        (\v. (psi:rseb_adele->complex)
               (ring_neg (adele_ring (k:A ring))
                  (ring_mul (adele_ring k) v z)) *
             (f2:rseb_adele->complex) v)`;
    `mj1:rseb_adele->real`; `mj2:rseb_adele->real`;
    `ba:real`; `bw:real`; `bc:real`] RSEB_DUAL_BOUND) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[LAMBDA_PAIR] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`x0:rseb_adele`; `u1:rseb_adele`; `u2:rseb_adele`; `t:A#A->bool`]) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The Gaussian tensors. The term of the Gaussian tensor with the coset      *)
(* p0 + d O^ (as the statements of FLT/cbd_rs_lattice.ml write it) is        *)
(* kept in an OCaml variable; rseb_gt p is its instance at p.                *)
(* ------------------------------------------------------------------------- *)

let rseb_gt_tm =
 `\x:rseb_adele.
     Cx(exp(--c * sum (complex_embeddings (k:A ring))
                      (\e. norm(FST x e) pow 2))) *
     (if ?z. z IN integral_finite_adeles(ring_of_integers k) /\
             SND x =
             ring_add (finite_adele_ring(ring_of_integers k))
                      (p0:rseb_fadele)
                      (ring_mul (finite_adele_ring(ring_of_integers k)) d z)
      then Cx(&1) else Cx(&0))`;;

let rseb_gt p = vsubst [p,`p0:rseb_fadele`] rseb_gt_tm;;

let rseb_mj_tm =
 `\z:rseb_adele.
     exp(--c1 * sum (complex_embeddings (k:A ring))
                    (\e. norm(FST z e) pow 2)) *
     (h1:rseb_fadele->real)(SND z)`;;

let RSEB_INTEGRAL_REAL = prove
 (`!(m:A measure_space) (a:A->real) (q:A->bool).
        real(measure_integral m
              (\x. Cx(a x) * (if q x then Cx(&1) else Cx(&0))))`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `(\x:A. Cx(a x) * (if q x then Cx(&1) else Cx(&0))) =
    (\x. Cx(a x * (if q x then &1 else &0)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN COND_CASES_TAC THEN
    REWRITE_TAC[CX_MUL];
    REWRITE_TAC[MEASURE_INTEGRAL_CX; REAL_CX]]);;

let RSEB_GT_NORM = prove
 (`!c s q. &0 < c /\ &0 <= s
           ==> norm(Cx(exp(--c * s)) *
                    (if q then Cx(&1) else Cx(&0))) <= &1`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `exp(--c * s) <= &1` ASSUME_TAC THENL
   [GEN_REWRITE_TAC RAND_CONV [GSYM REAL_EXP_0] THEN
    REWRITE_TAC[REAL_EXP_MONO_LE] THEN
    REWRITE_TAC[REAL_ARITH `--c * s <= &0 <=> &0 <= c * s`] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
    ALL_TAC] THEN
  COND_CASES_TAC THEN
  REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX; REAL_ABS_EXP;
              REAL_ABS_NUM; REAL_MUL_RID; REAL_MUL_RZERO; REAL_POS] THEN
  ASM_REWRITE_TAC[]);;

let RSEB_BOUND_ARITH = prove
 (`!n i a1 a2 x y.
        &0 <= n /\ &0 <= i /\ &0 <= x /\ &0 <= y
        ==> &1 + n * i * (a1 * x + a2 * y) <=
            &1 + (n * (abs a1 + abs a2)) * i * (x + y)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `a1 * x + a2 * y <= (abs a1 + abs a2) * (x + y)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`a1:real`; `abs a1`; `x:real`] REAL_LE_RMUL) THEN
    MP_TAC(ISPECL [`a2:real`; `abs a2`; `y:real`] REAL_LE_RMUL) THEN
    MP_TAC(ISPECL [`abs a1`; `y:real`] REAL_LE_MUL) THEN
    MP_TAC(ISPECL [`abs a2`; `x:real`] REAL_LE_MUL) THEN
    ASM_REWRITE_TAC[REAL_ABS_POS; REAL_ABS_LE] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[REAL_LE_LADD] THEN
  SUBST1_TAC(REAL_ARITH
   `(n * (abs a1 + abs a2)) * i * (x + y) =
    n * i * ((abs a1 + abs a2) * (x + y))`) THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[]);;

(* The theta series of a pair of Gaussian tensors in the coordinates         *)
(* (a1 u1, (a1 x0 + a2) u2): main term vq / (|u1| |u2|) with a real          *)
(* constant vq that does not depend on the cosets p1, p2.                    *)

let RSEB_THETA_SMALL = prove
 (`!(k:A ring) c (d:rseb_fadele).
        number_field k /\ &0 < c /\
        ring_unit (finite_adele_ring(ring_of_integers k)) d
        ==> ?vq. !(p1:rseb_fadele) (p2:rseb_fadele).
                p1 IN ring_carrier(finite_adele_ring(ring_of_integers k)) /\
                p2 IN ring_carrier(finite_adele_ring(ring_of_integers k))
                ==> ?b. &0 <= b /\
                        !(x0:rseb_adele) (u1:rseb_adele) (u2:rseb_adele).
                          x0 IN ring_carrier(adele_ring k) /\
                          ring_unit (adele_ring k) u1 /\
                          ring_unit (adele_ring k) u2
                          ==> norm(family_sum
                                ((ring_carrier k CROSS ring_carrier k) DELETE
                                 (ring_0 k,ring_0 k))
                                (\(a1,a2).
                                   cbd_rs_tensor k c d p1 p2
                                    (ring_mul (adele_ring k)
                                       (adele_map k a1) u1,
                                     ring_mul (adele_ring k)
                                       (ring_add (adele_ring k)
                                          (ring_mul (adele_ring k)
                                             (adele_map k a1) x0)
                                          (adele_map k a2)) u2)) -
                               Cx(vq * inv(idele_norm k u1 *
                                           idele_norm k u2)))
                              <= &1 +
                                 b * inv(idele_norm k u1 * idele_norm k u2) *
                                 (idele_norm k u1 +
                                  idele_norm k u2 * (&1 + idele_norm k u1))`,
  let gt0 = rseb_gt `ring_0(finite_adele_ring(ring_of_integers (k:A ring)))`
  and gt1 = rseb_gt `p1:rseb_fadele` and gt2 = rseb_gt `p2:rseb_fadele`
  and mj1 = rseb_mj_tm
  and mj2 = vsubst [`c2:real`,`c1:real`;
                    `h2:rseb_fadele->real`,`h1:rseb_fadele->real`]
                   rseb_mj_tm in
  REPEAT STRIP_TAC THEN
  X_CHOOSE_TAC `w:num->A`
   (MATCH_MP RING_OF_INTEGERS_FREE (ASSUME `number_field (k:A ring)`)) THEN
  X_CHOOSE_TAC `m:rseb_adele measure_space`
   (MATCH_MP ADELE_RING_HAAR_EXISTS (ASSUME `number_field (k:A ring)`)) THEN
  MP_TAC(SPEC `k:A ring` ADELIC_ADDITIVE_CHARACTER_STANDARD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `xnt:rseb_adele` STRIP_ASSUME_TAC)) THEN
  ABBREV_TAC `psi = standard_adelic_character (k:A ring)` THEN
  SUBGOAL_THEN
   `~(!x:rseb_adele. x IN ring_carrier(adele_ring (k:A ring))
                     ==> psi x = Cx(&1))`
  ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  ABBREV_TAC(vsubst [gt0,`fa:rseb_adele->complex`]
   `j0 = measure_integral (m:rseb_adele measure_space)
                          (fa:rseb_adele->complex)`) THEN
  SUBGOAL_THEN `real j0` ASSUME_TAC THENL
   [EXPAND_TAC "j0" THEN REWRITE_TAC[RSEB_INTEGRAL_REAL]; ALL_TAC] THEN
  ABBREV_TAC
   `cq = inv(Cx(measure_value (m:rseb_adele measure_space)
                 (adelic_box (k:A ring) w))) pow 2 * j0 * j0` THEN
  SUBGOAL_THEN `Cx(Re cq) = cq` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM REAL] THEN EXPAND_TAC "cq" THEN
    ASM_SIMP_TAC[REAL_MUL; REAL_POW; REAL_INV; REAL_CX];
    ALL_TAC] THEN
  EXISTS_TAC `Re cq` THEN
  MAP_EVERY X_GEN_TAC [`p1:rseb_fadele`; `p2:rseb_fadele`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `m:rseb_adele measure_space`; `psi:rseb_adele->complex`;
    `c:real`; `d:rseb_fadele`; `p1:rseb_fadele`]
   ADELIC_GAUSSIAN_TENSOR_FOURIER_MAJORANT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c1:real`
   (X_CHOOSE_THEN `h1:rseb_fadele->real` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `m:rseb_adele measure_space`; `psi:rseb_adele->complex`;
    `c:real`; `d:rseb_fadele`; `p2:rseb_fadele`]
   ADELIC_GAUSSIAN_TENSOR_FOURIER_MAJORANT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c2:real`
   (X_CHOOSE_THEN `h2:rseb_fadele->real` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`k:A ring`; `c1:real`; `h1:rseb_fadele->real`; `&1`]
    ADELIC_GAUSSIAN_LATTICE_SUM_NONZERO_IDELE_BOUND) THEN
  ASM_REWRITE_TAC[REAL_LE_REFL; RPOW_NEG; RPOW_POW; REAL_POW_1] THEN
  DISCH_THEN(X_CHOOSE_TAC `ba:real`) THEN
  MP_TAC(ISPECL [`k:A ring`; `c1:real`; `h1:rseb_fadele->real`]
    ADELIC_GAUSSIAN_LATTICE_SUM_IDELE_BOUND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `bw:real`) THEN
  MP_TAC(ISPECL [`k:A ring`; `c2:real`; `h2:rseb_fadele->real`; `&1`]
    ADELIC_GAUSSIAN_LATTICE_SUM_NONZERO_IDELE_BOUND) THEN
  ASM_REWRITE_TAC[REAL_LE_REFL; RPOW_NEG; RPOW_POW; REAL_POW_1] THEN
  DISCH_THEN(X_CHOOSE_TAC `bc:real`) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `w:num->A`; `m:rseb_adele measure_space`;
    `psi:rseb_adele->complex`; gt1; gt2; mj1; mj2;
    `ba:real`; `abs bw`; `bc:real`] RSEB_POISSON_SMALL) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[REAL_ABS_POS] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC ADELIC_GAUSSIAN_TENSOR_SCHWARTZ_BRUHAT THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC ADELIC_GAUSSIAN_TENSOR_SCHWARTZ_BRUHAT THEN
      ASM_REWRITE_TAC[];
      GEN_REWRITE_TAC LAND_CONV [COMPLEX_NORM_MUL] THEN
      MATCH_MP_TAC(REAL_ARITH `x * y <= &1 * &1 ==> x * y <= &1`) THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC[NORM_POS_LE] THEN
      CONJ_TAC THEN MATCH_MP_TAC RSEB_GT_NORM THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC SUM_POS_LE THEN REWRITE_TAC[REAL_LE_POW_2];
      GEN_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN
      ASM_REWRITE_TAC[REAL_EXP_POS_LE];
      GEN_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN
      ASM_REWRITE_TAC[REAL_EXP_POS_LE];
      REPEAT STRIP_TAC THEN
      TRANS_TAC REAL_LE_TRANS
       `bw * (&1 + inv(idele_norm (k:A ring) (u:rseb_adele)))` THEN
      CONJ_TAC THENL
       [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_ABS_LE] THEN
        MATCH_MP_TAC REAL_LE_ADD THEN
        REWRITE_TAC[REAL_POS; REAL_LE_INV_EQ] THEN
        ASM_SIMP_TAC[IDELE_NORM_POS; REAL_LT_IMP_LE]]];
    ALL_TAC] THEN
  ABBREV_TAC
   `m20 = exp(--c2 * sum (complex_embeddings (k:A ring))
                (\e. norm(FST(ring_0(adele_ring k):rseb_adele) e) pow 2)) *
          (h2:rseb_fadele->real)(SND(ring_0(adele_ring k):rseb_adele))` THEN
  DISCH_THEN(LABEL_TAC "ps") THEN
  EXISTS_TAC
   `norm(inv(Cx(measure_value (m:rseb_adele measure_space)
                 (adelic_box (k:A ring) w))) pow 2) *
    (abs(ba * m20) + abs(abs bw * bc))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[NORM_POS_LE] THEN
    MATCH_MP_TAC REAL_LE_ADD THEN REWRITE_TAC[REAL_ABS_POS];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x0:rseb_adele`; `u1:rseb_adele`; `u2:rseb_adele`] THEN
  STRIP_TAC THEN
  REMOVE_THEN "ps" (MP_TAC o SPECL
   [`x0:rseb_adele`; `u1:rseb_adele`; `u2:rseb_adele`]) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `m:rseb_adele measure_space`; `c:real`; `d:rseb_fadele`;
    `p1:rseb_fadele`;
    `ring_0(finite_adele_ring(ring_of_integers (k:A ring)))`]
   ADELIC_GAUSSIAN_TENSOR_INTEGRAL) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `m:rseb_adele measure_space`; `c:real`; `d:rseb_fadele`;
    `p2:rseb_fadele`;
    `ring_0(finite_adele_ring(ring_of_integers (k:A ring)))`]
   ADELIC_GAUSSIAN_TENSOR_INTEGRAL) THEN
  ASM_REWRITE_TAC[RING_0] THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
  ASM_REWRITE_TAC[cbd_rs_tensor; FST; SND; CX_MUL] THEN
  MATCH_MP_TAC(REAL_ARITH `r1 <= r2 ==> x <= r1 ==> x <= r2`) THEN
  MATCH_MP_TAC RSEB_BOUND_ARITH THEN
  REWRITE_TAC[NORM_POS_LE; REAL_LE_INV_EQ] THEN
  SUBGOAL_THEN
   `&0 <= idele_norm (k:A ring) (u1:rseb_adele) /\
    &0 <= idele_norm k (u2:rseb_adele)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[IDELE_NORM_POS; REAL_LT_IMP_LE]; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_MUL; REAL_LE_ADD; REAL_POS]);;

(* ------------------------------------------------------------------------- *)
(* The theta series in Iwasawa coordinates. The statement of                 *)
(* FLT/cbd_rs_lattice.ml on the action of the maximal compact subgroup       *)
(* is read with cbd_rs_tensor; then the theta series at t and N(x0)          *)
(* diag(u1,u2) v is the lattice sum of a pair of Gaussian tensors at (a1 t   *)
(* u1, (a1 x0 + a2) t u2).                                                   *)
(* ------------------------------------------------------------------------- *)

let RSEB_TENSOR_COMPACT = prove
 (`!(k:A ring) c d (v1:rseb_fadele) (v2:rseb_fadele).
        number_field k /\ &0 < c /\
        ring_unit (finite_adele_ring(ring_of_integers k)) d /\
        v1 IN ring_carrier(finite_adele_ring(ring_of_integers k)) /\
        v2 IN ring_carrier(finite_adele_ring(ring_of_integers k))
        ==> ?s. FINITE s /\
                !kp. kp IN adelic_maximal_compact k
                     ==> ?(p1:rseb_fadele) (p2:rseb_fadele).
                           (p1,p2) IN s /\
                           p1 IN ring_carrier
                                  (finite_adele_ring(ring_of_integers k)) /\
                           p2 IN ring_carrier
                                  (finite_adele_ring(ring_of_integers k)) /\
                           !x y. x IN ring_carrier(adele_ring k) /\
                                 y IN ring_carrier(adele_ring k)
                                 ==> cbd_rs_tensor k c d v1 v2
                                      (ring_add (adele_ring k)
                                         (ring_mul (adele_ring k) x (kp$1$1))
                                         (ring_mul (adele_ring k) y (kp$2$1)),
                                       ring_add (adele_ring k)
                                         (ring_mul (adele_ring k) x (kp$1$2))
                                         (ring_mul (adele_ring k) y
                                                   (kp$2$2))) =
                                     cbd_rs_tensor k c d p1 p2 (x,y)`,
  REWRITE_TAC[cbd_rs_tensor; FST; SND] THEN
  ACCEPT_TAC ADELIC_GAUSSIAN_TENSOR_PAIR_MAXIMAL_COMPACT);;

let RSEB_GL2_ENTRIES = prove
 (`!(r:B ring) (m:B^2^2).
        m IN group_carrier(general_linear_group r)
        ==> m$1$1 IN ring_carrier r /\ m$1$2 IN ring_carrier r /\
            m$2$1 IN ring_carrier r /\ m$2$2 IN ring_carrier r`,
  GEN_TAC THEN
  REWRITE_TAC[FORALL_RING_MAT2; IN_GENERAL_LINEAR_GROUP_MAT2;
              RING_MAT2_COMPONENT] THEN
  SIMP_TAC[]);;

let RSEB_THETA_COORD = prove
 (`!(k:A ring) c (d:rseb_fadele) (v1:rseb_fadele) (v2:rseb_fadele)
    (p1:rseb_fadele) (p2:rseb_fadele) (t:rseb_adele) x0 u1 u2
    (v:rseb_adele^2^2).
        number_field k /\ t IN ring_carrier(adele_ring k) /\
        x0 IN ring_carrier(adele_ring k) /\
        u1 IN ring_carrier(adele_ring k) /\
        u2 IN ring_carrier(adele_ring k) /\
        v IN group_carrier(general_linear_group(adele_ring k)) /\
        (!x y. x IN ring_carrier(adele_ring k) /\
               y IN ring_carrier(adele_ring k)
               ==> cbd_rs_tensor k c d v1 v2
                    (ring_add (adele_ring k)
                       (ring_mul (adele_ring k) x (v$1$1))
                       (ring_mul (adele_ring k) y (v$2$1)),
                     ring_add (adele_ring k)
                       (ring_mul (adele_ring k) x (v$1$2))
                       (ring_mul (adele_ring k) y (v$2$2))) =
                   cbd_rs_tensor k c d p1 p2 (x,y))
        ==> cbd_rs_theta k (cbd_rs_tensor k c d v1 v2) t
              (ring_matrix_mul (adele_ring k)
                 (ring_matrix_mul (adele_ring k)
                    (ring_mat2 (ring_1(adele_ring k)) x0
                               (ring_0(adele_ring k)) (ring_1(adele_ring k)))
                    (ring_mat2 u1 (ring_0(adele_ring k))
                               (ring_0(adele_ring k)) u2))
                 v) =
            family_sum
              ((ring_carrier k CROSS ring_carrier k) DELETE
               (ring_0 k,ring_0 k))
              (\(a1,a2).
                  cbd_rs_tensor k c d p1 p2
                   (ring_mul (adele_ring k) (adele_map k a1)
                             (ring_mul (adele_ring k) t u1),
                    ring_mul (adele_ring k)
                      (ring_add (adele_ring k)
                         (ring_mul (adele_ring k) (adele_map k a1) x0)
                         (adele_map k a2))
                      (ring_mul (adele_ring k) t u2)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[cbd_rs_theta] THEN
  MATCH_MP_TAC FAMILY_SUM_EQ THEN
  REWRITE_TAC[FORALL_PAIR_THM; IN_DELETE; IN_CROSS] THEN
  MAP_EVERY X_GEN_TAC [`a1:A`; `a2:A`] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RSEB_GL2_ENTRIES) THEN
  SUBGOAL_THEN
   `adele_map k (a1:A) IN ring_carrier(adele_ring k) /\
    adele_map k (a2:A) IN ring_carrier(adele_ring k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[APSB_ADELE_MAP_CARRIER]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`adele_ring (k:A ring)`; `t:rseb_adele`; `adele_map (k:A ring) a1`;
    `adele_map (k:A ring) a2`; `x0:rseb_adele`; `u1:rseb_adele`;
    `u2:rseb_adele`; `(v:rseb_adele^2^2)$1$1`; `(v:rseb_adele^2^2)$1$2`;
    `(v:rseb_adele^2^2)$2$1`; `(v:rseb_adele^2^2)$2$2`]
   RSEB_IWASAWA_ROWS) THEN
  ASM_REWRITE_TAC[GSYM RING_MAT2_EXPAND] THEN
  DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_MUL; RING_ADD]);;

(* ------------------------------------------------------------------------- *)
(* Iwasawa coordinates on GL2 of the adeles: g = N(x0) diag(u1,u2) v with v  *)
(* in the maximal compact subgroup; then |det g| = |u1| |u2| and the adelic  *)
(* height of g is |u1| / |u2|.                                               *)
(* ------------------------------------------------------------------------- *)

let RSEB_IWASAWA_COORDS = prove
 (`!(k:A ring) (x0:rseb_adele) u1 u2 (v:rseb_adele^2^2).
        number_field k /\ x0 IN ring_carrier(adele_ring k) /\
        ring_unit (adele_ring k) u1 /\ ring_unit (adele_ring k) u2 /\
        v IN adelic_maximal_compact k
        ==> v IN group_carrier(general_linear_group(adele_ring k)) /\
            ring_matrix_mul (adele_ring k)
              (ring_matrix_mul (adele_ring k)
                 (ring_mat2 (ring_1(adele_ring k)) x0
                            (ring_0(adele_ring k)) (ring_1(adele_ring k)))
                 (ring_mat2 u1 (ring_0(adele_ring k))
                            (ring_0(adele_ring k)) u2))
              v IN group_carrier(general_linear_group(adele_ring k)) /\
            idele_norm k
             (ring_matrix_det (adele_ring k)
               (ring_matrix_mul (adele_ring k)
                 (ring_matrix_mul (adele_ring k)
                    (ring_mat2 (ring_1(adele_ring k)) x0
                               (ring_0(adele_ring k)) (ring_1(adele_ring k)))
                    (ring_mat2 u1 (ring_0(adele_ring k))
                               (ring_0(adele_ring k)) u2))
                 v)) = idele_norm k u1 * idele_norm k u2 /\
            adelic_height k
              (ring_matrix_mul (adele_ring k)
                 (ring_matrix_mul (adele_ring k)
                    (ring_mat2 (ring_1(adele_ring k)) x0
                               (ring_0(adele_ring k)) (ring_1(adele_ring k)))
                    (ring_mat2 u1 (ring_0(adele_ring k))
                               (ring_0(adele_ring k)) u2))
                 v) = idele_norm k u1 / idele_norm k u2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(u1:rseb_adele) IN ring_carrier(adele_ring (k:A ring)) /\
    (u2:rseb_adele) IN ring_carrier(adele_ring k)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
  ASM_SIMP_TAC[RSEB_BOREL_MAT] THEN
  ABBREV_TAC
   `bt:rseb_adele^2^2 =
    ring_mat2 u1 (ring_mul (adele_ring (k:A ring)) x0 u2)
              (ring_0(adele_ring k)) u2` THEN
  SUBGOAL_THEN
   `(v:rseb_adele^2^2) IN adelic_level_zero (k:A ring)
                           (ring_carrier(ring_of_integers k)) /\
    v IN group_carrier(general_linear_group(adele_ring k)) /\
    (!s. s IN complex_embeddings k
         ==> norm(ring_matrix_det complex_ring
                   ((lambda i j. FST(v$i$j) s):complex^2^2)) = &1)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(v:rseb_adele^2^2) IN adelic_maximal_compact (k:A ring)` THEN
    REWRITE_TAC[adelic_maximal_compact; adelic_level_zero; IN_ELIM_THM;
                complex_row_isometry] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(bt:rseb_adele^2^2) IN group_carrier(general_linear_group
                                          (adele_ring (k:A ring))) /\
    bt$2$1 = ring_0(adele_ring k) /\ bt$1$1 = u1 /\ bt$2$2 = u2`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "bt" THEN
    ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_UPPER; RING_MAT2_COMPONENT;
                 RING_MUL];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GENERAL_LINEAR_GROUP_RING_MATRIX_MUL] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`adele_ring (k:A ring)`; `bt:rseb_adele^2^2`;
                   `v:rseb_adele^2^2`] RING_MATRIX_DET_MUL) THEN
    ASM_SIMP_TAC[GENERAL_LINEAR_GROUP_IMP_RING_MATRIX] THEN
    DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN
     `ring_matrix_det (adele_ring (k:A ring)) (bt:rseb_adele^2^2) =
      ring_mul (adele_ring k) u1 u2`
    SUBST1_TAC THENL
     [EXPAND_TAC "bt" THEN
      ASM_SIMP_TAC[RING_MATRIX_DET_MAT2; RING_MUL; RING_0; RING_MUL_RZERO;
                   RING_SUB_RZERO];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `ring_mul (adele_ring (k:A ring)) (u1:rseb_adele) u2`;
      `ring_matrix_det (adele_ring (k:A ring)) (v:rseb_adele^2^2)`]
     IDELE_NORM_MUL) THEN
    ASM_SIMP_TAC[RING_UNIT_MUL] THEN ANTS_TAC THENL
     [UNDISCH_TAC
       `(v:rseb_adele^2^2) IN
        group_carrier(general_linear_group(adele_ring (k:A ring)))` THEN
      SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[IDELE_NORM_MUL; IDELE_NORM_DET_ADELIC_LEVEL_ZERO] THEN
    MATCH_MP_TAC(REAL_RING `p = &1 ==> x * p = x`) THEN
    MATCH_MP_TAC PRODUCT_EQ_1 THEN ASM_SIMP_TAC[];
    MP_TAC(ISPECL [`k:A ring`; `bt:rseb_adele^2^2`; `v:rseb_adele^2^2`]
      ADELIC_HEIGHT_UPPER_TRIANGULAR_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC(REAL_RING `p = &1 ==> x * p = x`) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `ring_matrix_1 (adele_ring (k:A ring)):rseb_adele^2^2`;
      `v:rseb_adele^2^2`] ADELIC_HEIGHT_MUL_MAXIMAL_COMPACT) THEN
    ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_1; RING_MATRIX_MUL_LID;
                 GENERAL_LINEAR_GROUP_IMP_RING_MATRIX;
                 ADELIC_HEIGHT_RING_MATRIX_1]]);;

let RSEB_IWASAWA_FORM = prove
 (`!(k:A ring) (gx:rseb_adele^2^2).
        number_field k /\
        gx IN group_carrier(general_linear_group(adele_ring k))
        ==> ?x0 u1 u2 v.
              x0 IN ring_carrier(adele_ring k) /\
              ring_unit (adele_ring k) u1 /\ ring_unit (adele_ring k) u2 /\
              v IN adelic_maximal_compact k /\
              gx = ring_matrix_mul (adele_ring k)
                     (ring_matrix_mul (adele_ring k)
                        (ring_mat2 (ring_1(adele_ring k)) x0
                           (ring_0(adele_ring k)) (ring_1(adele_ring k)))
                        (ring_mat2 u1 (ring_0(adele_ring k))
                           (ring_0(adele_ring k)) u2))
                     v`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `gx:rseb_adele^2^2`] ADELE_GL2_IWASAWA) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:rseb_adele^2^2`
   (X_CHOOSE_THEN `kc:rseb_adele^2^2` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `ring_unit (adele_ring (k:A ring)) ((b:rseb_adele^2^2)$1$1) /\
    b$1$2 IN ring_carrier(adele_ring k) /\
    ring_unit (adele_ring k) (b$2$2)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `(b:rseb_adele^2^2) IN
      group_carrier(general_linear_group(adele_ring (k:A ring)))` THEN
    GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [RING_MAT2_EXPAND] THEN
    ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_UPPER];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`ring_mul (adele_ring (k:A ring)) ((b:rseb_adele^2^2)$1$2)
              (ring_inv (adele_ring k) (b$2$2))`;
    `(b:rseb_adele^2^2)$1$1`; `(b:rseb_adele^2^2)$2$2`;
    `kc:rseb_adele^2^2`] THEN
  SUBGOAL_THEN
   `(b:rseb_adele^2^2)$1$1 IN ring_carrier(adele_ring (k:A ring)) /\
    b$2$2 IN ring_carrier(adele_ring k) /\
    ring_inv (adele_ring k) (b$2$2) IN ring_carrier(adele_ring k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV; RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MUL; RSEB_BOREL_MAT] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  GEN_REWRITE_TAC LAND_CONV [RING_MAT2_EXPAND] THEN
  ASM_REWRITE_TAC[RING_MAT2_EQ] THEN
  ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_MUL_LINV; RING_MUL_RID]);;

(* ------------------------------------------------------------------------- *)
(* Real arithmetic for the main lemma: the bound of the small part in the    *)
(* variable y = |t| <= 1, and the final bound by a power of mm.              *)
(* ------------------------------------------------------------------------- *)

let RSEB_SMALL_ARITH = prove
 (`!y a e b bs.
        &0 < y /\ y <= &1 /\ &0 < a /\ &0 < e /\ &0 <= b /\ b <= bs
        ==> &1 + b * inv((y * a) * (y * e)) *
                 (y * a + (y * e) * (&1 + y * a)) <=
            (&1 + bs * inv(a * e) * (a + e * (&1 + a))) * inv y`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `inv((y * a) * (y * e)) * (y * a + (y * e) * (&1 + y * a)) =
    inv(a * e) * inv y * (a + e * (&1 + y * a))`
  SUBST1_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`&0 < y`; `&0 < a`; `&0 < e`] THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN `&1 <= inv y` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_INV_1_LE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `b * inv(a * e) * inv y * (a + e * (&1 + y * a)) <=
    bs * inv(a * e) * inv y * (a + e * (&1 + a))`
  MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `&0 <= inv(a * e) /\ &0 <= inv y /\ &0 <= e /\ &0 <= a /\ y * a <= a`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LE_MUL; REAL_LT_IMP_LE] THEN
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_LE_ADD THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_LE_ADD THEN REWRITE_TAC[REAL_POS] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_LE_LADD] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_LE_LADD]];
    ALL_TAC] THEN
  UNDISCH_TAC `&1 <= inv y` THEN REAL_ARITH_TAC);;

let RSEB_FINAL_ARITH = prove
 (`!mm dx al0 as0 kl vo ab bs.
        &1 <= mm /\ &0 <= dx /\ dx <= mm pow 4 /\
        &0 <= al0 /\ al0 <= (ab * &3) * mm pow 6 /\
        &0 <= as0 /\ as0 <= (&1 + &3 * bs) * mm pow 4 /\
        &0 <= kl /\ &0 <= vo /\ &0 <= ab /\ &0 <= bs
        ==> dx * &2 * ((&2 * al0) * kl + as0 * vo) <=
            (&2 * (&6 * ab * kl + (&1 + &3 * bs) * vo)) * mm pow 10`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `&0 <= mm pow 4 /\ mm pow 4 <= mm pow 6 /\
    mm pow 10 = mm pow 4 * mm pow 6`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM REAL_POW_ADD] THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_POW_MONO THEN ASM_REWRITE_TAC[] THEN ARITH_TAC];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `p4 = mm pow 4` THEN ABBREV_TAC `p6 = mm pow 6` THEN
  SUBGOAL_THEN
   `(&2 * al0) * kl <= (&6 * ab * kl) * p6 /\
    as0 * vo <= ((&1 + &3 * bs) * vo) * p6`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [TRANS_TAC REAL_LE_TRANS `(&2 * ((ab * &3) * p6)) * kl` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC;
        REAL_ARITH_TAC];
      TRANS_TAC REAL_LE_TRANS `((&1 + &3 * bs) * p4) * vo` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[];
        SUBST1_TAC(REAL_ARITH
         `((&1 + &3 * bs) * p4) * vo = ((&1 + &3 * bs) * vo) * p4`) THEN
        MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC]];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS
   `dx * (&2 * ((&6 * ab * kl + (&1 + &3 * bs) * vo) * p6))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
    ASM_REAL_ARITH_TAC;
    SUBST1_TAC(REAL_ARITH
     `(&2 * (&6 * ab * kl + (&1 + &3 * bs) * vo)) * p4 * p6 =
      p4 * (&2 * ((&6 * ab * kl + (&1 + &3 * bs) * vo) * p6))`) THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_POS] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_ADD THEN CONJ_TAC THEN
      REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
      ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC]]);;


let RSEB_LARGE_ARITH = prove
 (`!bdl t5 a b y e.
        &0 <= t5 /\ &0 <= a /\ &0 <= b /\ &1 < y /\ &0 < e
        ==> bdl * t5 * (a + b * (&1 + inv(y * e))) <=
            (abs bdl * (a + b * (&1 + inv e))) * t5`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= inv(y * e) /\ inv(y * e) <= inv e`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[REAL_LE_INV_EQ] THEN MATCH_MP_TAC REAL_LE_MUL THEN
      ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REWRITE_TAC[] THEN
      GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS
   `abs bdl * t5 * (a + b * (&1 + inv(y * e)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_ABS_LE] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_ADD THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
    ASM_REAL_ARITH_TAC;
    SUBST1_TAC(REAL_ARITH
     `(abs bdl * (a + b * (&1 + inv e))) * t5 =
      abs bdl * t5 * (a + b * (&1 + inv e))`) THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_LE_LADD] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_LE_LADD]]);;

let RSEB_AL_ARITH = prove
 (`!mm i1 i2 ab.
        &1 <= mm /\ &0 <= i1 /\ i1 <= mm /\ &0 <= i2 /\ i2 <= mm /\ &0 <= ab
        ==> ab * (i2 pow 5 + i1 pow 5 * (&1 + i2)) <= (ab * &3) * mm pow 6`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `i2 pow 5 <= mm pow 5 /\
    i1 pow 5 * (&1 + i2) <= mm pow 5 * (&1 + mm) /\
    mm pow 5 <= mm pow 6 /\
    mm pow 5 * (&1 + mm) = mm pow 5 + mm pow 6`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC REAL_LE_MUL2 THEN
      ASM_SIMP_TAC[REAL_POW_LE; REAL_POW_LE2] THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_POW_MONO THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
      CONV_TAC REAL_RING];
    ALL_TAC] THEN
  SUBST1_TAC(REAL_ARITH `(ab * &3) * mm pow 6 = ab * (&3 * mm pow 6)`) THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC);;

let RSEB_AS_ARITH = prove
 (`!mm a e bs.
        &1 <= mm /\ &0 < a /\ a <= mm /\ inv a <= mm /\
        &0 < e /\ e <= mm /\ inv e <= mm /\ &0 <= bs
        ==> &1 + bs * inv(a * e) * (a + e * (&1 + a)) <=
            (&1 + &3 * bs) * mm pow 4`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[REAL_INV_MUL] THEN
  SUBGOAL_THEN
   `(inv a * inv e) * (a + e * (&1 + a)) <=
    (mm * mm) * (mm + mm * (&1 + mm))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL2 THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN
      ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LT_IMP_LE];
      MATCH_MP_TAC REAL_LE_MUL2 THEN
      ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LT_IMP_LE];
      MATCH_MP_TAC REAL_LE_ADD THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_ADD2 THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&1 <= mm pow 4 /\ mm pow 3 <= mm pow 4 /\
    (mm * mm) * (mm + mm * (&1 + mm)) = &2 * mm pow 3 + mm pow 4`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE_1 THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC REAL_POW_MONO THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
      CONV_TAC REAL_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `bs * (inv a * inv e) * (a + e * (&1 + a)) <= bs * (&3 * mm pow 4)`
  MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  UNDISCH_TAC `&1 <= mm pow 4` THEN REAL_ARITH_TAC);;

let RSEB_DX_ARITH = prove
 (`!mm a e x.
        &1 <= mm /\ &0 < a /\ a <= mm /\ &0 < e /\ e <= mm /\
        &1 < x /\ x <= &2
        ==> (a * e) rpow x <= mm pow 4`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC REAL_LE_TRANS `(mm * mm) rpow x` THEN CONJ_TAC THENL
   [MATCH_MP_TAC RPOW_LE2 THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
      MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `(mm * mm) rpow (&2)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC RPOW_MONO_LE THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`&1`; `mm:real`; `&1`; `mm:real`] REAL_LE_MUL2) THEN
    ASM_REAL_ARITH_TAC;
    REWRITE_TAC[RPOW_POW] THEN MATCH_MP_TAC REAL_EQ_IMP_LE THEN
    CONV_TAC REAL_RING]);;

let RSEB_MAIN_ALG = prove
 (`!dx q dq (iz:complex) pol rb bw.
        &0 <= dx /\ dq = dx * q /\ dx * rb <= bw
        ==> norm(iz - Cx q * pol) <= rb
            ==> norm(Cx dx * iz - Cx dq * pol) <= bw`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `Cx dx * iz - Cx dq * pol = Cx dx * (iz - Cx q * pol)`
  SUBST1_TAC THENL
   [ASM_REWRITE_TAC[CX_MUL] THEN CONV_TAC COMPLEX_RING; ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX] THEN
  TRANS_TAC REAL_LE_TRANS `dx * rb` THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[real_abs] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The main lemma: in Iwasawa coordinates gx = N(x0) diag(u1,u2) v the       *)
(* Eisenstein series at 1 < x <= 2 is                                        *)
(*   vq * (|u1| |u2|)^(x-1) * (integral of et |t|^(2x-2) over |t| <= 1)      *)
(* up to bm * mm^10, when |u1|, |u2| and their inverses are at most mm.      *)
(* ------------------------------------------------------------------------- *)

let rseb_main_tm =
 `!(x0:rseb_adele) u1 u2 (v:rseb_adele^2^2) x mm.
     x0 IN ring_carrier(adele_ring (k:A ring)) /\
     ring_unit (adele_ring k) u1 /\
     ring_unit (adele_ring k) u2 /\
     v IN adelic_maximal_compact k /\ &1 < x /\ x <= &2 /\
     &1 <= mm /\
     idele_norm k u1 <= mm /\ inv(idele_norm k u1) <= mm /\
     idele_norm k u2 <= mm /\ inv(idele_norm k u2) <= mm
     ==> norm(cbd_rs_eis k (mi:rseb_adele measure_space) dom
               (cbd_rs_tensor k c d v1 v2) et x
               (ring_matrix_mul (adele_ring k)
                  (ring_matrix_mul (adele_ring k)
                     (ring_mat2 (ring_1(adele_ring k)) x0
                        (ring_0(adele_ring k))
                        (ring_1(adele_ring k)))
                     (ring_mat2 u1 (ring_0(adele_ring k))
                        (ring_0(adele_ring k)) u2))
                  v) -
              Cx(vq * (idele_norm k u1 * idele_norm k u2) rpow
                      (x - &1)) *
              measure_integral (restrict_measure mi dom)
                (\t. et t *
                     Cx(if idele_norm k t <= &1
                        then idele_norm k t rpow (&2 * x - &2)
                        else &0)))
         <= bm * mm pow 10`;;

let rseb_main_vars =
  [`k:A ring`; `mi:rseb_adele measure_space`; `dom:rseb_adele->bool`;
   `c:real`; `d:rseb_fadele`; `v1:rseb_fadele`; `v2:rseb_fadele`;
   `et:rseb_adele->complex`];;

let RSEB_MAIN = prove
 (list_mk_forall(rseb_main_vars,
   mk_imp(
    `number_field (k:A ring) /\
     haar_measure (unit_group(adele_ring k)) (idele_topology k)
                  (mi:rseb_adele measure_space) /\
     fundamental_domain (principal_ideles k) (ring_mul (adele_ring k))
                        mi dom /\
     &0 < c /\ ring_unit (finite_adele_ring(ring_of_integers k)) d /\
     v1 IN ring_carrier(finite_adele_ring(ring_of_integers k)) /\
     v2 IN ring_carrier(finite_adele_ring(ring_of_integers k)) /\
     hecke_character k et /\ has_modulus k et (&0)`,
    list_mk_exists([`vq:real`; `bm:real`],
                   mk_conj(`&0 <= bm`,rseb_main_tm)))),
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `mi:rseb_adele measure_space`; `dom:rseb_adele->bool`]
   RSEB_NORM_INTEGRALS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `vo:real` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC
   `kl = measure_real_integral
          (restrict_measure (mi:rseb_adele measure_space) dom)
          (\t:rseb_adele. idele_norm (k:A ring) t *
                          inv(&1 + idele_norm k t pow 2))` THEN
  MP_TAC(ISPECL
   [`k:A ring`; `c:real`; `d:rseb_fadele`; `v1:rseb_fadele`;
    `v2:rseb_fadele`; `&5`] RS_THETA_BOUND_LARGE) THEN
  ASM_REWRITE_TAC[REAL_OF_NUM_LE; ARITH] THEN
  DISCH_THEN(X_CHOOSE_THEN `bdl:real` (LABEL_TAC "lg")) THEN
  MP_TAC(ISPECL [`k:A ring`; `c:real`; `d:rseb_fadele`]
    RSEB_THETA_SMALL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `vq:real`
   (MP_TAC o REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM])) THEN
  DISCH_THEN(X_CHOOSE_THEN `bf:rseb_fadele->rseb_fadele->real`
   (LABEL_TAC "sm")) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `c:real`; `d:rseb_fadele`; `v1:rseb_fadele`;
    `v2:rseb_fadele`] RSEB_TENSOR_COMPACT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `s0:rseb_fadele#rseb_fadele->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "kc"))) THEN
  MP_TAC(REWRITE_RULE[FORALL_PAIR_THM; FST; SND] (ISPECL
   [`\p:rseb_fadele#rseb_fadele.
        (bf:rseb_fadele->rseb_fadele->real) (FST p) (SND p)`;
    `s0:rseb_fadele#rseb_fadele->bool`] UPPER_BOUND_FINITE_SET_REAL)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `bs0:real` (LABEL_TAC "bs")) THEN
  MAP_EVERY EXISTS_TAC
   [`vq:real`;
    `&2 * (&6 * abs bdl * kl + (&1 + &3 * abs bs0) * vo)`] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_POS] THEN
    MATCH_MP_TAC REAL_LE_ADD THEN CONJ_TAC THEN
    REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC
   [`x0:rseb_adele`; `u1:rseb_adele`; `u2:rseb_adele`; `v:rseb_adele^2^2`;
    `x:real`; `mm:real`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `x0:rseb_adele`; `u1:rseb_adele`; `u2:rseb_adele`;
    `v:rseb_adele^2^2`] RSEB_IWASAWA_COORDS) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `gx:rseb_adele^2^2 =
    ring_matrix_mul (adele_ring (k:A ring))
      (ring_matrix_mul (adele_ring k)
         (ring_mat2 (ring_1(adele_ring k)) x0
                    (ring_0(adele_ring k)) (ring_1(adele_ring k)))
         (ring_mat2 u1 (ring_0(adele_ring k)) (ring_0(adele_ring k)) u2))
      v` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `&0 < idele_norm (k:A ring) (u1:rseb_adele) /\
    &0 < idele_norm k (u2:rseb_adele)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[IDELE_NORM_POS]; ALL_TAC] THEN
  REMOVE_THEN "kc" (MP_TAC o SPEC `v:rseb_adele^2^2`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `p1:rseb_fadele`
   (X_CHOOSE_THEN `p2:rseb_fadele`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ti")))))) THEN
  REMOVE_THEN "sm" (MP_TAC o SPECL [`p1:rseb_fadele`; `p2:rseb_fadele`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "sm1")) THEN
  REMOVE_THEN "bs" (MP_TAC o SPECL [`p1:rseb_fadele`; `p2:rseb_fadele`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[cbd_rs_eis] THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `mi:rseb_adele measure_space`; `dom:rseb_adele->bool`;
    `et:rseb_adele->complex`;
    `\t:rseb_adele. cbd_rs_theta (k:A ring) (cbd_rs_tensor k c d v1 v2) t
                      (gx:rseb_adele^2^2)`;
    `vo:real`; `x:real`;
    `vq * inv(idele_norm (k:A ring) (u1:rseb_adele) *
              idele_norm k (u2:rseb_adele))`;
    `abs bdl * (inv(idele_norm (k:A ring) (u2:rseb_adele)) pow 5 +
                inv(idele_norm k (u1:rseb_adele)) pow 5 *
                (&1 + inv(idele_norm k u2)))`;
    `&1 + abs bs0 *
          inv(idele_norm (k:A ring) (u1:rseb_adele) *
              idele_norm k (u2:rseb_adele)) *
          (idele_norm k u1 + idele_norm k u2 * (&1 + idele_norm k u1))`]
   RSEB_SPLIT) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [RSEB_NONNEG_TAC;
      RSEB_NONNEG_TAC;
      MATCH_MP_TAC RS_EIS_INTEGRABLE THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `t:rseb_adele` THEN STRIP_TAC THEN
      REMOVE_THEN "lg" (MP_TAC o SPECL
       [`t:rseb_adele`; `x0:rseb_adele`; `u1:rseb_adele`; `u2:rseb_adele`;
        `v:rseb_adele^2^2`]) THEN
      ASM_REWRITE_TAC[RPOW_NEG; RPOW_POW; REAL_INV_POW] THEN
      MATCH_MP_TAC(REAL_ARITH `a <= b ==> n <= a ==> n <= b`) THEN
      MATCH_MP_TAC RSEB_LARGE_ARITH THEN
      ASM_SIMP_TAC[REAL_POW_LE; REAL_LE_INV_EQ; REAL_LT_IMP_LE;
                   IDELE_NORM_POS];
      X_GEN_TAC `t:rseb_adele` THEN STRIP_TAC THEN
      SUBGOAL_THEN `&0 < idele_norm (k:A ring) (t:rseb_adele)`
      ASSUME_TAC THENL [ASM_SIMP_TAC[IDELE_NORM_POS]; ALL_TAC] THEN
      MP_TAC(ISPECL
       [`k:A ring`; `c:real`; `d:rseb_fadele`; `v1:rseb_fadele`;
        `v2:rseb_fadele`; `p1:rseb_fadele`; `p2:rseb_fadele`;
        `t:rseb_adele`; `x0:rseb_adele`; `u1:rseb_adele`; `u2:rseb_adele`;
        `v:rseb_adele^2^2`] RSEB_THETA_COORD) THEN
      ASM_SIMP_TAC[RING_UNIT_IN_CARRIER] THEN DISCH_THEN SUBST1_TAC THEN
      REMOVE_THEN "sm1" (MP_TAC o SPECL
       [`x0:rseb_adele`;
        `ring_mul (adele_ring (k:A ring)) (t:rseb_adele) u1`;
        `ring_mul (adele_ring (k:A ring)) (t:rseb_adele) u2`]) THEN
      ASM_SIMP_TAC[RING_UNIT_MUL; IDELE_NORM_MUL] THEN
      SUBGOAL_THEN
       `(vq * inv(idele_norm (k:A ring) (u1:rseb_adele) *
                  idele_norm k (u2:rseb_adele))) *
        inv(idele_norm k (t:rseb_adele) pow 2) =
        vq * inv((idele_norm k t * idele_norm k u1) *
                 (idele_norm k t * idele_norm k u2))`
      SUBST1_TAC THENL
       [REWRITE_TAC[REAL_INV_MUL; REAL_POW_2] THEN REAL_ARITH_TAC;
        ALL_TAC] THEN
      MATCH_MP_TAC(REAL_ARITH `a <= b ==> n <= a ==> n <= b`) THEN
      MATCH_MP_TAC RSEB_SMALL_ARITH THEN ASM_REWRITE_TAC[] THEN
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RSEB_MAIN_ALG THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC RPOW_POS_LE THEN MATCH_MP_TAC REAL_LE_MUL THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE];
    SUBGOAL_THEN
     `&0 < idele_norm (k:A ring) (u1:rseb_adele) * idele_norm k
                                                     (u2:rseb_adele)`
    ASSUME_TAC THENL [ASM_SIMP_TAC[REAL_LT_MUL]; ALL_TAC] THEN
    ASM_SIMP_TAC[RPOW_SUB; RPOW_POW; REAL_POW_1; real_div] THEN
    REAL_ARITH_TAC;
    MATCH_MP_TAC RSEB_FINAL_ARITH THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_ABS_POS; RSEB_DX_ARITH] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RPOW_POS_LE THEN MATCH_MP_TAC REAL_LE_MUL THEN
      ASM_SIMP_TAC[REAL_LT_IMP_LE];
      RSEB_NONNEG_TAC;
      MATCH_MP_TAC RSEB_AL_ARITH THEN
      ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LT_IMP_LE; REAL_ABS_POS];
      RSEB_NONNEG_TAC;
      MATCH_MP_TAC RSEB_AS_ARITH THEN
      ASM_REWRITE_TAC[REAL_ABS_POS]]]);;

(* ------------------------------------------------------------------------- *)
(* Iwasawa coordinates on a Siegel union: the height is bounded below, the   *)
(* idele norm of the determinant is bounded above and below, hence |u1|,     *)
(* |u2| and their inverses are at most a constant times 1 + height.          *)
(* ------------------------------------------------------------------------- *)

let RSEB_SQUARE_BOUND = prove
 (`!x. x <= &1 + x * x`,
  GEN_TAC THEN MP_TAC(SPEC `x - &1 / &2` REAL_LE_SQUARE) THEN
  REAL_ARITH_TAC);;

let RSEB_COORD_ARITH = prove
 (`!a e dl du hh.
        &0 < a /\ &0 < e /\ &0 < dl /\ dl <= a * e /\ a * e <= du /\
        &0 < hh /\ hh <= a / e
        ==> a <= (&1 + abs du + inv(dl * hh) + abs du * inv hh + inv dl) *
                 (&1 + a / e) /\
            inv a <= (&1 + abs du + inv(dl * hh) + abs du * inv hh + inv dl) *
                     (&1 + a / e) /\
            e <= (&1 + abs du + inv(dl * hh) + abs du * inv hh + inv dl) *
                 (&1 + a / e) /\
            inv e <= (&1 + abs du + inv(dl * hh) + abs du * inv hh + inv dl) *
                     (&1 + a / e)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `h = a / e` THEN ABBREV_TAC `dt = a * e` THEN
  SUBGOAL_THEN `&0 < h /\ &0 < dt /\ &0 < inv hh /\ &0 < inv dl /\
                &0 < inv(dl * hh)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_INV_EQ; REAL_LT_MUL] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `a * a = dt * h /\ inv a * inv a = inv(dt * h) /\
    e * e = dt * inv h /\ inv e * inv e = h * inv dt`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["dt"; "h"] THEN
    MAP_EVERY UNDISCH_TAC [`&0 < a`; `&0 < e`] THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `dt * h <= abs du * h /\ inv(dt * h) <= inv(dl * hh) /\
    dt * inv h <= abs du * inv hh /\ h * inv dt <= h * inv dl`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_INV2 THEN ASM_SIMP_TAC[REAL_LT_MUL] THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_MUL2 THEN
      REPEAT CONJ_TAC THENL
       [ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC;
        ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LT_IMP_LE];
        MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REWRITE_TAC[]];
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
      MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(SPEC `a:real` RSEB_SQUARE_BOUND) THEN
  MP_TAC(SPEC `inv a:real` RSEB_SQUARE_BOUND) THEN
  MP_TAC(SPEC `e:real` RSEB_SQUARE_BOUND) THEN
  MP_TAC(SPEC `inv e:real` RSEB_SQUARE_BOUND) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `&0 <= abs du * h /\ &0 <= inv(dl * hh) * h /\
    &0 <= abs du * inv hh /\
    &0 <= (abs du * inv hh) * h /\ &0 <= inv dl * h`
  MP_TAC THENL
   [REPEAT CONJ_TAC THEN REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MAP_EVERY UNDISCH_TAC
   [`dt * h <= abs du * h`; `inv(dt * h) <= inv(dl * hh)`;
    `dt * inv h <= abs du * inv hh`; `h * inv dt <= h * inv dl`;
    `&0 < h`; `&0 < inv hh`; `&0 < inv dl`; `&0 < inv(dl * hh)`] THEN
  REAL_ARITH_TAC);;


let RSEB_PRODUCT_LOWER = prove
 (`!(s:B->bool) f lo.
        FINITE s /\ &0 <= lo /\ (!x. x IN s ==> lo <= f x)
        ==> lo pow (CARD s) <= product s f`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GSYM PRODUCT_CONST] THEN
  MATCH_MP_TAC PRODUCT_LE THEN ASM_SIMP_TAC[]);;

let RSEB_PRODUCT_UPPER = prove
 (`!(s:B->bool) f hi.
        FINITE s /\ (!x. x IN s ==> &0 <= f x /\ f x <= hi)
        ==> product s f <= hi pow (CARD s)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GSYM PRODUCT_CONST] THEN
  MATCH_MP_TAC PRODUCT_LE THEN ASM_SIMP_TAC[]);;

let RSEB_SIEGEL_COORDS = prove
 (`!(k:A ring) (ts:rseb_adele^2^2->bool) c0 u0 d1 d2.
        number_field k /\ FINITE ts /\
        ts SUBSET group_carrier(general_linear_group(adele_ring k)) /\
        &0 < c0 /\ &0 < d1
        ==> ?cz hh.
              &0 < cz /\ &0 < hh /\
              !gx. gx IN siegel_union k ts c0 u0 d1 d2
                   ==> hh <= adelic_height k gx /\
                       ?x0 u1 u2 v.
                         x0 IN ring_carrier(adele_ring k) /\
                         ring_unit (adele_ring k) u1 /\
                         ring_unit (adele_ring k) u2 /\
                         v IN adelic_maximal_compact k /\
                         gx = ring_matrix_mul (adele_ring k)
                                (ring_matrix_mul (adele_ring k)
                                   (ring_mat2 (ring_1(adele_ring k)) x0
                                      (ring_0(adele_ring k))
                                      (ring_1(adele_ring k)))
                                   (ring_mat2 u1 (ring_0(adele_ring k))
                                      (ring_0(adele_ring k)) u2))
                                v /\
                         idele_norm k u1 <= cz * (&1 + adelic_height k gx) /\
                         inv(idele_norm k u1) <=
                         cz * (&1 + adelic_height k gx) /\
                         idele_norm k u2 <= cz * (&1 + adelic_height k gx) /\
                         inv(idele_norm k u2) <=
                         cz * (&1 + adelic_height k gx)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `n = CARD(complex_embeddings (k:A ring))` THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_COMPLEX_EMBEDDINGS) THEN
  MP_TAC(ISPECL [`k:A ring`; `ts:rseb_adele^2^2->bool`]
    ADELIC_HEIGHT_MUL_COMPACT_BOUNDS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC FINITE_IMP_COMPACT_IN THEN
    ASM_REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `kap:real` (X_CHOOSE_THEN `bup:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "hc"))))) THEN
  SUBGOAL_THEN
   `!x:rseb_adele^2^2. x IN ts
        ==> x IN group_carrier(general_linear_group(adele_ring (k:A ring))) /\
            ring_matrix (adele_ring k) x /\
            ring_unit (adele_ring k) (ring_matrix_det (adele_ring k) x) /\
            &0 < idele_norm k (ring_matrix_det (adele_ring k) x)`
  (LABEL_TAC "tsf") THENL
   [X_GEN_TAC `x:rseb_adele^2^2` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(x:rseb_adele^2^2) IN
      group_carrier(general_linear_group(adele_ring (k:A ring)))`
    MP_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    SIMP_TAC[IN_GENERAL_LINEAR_GROUP] THEN ASM_SIMP_TAC[IDELE_NORM_POS];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\x:rseb_adele^2^2.
       idele_norm (k:A ring) (ring_matrix_det (adele_ring k) x)`;
    `ts:rseb_adele^2^2->bool`] LOWER_BOUND_FINITE_SET_REAL_POS) THEN
  MP_TAC(ISPECL
   [`\x:rseb_adele^2^2.
       idele_norm (k:A ring) (ring_matrix_det (adele_ring k) x)`;
    `ts:rseb_adele^2^2->bool`] UPPER_BOUND_FINITE_SET_REAL) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `du0:real` (LABEL_TAC "du")) THEN
  DISCH_THEN(X_CHOOSE_THEN `dl0:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "dl"))) THEN
  ABBREV_TAC `hh = kap * c0 pow n` THEN
  ABBREV_TAC `dlo = d1 pow n * dl0` THEN
  ABBREV_TAC `dup = d2 pow n * du0` THEN
  SUBGOAL_THEN `&0 < hh /\ &0 < dlo` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["hh"; "dlo"] THEN
    ASM_SIMP_TAC[REAL_LT_MUL; REAL_POW_LT];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`&1 + abs dup + inv(dlo * hh) + abs dup * inv hh + inv dlo`;
    `hh:real`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH
     `&0 <= a /\ &0 < b /\ &0 <= c /\ &0 < d ==> &0 < &1 + a + b + c + d`) THEN
    ASM_SIMP_TAC[REAL_ABS_POS; REAL_LT_INV_EQ; REAL_LT_MUL; REAL_LE_MUL;
                 REAL_LE_INV_EQ; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  X_GEN_TAC `gx:rseb_adele^2^2` THEN
  REWRITE_TAC[siegel_union; IN_UNIONS; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `uu:rseb_adele^2^2->bool`
   (CONJUNCTS_THEN2 (X_CHOOSE_THEN `xt:rseb_adele^2^2` STRIP_ASSUME_TAC)
                    MP_TAC)) THEN
  ASM_REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `g0:rseb_adele^2^2` STRIP_ASSUME_TAC) THEN
  USE_THEN "tsf" (MP_TAC o SPEC `xt:rseb_adele^2^2`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN
   `(g0:rseb_adele^2^2) IN adelic_level_zero (k:A ring)
                            (ring_carrier(ring_of_integers k)) /\
    (!s. s IN complex_embeddings k
         ==> c0 <= arch_local_height
                    ((lambda i j. FST(g0$i$j) s):complex^2^2) /\
             d1 <= norm(ring_matrix_det complex_ring
                         ((lambda i j. FST(g0$i$j) s):complex^2^2)) /\
             norm(ring_matrix_det complex_ring
                   ((lambda i j. FST(g0$i$j) s):complex^2^2)) <= d2)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `(g0:rseb_adele^2^2) IN centre_cut_siegel_set (k:A ring) c0 u0 d1 d2` THEN
    REWRITE_TAC[centre_cut_siegel_set; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(g0:rseb_adele^2^2) IN
    group_carrier(general_linear_group(adele_ring (k:A ring)))`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `(g0:rseb_adele^2^2) IN adelic_level_zero (k:A ring)
                              (ring_carrier(ring_of_integers k))` THEN
    SIMP_TAC[adelic_level_zero; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix (adele_ring (k:A ring)) (g0:rseb_adele^2^2) /\
    ring_unit (adele_ring k) (ring_matrix_det (adele_ring k) g0)`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM IN_GENERAL_LINEAR_GROUP]; ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && lhand(concl th) = `gx:rseb_adele^2^2`)) THEN
  SUBGOAL_THEN `c0 pow n <= adelic_height (k:A ring) (g0:rseb_adele^2^2)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `g0:rseb_adele^2^2`; `ring_1(adele_ring (k:A ring))`]
     ADELIC_HEIGHT_LEVEL_ZERO_MUL_SCALAR) THEN
    ASM_SIMP_TAC[RING_UNIT_1; RING_MATRIX_SCALAR_1; RING_MATRIX_MUL_RID] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[arch_height] THEN
    EXPAND_TAC "n" THEN MATCH_MP_TAC RSEB_PRODUCT_LOWER THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN X_GEN_TAC `s:A->complex` THEN
    DISCH_TAC THEN
    SUBGOAL_THEN
     `((lambda i j. ((ring_matrix_map FST (g0:rseb_adele^2^2))$i$j) s)
       :complex^2^2) = (lambda i j. FST(g0$i$j) s)`
    SUBST1_TAC THENL
     [SIMP_TAC[CART_EQ; LAMBDA_BETA; RING_MATRIX_MAP_COMPONENT];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `d1 pow n <= idele_norm (k:A ring)
                 (ring_matrix_det (adele_ring k) (g0:rseb_adele^2^2)) /\
    idele_norm k (ring_matrix_det (adele_ring k) g0) <= d2 pow n`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[IDELE_NORM_DET_ADELIC_LEVEL_ZERO] THEN EXPAND_TAC "n" THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RSEB_PRODUCT_LOWER THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
      MATCH_MP_TAC RSEB_PRODUCT_UPPER THEN ASM_SIMP_TAC[NORM_POS_LE]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `hh <= adelic_height (k:A ring)
           (ring_matrix_mul (adele_ring k) (g0:rseb_adele^2^2)
      (xt:rseb_adele^2^2))`
  ASSUME_TAC THENL
   [REMOVE_THEN "hc" (MP_TAC o SPECL
     [`g0:rseb_adele^2^2`; `xt:rseb_adele^2^2`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    MATCH_MP_TAC(REAL_ARITH `a <= b ==> b <= c ==> a <= c`) THEN
    EXPAND_TAC "hh" THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_mul (adele_ring (k:A ring)) (g0:rseb_adele^2^2)
      (xt:rseb_adele^2^2) IN
    group_carrier(general_linear_group(adele_ring k)) /\
    dlo <= idele_norm k
            (ring_matrix_det (adele_ring k)
              (ring_matrix_mul (adele_ring k) g0 (xt:rseb_adele^2^2))) /\
    idele_norm k
     (ring_matrix_det (adele_ring k)
       (ring_matrix_mul (adele_ring k) g0 (xt:rseb_adele^2^2))) <= dup`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[GENERAL_LINEAR_GROUP_RING_MATRIX_MUL; RING_MATRIX_DET_MUL;
                 IDELE_NORM_MUL] THEN
    MAP_EVERY EXPAND_TAC ["dlo"; "dup"] THEN CONJ_TAC THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN
    ASM_SIMP_TAC[REAL_POW_LE; REAL_LT_IMP_LE; IDELE_NORM_POS];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `ring_matrix_mul (adele_ring (k:A ring)) (g0:rseb_adele^2^2)
      (xt:rseb_adele^2^2)`]
   RSEB_IWASAWA_FORM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `x0:rseb_adele` (X_CHOOSE_THEN `u1:rseb_adele`
   (X_CHOOSE_THEN `u2:rseb_adele` (X_CHOOSE_THEN `v:rseb_adele^2^2`
     STRIP_ASSUME_TAC)))) THEN
  MAP_EVERY EXISTS_TAC
   [`x0:rseb_adele`; `u1:rseb_adele`; `u2:rseb_adele`; `v:rseb_adele^2^2`] THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) &&
    lhand(concl th) =
    `ring_matrix_mul (adele_ring (k:A ring)) (g0:rseb_adele^2^2)
      (xt:rseb_adele^2^2)`)) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `x0:rseb_adele`; `u1:rseb_adele`; `u2:rseb_adele`;
    `v:rseb_adele^2^2`] RSEB_IWASAWA_COORDS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN STRIP_ASSUME_TAC th) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`idele_norm (k:A ring) (u1:rseb_adele)`;
    `idele_norm (k:A ring) (u2:rseb_adele)`;
    `dlo:real`; `dup:real`; `hh:real`] RSEB_COORD_ARITH) THEN
  ASM_SIMP_TAC[IDELE_NORM_POS]);;

(* ------------------------------------------------------------------------- *)
(* Auxiliary facts for the two theorems: the points of a fundamental domain  *)
(* are ideles; the passage from 1 + height to the height; the comparison of  *)
(* the polar term at a point and at its translate by a central idele.        *)
(* ------------------------------------------------------------------------- *)

let RSEB_DOM_UNITS = prove
 (`!(k:A ring) (mi:rseb_adele measure_space) (dom:rseb_adele->bool).
        number_field k /\
        haar_measure (unit_group(adele_ring k)) (idele_topology k) mi /\
        fundamental_domain (principal_ideles k) (ring_mul (adele_ring k))
                           mi dom
        ==> dom IN measure_sets mi /\
            measure_carrier(restrict_measure mi dom) = dom /\
            !t. t IN dom ==> ring_unit (adele_ring k) t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(dom:rseb_adele->bool) IN measure_sets mi` ASSUME_TAC THENL
   [ASM_SMT_TAC[fundamental_domain]; ALL_TAC] THEN
  ASM_SIMP_TAC[RESTRICT_MEASURE] THEN
  SUBGOAL_THEN `radon_measure (idele_topology (k:A ring)) mi` ASSUME_TAC THENL
   [ASM_MESON_TAC[haar_measure]; ALL_TAC] THEN
  MP_TAC(ISPECL [`mi:rseb_adele measure_space`; `dom:rseb_adele->bool`]
    MEASURE_SETS_SUBSET_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(SUBST1_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [radon_measure]) THEN
  ASM_SIMP_TAC[TOPSPACE_IDELE_TOPOLOGY; SUBSET; IN_ELIM_THM]);;

let RSEB_HEIGHT_ARITH = prove
 (`!cz hh hg.
        &0 < cz /\ &0 < hh /\ hh <= hg
        ==> &1 <= ((&1 + cz) * (&1 + inv hh)) * hg /\
            (!q. q <= cz * (&1 + hg)
                 ==> q <= ((&1 + cz) * (&1 + inv hh)) * hg)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&1 <= inv hh * hg` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`inv hh:real`; `hh:real`; `hg:real`] REAL_LE_LMUL) THEN
    ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LT_IMP_LE; REAL_MUL_LINV;
                 REAL_LT_IMP_NZ];
    ALL_TAC] THEN
  SUBGOAL_THEN `cz <= cz * (inv hh * hg) /\ &0 <= cz * hg`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_REAL_ARITH_TAC;
    X_GEN_TAC `q:real` THEN DISCH_TAC THEN ASM_REAL_ARITH_TAC]);;

let RSEB_RPOW_MIN = prove
 (`!z x. &0 < z /\ &1 < x /\ x <= &2 ==> min (&1) z <= z rpow (x - &1)`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `&1 <= z` THENL
   [MATCH_MP_TAC(REAL_ARITH `&1 <= y ==> min (&1) z <= y`) THEN
    MATCH_MP_TAC RPOW_LE_1 THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC(REAL_ARITH `z <= y ==> min (&1) z <= y`) THEN
    MP_TAC(ISPECL [`&1`; `x - &1`; `z:real`] RPOW_MONO_INV) THEN
    REWRITE_TAC[RPOW_POW; REAL_POW_1] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REAL_ARITH_TAC]);;

let RSEB_DX1_ARITH = prove
 (`!mm a e x.
        &1 <= mm /\ &0 < a /\ a <= mm /\ &0 < e /\ e <= mm /\
        &1 < x /\ x <= &2
        ==> (a * e) rpow (x - &1) <= mm pow 2`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC REAL_LE_TRANS `(mm * mm) rpow (x - &1)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC RPOW_LE2 THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
      MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `(mm * mm) rpow (&1)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC RPOW_MONO_LE THEN
    MP_TAC(ISPECL [`&1`; `mm:real`; `&1`; `mm:real`] REAL_LE_MUL2) THEN
    ASM_REAL_ARITH_TAC;
    REWRITE_TAC[RPOW_POW; REAL_POW_1; REAL_POW_2; REAL_LE_REFL]]);;

let RSEB_UNIT_CIRCLE_GAP = prove
 (`!w y. norm w = &1 /\ ~(w = Cx(&1))
         ==> &0 < &1 - Re w /\
             &2 * y * (&1 - Re w) <= norm(cnj w - Cx y) pow 2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `Re w pow 2 + Im w pow 2 = &1` ASSUME_TAC THENL
   [MP_TAC(SPEC `w:complex` (GEN_ALL COMPLEX_SQNORM)) THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < norm(w - Cx(&1)) pow 2` MP_TAC THENL
   [MATCH_MP_TAC REAL_POW_LT THEN
    ASM_REWRITE_TAC[COMPLEX_NORM_NZ; COMPLEX_SUB_0];
    ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_SQNORM; RE_SUB; IM_SUB; RE_CNJ; IM_CNJ; RE_CX;
              IM_CX] THEN
  MP_TAC(SPEC `&1 - y` REAL_LE_SQUARE) THEN
  POP_ASSUM MP_TAC THEN REAL_ARITH_TAC);;

let RSEB_CENTRE_TRICK = prove
 (`!w ea p yy ba bw m0.
        norm w = &1 /\ ~(w = Cx(&1)) /\ &0 < m0 /\ m0 <= yy /\
        norm(ea - p) <= ba /\ norm(cnj w * ea - Cx yy * p) <= bw
        ==> norm p <= &1 + (ba + bw) pow 2 * inv(&2 * m0 * (&1 - Re w))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`w:complex`; `yy:real`] RSEB_UNIT_CIRCLE_GAP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `&0 < &2 * m0 * (&1 - Re w) /\
    &2 * m0 * (&1 - Re w) <= norm(cnj w - Cx yy) pow 2`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_MUL THEN REWRITE_TAC[REAL_OF_NUM_LT; ARITH] THEN
      MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[];
      TRANS_TAC REAL_LE_TRANS `&2 * yy * (&1 - Re w)` THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_POS] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]];
    ALL_TAC] THEN
  ABBREV_TAC `cl = &2 * m0 * (&1 - Re w)` THEN
  ABBREV_TAC `qn = norm(cnj w - Cx yy)` THEN
  SUBGOAL_THEN `&0 <= qn` ASSUME_TAC THENL
   [EXPAND_TAC "qn" THEN REWRITE_TAC[NORM_POS_LE]; ALL_TAC] THEN
  SUBGOAL_THEN `qn * norm(p:complex) <= ba + bw` ASSUME_TAC THENL
   [EXPAND_TAC "qn" THEN REWRITE_TAC[GSYM COMPLEX_NORM_MUL] THEN
    SUBST1_TAC(COMPLEX_RING
     `(cnj w - Cx yy) * p = cnj w * (p - ea) + (cnj w * ea - Cx yy * p)`) THEN
    MATCH_MP_TAC(NORM_ARITH
     `norm a <= x /\ norm b <= y ==> norm(a + b) <= x + y`) THEN
    ASM_REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CNJ; REAL_MUL_LID] THEN
    ASM_MESON_TAC[NORM_SUB];
    ALL_TAC] THEN
  ASM_CASES_TAC `norm(p:complex) <= &1` THENL
   [MATCH_MP_TAC(REAL_ARITH `n <= &1 /\ &0 <= z ==> n <= &1 + z`) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_MUL THEN
    ASM_SIMP_TAC[REAL_LE_POW_2; REAL_LE_INV_EQ; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `n <= z ==> n <= &1 + z`) THEN
  REWRITE_TAC[GSYM real_div] THEN ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN
  TRANS_TAC REAL_LE_TRANS `(qn * norm(p:complex)) pow 2` THEN CONJ_TAC THENL
   [SUBST1_TAC(REAL_RING
     `(qn * norm(p:complex)) pow 2 = norm p * (norm p * qn pow 2)`) THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[NORM_POS_LE] THEN
    TRANS_TAC REAL_LE_TRANS `&1 * qn pow 2` THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[REAL_MUL_LID];
      MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_LE_POW_2] THEN
      ASM_REAL_ARITH_TAC];
    MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[NORM_POS_LE]]);;

(* ------------------------------------------------------------------------- *)
(* Consequences of the main lemma (its conclusion rseb_main_tm is taken as a *)
(* hypothesis, with the constants vq and bm): at a single point of GL2 of    *)
(* the adeles, uniformly in the exponent; on a Siegel union, with a power    *)
(* of the height; and the bound of the polar term for a character that is    *)
(* not trivial.                                                              *)
(* ------------------------------------------------------------------------- *)

let RSEB_MAIN_AT_POINT = prove
 (list_mk_forall(rseb_main_vars @
                 [`vq:real`; `bm:real`; `gz:rseb_adele^2^2`],
   mk_imp(mk_conj(rseb_main_tm,
    `number_field (k:A ring) /\
     (gz:rseb_adele^2^2) IN
     group_carrier(general_linear_group(adele_ring k))`),
    `?bz. !x. &1 < x /\ x <= &2
              ==> norm(cbd_rs_eis (k:A ring) (mi:rseb_adele measure_space)
                         dom (cbd_rs_tensor k c d v1 v2) et x
                         (gz:rseb_adele^2^2) -
                       Cx(vq * idele_norm k
                                (ring_matrix_det (adele_ring k) gz) rpow
                               (x - &1)) *
                       measure_integral (restrict_measure mi dom)
                         (\t. et t *
                              Cx(if idele_norm k t <= &1
                                 then idele_norm k t rpow (&2 * x - &2)
                                 else &0))) <= bz`)),
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "mn") STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `gz:rseb_adele^2^2`] RSEB_IWASAWA_FORM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `x0:rseb_adele` (X_CHOOSE_THEN `u1:rseb_adele`
   (X_CHOOSE_THEN `u2:rseb_adele` (X_CHOOSE_THEN `v:rseb_adele^2^2`
     STRIP_ASSUME_TAC)))) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && lhand(concl th) = `gz:rseb_adele^2^2`)) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `x0:rseb_adele`; `u1:rseb_adele`; `u2:rseb_adele`;
    `v:rseb_adele^2^2`] RSEB_IWASAWA_COORDS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `&0 < idele_norm (k:A ring) (u1:rseb_adele) /\
    &0 < idele_norm k (u2:rseb_adele) /\
    &0 < inv(idele_norm k u1) /\ &0 < inv(idele_norm k u2)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[IDELE_NORM_POS; REAL_LT_INV_EQ]; ALL_TAC] THEN
  EXISTS_TAC
   `bm * (&1 + idele_norm (k:A ring) (u1:rseb_adele) +
               inv(idele_norm k u1) +
               idele_norm k (u2:rseb_adele) +
               inv(idele_norm k u2)) pow 10` THEN
  X_GEN_TAC `x:real` THEN STRIP_TAC THEN
  USE_THEN "mn" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_REAL_ARITH_TAC);;

let RSEB_SIEGEL_MAIN = prove
 (list_mk_forall(rseb_main_vars @
                 [`vq:real`; `bm:real`; `ts:rseb_adele^2^2->bool`;
                  `c0:real`; `u0:real`; `d1:real`; `d2:real`],
   mk_imp(mk_conj(rseb_main_tm,
    `number_field (k:A ring) /\ FINITE (ts:rseb_adele^2^2->bool) /\
     ts SUBSET group_carrier(general_linear_group(adele_ring k)) /\
     &0 < c0 /\ &0 < d1`),
    `?cm. !gx x.
            gx IN siegel_union (k:A ring) ts c0 u0 d1 d2 /\
            &1 < x /\ x <= &2
            ==> &1 <= cm * adelic_height k gx /\
                &0 <= idele_norm k (ring_matrix_det (adele_ring k) gx) rpow
                      (x - &1) /\
                norm(cbd_rs_eis k (mi:rseb_adele measure_space) dom
                       (cbd_rs_tensor k c d v1 v2) et x gx -
                     Cx(vq * idele_norm k
                              (ring_matrix_det (adele_ring k) gx) rpow
                             (x - &1)) *
                     measure_integral (restrict_measure mi dom)
                       (\t. et t *
                            Cx(if idele_norm k t <= &1
                               then idele_norm k t rpow (&2 * x - &2)
                               else &0))) <=
                bm * (cm * adelic_height k gx) pow 10 /\
                idele_norm k (ring_matrix_det (adele_ring k) gx) rpow
                (x - &1) <= (cm * adelic_height k gx) pow 2`)),
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "mn") STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `ts:rseb_adele^2^2->bool`; `c0:real`; `u0:real`;
    `d1:real`; `d2:real`] RSEB_SIEGEL_COORDS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `cz:real` (X_CHOOSE_THEN `hh:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "sg"))))) THEN
  EXISTS_TAC `(&1 + cz) * (&1 + inv hh)` THEN
  MAP_EVERY X_GEN_TAC [`gx:rseb_adele^2^2`; `x:real`] THEN STRIP_TAC THEN
  REMOVE_THEN "sg" (MP_TAC o SPEC `gx:rseb_adele^2^2`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `x0:rseb_adele` (X_CHOOSE_THEN `u1:rseb_adele`
     (X_CHOOSE_THEN `u2:rseb_adele` (X_CHOOSE_THEN `v:rseb_adele^2^2`
       STRIP_ASSUME_TAC))))) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && lhand(concl th) = `gx:rseb_adele^2^2`)) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `x0:rseb_adele`; `u1:rseb_adele`; `u2:rseb_adele`;
    `v:rseb_adele^2^2`] RSEB_IWASAWA_COORDS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPECL [`cz:real`; `hh:real`] RSEB_HEIGHT_ARITH) THEN
  DISCH_THEN(fun th -> FIRST_ASSUM(MP_TAC o MATCH_MP th o
    CONJ (ASSUME `&0 < cz`) o CONJ (ASSUME `&0 < hh`))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "hq")) THEN
  SUBGOAL_THEN
   `&0 < idele_norm (k:A ring) (u1:rseb_adele) /\
    &0 < idele_norm k (u2:rseb_adele)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[IDELE_NORM_POS]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC RPOW_POS_LE THEN MATCH_MP_TAC REAL_LE_MUL THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE];
    USE_THEN "mn" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THEN USE_THEN "hq" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC RSEB_DX1_ARITH THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THEN USE_THEN "hq" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let RSEB_NONTRIVIAL_ARITH = prove
 (`!(ee:complex) pz rr mh bm kp.
        &1 <= mh /\ &0 <= rr /\ rr <= mh pow 2 /\
        norm(ee - Cx rr * pz) <= bm * mh pow 10 /\ norm pz <= kp
        ==> norm ee <= (bm + abs kp) * mh pow 10`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `norm(Cx rr * pz) <= abs kp * mh pow 10` ASSUME_TAC THENL
   [REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX] THEN
    TRANS_TAC REAL_LE_TRANS `mh pow 2 * abs kp` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL2 THEN
      REWRITE_TAC[NORM_POS_LE; REAL_ABS_POS] THEN ASM_REAL_ARITH_TAC;
      SUBST1_TAC(REAL_ARITH `mh pow 2 * abs kp = abs kp * mh pow 2`) THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
      MATCH_MP_TAC REAL_POW_MONO THEN ASM_REWRITE_TAC[] THEN ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_ADD_RDISTRIB] THEN
  MATCH_MP_TAC(GEN_ALL(NORM_ARITH
   `norm(e - q) <= a /\ norm q <= b ==> norm e <= a + b`)) THEN
  EXISTS_TAC `Cx rr * pz` THEN ASM_REWRITE_TAC[]);;

let RSEB_POLAR_BOUNDED = prove
 (list_mk_forall(rseb_main_vars @ [`vq:real`; `bm:real`],
   mk_imp(mk_conj(rseb_main_tm,
    `number_field (k:A ring) /\
     haar_measure (unit_group(adele_ring k)) (idele_topology k)
                  (mi:rseb_adele measure_space) /\
     fundamental_domain (principal_ideles k) (ring_mul (adele_ring k))
                        mi dom /\
     &0 < c /\ ring_unit (finite_adele_ring(ring_of_integers k)) d /\
     v1 IN ring_carrier(finite_adele_ring(ring_of_integers k)) /\
     v2 IN ring_carrier(finite_adele_ring(ring_of_integers k)) /\
     hecke_character k et /\ has_modulus k et (&0) /\
     (?u. ring_unit (adele_ring k) u /\ ~(et u = Cx(&1)))`),
    `?kp. !x. &1 < x /\ x <= &2
              ==> norm(Cx vq *
                       measure_integral
                         (restrict_measure (mi:rseb_adele measure_space) dom)
                         (\t. (et:rseb_adele->complex) t *
                              Cx(if idele_norm (k:A ring) t <= &1
                                 then idele_norm k t rpow (&2 * x - &2)
                                 else &0))) <= kp`)),
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "mn") STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `(u:rseb_adele) IN ring_carrier(adele_ring (k:A ring)) /\
    &0 < idele_norm k u /\ norm((et:rseb_adele->complex) u) = &1`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_UNIT_IN_CARRIER; IDELE_NORM_POS] THEN
    UNDISCH_TAC `has_modulus (k:A ring) et (&0)` THEN
    REWRITE_TAC[has_modulus; RPOW_0] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(ring_matrix_1 (adele_ring (k:A ring)):rseb_adele^2^2) IN
    group_carrier(general_linear_group(adele_ring k)) /\
    ring_matrix_mul (adele_ring k)
      (ring_mat2 u (ring_0(adele_ring k)) (ring_0(adele_ring k)) u)
      (ring_matrix_1 (adele_ring k):rseb_adele^2^2) IN
    group_carrier(general_linear_group(adele_ring k)) /\
    idele_norm k (ring_matrix_det (adele_ring k)
      (ring_matrix_1 (adele_ring k):rseb_adele^2^2)) = &1 /\
    idele_norm k (ring_matrix_det (adele_ring k)
      (ring_matrix_mul (adele_ring k)
         (ring_mat2 u (ring_0(adele_ring k)) (ring_0(adele_ring k)) u)
         (ring_matrix_1 (adele_ring k):rseb_adele^2^2))) =
    idele_norm k u * idele_norm k u`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_1; RING_MATRIX_MUL_RID;
                 RING_MATRIX_MAT2; RING_0; IN_GENERAL_LINEAR_GROUP_MAT2_UPPER;
                 RING_MATRIX_DET_1; THSM_IDELE_NORM_1; RING_MATRIX_DET_MAT2;
                 RING_MUL_LZERO; RING_SUB_RZERO; RING_MUL; IDELE_NORM_MUL];
    ALL_TAC] THEN
  ABBREV_TAC
   `g1:rseb_adele^2^2 = ring_matrix_1 (adele_ring (k:A ring))` THEN
  ABBREV_TAC
   `g2:rseb_adele^2^2 =
    ring_matrix_mul (adele_ring (k:A ring))
      (ring_mat2 u (ring_0(adele_ring k)) (ring_0(adele_ring k)) u) g1` THEN
  MP_TAC(ISPECL (rseb_main_vars @
                 [`vq:real`; `bm:real`; `g1:rseb_adele^2^2`])
    RSEB_MAIN_AT_POINT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `ba:real` (LABEL_TAC "pa")) THEN
  MP_TAC(ISPECL (rseb_main_vars @
                 [`vq:real`; `bm:real`; `g2:rseb_adele^2^2`])
    RSEB_MAIN_AT_POINT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `bw:real` (LABEL_TAC "pb")) THEN
  EXISTS_TAC
   `&1 + (ba + bw) pow 2 *
         inv(&2 * min (&1) (idele_norm (k:A ring) (u:rseb_adele) *
                            idele_norm k u) *
             (&1 - Re((et:rseb_adele->complex) u)))` THEN
  X_GEN_TAC `x:real` THEN STRIP_TAC THEN
  REMOVE_THEN "pa" (MP_TAC o SPEC `x:real`) THEN
  REMOVE_THEN "pb" (MP_TAC o SPEC `x:real`) THEN
  ASM_REWRITE_TAC[RPOW_ONE; REAL_MUL_RID] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `mi:rseb_adele measure_space`; `dom:rseb_adele->bool`;
    `c:real`; `d:rseb_fadele`; `v1:rseb_fadele`; `v2:rseb_fadele`;
    `et:rseb_adele->complex`; `x:real`; `u:rseb_adele`;
    `g1:rseb_adele^2^2`] RS_EIS_CENTRE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REPEAT DISCH_TAC THEN MATCH_MP_TAC RSEB_CENTRE_TRICK THEN
  EXISTS_TAC
   `cbd_rs_eis (k:A ring) (mi:rseb_adele measure_space) dom
      (cbd_rs_tensor k c d v1 v2) et x (g1:rseb_adele^2^2)` THEN
  EXISTS_TAC
   `(idele_norm (k:A ring) (u:rseb_adele) * idele_norm k u) rpow
    (x - &1)` THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[REAL_LT_MIN; REAL_LT_01] THEN
    MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC RSEB_RPOW_MIN THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[];
    FIRST_X_ASSUM(MP_TAC o check (free_in `bw:real` o concl)) THEN
    REWRITE_TAC[CX_MUL; COMPLEX_MUL_AC]]);;

(* ------------------------------------------------------------------------- *)
(* The two main statements.                                                  *)
(* ------------------------------------------------------------------------- *)

let RS_EIS_BOUND_POLAR = prove
 (`!(k:A ring) mi dom c d v1 v2 et ts c0 u0 d1 d2.
   number_field k /\ haar_measure (unit_group(adele_ring k))
     (idele_topology k) mi /\ fundamental_domain (principal_ideles k)
     (ring_mul (adele_ring k)) mi dom /\ &0 < c /\ ring_unit
     (finite_adele_ring(ring_of_integers k)) d /\ v1 IN ring_carrier
     (finite_adele_ring(ring_of_integers k)) /\ v2 IN ring_carrier
     (finite_adele_ring(ring_of_integers k)) /\ hecke_character k et /\
     has_modulus k et (&0) /\
   (!u. ring_unit (adele_ring k) u ==> et u = Cx(&1)) /\ FINITE ts /\ ts
     SUBSET group_carrier(general_linear_group(adele_ring k)) /\ &0 < c0 /\
     &0 < d1
   ==> ?vp bd r.
         !(gx:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
             bool)->bool))^2^2)
           x.
            gx IN siegel_union k ts c0 u0 d1 d2 /\ &1 < x /\ x <= &2
            ==> norm(cbd_rs_eis k mi dom ((cbd_rs_tensor k c d v1 v2))
              (et) (x) (gx) -
                     Cx(vp * idele_norm k ((ring_matrix_det (adele_ring k)
                       (gx))) rpow (x - &1) / (&2 * x - &2))) <=
                bd * adelic_height k gx rpow r`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL rseb_main_vars RSEB_MAIN) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `vq:real` (X_CHOOSE_THEN `bm:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "mn")))) THEN
  MP_TAC(ISPECL (rseb_main_vars @
                 [`vq:real`; `bm:real`; `ts:rseb_adele^2^2->bool`;
                  `c0:real`; `u0:real`; `d1:real`; `d2:real`])
    RSEB_SIEGEL_MAIN) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `cm:real` (LABEL_TAC "sm")) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `mi:rseb_adele measure_space`; `dom:rseb_adele->bool`]
   RSEB_NORM_INTEGRALS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `vo:real` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "ni"))))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `mi:rseb_adele measure_space`; `dom:rseb_adele->bool`]
   RSEB_DOM_UNITS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`vq * vo`; `bm * cm pow 10`; `&10`] THEN
  MAP_EVERY X_GEN_TAC [`gx:rseb_adele^2^2`; `x:real`] THEN STRIP_TAC THEN
  REMOVE_THEN "sm" (MP_TAC o SPECL [`gx:rseb_adele^2^2`; `x:real`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN
  SUBGOAL_THEN
   `measure_integral (restrict_measure (mi:rseb_adele measure_space) dom)
      (\t. (et:rseb_adele->complex) t *
           Cx(if idele_norm (k:A ring) t <= &1
              then idele_norm k t rpow (&2 * x - &2) else &0)) =
    Cx(vo * inv(&2 * x - &2))`
  SUBST1_TAC THENL
   [REMOVE_THEN "ni" (MP_TAC o SPEC `&2 * x - &2`) THEN
    ASM_REWRITE_TAC[REAL_ARITH `&0 < &2 * x - &2 <=> &1 < x`] THEN
    DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
    REWRITE_TAC[GSYM MEASURE_INTEGRAL_CX] THEN
    MATCH_MP_TAC RSEB_INTEGRAL_EQ_ON THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `t:rseb_adele` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[COMPLEX_MUL_LID];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM CX_MUL; RPOW_POW; REAL_POW_MUL; real_div] THEN
  MATCH_MP_TAC EQ_IMP THEN BINOP_TAC THENL
   [AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN REAL_ARITH_TAC;
    REAL_ARITH_TAC]);;

let RS_EIS_BOUND_NONTRIVIAL = prove
 (`!(k:A ring) mi dom c d v1 v2 et ts c0 u0 d1 d2.
   number_field k /\ haar_measure (unit_group(adele_ring k))
     (idele_topology k) mi /\ fundamental_domain (principal_ideles k)
     (ring_mul (adele_ring k)) mi dom /\ &0 < c /\ ring_unit
     (finite_adele_ring(ring_of_integers k)) d /\ v1 IN ring_carrier
     (finite_adele_ring(ring_of_integers k)) /\ v2 IN ring_carrier
     (finite_adele_ring(ring_of_integers k)) /\ hecke_character k et /\
     has_modulus k et (&0) /\
   (?u. ring_unit (adele_ring k) u /\ ~(et u = Cx(&1))) /\ FINITE ts /\ ts
     SUBSET group_carrier(general_linear_group(adele_ring k)) /\ &0 < c0 /\
     &0 < d1
   ==> ?bd r.
         !(gx:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
             bool)->bool))^2^2)
           x.
            gx IN siegel_union k ts c0 u0 d1 d2 /\ &1 < x /\ x <= &2
            ==> norm(cbd_rs_eis k mi dom ((cbd_rs_tensor k c d v1 v2))
              (et) (x) (gx)) <=
                bd * adelic_height k gx rpow r`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL rseb_main_vars RSEB_MAIN) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `vq:real` (X_CHOOSE_THEN `bm:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "mn")))) THEN
  MP_TAC(ISPECL (rseb_main_vars @
                 [`vq:real`; `bm:real`; `ts:rseb_adele^2^2->bool`;
                  `c0:real`; `u0:real`; `d1:real`; `d2:real`])
    RSEB_SIEGEL_MAIN) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `cm:real` (LABEL_TAC "sm")) THEN
  MP_TAC(ISPECL (rseb_main_vars @ [`vq:real`; `bm:real`])
    RSEB_POLAR_BOUNDED) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `kp:real` (LABEL_TAC "kp")) THEN
  MAP_EVERY EXISTS_TAC [`(bm + abs kp) * cm pow 10`; `&10`] THEN
  MAP_EVERY X_GEN_TAC [`gx:rseb_adele^2^2`; `x:real`] THEN STRIP_TAC THEN
  REMOVE_THEN "sm" (MP_TAC o SPECL [`gx:rseb_adele^2^2`; `x:real`]) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REMOVE_THEN "kp" (MP_TAC o SPEC `x:real`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  REWRITE_TAC[RPOW_POW; GSYM REAL_MUL_ASSOC; GSYM REAL_POW_MUL] THEN
  MATCH_MP_TAC RSEB_NONTRIVIAL_ARITH THEN
  EXISTS_TAC
   `Cx vq *
    measure_integral (restrict_measure (mi:rseb_adele measure_space) dom)
      (\t. (et:rseb_adele->complex) t *
           Cx(if idele_norm (k:A ring) t <= &1
              then idele_norm k t rpow (&2 * x - &2) else &0))` THEN
  EXISTS_TAC
   `idele_norm (k:A ring)
      (ring_matrix_det (adele_ring k) (gx:rseb_adele^2^2)) rpow
    (x - &1)` THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    free_in `bm:real` (concl th) && not(is_forall(concl th)))) THEN
  REWRITE_TAC[CX_MUL; COMPLEX_MUL_AC]);;

remove_type_abbrev "rseb_adele";;
remove_type_abbrev "rseb_fadele";;

the_interface := cbd_rs_eisbound_saved_interface;;
type_invention_error := cbd_rs_eisbound_saved_tie;;
