(* ========================================================================= *)
(* The lower bound for the archimedean integrals of the Rankin-Selberg       *)
(* inequality (Langlands-Tunnell).                                           *)
(*                                                                           *)
(* Notation: k a number field without real places, MINF = s_part_measure k   *)
(* {} mi the Haar measure of the infinite ideles (carried by the ideles with *)
(* finite part 1), d(t) = [t 0; 0 1], W(f,gx) = cbd_whittaker k f gx, |t| =  *)
(* idele_norm k t.                                                           *)
(*                                                                           *)
(*   RS_ARCH_LOWER_BOUND   for two spherical members x1, x2 of class spaces  *)
(*     with central characters of modulus 1 that agree on the infinite       *)
(*     ideles and with the same Casimir eigenvalues, and g1, g2 in the       *)
(*     finite adelic subgroup, such that neither t |-> W(x1, d(t) g1) nor    *)
(*     t |-> W(x2, d(t) g2) vanishes on the infinite ideles and the          *)
(*     functions norm(W(xi, d(t) gi))^2 |t|^(x-2) are integrable for MINF,   *)
(*     there is c2 > 0 with c2 <= norm(TINT(x) * UINT(x)) for 1 < x <= 2,    *)
(*     where TINT(x) is the integral for MINF of W(x1, d(t) g1) *            *)
(*     cnj(W(x2, d(t) g2)) * |t|^(x-2) and UINT(x) that of xc1 u *           *)
(*     cnj(xc2 u) * exp(-c * sum over the embeddings e of norm(u_e)^2) *     *)
(*     |u|^(2x-2).                                                           *)
(*                                                                           *)
(* Route. TINT. By RS_WHITTAKER_ARCH_PROPORTIONAL the two Whittaker          *)
(* functions are linearly dependent on the image of GL2 of the infinite      *)
(* adeles, to which d(t) belongs when t has finite part 1 (RSAC_DIAG_ARCH);  *)
(* with the two nonvanishing hypotheses W(x2, d(t) g2) = cp * W(x1, d(t) g1) *)
(* with cp not 0 (RSAC_PROPORTIONAL). An integral for MINF depends only on   *)
(* the values at the ideles with finite part 1                               *)
(* (S_PART_MEASURE_EMPTY_INTEGRAL_EQ), so TINT(x) = cnj cp * the integral of *)
(* norm(W(x1, d(t) g1))^2 |t|^(x-2).                                         *)
(* That integral is bounded below (RSAC_TINT_LOWER): t |-> W(x1, d(t) g1) is *)
(* continuous on the ideles (RS_WHITTAKER_CONTINUOUS and                     *)
(* CONTINUOUS_MAP_IDELE_DIAGONAL_GL2), so it has norm > r > 0 on an open     *)
(* neighbourhood of an idele t0 with finite part 1, which is not a null set  *)
(* (S_PART_MEASURE_OPEN_POS); the set where the norm is > r has finite       *)
(* measure because the integrand at x = 2 is integrable, its part where      *)
(* |t| < b is measurable (the norm is continuous), and there |t|^(x-2) >=    *)
(* 1/b for 1 <= x <= 2 (RSAC_RPOW_LBOUND).                                   *)
(* UINT. At an idele u with finite part 1, xc1 u * cnj(xc2 u) = |u|^2 (the   *)
(* modulus and the agreement), |u| is the product over the places w of r_w^2 *)
(* (r_w the absolute value of the component of u at w: IDELE_NORM_FINITE_    *)
(* ONE_PLACES) and the sum over the embeddings is twice the sum over the     *)
(* places (INFINITE_ADELE_SUM_PLACES), so the integrand is the product over  *)
(* the places of exp(-2c r_w^2) r_w^(4x) (RSAC_UINT_POINTWISE). By the       *)
(* product formula S_PART_MEASURE_EMPTY_INTEGRAL_PRODUCT_NORM (FLT/          *)
(* idelespart2.ml) it is integrable, and UINT(x) is a positive constant      *)
(* times the product of the Gaussian moments, the integrals of exp(-2c t^2)  *)
(* t^(4x-1) over t > 0; these exist (GAUSSIAN_RPOW_REAL_INTEGRABLE, by       *)
(* comparison with Euler's integral) and are at least exp(-8c) (GAUSSIAN_    *)
(* RPOW_REAL_INTEGRAL_LBOUND, by the interval [1,2]). The integrability is   *)
(* proved, not assumed: the integral of a function that is not integrable is *)
(* 0 by convention. The integrability hypothesis for (x2, g2) is not used.   *)
(*                                                                           *)
(* The first sections hold the general lemmas (without prefix); the other    *)
(* lemmas have the prefix RSAC_. The file uses                               *)
(* RS_WHITTAKER_ARCH_PROPORTIONAL (FLT/cbd_rs_arch.ml).                      *)
(* ========================================================================= *)

let cbd_rs_archbound_saved_tie = !type_invention_error;;
(* The needs lines of the files on the Rankin-Selberg inequality in their    *)
(* one order.                                                                *)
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
needs "FLT/cuspunfold.ml";;
type_invention_error := false;;
needs "FLT/adele_glhaar.ml";;
type_invention_error := false;;
needs "FLT/measurelp2.ml";;
type_invention_error := false;;
needs "Multivariate/lpspaces.ml";;
type_invention_error := false;;
needs "FLT/idelespart3.ml";;
type_invention_error := false;;
needs "Multivariate/zeta.ml";;
type_invention_error := false;;
needs "FLT/archgl2.ml";;
type_invention_error := false;;
needs "Modular/hecke_mean_square.ml";;
type_invention_error := false;;
needs "ANT/frobenius_density.ml";;
type_invention_error := false;;
needs "FLT/cfunspectral.ml";;
type_invention_error := false;;
needs "FLT/thetawhittaker.ml";;
type_invention_error := false;;
needs "FLT/mf_newform_level.ml";;
type_invention_error := false;;
needs "FLT/archcomplex.ml";;
type_invention_error := false;;
needs "FLT/archcasimir.ml";;
type_invention_error := false;;
needs "FLT/adeliclevelhecke.ml";;
type_invention_error := false;;
needs "FLT/heckecharartin.ml";;
type_invention_error := false;;
needs "FLT/cbd_defs.ml";;
type_invention_error := false;;
needs "Multivariate/family_sums.ml";;
(* Two files with lemmas that are used here: the torus integrals             *)
(* (S_PART_MEASURE_INTEGRAL_PART, IDELE_PART_AT_EMPTY, IDELE_PART_AT_SPLIT,  *)
(* CONTINUOUS_MAP_IDELE_DIAGONAL_GL2) and the Whittaker functions of the     *)
(* members (RS_WHITTAKER_CONTINUOUS), in this order. Both are in the closure *)
(* of FLT/cbd_rs_arch.ml.                                                    *)
type_invention_error := false;;
needs "FLT/cbd_rs_torusintegrals.ml";;
type_invention_error := false;;
needs "FLT/cbd_rs_whittaker.ml";;
(* RS_WHITTAKER_ARCH_PROPORTIONAL.                                           *)
type_invention_error := false;;
needs "FLT/cbd_rs_arch.ml";;
type_invention_error := true;;

let cbd_rs_archbound_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* An abbreviation of the type of the adeles of k, for this file only        *)
(* (removed at its end).                                                     *)

new_type_abbrev("rsac_ad",
 `:((A->complex)->complex)#
   ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`);;

(* Witnesses for existential quantifiers by the names of free variables of   *)
(* the goal and its assumptions.                                             *)

let RSAC_EXISTS_TAC (names:string list) : tactic =
  fun (asl,w as gl) ->
    let fvs = freesl (w :: map (concl o snd) asl) in
    let v n = find (fun x -> fst(dest_var x) = n) fvs in
    MAP_EVERY (fun n -> EXISTS_TAC (v n)) names gl;;

(* ========================================================================= *)
(* Gaussian integrals on the positive half line.                             *)
(* ========================================================================= *)

(* A Gaussian is dominated by a multiple of the exponential.                 *)

let GAUSSIAN_LE_EXP_NEG = prove
 (`!c t. &0 < c ==> exp(--c * t pow 2) <= exp(inv(&4 * c)) * exp(--t)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM REAL_EXP_ADD; REAL_EXP_MONO_LE] THEN
  SUBGOAL_THEN
   `(inv(&4 * c) + --t) - --c * t pow 2 =
    (&2 * c * t - &1) pow 2 * inv(&4 * c)`
  MP_TAC THENL
   [SUBGOAL_THEN `~(c = &0)` MP_TAC THENL
     [ASM_REAL_ARITH_TAC; CONV_TAC REAL_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= (&2 * c * t - &1) pow 2 * inv(&4 * c)` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_LE_POW_2] THEN
    MATCH_MP_TAC REAL_LE_INV THEN ASM_REAL_ARITH_TAC;
    REAL_ARITH_TAC]);;

(* The moments of a Gaussian on t > 0: the integrand exp(-c t^2) t^(a-1) is  *)
(* integrable for c > 0 and a > 0 (it is measurable and dominated by a       *)
(* multiple of the integrand of Euler's integral for the gamma function).    *)

let GAUSSIAN_RPOW_REAL_INTEGRABLE = prove
 (`!c a. &0 < c /\ &0 < a
         ==> (\t. exp(--c * t pow 2) * t rpow (a - &1)) real_integrable_on
             {t | &0 < t}`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC REAL_MEASURABLE_BOUNDED_BY_INTEGRABLE_IMP_INTEGRABLE THEN
  EXISTS_TAC `\t. exp(inv(&4 * c)) * (t rpow (a - &1) / exp t)` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC
      REAL_CONTINUOUS_AE_IMP_MEASURABLE_ON_LEBESGUE_MEASURABLE_SUBSET THEN
    EXISTS_TAC `{}:real->bool` THEN
    REWRITE_TAC[REAL_NEGLIGIBLE_EMPTY; DIFF_EMPTY] THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_CONTINUOUS_ON_MUL THEN CONJ_TAC THENL
       [SUBGOAL_THEN
         `(\t. exp(--c * t pow 2)) = exp o (\t. --c * t pow 2)`
        SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
        MATCH_MP_TAC REAL_CONTINUOUS_ON_COMPOSE THEN
        REWRITE_TAC[REAL_CONTINUOUS_ON_EXP] THEN
        MATCH_MP_TAC REAL_CONTINUOUS_ON_LMUL THEN
        MATCH_MP_TAC REAL_CONTINUOUS_ON_POW THEN
        REWRITE_TAC[REAL_CONTINUOUS_ON_ID];
        MATCH_MP_TAC REAL_CONTINUOUS_ON_RPOW THEN
        REWRITE_TAC[IN_ELIM_THM; REAL_LT_REFL]];
      MATCH_MP_TAC REAL_LEBESGUE_MEASURABLE_OPEN THEN
      REWRITE_TAC[GSYM real_gt; REAL_OPEN_HALFSPACE_GT]];
    MATCH_MP_TAC REAL_INTEGRABLE_LMUL THEN
    MP_TAC(SPEC `a:real` EULER_REAL_INTEGRABLE) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_INTEGRABLE_SPIKE_SET THEN
    MATCH_MP_TAC REAL_NEGLIGIBLE_SUBSET THEN EXISTS_TAC `{&0}` THEN
    REWRITE_TAC[REAL_NEGLIGIBLE_SING; SUBSET; IN_UNION; IN_DIFF;
                IN_ELIM_THM; IN_SING] THEN
    REAL_ARITH_TAC;
    X_GEN_TAC `t:real` THEN DISCH_TAC THEN
    SUBGOAL_THEN `&0 < t rpow (a - &1)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[RPOW_POS_LT]; ALL_TAC] THEN
    REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_EXP] THEN
    ASM_SIMP_TAC[REAL_ARITH `&0 < x ==> abs x = x`] THEN
    REWRITE_TAC[real_div; GSYM REAL_EXP_NEG] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `(exp(inv(&4 * c)) * exp(--t)) * t rpow (a - &1)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN
      ASM_SIMP_TAC[GAUSSIAN_LE_EXP_NEG; REAL_LT_IMP_LE];
      REAL_ARITH_TAC]]);;

(* A lower bound for these moments when a >= 1, by the interval [1,2].       *)

let GAUSSIAN_RPOW_REAL_INTEGRAL_LBOUND = prove
 (`!c a. &0 < c /\ &1 <= a
         ==> exp(--(&4 * c)) <=
             real_integral {t | &0 < t}
                           (\t. exp(--c * t pow 2) * t rpow (a - &1))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`c:real`; `a:real`] GAUSSIAN_RPOW_REAL_INTEGRABLE) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
  SUBGOAL_THEN `real_interval[&1,&2] SUBSET {t | &0 < t}` ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; IN_REAL_INTERVAL; IN_ELIM_THM] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\t. exp(--c * t pow 2) * t rpow (a - &1)) real_integrable_on
    real_interval[&1,&2]`
  ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_INTEGRABLE_ON_SUBINTERVAL THEN
    EXISTS_TAC `{t:real | &0 < t}` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC
   `real_integral (real_interval[&1,&2])
                  (\t. exp(--c * t pow 2) * t rpow (a - &1))` THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN `exp(--(&4 * c)) = exp(--(&4 * c)) * (&2 - &1)`
    SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_INTEGRAL_LBOUND THEN
    ASM_REWRITE_TAC[IN_REAL_INTERVAL] THEN
    CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    X_GEN_TAC `t:real` THEN STRIP_TAC THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `exp(--c * t pow 2) * &1` THEN CONJ_TAC THENL
     [REWRITE_TAC[REAL_MUL_RID; REAL_EXP_MONO_LE] THEN
      SUBGOAL_THEN `c * t pow 2 <= c * &2 pow 2` MP_TAC THENL
       [MATCH_MP_TAC REAL_LE_LMUL THEN
        CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
        MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC;
        CONV_TAC REAL_RAT_REDUCE_CONV THEN REAL_ARITH_TAC];
      MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN
      MATCH_MP_TAC RPOW_LE_1 THEN ASM_REAL_ARITH_TAC];
    MATCH_MP_TAC REAL_INTEGRAL_SUBSET_LE THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `t:real` THEN DISCH_TAC THEN
    MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN
    MATCH_MP_TAC RPOW_POS_LE THEN ASM_REAL_ARITH_TAC]);;

(* The functions exp(-c t^2) t^a with a >= 0 are continuous on the real      *)
(* line, hence Borel measurable.                                             *)

let BOREL_MEASURABLE_MAP_GAUSSIAN_RPOW = prove
 (`!c a. &0 <= a
         ==> borel_measurable_map (euclideanreal,euclideanreal)
               (\t. exp(--c * t pow 2) * t rpow a)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTINUOUS_IMP_BOREL_MEASURABLE_MAP THEN
  MP_TAC(ISPECL [`\t. exp(--c * t pow 2) * t rpow a`; `(:real)`]
    REAL_CONTINUOUS_ON_EQ_CONTINUOUS_MAP) THEN
  REWRITE_TAC[SUBTOPOLOGY_UNIV] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC REAL_CONTINUOUS_ON_MUL THEN CONJ_TAC THENL
   [SUBGOAL_THEN `(\t. exp(--c * t pow 2)) = exp o (\t. --c * t pow 2)`
    SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
    MATCH_MP_TAC REAL_CONTINUOUS_ON_COMPOSE THEN
    REWRITE_TAC[REAL_CONTINUOUS_ON_EXP] THEN
    MATCH_MP_TAC REAL_CONTINUOUS_ON_LMUL THEN
    MATCH_MP_TAC REAL_CONTINUOUS_ON_POW THEN
    REWRITE_TAC[REAL_CONTINUOUS_ON_ID];
    MATCH_MP_TAC REAL_CONTINUOUS_ON_RPOW THEN ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* Sums over the complex embeddings of a number field as sums over its       *)
(* infinite places, for functions of the absolute values of the components   *)
(* of an infinite adele (the additive companion of                           *)
(* INFINITE_IDELE_NORM_PLACES).                                              *)
(* ========================================================================= *)

(* The absolute value of an infinite adele at the chosen embedding of a      *)
(* place is its absolute value at any embedding of the place.                *)

let INFINITE_ADELE_NORM_PLACE_EMBEDDING = prove
 (`!(k:A ring) (z:(A->complex)->complex) (f:A->complex).
        z IN ring_carrier(infinite_adele_ring k) /\
        f IN complex_embeddings k
        ==> norm(z(infinite_place_embedding k (\x. norm(f x)))) =
            norm(z f)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!h. h IN complex_embeddings k /\
        (\x. norm(h x)) = (\x. norm((f:A->complex) x))
        ==> norm((z:(A->complex)->complex) h) = norm(z f)`
  MATCH_MP_TAC THENL
   [X_GEN_TAC `h:A->complex` THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `h IN {f, RESTRICTION (ring_carrier k) (cnj o (f:A->complex))}`
    MP_TAC THENL
     [ASM_SIMP_TAC[GSYM INFINITE_PLACE_EMBEDDINGS; IN_ELIM_THM];
      ALL_TAC] THEN
    REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `(z:(A->complex)->complex) IN
      ring_carrier(infinite_adele_ring(k:A ring))` THEN
    REWRITE_TAC[INFINITE_ADELE_RING; IN_ELIM_THM] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[COMPLEX_NORM_CNJ];
    REWRITE_TAC[infinite_place_embedding] THEN CONV_TAC SELECT_CONV THEN
    EXISTS_TAC `f:A->complex` THEN ASM_REWRITE_TAC[]]);;

(* The number of embeddings over an infinite place: 1 if it is real, 2 if    *)
(* not.                                                                      *)

let CARD_INFINITE_PLACE_EMBEDDINGS_PLACE = prove
 (`!(k:A ring) (v:A->real).
        v IN infinite_places k
        ==> CARD {h | h IN complex_embeddings k /\ (\x. norm(h x)) = v} =
            if v IN real_infinite_places k then 1 else 2`,
  REPEAT GEN_TAC THEN REWRITE_TAC[infinite_places; IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:A->complex`
    (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
  ASM_SIMP_TAC[CARD_INFINITE_PLACE_EMBEDDINGS] THEN
  SUBGOAL_THEN
   `(\x. norm((f:A->complex) x)) IN real_infinite_places k <=>
    f IN real_embeddings k`
   (fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[real_infinite_places; IN_IMAGE] THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `f':A->complex` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `(f':A->complex) IN complex_embeddings k` ASSUME_TAC THENL
     [UNDISCH_TAC `(f':A->complex) IN real_embeddings k` THEN
      SIMP_TAC[real_embeddings; IN_ELIM_THM];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `f':A->complex`]
      CARD_INFINITE_PLACE_EMBEDDINGS) THEN
    MP_TAC(ISPECL [`k:A ring`; `f:A->complex`]
      CARD_INFINITE_PLACE_EMBEDDINGS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[ARITH_EQ];
    DISCH_TAC THEN EXISTS_TAC `f:A->complex` THEN ASM_REWRITE_TAC[]]);;

(* The sum over the embeddings of a function of the absolute value of the    *)
(* component of an infinite adele is the sum over the places, a real place   *)
(* counted once and a complex place twice.                                   *)

let INFINITE_ADELE_SUM_PLACES = prove
 (`!(k:A ring) (z:(A->complex)->complex) (p:real->real).
        number_field k /\ z IN ring_carrier(infinite_adele_ring k)
        ==> sum (complex_embeddings k) (\f. p(norm(z f))) =
            sum (infinite_places k)
                (\v. &(if v IN real_infinite_places k then 1 else 2) *
                     p(norm(z(infinite_place_embedding k v))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `\v:A->real. (p:real->real)
       (norm((z:(A->complex)->complex)(infinite_place_embedding k v)))`]
   INFINITE_PLACES_SUM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC
   `sum (complex_embeddings k)
        (\f:A->complex. (p:real->real)
           (norm((z:(A->complex)->complex)
                 (infinite_place_embedding k (\x. norm(f x))))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `f:A->complex` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC INFINITE_ADELE_NORM_PLACE_EMBEDDING THEN
    ASM_REWRITE_TAC[];
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `v:A->real` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC CARD_INFINITE_PLACE_EMBEDDINGS_PLACE THEN
    ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* The sum of squares over the embeddings of a field without real places.    *)
(* ========================================================================= *)

let RSAC_SUM_PLACES = prove
 (`!(k:A ring) (z:(A->complex)->complex).
        number_field k /\ real_infinite_places k = {} /\
        z IN ring_carrier(infinite_adele_ring k)
        ==> sum (complex_embeddings k) (\f. norm(z f) pow 2) =
            &2 * sum (infinite_places k)
                     (\v. norm(z(infinite_place_embedding k v)) pow 2)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `z:(A->complex)->complex`; `\r:real. r pow 2`]
    INFINITE_ADELE_SUM_PLACES) THEN
  ASM_REWRITE_TAC[NOT_IN_EMPTY; SUM_LMUL]);;

(* ========================================================================= *)
(* The s-part measure of the ideles.                                         *)
(* ========================================================================= *)

(* The carrier, the measurable sets, the sets of finite measure and the      *)
(* values of the s-part measure, written out in terms of the Haar measure.   *)

let S_PART_MEASURE = prove
 (`!(k:A ring) (s:(A->bool)->bool) (m:rsac_ad measure_space).
        number_field k /\
        haar_measure (unit_group(adele_ring k)) (idele_topology k) m
        ==> measure_carrier(s_part_measure k s m) =
            {x | ring_unit (adele_ring k) x} /\
            measure_sets(s_part_measure k s m) =
            {t | t SUBSET {x | ring_unit (adele_ring k) x} /\
                 {x | x IN unit_ideles_outside k s /\
                      idele_part_at k s x IN t} IN measure_sets m} /\
            measure_finite(s_part_measure k s m) =
            {t | t SUBSET {x | ring_unit (adele_ring k) x} /\
                 {x | x IN unit_ideles_outside k s /\
                      idele_part_at k s x IN t} IN measure_finite m} /\
            measure_value(s_part_measure k s m) =
            (\t. if t SUBSET {x | ring_unit (adele_ring k) x}
                 then measure_value m
                       {x | x IN unit_ideles_outside k s /\
                            idele_part_at k s x IN t}
                 else &0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `unit_ideles_outside (k:A ring) s IN measure_sets m`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[UNIT_IDELES_OUTSIDE_IN_MEASURE_SETS]; ALL_TAC] THEN
  MP_TAC(ISPECL [`m:rsac_ad measure_space`;
                 `unit_ideles_outside (k:A ring) s`] RESTRICT_MEASURE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`idele_part_at (k:A ring) s`;
    `{x:rsac_ad | ring_unit (adele_ring(k:A ring)) x}`;
    `restrict_measure (m:rsac_ad measure_space)
       (unit_ideles_outside (k:A ring) s)`] PUSHFORWARD_MEASURE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REWRITE_TAC[unit_ideles_outside; IN_ELIM_THM] THEN
    MESON_TAC[IDELE_PART_AT_UNIT];
    ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[s_part_measure; th]) THEN
  SUBGOAL_THEN
   `!t:rsac_ad->bool.
        {x | x IN unit_ideles_outside (k:A ring) s /\
             idele_part_at k s x IN t} SUBSET unit_ideles_outside k s`
   (fun th -> REWRITE_TAC[IN_ELIM_THM; th]) THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN SIMP_TAC[]);;

(* An integral for the s-part measure of the empty set of primes depends     *)
(* only on the values at the ideles with finite part 1.                      *)

let S_PART_MEASURE_EMPTY_INTEGRAL_EQ = prove
 (`!(k:A ring) (m:rsac_ad measure_space) (f:rsac_ad->complex) f'.
        number_field k /\
        haar_measure (unit_group(adele_ring k)) (idele_topology k) m /\
        (!t. ring_unit (adele_ring k) t /\
             SND t = ring_1(finite_adele_ring(ring_of_integers k))
             ==> f t = f' t)
        ==> measure_integral (s_part_measure k {} m) f =
            measure_integral (s_part_measure k {} m) f'`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[CBDRSP_S_PART_MEASURE_INTEGRAL_PART] THEN
  AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
  X_GEN_TAC `x:rsac_ad` THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC IDELE_PART_AT_UNIT THEN
    UNDISCH_TAC `(x:rsac_ad) IN unit_ideles_outside (k:A ring) {}` THEN
    SIMP_TAC[unit_ideles_outside; IN_ELIM_THM];
    REWRITE_TAC[IDELE_PART_AT_EMPTY]]);;

(* The idele norm of a unit idele outside the empty set is that of its part  *)
(* with finite part 1.                                                       *)

let IDELE_NORM_IDELE_PART_AT_EMPTY = prove
 (`!(k:A ring) (u:rsac_ad).
        number_field k /\ u IN unit_ideles_outside k {}
        ==> idele_norm k (idele_part_at k {} u) = idele_norm k u`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `{}:(A->bool)->bool`; `u:rsac_ad`]
    IDELE_PART_AT_SPLIT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:rsac_ad` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `ring_unit (adele_ring (k:A ring)) (u:rsac_ad) /\
    ring_unit (adele_ring k) (w:rsac_ad)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(u:rsac_ad) IN unit_ideles_outside (k:A ring) {}` THEN
    UNDISCH_TAC `(w:rsac_ad) IN unit_ideles_outside (k:A ring) {}` THEN
    SIMP_TAC[unit_ideles_outside; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `idele_norm (k:A ring) (w:rsac_ad) = &1` ASSUME_TAC THENL
   [MATCH_MP_TAC IDELE_NORM_UNIT_IDELES_OUTSIDE_EMPTY THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `idele_part_at (k:A ring) {} (w:rsac_ad) = ring_1(adele_ring k)` THEN
    REWRITE_TAC[IDELE_PART_AT_EMPTY; adele_ring; PROD_RING; PAIR_EQ] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `w:rsac_ad`; `idele_part_at (k:A ring) {} (u:rsac_ad)`]
   IDELE_NORM_MUL) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[IDELE_PART_AT_UNIT]; ALL_TAC] THEN
  ASM_REWRITE_TAC[REAL_MUL_LID] THEN DISCH_THEN(ACCEPT_TAC o SYM));;

(* ========================================================================= *)
(* The Gaussian integral UINT. At an idele u with finite part 1 of a field   *)
(* without real places the integrand is a product over the infinite places   *)
(* of functions of the absolute values of the components of u.               *)
(* ========================================================================= *)

let RSAC_UINT_POINTWISE = prove
 (`!(k:A ring) xc1 xc2 c x (u:rsac_ad).
        number_field k /\ real_infinite_places k = {} /\
        has_modulus k xc1 (&1) /\
        (!z. ring_unit (adele_ring k) z /\
             SND z = ring_1(finite_adele_ring(ring_of_integers k))
             ==> xc1 z = xc2 z) /\
        ring_unit (adele_ring k) u /\
        SND u = ring_1(finite_adele_ring(ring_of_integers k))
        ==> xc1 u * cnj(xc2 u) *
            Cx(exp(--c * sum (complex_embeddings k)
                             (\e. norm(FST u e) pow 2)) *
               idele_norm k u rpow (&2 * x - &2)) =
            Cx(product (infinite_places k)
                 (\w. exp(--(&2 * c) *
                          norm(FST u (infinite_place_embedding k w)) pow 2) *
                      norm(FST u (infinite_place_embedding k w)) rpow
                      (&4 * x)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(xc2:rsac_ad->complex) u = xc1 u` SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < idele_norm (k:A ring) (u:rsac_ad)` ASSUME_TAC THENL
   [MATCH_MP_TAC IDELE_NORM_POS THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `norm((xc1:rsac_ad->complex) u) = idele_norm (k:A ring) u`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `u:rsac_ad` o
      GEN_REWRITE_RULE I [has_modulus]) THEN
    ASM_REWRITE_TAC[RPOW_POW; REAL_POW_1];
    ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_MUL_ASSOC; COMPLEX_MUL_CNJ] THEN
  ASM_REWRITE_TAC[GSYM CX_POW; GSYM CX_MUL; CX_INJ] THEN
  SUBGOAL_THEN
   `sum (complex_embeddings (k:A ring))
        (\e. norm(FST (u:rsac_ad) e) pow 2) =
    &2 * sum (infinite_places k)
             (\w. norm(FST u (infinite_place_embedding k w)) pow 2)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC RSAC_SUM_PLACES THEN ASM_REWRITE_TAC[ETA_AX] THEN
    UNDISCH_TAC `ring_unit (adele_ring (k:A ring)) (u:rsac_ad)` THEN
    DISCH_THEN(MP_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
    REWRITE_TAC[adele_ring; PROD_RING; CROSS; IN_ELIM_THM] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(infinite_places (k:A ring))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_INFINITE_PLACES]; ALL_TAC] THEN
  ASM_SIMP_TAC[PRODUCT_MUL; GSYM REAL_EXP_SUM; SUM_LMUL] THEN
  SUBGOAL_THEN
   `product (infinite_places (k:A ring))
      (\w. norm(FST (u:rsac_ad) (infinite_place_embedding k w)) rpow
           (&4 * x)) =
    idele_norm k u pow 2 * idele_norm k u rpow (&2 * x - &2)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `idele_norm (k:A ring) (u:rsac_ad) rpow (&2 * x)` THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `u:rsac_ad`]
        IDELE_NORM_FINITE_ONE_PLACES) THEN
      ASM_REWRITE_TAC[NOT_IN_EMPTY] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_SIMP_TAC[RPOW_PRODUCT] THEN
      MATCH_MP_TAC PRODUCT_EQ THEN X_GEN_TAC `w:A->real` THEN
      DISCH_TAC THEN REWRITE_TAC[GSYM RPOW_POW] THEN
      SIMP_TAC[RPOW_RPOW; NORM_POS_LE] THEN
      AP_TERM_TAC THEN REAL_ARITH_TAC;
      REWRITE_TAC[GSYM RPOW_POW] THEN ASM_SIMP_TAC[GSYM RPOW_ADD] THEN
      AP_TERM_TAC THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_RING `ya = yb ==> xa * ya * xb = yb * xa * xb`) THEN
  AP_TERM_TAC THEN CONV_TAC REAL_RING);;

(* The integrand h(t) / t of the product formula in the form of the          *)
(* Gaussian moments.                                                         *)

let RSAC_GAUSS_INV = prove
 (`!c a t. &0 < t
           ==> exp(--c * t pow 2) * t rpow (a - &1) =
               (exp(--c * t pow 2) * t rpow a) * inv t`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RPOW_SUB; RPOW_POW; REAL_POW_1] THEN
  REWRITE_TAC[real_div; REAL_MUL_ASSOC]);;

(* UINT is the constant of the product formula times a product of Gaussian   *)
(* moments, and is bounded below for 1 < x <= 2.                             *)

let RSAC_UINT_LOWER = prove
 (`!(k:A ring) (mi:rsac_ad measure_space) xc1 xc2 c.
        number_field k /\ real_infinite_places k = {} /\
        haar_measure (unit_group(adele_ring k)) (idele_topology k) mi /\
        has_modulus k xc1 (&1) /\
        (!z. ring_unit (adele_ring k) z /\
             SND z = ring_1(finite_adele_ring(ring_of_integers k))
             ==> xc1 z = xc2 z) /\
        &0 < c
        ==> ?cu. &0 < cu /\
                 !x. &1 < x /\ x <= &2
                     ==> cu <=
                         norm(measure_integral (s_part_measure k {} mi)
                               (\u. xc1 u * cnj(xc2 u) *
                                    Cx(exp(--c * sum (complex_embeddings k)
                                             (\e. norm(FST u e) pow 2)) *
                                       idele_norm k u rpow (&2 * x - &2))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `mi:rsac_ad measure_space`]
    S_PART_MEASURE_EMPTY_INTEGRAL_PRODUCT_NORM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `cm:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC
   `cm * exp(--(&4 * &2 * c)) pow CARD(infinite_places (k:A ring))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_POW_LT THEN REWRITE_TAC[REAL_EXP_POS_LT];
    ALL_TAC] THEN
  X_GEN_TAC `x:real` THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `mi:rsac_ad measure_space`;
    `\u:rsac_ad. xc1 u * cnj(xc2 u) *
         Cx(exp(--c * sum (complex_embeddings (k:A ring))
                          (\e. norm(FST u e) pow 2)) *
            idele_norm k u rpow (&2 * x - &2))`;
    `\u:rsac_ad.
         Cx(product (infinite_places (k:A ring))
              (\w. exp(--(&2 * c) *
                       norm(FST u (infinite_place_embedding k w)) pow 2) *
                   norm(FST u (infinite_place_embedding k w)) rpow
                   (&4 * x)))`]
   S_PART_MEASURE_EMPTY_INTEGRAL_EQ) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `t:rsac_ad` THEN STRIP_TAC THEN
    MATCH_MP_TAC RSAC_UINT_POINTWISE THEN ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[MEASURE_INTEGRAL_CX; COMPLEX_NORM_CX] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
   `\(w:A->real) (t:real). exp(--(&2 * c) * t pow 2) * t rpow (&4 * x)`) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `w:A->real` THEN DISCH_TAC THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC BOREL_MEASURABLE_MAP_GAUSSIAN_RPOW THEN
      ASM_REAL_ARITH_TAC;
      X_GEN_TAC `t:real` THEN DISCH_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN
      REWRITE_TAC[REAL_EXP_POS_LE] THEN MATCH_MP_TAC RPOW_POS_LE THEN
      ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_INTEGRABLE_EQ THEN
      EXISTS_TAC `\t. exp(--(&2 * c) * t pow 2) * t rpow (&4 * x - &1)` THEN
      SIMP_TAC[IN_ELIM_THM; RSAC_GAUSS_INV] THEN
      MATCH_MP_TAC GAUSSIAN_RPOW_REAL_INTEGRABLE THEN ASM_REAL_ARITH_TAC];
    STRIP_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REAL_ARITH `a <= b ==> a <= abs b`) THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM PRODUCT_CONST; FINITE_INFINITE_PLACES] THEN
  MATCH_MP_TAC PRODUCT_LE THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[FINITE_INFINITE_PLACES]; ALL_TAC] THEN
  X_GEN_TAC `w:A->real` THEN DISCH_TAC THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC
   `real_integral {t | &0 < t}
      (\t. exp(--(&2 * c) * t pow 2) * t rpow (&4 * x - &1))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GAUSSIAN_RPOW_REAL_INTEGRAL_LBOUND THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_EQ_IMP_LE THEN MATCH_MP_TAC REAL_INTEGRAL_EQ THEN
    SIMP_TAC[IN_ELIM_THM; RSAC_GAUSS_INV]]);;

(* ========================================================================= *)
(* The integral TINT. Three lemmas: a lower bound for |t|^(x-2), 1 <= x <=   *)
(* 2, on the ideles of norm at most b; the ideles of norm less than b are a  *)
(* measurable set for the s-part measure of the empty set; an open           *)
(* neighbourhood of an idele with finite part 1 is not a null set.           *)
(* ========================================================================= *)

let RSAC_RPOW_LBOUND = prove
 (`!n b x. &0 < n /\ n <= b /\ &1 <= b /\ &1 <= x /\ x <= &2
           ==> inv b <= n rpow (x - &2)`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `&1 <= n` THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `n rpow (-- &1)` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[RPOW_NEG; RPOW_POW; REAL_POW_1] THEN
      MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC RPOW_MONO_LE THEN ASM_REAL_ARITH_TAC];
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&1` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_INV_LE_1 THEN ASM_REWRITE_TAC[];
      MP_TAC(SPECL [`&0`; `x - &2`; `n:real`] RPOW_MONO_INV) THEN
      REWRITE_TAC[RPOW_0] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REAL_ARITH_TAC]]);;

let RSAC_NORM_CUT_MEASURABLE = prove
 (`!(k:A ring) (mi:rsac_ad measure_space) b.
        number_field k /\
        haar_measure (unit_group(adele_ring k)) (idele_topology k) mi
        ==> {x | ring_unit (adele_ring k) x /\ idele_norm k x < b} IN
            measure_sets (s_part_measure k {} mi)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[S_PART_MEASURE; IN_ELIM_THM] THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `{x:rsac_ad | x IN unit_ideles_outside (k:A ring) {} /\
                 ring_unit (adele_ring k) (idele_part_at k {} x) /\
                 idele_norm k (idele_part_at k {} x) < b} =
    unit_ideles_outside k {} INTER
    {x | x IN topspace(idele_topology k) /\ idele_norm k x IN {y | y < b}}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM] THEN
    X_GEN_TAC `x:rsac_ad` THEN
    ASM_CASES_TAC `(x:rsac_ad) IN unit_ideles_outside (k:A ring) {}` THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `ring_unit (adele_ring (k:A ring)) (x:rsac_ad)`
    ASSUME_TAC THENL
     [UNDISCH_TAC `(x:rsac_ad) IN unit_ideles_outside (k:A ring) {}` THEN
      SIMP_TAC[unit_ideles_outside; IN_ELIM_THM];
      ALL_TAC] THEN
    ASM_SIMP_TAC[IDELE_PART_AT_UNIT; IDELE_NORM_IDELE_PART_AT_EMPTY;
                 TOPSPACE_IDELE_TOPOLOGY; IN_ELIM_THM];
    ALL_TAC] THEN
  MATCH_MP_TAC MEASURE_SETS_INTER THEN CONJ_TAC THENL
   [ASM_MESON_TAC[UNIT_IDELES_OUTSIDE_IN_MEASURE_SETS]; ALL_TAC] THEN
  UNDISCH_TAC
   `haar_measure (unit_group(adele_ring(k:A ring))) (idele_topology k)
                 (mi:rsac_ad measure_space)` THEN
  REWRITE_TAC[haar_measure; radon_measure] THEN STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN MATCH_MP_TAC OPEN_IMP_BOREL_IN THEN
  MP_TAC(ISPECL
   [`idele_norm (k:A ring)`; `idele_topology (k:A ring)`; `euclideanreal`;
    `{y:real | y < b}`] OPEN_IN_CONTINUOUS_MAP_PREIMAGE) THEN
  ASM_SIMP_TAC[CONTINUOUS_MAP_IDELE_NORM] THEN
  REWRITE_TAC[GSYM REAL_OPEN_IN; REAL_OPEN_HALFSPACE_LT]);;

let RSAC_OPEN_NOT_NULL = prove
 (`!(k:A ring) (mi:rsac_ad measure_space) (wf:rsac_ad->complex) t0 r b.
        number_field k /\
        haar_measure (unit_group(adele_ring k)) (idele_topology k) mi /\
        continuous_map (idele_topology k,euclidean) wf /\
        ring_unit (adele_ring k) t0 /\
        SND t0 = ring_1(finite_adele_ring(ring_of_integers k)) /\
        &0 < r /\ idele_norm k t0 < b
        ==> ~measure_null (s_part_measure k {} mi)
              ({t | t IN topspace(idele_topology k) /\
                    wf t IN ball(wf t0,r)} INTER
               {t | t IN topspace(idele_topology k) /\
                    idele_norm k t IN {y | y < b}})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC S_PART_MEASURE_OPEN_POS THEN EXISTS_TAC `t0:rsac_ad` THEN
  ASM_REWRITE_TAC[NOT_IN_EMPTY] THEN REPEAT CONJ_TAC THENL
   [SUBGOAL_THEN `ring_0(ring_of_integers k) = ring_0(k:A ring)`
    ASSUME_TAC THENL
     [REWRITE_TAC[ring_of_integers; SUBRING_GENERATED]; ALL_TAC] THEN
    ASM_REWRITE_TAC[FINITE_ADELE_RING; RESTRICTION; IN_ELIM_THM] THEN
    SIMP_TAC[];
    MATCH_MP_TAC OPEN_IN_INTER THEN CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`wf:rsac_ad->complex`; `idele_topology (k:A ring)`;
        `euclidean:(complex)topology`;
        `ball((wf:rsac_ad->complex) t0,r)`]
       OPEN_IN_CONTINUOUS_MAP_PREIMAGE) THEN
      ASM_REWRITE_TAC[GSYM OPEN_IN; OPEN_BALL];
      MP_TAC(ISPECL
       [`idele_norm (k:A ring)`; `idele_topology (k:A ring)`;
        `euclideanreal`; `{y:real | y < b}`]
       OPEN_IN_CONTINUOUS_MAP_PREIMAGE) THEN
      ASM_SIMP_TAC[CONTINUOUS_MAP_IDELE_NORM] THEN
      REWRITE_TAC[GSYM REAL_OPEN_IN; REAL_OPEN_HALFSPACE_LT]];
    ASM_SIMP_TAC[IN_INTER; IN_ELIM_THM; IN_BALL; DIST_REFL;
                 TOPSPACE_IDELE_TOPOLOGY]]);;

(* The lower bound: for a continuous function wf on the ideles that is not 0 *)
(* at an idele t0 with finite part 1, the integrals of norm(wf t)^2 *        *)
(* |t|^(x-2) for the s-part measure of the empty set are bounded below for   *)
(* 1 < x <= 2. The set where r^2 < norm(wf t)^2 (r half the norm of wf t0)   *)
(* has finite measure, because the integrand at x = 2 is integrable; cut by  *)
(* the ideles of norm less than b it contains a neighbourhood of t0, and on  *)
(* it the integrand is at least r^2 / b for all x.                           *)

let RSAC_TINT_LOWER = prove
 (`!(k:A ring) (mi:rsac_ad measure_space) (wf:rsac_ad->complex).
        number_field k /\
        haar_measure (unit_group(adele_ring k)) (idele_topology k) mi /\
        continuous_map (idele_topology k,euclidean) wf /\
        (?t. ring_unit (adele_ring k) t /\
             SND t = ring_1(finite_adele_ring(ring_of_integers k)) /\
             ~(wf t = Cx(&0))) /\
        (!x. &1 < x /\ x <= &2
             ==> measure_real_integrable (s_part_measure k {} mi)
                   (\t. norm(wf t) pow 2 * idele_norm k t rpow (x - &2)))
        ==> ?ct. &0 < ct /\
                 !x. &1 < x /\ x <= &2
                     ==> ct <= measure_real_integral (s_part_measure k {} mi)
                                 (\t. norm(wf t) pow 2 *
                                      idele_norm k t rpow (x - &2))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
      (X_CHOOSE_THEN `t0:rsac_ad` STRIP_ASSUME_TAC) ASSUME_TAC)))) THEN
  ABBREV_TAC `r = norm((wf:rsac_ad->complex) t0) / &2` THEN
  ABBREV_TAC `nb = idele_norm (k:A ring) (t0:rsac_ad) + &1` THEN
  SUBGOAL_THEN `&0 < r` ASSUME_TAC THENL
   [EXPAND_TAC "r" THEN REWRITE_TAC[REAL_HALF; COMPLEX_NORM_NZ] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < idele_norm (k:A ring) (t0:rsac_ad)` ASSUME_TAC THENL
   [MATCH_MP_TAC IDELE_NORM_POS THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `&1 <= nb /\ idele_norm (k:A ring) (t0:rsac_ad) < nb`
  STRIP_ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_carrier(s_part_measure (k:A ring) {} (mi:rsac_ad measure_space)) =
    {x | ring_unit (adele_ring k) x}`
  ASSUME_TAC THENL [ASM_SIMP_TAC[S_PART_MEASURE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `{x:rsac_ad | ring_unit (adele_ring (k:A ring)) x /\
                 r pow 2 < norm((wf:rsac_ad->complex) x) pow 2} IN
    measure_finite (s_part_measure k {} mi)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPEC `&2`) THEN
    ANTS_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[measure_real_integrable] THEN
    DISCH_THEN(MP_TAC o SPEC `r pow 2` o CONJUNCT1 o CONJUNCT2) THEN
    ASM_SIMP_TAC[REAL_POW_LT; REAL_SUB_REFL; RPOW_0; REAL_MUL_RID;
                 REAL_ABS_POW; REAL_ABS_NORM; IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`s_part_measure (k:A ring) {} (mi:rsac_ad measure_space)`;
    `{x:rsac_ad | ring_unit (adele_ring (k:A ring)) x /\
                  r pow 2 < norm((wf:rsac_ad->complex) x) pow 2}`;
    `{x:rsac_ad | ring_unit (adele_ring (k:A ring)) x /\
                  idele_norm k x < nb}`]
   MEASURE_FINITE_INTER) THEN
  ASM_SIMP_TAC[RSAC_NORM_CUT_MEASURABLE] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  ABBREV_TAC
   `bs = {x:rsac_ad | ring_unit (adele_ring (k:A ring)) x /\
                      r pow 2 < norm((wf:rsac_ad->complex) x) pow 2} INTER
         {x:rsac_ad | ring_unit (adele_ring (k:A ring)) x /\
                      idele_norm k x < nb}` THEN
  SUBGOAL_THEN
   `!x:rsac_ad. x IN bs <=>
                ring_unit (adele_ring (k:A ring)) x /\
                r pow 2 < norm((wf:rsac_ad->complex) x) pow 2 /\
                idele_norm k x < nb`
  ASSUME_TAC THENL
   [EXPAND_TAC "bs" THEN REWRITE_TAC[IN_INTER; IN_ELIM_THM] THEN
    GEN_TAC THEN CONV_TAC TAUT;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~measure_null (s_part_measure (k:A ring) {} (mi:rsac_ad measure_space)) bs`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `mi:rsac_ad measure_space`; `wf:rsac_ad->complex`;
      `t0:rsac_ad`; `r:real`; `nb:real`] RSAC_OPEN_NOT_NULL) THEN
    ASM_REWRITE_TAC[CONTRAPOS_THM] THEN DISCH_TAC THEN
    MATCH_MP_TAC MEASURE_NULL_SUBSET THEN EXISTS_TAC `bs:rsac_ad->bool` THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[SUBSET; IN_INTER; IN_ELIM_THM; IN_BALL] THEN
    X_GEN_TAC `t:rsac_ad` THEN
    ASM_SIMP_TAC[TOPSPACE_IDELE_TOPOLOGY; IN_ELIM_THM] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_POW_LT2 THEN
    REWRITE_TAC[ARITH_EQ] THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    UNDISCH_TAC `dist((wf:rsac_ad->complex) t0,wf (t:rsac_ad)) < r` THEN
    EXPAND_TAC "r" THEN CONV_TAC NORM_ARITH;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 < measure_value
           (s_part_measure (k:A ring) {} (mi:rsac_ad measure_space)) bs`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `~measure_null
        (s_part_measure (k:A ring) {} (mi:rsac_ad measure_space)) bs` THEN
    ASM_REWRITE_TAC[measure_null] THEN
    MP_TAC(ISPECL
     [`s_part_measure (k:A ring) {} (mi:rsac_ad measure_space)`;
      `bs:rsac_ad->bool`] MEASURE_VALUE_POS) THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  EXISTS_TAC
   `(r pow 2 * inv nb) *
    measure_value
      (s_part_measure (k:A ring) {} (mi:rsac_ad measure_space)) bs` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LT_MUL THEN ASM_SIMP_TAC[REAL_POW_LT] THEN
    MATCH_MP_TAC REAL_LT_INV THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `x:real` THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`s_part_measure (k:A ring) {} (mi:rsac_ad measure_space)`;
    `bs:rsac_ad->bool`; `r pow 2 * inv nb`]
   MEASURE_REAL_INTEGRAL_INDICATOR_CONST) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
  MATCH_MP_TAC MEASURE_REAL_INTEGRAL_LE_AE THEN
  ASM_SIMP_TAC[] THEN MATCH_MP_TAC MEASURE_AE_TRIVIAL THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN
  X_GEN_TAC `t:rsac_ad` THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  COND_CASES_TAC THENL
   [POP_ASSUM STRIP_ASSUME_TAC THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC[REAL_LE_POW_2] THEN
    REPEAT CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_INV THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC RSAC_RPOW_LBOUND THEN ASM_SIMP_TAC[IDELE_NORM_POS] THEN
      ASM_REAL_ARITH_TAC];
    MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_LE_POW_2] THEN
    MATCH_MP_TAC RPOW_POS_LE THEN MATCH_MP_TAC REAL_LT_IMP_LE THEN
    MATCH_MP_TAC IDELE_NORM_POS THEN ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* The Whittaker functions on the torus of the infinite ideles.              *)
(* ========================================================================= *)

(* diag(t,1), t an idele with finite part 1, is the image of the matrix      *)
(* diag(FST t,1) of GL2 of the infinite adeles.                              *)

let RSAC_DIAG_ARCH = prove
 (`!(k:A ring) (t:rsac_ad).
        ring_unit (adele_ring k) t /\
        SND t = ring_1(finite_adele_ring(ring_of_integers k))
        ==> ring_mat2 (FST t) (ring_0(infinite_adele_ring k))
                      (ring_0(infinite_adele_ring k))
                      (ring_1(infinite_adele_ring k)) IN
            group_carrier(general_linear_group(infinite_adele_ring k)) /\
            arch_gl_embedding k
              (ring_mat2 (FST t) (ring_0(infinite_adele_ring k))
                         (ring_0(infinite_adele_ring k))
                         (ring_1(infinite_adele_ring k))) =
            (ring_mat2 t (ring_0(adele_ring k)) (ring_0(adele_ring k))
                       (ring_1(adele_ring k)):rsac_ad^2^2)`,
  GEN_TAC THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`ti:(A->complex)->complex`;
    `tf:(A->bool)->(num->A->bool)#(num->A->bool)->bool`] THEN
  REWRITE_TAC[adele_ring; RING_UNIT_PROD_RING; PROD_RING] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2] THEN
    ASM_SIMP_TAC[RING_0; RING_1; RING_UNIT_IN_CARRIER; RING_MUL_RID;
                 RING_MUL_LZERO; RING_SUB_RZERO];
    ASM_SIMP_TAC[arch_gl_embedding; CART_EQ; LAMBDA_BETA; DIMINDEX_2;
                 FORALL_1_2; ARITH; RING_MAT2_COMPONENT; PAIR_EQ]]);;

(* t |-> W(f, diag(t,1) gx) is continuous on the ideles, for a member f of a *)
(* class space and gx in GL2 of the adeles (the membership comes first, so   *)
(* that the lemma can be applied to an assumption by MATCH_MP).              *)

let RSAC_TORUS_CONTINUOUS = prove
 (`!(k:A ring) s0 xc U s chis tb f.
        f IN cbd_class_space k s0 xc U s chis tb
        ==> !alpha beta (gx:rsac_ad^2^2).
                number_field k /\
                is_slab_fundamental_domain k alpha beta s0 /\
                hecke_character k xc /\ cbd_level k s U /\
                gx IN group_carrier(general_linear_group(adele_ring k))
                ==> continuous_map (idele_topology k,euclidean)
                      (\t. cbd_whittaker k f
                            (ring_matrix_mul (adele_ring k)
                               (ring_mat2 t (ring_0(adele_ring k))
                                            (ring_0(adele_ring k))
                                            (ring_1(adele_ring k)))
                               gx))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `continuous_map
     (general_linear_topology (adele_ring (k:A ring)) (adele_topology k),
      euclidean)
     (cbd_whittaker k f)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RS_WHITTAKER_CONTINUOUS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(\t:rsac_ad. cbd_whittaker (k:A ring) f
        (ring_matrix_mul (adele_ring k)
           (ring_mat2 t (ring_0(adele_ring k)) (ring_0(adele_ring k))
                        (ring_1(adele_ring k)))
           (gx:rsac_ad^2^2))) =
    cbd_whittaker k f o
    (\t. group_mul (general_linear_group(adele_ring k))
           (ring_mat2 t (ring_0(adele_ring k)) (ring_0(adele_ring k))
                        (ring_1(adele_ring k)))
           gx)`
  SUBST1_TAC THENL
   [REWRITE_TAC[o_DEF; GENERAL_LINEAR_GROUP]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
  EXISTS_TAC
   `general_linear_topology (adele_ring (k:A ring)) (adele_topology k):
    (rsac_ad^2^2)topology` THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
  ASM_SIMP_TAC[TOPOLOGICAL_GROUP_GL2_ADELE_RING;
               CONTINUOUS_MAP_IDELE_DIAGONAL_GL2] THEN
  REWRITE_TAC[CONTINUOUS_MAP_CONST] THEN DISJ2_TAC THEN
  MP_TAC(ISPEC `k:A ring` TOPOLOGICAL_GROUP_GL2_ADELE_RING) THEN
  ASM_REWRITE_TAC[topological_group] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[]);;

(* Two functions on GL2 of the adeles whose translates by g1, g2 are        *)
(* linearly dependent on the image of GL2 of the infinite adeles, of which   *)
(* neither vanishes on the torus diag(t,1), t an idele with finite part 1,   *)
(* are proportional on that torus with a nonzero factor.                     *)

let RSAC_PROPORTIONAL = prove
 (`!(k:A ring) (w1:rsac_ad^2^2->complex) (w2:rsac_ad^2^2->complex) g1 g2.
        (?c1 c2. ~(c1 = Cx(&0) /\ c2 = Cx(&0)) /\
                 !y. y IN group_carrier
                          (general_linear_group(infinite_adele_ring k))
                     ==> c1 * w1(ring_matrix_mul (adele_ring k)
                                   (arch_gl_embedding k y) g1) +
                         c2 * w2(ring_matrix_mul (adele_ring k)
                                   (arch_gl_embedding k y) g2) = Cx(&0)) /\
        (?t. ring_unit (adele_ring k) t /\
             SND t = ring_1(finite_adele_ring(ring_of_integers k)) /\
             ~(w1(ring_matrix_mul (adele_ring k)
                    (ring_mat2 t (ring_0(adele_ring k))
                       (ring_0(adele_ring k)) (ring_1(adele_ring k)))
                    g1) = Cx(&0))) /\
        (?t. ring_unit (adele_ring k) t /\
             SND t = ring_1(finite_adele_ring(ring_of_integers k)) /\
             ~(w2(ring_matrix_mul (adele_ring k)
                    (ring_mat2 t (ring_0(adele_ring k))
                       (ring_0(adele_ring k)) (ring_1(adele_ring k)))
                    g2) = Cx(&0)))
        ==> ?cp. ~(cp = Cx(&0)) /\
                 !t. ring_unit (adele_ring k) t /\
                     SND t = ring_1(finite_adele_ring(ring_of_integers k))
                     ==> w2(ring_matrix_mul (adele_ring k)
                              (ring_mat2 t (ring_0(adele_ring k))
                                 (ring_0(adele_ring k))
                                 (ring_1(adele_ring k)))
                              g2) =
                         cp * w1(ring_matrix_mul (adele_ring k)
                                   (ring_mat2 t (ring_0(adele_ring k))
                                      (ring_0(adele_ring k))
                                      (ring_1(adele_ring k)))
                                   g1)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `c1:complex` (X_CHOOSE_THEN `c2:complex` STRIP_ASSUME_TAC))
   (CONJUNCTS_THEN2
     (X_CHOOSE_THEN `t1:rsac_ad` STRIP_ASSUME_TAC)
     (X_CHOOSE_THEN `t2:rsac_ad` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN
   `!t:rsac_ad.
        ring_unit (adele_ring (k:A ring)) t /\
        SND t = ring_1(finite_adele_ring(ring_of_integers k))
        ==> c1 * (w1:rsac_ad^2^2->complex)
                   (ring_matrix_mul (adele_ring k)
                      (ring_mat2 t (ring_0(adele_ring k))
                         (ring_0(adele_ring k)) (ring_1(adele_ring k)))
                      g1) +
            c2 * (w2:rsac_ad^2^2->complex)
                   (ring_matrix_mul (adele_ring k)
                      (ring_mat2 t (ring_0(adele_ring k))
                         (ring_0(adele_ring k)) (ring_1(adele_ring k)))
                      g2) = Cx(&0)`
  ASSUME_TAC THENL
   [X_GEN_TAC `t:rsac_ad` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `t:rsac_ad`] RSAC_DIAG_ARCH) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(c2 = Cx(&0))` ASSUME_TAC THENL
   [DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `t1:rsac_ad`) THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_ADD_RID; COMPLEX_ENTIRE] THEN
    DISCH_TAC THEN UNDISCH_TAC `~(c1 = Cx(&0) /\ c2 = Cx(&0))` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(c1 = Cx(&0))` ASSUME_TAC THENL
   [DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `t2:rsac_ad`) THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_ADD_LID; COMPLEX_ENTIRE];
    ALL_TAC] THEN
  EXISTS_TAC `--((c1:complex) / c2)` THEN CONJ_TAC THENL
   [UNDISCH_TAC `~(c1 = Cx(&0))` THEN UNDISCH_TAC `~(c2 = Cx(&0))` THEN
    CONV_TAC COMPLEX_FIELD;
    X_GEN_TAC `t:rsac_ad` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `t:rsac_ad`) THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `~(c2 = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD]);;

(* ========================================================================= *)
(* The main statement.                                                       *)
(* ========================================================================= *)

let RS_ARCH_LOWER_BOUND = prove
 (`!(k:A ring) alpha beta s0 xc1 xc2 U1 s1 U2 s2 N1 a1 b1 ac1 N2 a2 b2 ac2 lam
   x1 x2 (g1:rsac_ad^2^2) (g2:rsac_ad^2^2) mi c. number_field k /\
   real_infinite_places k = {} /\ is_slab_fundamental_domain k alpha beta s0
   /\ hecke_character k xc1 /\ has_modulus k xc1 (&1) /\ hecke_character k xc2
   /\ has_modulus k xc2 (&1) /\ (!z. ring_unit (adele_ring k) z /\ SND z =
   (ring_1(finite_adele_ring(ring_of_integers k))) ==> xc1 z = xc2 z) /\
   cbd_level k s1 U1 /\ cbd_level k s2 U2 /\ cbd_table_spherical k (cbd_ktypes
   k) ((N1,a1,b1),cbd_weight_type k (&0),ac1) /\ cbd_table_spherical k
   (cbd_ktypes k) ((N2,a2,b2),cbd_weight_type k (&0),ac2) /\ (!w fa. w IN
   infinite_places k /\ fa IN cbd_arch_algebra k (cbd_ktypes k) ==> ac1(\x. if
   x IN group_carrier(general_linear_group(infinite_adele_ring k)) then
   arch_left_casimir k w fa x else Cx(&0)) = lam w * ac1 fa) /\ (!w fa. w IN
   infinite_places k /\ fa IN cbd_arch_algebra k (cbd_ktypes k) ==> ac2(\x. if
   x IN group_carrier(general_linear_group(infinite_adele_ring k)) then
   arch_left_casimir k w fa x else Cx(&0)) = lam w * ac2 fa) /\ x1 IN
   cbd_class_space k s0 xc1 U1 s1 (cbd_ktypes k) ((N1,a1,b1),cbd_weight_type k
   (&0),ac1) /\ x2 IN cbd_class_space k s0 xc2 U2 s2 (cbd_ktypes k)
   ((N2,a2,b2),cbd_weight_type k (&0),ac2) /\ g1 IN finite_adelic_gl_subgroup
   k /\ g2 IN finite_adelic_gl_subgroup k /\ haar_measure
   (unit_group(adele_ring k)) (idele_topology k) mi /\ &0 < c /\ (?t.
   ring_unit (adele_ring k) t /\ SND t =
   (ring_1(finite_adele_ring(ring_of_integers k))) /\ ~(cbd_whittaker k (x1)
   ((ring_matrix_mul (adele_ring k) ((ring_mat2 (t) (ring_0(adele_ring k))
   (ring_0(adele_ring k)) (ring_1(adele_ring k)):rsac_ad^2^2)) (g1))) =
   Cx(&0))) /\ (?t. ring_unit (adele_ring k) t /\ SND t =
   (ring_1(finite_adele_ring(ring_of_integers k))) /\ ~(cbd_whittaker k (x2)
   ((ring_matrix_mul (adele_ring k) ((ring_mat2 (t) (ring_0(adele_ring k))
   (ring_0(adele_ring k)) (ring_1(adele_ring k)):rsac_ad^2^2)) (g2))) =
   Cx(&0))) /\ (!x. &1 < x /\ x <= &2 ==> measure_real_integrable
   (s_part_measure k {} mi) (\t. norm(cbd_whittaker k (x1) ((ring_matrix_mul
   (adele_ring k) ((ring_mat2 (t) (ring_0(adele_ring k)) (ring_0(adele_ring
   k)) (ring_1(adele_ring k)):rsac_ad^2^2)) (g1)))) pow 2 * idele_norm k t
   rpow ((x) - &2)) /\ measure_real_integrable (s_part_measure k {} mi) (\t.
   norm(cbd_whittaker k (x2) ((ring_matrix_mul (adele_ring k) ((ring_mat2 (t)
   (ring_0(adele_ring k)) (ring_0(adele_ring k)) (ring_1(adele_ring
   k)):rsac_ad^2^2)) (g2)))) pow 2 * idele_norm k t rpow ((x) - &2))) ==> ?c2.
   &0 < c2 /\ !x. &1 < x /\ x <= &2 ==> c2 <= norm(measure_integral
   (s_part_measure k {} mi) (\t. cbd_whittaker k (x1) ((ring_matrix_mul
   (adele_ring k) ((ring_mat2 (t) (ring_0(adele_ring k)) (ring_0(adele_ring
   k)) (ring_1(adele_ring k)):rsac_ad^2^2)) (g1))) * cnj(cbd_whittaker k (x2)
   ((ring_matrix_mul (adele_ring k) ((ring_mat2 (t) (ring_0(adele_ring k))
   (ring_0(adele_ring k)) (ring_1(adele_ring k)):rsac_ad^2^2)) (g2)))) *
   Cx(idele_norm k t rpow ((x) - &2))) * measure_integral (s_part_measure k {}
   mi) (\u. xc1 u * cnj(xc2 u) * Cx(exp(--(c) * sum (complex_embeddings k)
   (\e. norm(FST(u) e) pow 2)) * idele_norm k u rpow (&2 * (x) - &2))))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  (* The two Whittaker functions are proportional on the torus. *)
  MP_TAC(SPEC_ALL RS_WHITTAKER_ARCH_PROPORTIONAL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `cbd_whittaker (k:A ring) x1`; `cbd_whittaker (k:A ring) x2`;
    `g1:rsac_ad^2^2`; `g2:rsac_ad^2^2`] RSAC_PROPORTIONAL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `cp:complex`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "prop"))) THEN
  (* The torus function of x1 is continuous. *)
  SUBGOAL_THEN
   `continuous_map (idele_topology (k:A ring),euclidean)
     (\t:rsac_ad. cbd_whittaker k x1
        (ring_matrix_mul (adele_ring k)
           (ring_mat2 t (ring_0(adele_ring k)) (ring_0(adele_ring k))
                        (ring_1(adele_ring k)))
           (g1:rsac_ad^2^2)))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP RSAC_TORUS_CONTINUOUS) THEN
    RSAC_EXISTS_TAC ["alpha"; "beta"] THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(g1:rsac_ad^2^2) IN finite_adelic_gl_subgroup (k:A ring)` THEN
    SIMP_TAC[finite_adelic_gl_subgroup; IN_ELIM_THM];
    ALL_TAC] THEN
  (* Abbreviations for the two torus functions. *)
  ABBREV_TAC
   `wa (t:rsac_ad) =
    cbd_whittaker (k:A ring) x1
      (ring_matrix_mul (adele_ring k)
         (ring_mat2 t (ring_0(adele_ring k)) (ring_0(adele_ring k))
                      (ring_1(adele_ring k)))
         (g1:rsac_ad^2^2))` THEN
  ABBREV_TAC
   `wb (t:rsac_ad) =
    cbd_whittaker (k:A ring) x2
      (ring_matrix_mul (adele_ring k)
         (ring_mat2 t (ring_0(adele_ring k)) (ring_0(adele_ring k))
                      (ring_1(adele_ring k)))
         (g2:rsac_ad^2^2))` THEN
  (* The lower bounds of the two integrals. *)
  MP_TAC(ISPECL
   [`k:A ring`; `mi:rsac_ad measure_space`; `wa:rsac_ad->complex`]
   RSAC_TINT_LOWER) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [GEN_REWRITE_TAC RAND_CONV [GSYM ETA_AX] THEN FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `x:real` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `x:real`) THEN ASM_REWRITE_TAC[] THEN
      SIMP_TAC[]];
    DISCH_THEN(X_CHOOSE_THEN `ct:real` STRIP_ASSUME_TAC)] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `mi:rsac_ad measure_space`; `xc1:rsac_ad->complex`;
    `xc2:rsac_ad->complex`; `c:real`] RSAC_UINT_LOWER) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `cu:real` STRIP_ASSUME_TAC)] THEN
  EXISTS_TAC `(norm(cp:complex) * ct) * cu` THEN CONJ_TAC THENL
   [REPEAT(MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC) THEN
    ASM_REWRITE_TAC[COMPLEX_NORM_NZ];
    ALL_TAC] THEN
  X_GEN_TAC `x:real` THEN STRIP_TAC THEN
  (* TINT is cnj cp times the integral of the squared norm. *)
  SUBGOAL_THEN
   `measure_integral (s_part_measure (k:A ring) {} (mi:rsac_ad measure_space))
      (\t. (wa:rsac_ad->complex) t * cnj(wb t) *
           Cx(idele_norm k t rpow (x - &2))) =
    cnj cp *
    Cx(measure_real_integral (s_part_measure k {} mi)
         (\t. norm(wa t) pow 2 * idele_norm k t rpow (x - &2)))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC
     `measure_integral
        (s_part_measure (k:A ring) {} (mi:rsac_ad measure_space))
        (\t. cnj cp *
             Cx(norm((wa:rsac_ad->complex) t) pow 2 *
                idele_norm k t rpow (x - &2)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC S_PART_MEASURE_EMPTY_INTEGRAL_EQ THEN
      ASM_REWRITE_TAC[] THEN X_GEN_TAC `t:rsac_ad` THEN STRIP_TAC THEN
      REMOVE_THEN "prop" (MP_TAC o SPEC `t:rsac_ad`) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[CNJ_MUL; CX_MUL; CX_POW;
                  GSYM(CONJUNCT2(SPEC_ALL COMPLEX_MUL_CNJ))] THEN
      CONV_TAC COMPLEX_RING;
      REWRITE_TAC[MEASURE_INTEGRAL_COMPLEX_LMUL_GEN; MEASURE_INTEGRAL_CX]];
    ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CNJ; COMPLEX_NORM_CX] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[NORM_POS_LE] THEN
    ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[NORM_POS_LE] THEN
    MATCH_MP_TAC(REAL_ARITH `a <= b ==> a <= abs b`) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ASM_REAL_ARITH_TAC;
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

remove_type_abbrev "rsac_ad";;

the_interface := cbd_rs_archbound_saved_interface;;
type_invention_error := cbd_rs_archbound_saved_tie;;
