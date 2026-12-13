(* ========================================================================= *)
(* Tate's global zeta integral and its functional equation.                  *)
(*                                                                           *)
(* Setting: k a number field, A its adele ring with a Haar measure m, J the  *)
(* ideles with a Haar measure mi, |t| = idele_norm k t, psi a nontrivial     *)
(* additive character of A that is 1 on k, vol = the measure of the adelic   *)
(* box (a fundamental domain of k in A), and for a function f on A           *)
(*     f^ w = the integral of psi(-(v w)) * f v over A   (the transform),    *)
(*     th f t = the sum of f(a t) over the nonzero a of k   (t an idele).    *)
(*                                                                           *)
(* TATE_GLOBAL_THETA_INVERSION    for a Schwartz-Bruhat function f and an    *)
(*     idele t: the sum over all a in k of f(a t) is the sum over a of       *)
(*     f^(a / t), divided by vol * |t| (the Riemann-Roch theorem in Tate's   *)
(*     form: Poisson summation for v |-> f(t v)).                            *)
(* TATE_GLOBAL_THETA_SPLIT        the same with the terms at 0 split off:    *)
(*     th f t + f 0 = (th f^ (1 / t) + f^ 0) / (vol * |t|), and for a        *)
(*     function with a Gaussian majorant the bound th f t <= b * |t|^-r      *)
(*     for every r >= 1 (b depends on r only).                               *)
(* TATE_GLOBAL_ZETA_FE            for a unitary Hecke character om that is   *)
(*     not 1 at some idele of norm 1 and Schwartz-Bruhat functions f, g      *)
(*     with one Gaussian majorant, f^ = cf * g and g^ = cg * f(-.): there    *)
(*     is an entire function Z with, for Re s > 1,                           *)
(*         Z s = the integral over J of f x * om x * |x|^s,                  *)
(*         vol * Z(1 - s) = cf * the integral of g x * inv(om x) * |x|^s     *)
(*     (both integrands are integrable there).                               *)
(*                                                                           *)
(* Route. Write U for the ideles of norm >= 1 (or > 1) and V for the rest.   *)
(* (1) Upper part. The integral of f x * om x * |x|^s over U converges for   *)
(* every s and is entire in s (TATE_ZETA_UPPER_INTEGRABLE, _HOLOMORPHIC):    *)
(* unfolded over a fundamental domain dom of the principal ideles            *)
(* (IDELE_INTEGRAL_UNFOLD, from FUNDAMENTAL_DOMAIN_UNFOLD) the partial sums  *)
(* of the integrand are at most b * |x|^-1 on dom by the bound of the theta  *)
(* sum, which is integrable there (the norm integrals of FLT/                *)
(* cbd_rs_eisbound.ml); holomorphy of parametric integrals is a theorem of   *)
(* FLT/torusfe.ml.                                                           *)
(* (2) Lower part, Re s > 1 (TATE_ZETA_LOWER). Unfolded over dom, the        *)
(* integral over V is the integral of th f x * om x * |x|^s over the part of *)
(* dom in V. The theta inversion replaces th f x by (cf / (vol * |x|)) *     *)
(* th g (1 / x) up to the two terms with f 0 and g 0, whose integrals vanish *)
(* because om is not 1 on the ideles of norm 1 (TATE_ZETA_POLAR_ZERO, from   *)
(* FLT/idelenormint.ml). What is left is the unfolding of the function       *)
(* x |-> g(1 / x) * om x * |x|^(s - 1) on V, and the inversion x |-> 1 / x   *)
(* preserves the Haar measure of the ideles (IDELE_INTEGRAL_INV): the lower  *)
(* part is (cf / vol) times the integral of g x * inv(om x) * |x|^(1 - s)    *)
(* over the ideles with 1 / |x| in V.                                        *)
(* (3) So Z s = (the upper part of f at s) + (cf / vol) * (the upper part of *)
(* g at 1 - s), with |x| >= 1 for f and |x| > 1 for g; the same for g with   *)
(* the two cuts exchanged (g^ w = cg * f(e w) for the element e = -1 of k),  *)
(* and cf * cg = vol^2 (TATE_GLOBAL_FOURIER_CONSTANTS: the theta inversion   *)
(* applied twice to a sum that is not 0) give the functional equation. No    *)
(* fact on the measure of the ideles of norm 1 is used.                      *)
(*                                                                           *)
(* Lemmas of general use, in the order of the file:                          *)
(*   TATE_GLOBAL_THETA_BOUND, TATE_GLOBAL_THETA_PAIR   the bound alone; the  *)
(*       inversion for a pair with f^ w = cf * g(e w), e nonzero in k        *)
(*   SCHWARTZ_BRUHAT_CONTINUOUS_MAP, ADELIC_SCHWARTZ_BRUHAT_CONTINUOUS_MAP,  *)
(*   ADELIC_SCHWARTZ_BRUHAT_CONTINUOUS_MAP_IDELES   Schwartz-Bruhat          *)
(*       functions are continuous on the adeles and on the ideles            *)
(*   CONTINUOUS_MAP_IDELE_NORM_CPOW   x |-> |x|^s is continuous              *)
(*   IDELE_INTEGRAL_UNFOLD, IDELE_INTEGRAL_UNFOLD_DOMINATED   unfolding over *)
(*       a fundamental domain of the principal ideles                        *)
(*   IDELE_TRANSLATE_MEASURABLE, IDELE_HAAR_MEASURE_CARRIER,                 *)
(*   IDELE_NORM_CASES_MEASURABLE, IDELE_NORM_SET_MEASURABLE,                 *)
(*   IDELE_NORM_CUT_MEASURABLE   measurability on the ideles                 *)
(*   IDELE_HAAR_PUSHFORWARD_INV, IDELE_INTEGRAL_INV   the inversion          *)
(*   UNITARY_HECKE_CHARACTER_INV   the inverse of a unitary character        *)
(*   CX_INV_CPOW_SHIFT, REAL_INV_CUT_1, ADELE_MAP_UNITS_MUL   small facts    *)
(* The lemmas TATE_ZETA_... are the steps of the main proof.                 *)
(*                                                                           *)
(* The types of the adeles and of the finite adeles are abbreviated in this  *)
(* file by tgz_ad and tgz_fa (type abbreviations, removed at the end).       *)
(* Loading: the needs lines below in this order; the file pins the numeral   *)
(* priorities after them and restores the interface at its end.              *)
(* ========================================================================= *)
(* Pruned for this repository: 33 of the 34 theorems of this file are kept.  *)

let tateglobal_zeta_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/torusfe.ml";;
type_invention_error := false;;
needs "FLT/cbd_rs_unfold.ml";;
type_invention_error := false;;
needs "FLT/cbd_rs_eisbound.ml";;
type_invention_error := false;;
needs "FLT/idelenormint.ml";;
type_invention_error := true;;

let tateglobal_zeta_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

new_type_abbrev("tgz_ad",
 `:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->bool)`);;
new_type_abbrev("tgz_fa",
 `:(A->bool)->(num->A->bool)#(num->A->bool)->bool`);;

(* ------------------------------------------------------------------------- *)
(* The theta inversion at an idele.                                          *)
(* ------------------------------------------------------------------------- *)

let TATE_GLOBAL_THETA_INVERSION = prove
 (`!(k:A ring) (wb:num->A) m (psi:tgz_ad->complex) (f:tgz_ad->complex) t.
     number_field k /\
     free_basis (integer_ring,ring_of_integers k) (ring_of_int k)
       (extension_degree (subfield_generated k {},k) I) wb /\
     haar_measure (ring_additive_group(adele_ring k)) (adele_topology k) m /\
     adelic_additive_character k psi /\
     ~(!x. x IN ring_carrier(adele_ring k) ==> psi x = Cx(&1)) /\
     f IN adelic_schwartz_bruhat k /\ ring_unit (adele_ring k) t
     ==> family_summable (ring_carrier k)
           (\a. f(ring_mul (adele_ring k) (adele_map k a) t)) /\
         family_summable (ring_carrier k)
           (\a. measure_integral m
                  (\v. psi(ring_neg (adele_ring k)
                         (ring_mul (adele_ring k) v
                           (ring_mul (adele_ring k) (adele_map k a)
                             (ring_inv (adele_ring k) t)))) * f v)) /\
         family_sum (ring_carrier k)
           (\a. f(ring_mul (adele_ring k) (adele_map k a) t)) =
         inv(Cx(measure_value m (adelic_box k wb))) *
         Cx(inv(idele_norm k t)) *
         family_sum (ring_carrier k)
           (\a. measure_integral m
                  (\v. psi(ring_neg (adele_ring k)
                         (ring_mul (adele_ring k) v
                           (ring_mul (adele_ring k) (adele_map k a)
                             (ring_inv (adele_ring k) t)))) * f v))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(t:tgz_ad) IN ring_carrier(adele_ring(k:A ring))`
  ASSUME_TAC THENL [ASM_SMT_TAC[ring_unit]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < idele_norm (k:A ring) t` ASSUME_TAC THENL
   [ASM_SIMP_TAC[IDELE_NORM_POS]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `wb:num->A`; `m:(tgz_ad)measure_space`;
    `psi:tgz_ad->complex`;
    `\x:tgz_ad. (f:tgz_ad->complex)(ring_mul (adele_ring k) t x)`;
    `ring_0(adele_ring(k:A ring)):tgz_ad`]
   ADELIC_SCHWARTZ_BRUHAT_POISSON_SUMMATION_TRANSLATE) THEN
  ASM_SIMP_TAC[CBDRST_SCHWARTZ_BRUHAT_MUL_UNIT; RING_0] THEN
  (* The terms of the two families, for a in k. *)
  SUBGOAL_THEN
   `(!a. a IN ring_carrier (k:A ring)
         ==> (f:tgz_ad->complex)
               (ring_mul (adele_ring k) t
                 (ring_add (adele_ring k) (ring_0(adele_ring k))
                           (adele_map k a))) =
             f(ring_mul (adele_ring k) (adele_map k a) t)) /\
    (!a. a IN ring_carrier k
         ==> measure_integral m
               (\v. (psi:tgz_ad->complex)
                      (ring_neg (adele_ring k)
                        (ring_mul (adele_ring k) v (adele_map k a))) *
                    f(ring_mul (adele_ring k) t v)) *
             psi(ring_mul (adele_ring k) (adele_map k a)
                          (ring_0(adele_ring k))) =
             Cx(inv(idele_norm k t)) *
             measure_integral m
               (\v. psi(ring_neg (adele_ring k)
                      (ring_mul (adele_ring k) v
                        (ring_mul (adele_ring k) (adele_map k a)
                          (ring_inv (adele_ring k) t)))) * f v))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN X_GEN_TAC `a:A` THEN DISCH_TAC THEN
    (SUBGOAL_THEN `adele_map (k:A ring) a IN ring_carrier(adele_ring k)`
     ASSUME_TAC THENL [ASM_SIMP_TAC[APSB_ADELE_MAP_CARRIER]; ALL_TAC]) THENL
     [ASM_SIMP_TAC[RING_ADD_LZERO] THEN AP_TERM_TAC THEN
      ASM_SIMP_TAC[RING_MUL_SYM];
      ASM_SIMP_TAC[RING_MUL_RZERO] THEN
      FIRST_ASSUM(fun th -> REWRITE_TAC
       [CONJUNCT1(CONJUNCT2(REWRITE_RULE[adelic_additive_character] th))]) THEN
      REWRITE_TAC[COMPLEX_MUL_RID] THEN
      MP_TAC(ISPECL
       [`k:A ring`; `m:(tgz_ad)measure_space`; `psi:tgz_ad->complex`;
        `f:tgz_ad->complex`; `t:tgz_ad`; `adele_map (k:A ring) a`]
       CBDRST_FOURIER_IDELE_SCALE) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `a /\ b /\ (a /\ b ==> c) ==> a /\ b /\ c`) THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC APSB_USUMMABLE_EQ_ON THEN
    EXISTS_TAC `\a. (f:tgz_ad->complex)
                 (ring_mul (adele_ring (k:A ring)) t
                   (ring_add (adele_ring k) (ring_0(adele_ring k))
                             (adele_map k a)))` THEN
    ASM_SIMP_TAC[];
    MP_TAC(ISPECL
     [`ring_carrier(k:A ring)`;
      `\a. measure_integral m
               (\v. (psi:tgz_ad->complex)
                      (ring_neg (adele_ring (k:A ring))
                        (ring_mul (adele_ring k) v (adele_map k a))) *
                    (f:tgz_ad->complex)(ring_mul (adele_ring k) t v)) *
             psi(ring_mul (adele_ring k) (adele_map k a)
                          (ring_0(adele_ring k)))`;
      `Cx(idele_norm (k:A ring) t)`] APSB_USUMMABLE_CMUL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> MATCH_MP_TAC
     (MATCH_MP (REWRITE_RULE[IMP_CONJ] APSB_USUMMABLE_EQ_ON) th)) THEN
    X_GEN_TAC `a:A` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    REWRITE_TAC[COMPLEX_MUL_ASSOC; GSYM CX_MUL] THEN
    ASM_SIMP_TAC[REAL_MUL_RINV; REAL_LT_IMP_NZ; COMPLEX_MUL_LID];
    STRIP_TAC THEN
    MP_TAC(ISPECL
     [`ring_carrier(k:A ring)`;
      `\a. measure_integral m
               (\v. (psi:tgz_ad->complex)
                      (ring_neg (adele_ring (k:A ring))
                        (ring_mul (adele_ring k) v
                          (ring_mul (adele_ring k) (adele_map k a)
                            (ring_inv (adele_ring k) t)))) *
                    (f:tgz_ad->complex) v)`;
      `\a. measure_integral m
               (\v. (psi:tgz_ad->complex)
                      (ring_neg (adele_ring (k:A ring))
                        (ring_mul (adele_ring k) v (adele_map k a))) *
                    (f:tgz_ad->complex)(ring_mul (adele_ring k) t v)) *
             psi(ring_mul (adele_ring k) (adele_map k a)
                          (ring_0(adele_ring k)))`;
      `Cx(inv(idele_norm (k:A ring) t))`] USUM_COMPLEX_LMUL_EQ_ON) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[]; DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2)] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC APSB_USUM_EQ THEN ASM_SIMP_TAC[]]);;

let TATE_GLOBAL_THETA_BOUND = prove
 (`!(k:A ring) (f:tgz_ad->complex) (c:real) (hh:tgz_fa->real) r.
     number_field k /\
     &0 < c /\ (!y. &0 <= hh y) /\
     schwartz_bruhat (finite_adele_topology (ring_of_integers k))
                     (\y. Cx(hh y)) /\
     (!x. x IN ring_carrier(adele_ring k)
          ==> norm(f x) <=
              exp(--c * sum (complex_embeddings k)
                            (\e. norm(FST x e) pow 2)) * hh(SND x)) /\
     &1 <= r
     ==> ?b. &0 <= b /\
             !t s. ring_unit (adele_ring k) t /\ FINITE s /\
                   s SUBSET ring_carrier k DELETE ring_0 k
                   ==> sum s (\a. norm(f(ring_mul (adele_ring k)
                                         (adele_map k a) t))) <=
                       b * idele_norm k t rpow (--r)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `c:real`; `hh:tgz_fa->real`; `r:real`]
    ADELIC_GAUSSIAN_LATTICE_SUM_NONZERO_IDELE_BOUND) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `b:real`) THEN EXISTS_TAC `abs b` THEN
  REWRITE_TAC[REAL_ABS_POS] THEN
  MAP_EVERY X_GEN_TAC [`t:tgz_ad`; `s:A->bool`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`t:tgz_ad`; `s:A->bool`]) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH
   `x <= y /\ b * p <= abs b * p ==> y <= b * p ==> x <= abs b * p`) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_LE THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `a:A` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN MATCH_MP_TAC RING_MUL THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC APSB_ADELE_MAP_CARRIER THEN ASM SET_TAC[];
      ASM_SMT_TAC[ring_unit]];
    MATCH_MP_TAC REAL_LE_RMUL THEN
    SIMP_TAC[RPOW_POS_LE; IDELE_NORM_POS_LE] THEN REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Continuity: Schwartz-Bruhat functions on the adeles and on the ideles,    *)
(* complex powers of the idele norm.                                         *)
(* ------------------------------------------------------------------------- *)

let SCHWARTZ_BRUHAT_CONTINUOUS_MAP = prove
 (`!(top:X topology) (h:X->complex).
     schwartz_bruhat top h ==> continuous_map (top,euclidean) h`,
  REPEAT GEN_TAC THEN REWRITE_TAC[schwartz_bruhat] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[continuous_map; TOPSPACE_EUCLIDEAN; IN_UNIV]);;

let ADELIC_SCHWARTZ_BRUHAT_CONTINUOUS_MAP = prove
 (`!(k:A ring) (f:tgz_ad->complex).
     number_field k /\ f IN adelic_schwartz_bruhat k
     ==> continuous_map (adele_topology k,euclidean) f`,
  GEN_TAC THEN REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN DISCH_TAC THEN
  MATCH_MP_TAC ADELIC_SCHWARTZ_BRUHAT_INDUCT THEN
  SIMP_TAC[CONTINUOUS_MAP_VECTOR_ADD; CONTINUOUS_MAP_COMPLEX_LMUL] THEN
  REWRITE_TAC[CONTINUOUS_MAP_CONST; TOPSPACE_EUCLIDEAN; IN_UNIV] THEN
  X_GEN_TAC `f:tgz_ad->complex` THEN REWRITE_TAC[adelic_pure_tensor] THEN
  DISCH_THEN(X_CHOOSE_THEN
    `g:((A->real)->real)#((A->real)->complex)->complex`
    (X_CHOOSE_THEN `h:tgz_fa->complex` STRIP_ASSUME_TAC)) THEN
  MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
  EXISTS_TAC
   `\x:tgz_ad. (g:((A->real)->real)#((A->real)->complex)->complex)
                 (mixed_space_map (k:A ring) (FST x)) *
               (h:tgz_fa->complex) (SND x)` THEN
  ASM_SIMP_TAC[TOPSPACE_ADELE_TOPOLOGY] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL THEN
  REWRITE_TAC[adele_topology] THEN CONJ_TAC THENL
   [SUBGOAL_THEN
     `(\x:tgz_ad. (g:((A->real)->real)#((A->real)->complex)->complex)
                    (mixed_space_map (k:A ring) (FST x))) =
      g o mixed_space_map k o FST`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC `mixed_space_topology (k:A ring)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
      EXISTS_TAC `infinite_adele_topology (k:A ring)` THEN
      REWRITE_TAC[CONTINUOUS_MAP_FST; CONTINUOUS_MAP_MIXED_SPACE_MAP];
      MATCH_MP_TAC APSB_AP_MIXED_CONTINUOUS THEN ASM_REWRITE_TAC[]];
    SUBGOAL_THEN
     `(\x:tgz_ad. (h:tgz_fa->complex) (SND x)) = h o SND`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC `finite_adele_topology (ring_of_integers (k:A ring))` THEN
    ASM_SIMP_TAC[CONTINUOUS_MAP_SND; SCHWARTZ_BRUHAT_CONTINUOUS_MAP]]);;

let ADELIC_SCHWARTZ_BRUHAT_CONTINUOUS_MAP_IDELES = prove
 (`!(k:A ring) (f:tgz_ad->complex).
     number_field k /\ f IN adelic_schwartz_bruhat k
     ==> continuous_map (idele_topology k,euclidean) f`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(f:tgz_ad->complex) = f o (\x. x)` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
  EXISTS_TAC `adele_topology (k:A ring)` THEN
  ASM_SIMP_TAC[CONTINUOUS_MAP_IDELE_INCLUSION;
               ADELIC_SCHWARTZ_BRUHAT_CONTINUOUS_MAP]);;

let CONTINUOUS_MAP_IDELE_NORM_CPOW = prove
 (`!(k:A ring) s.
     number_field k
     ==> continuous_map (idele_topology k,euclidean)
           (\x. Cx(idele_norm k x) cpow s)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
  EXISTS_TAC `\x:tgz_ad. cexp(s * Cx(log(idele_norm (k:A ring) x)))` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[TOPSPACE_IDELE_TOPOLOGY; IN_ELIM_THM] THEN
    X_GEN_TAC `x:tgz_ad` THEN DISCH_TAC THEN
    SUBGOAL_THEN `&0 < idele_norm (k:A ring) x` ASSUME_TAC THENL
     [ASM_SIMP_TAC[IDELE_NORM_POS]; ALL_TAC] THEN
    ASM_SIMP_TAC[cpow; CX_INJ; REAL_LT_IMP_NZ; CX_LOG];
    MATCH_MP_TAC CONTINUOUS_MAP_CEXP THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_LMUL THEN
    MATCH_MP_TAC CONTINUOUS_MAP_CX_EUCLIDEANREAL THEN
    MP_TAC(ISPECL [`k:A ring`; `log`] CONTINUOUS_MAP_IDELE_NORM_COMPOSE) THEN
    ASM_REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC REAL_CONTINUOUS_ON_LOG THEN REWRITE_TAC[IN_ELIM_THM]]);;

(* ------------------------------------------------------------------------- *)
(* Unfolding over a fundamental domain of the principal ideles: the integral *)
(* of ph over the ideles is the integral over the domain of the sum of       *)
(* ph(a x) over the nonzero a of k, when the integrals over the domain of    *)
(* the finite partial sums of the norms are bounded.                         *)
(* ------------------------------------------------------------------------- *)

let IDELE_INTEGRAL_UNFOLD = prove
 (`!(k:A ring) mi dom (ph:tgz_ad->complex).
     number_field k /\
     haar_measure (unit_group(adele_ring k)) (idele_topology k) mi /\
     fundamental_domain (principal_ideles k) (ring_mul (adele_ring k))
                        mi dom /\
     measure_measurable mi ph /\
     (?b. !t. FINITE t /\ t SUBSET ring_carrier k DELETE ring_0 k
              ==> measure_real_integrable (restrict_measure mi dom)
                    (\x. sum t (\a. norm(ph(ring_mul (adele_ring k)
                                              (adele_map k a) x)))) /\
                  measure_real_integral (restrict_measure mi dom)
                    (\x. sum t (\a. norm(ph(ring_mul (adele_ring k)
                                              (adele_map k a) x)))) <= b)
     ==> measure_integrable mi ph /\
         measure_integrable (restrict_measure mi dom)
           (\x. family_sum (ring_carrier k DELETE ring_0 k)
                  (\a. ph(ring_mul (adele_ring k) (adele_map k a) x))) /\
         measure_integral (restrict_measure mi dom)
           (\x. family_sum (ring_carrier k DELETE ring_0 k)
                  (\a. ph(ring_mul (adele_ring k) (adele_map k a) x))) =
         measure_integral mi ph`,
  let lemma = prove
   (`!r (c:X) z x.
        ring_unit r z /\ c IN ring_carrier r /\ x IN ring_carrier r
        ==> ring_mul r (ring_mul r c (ring_inv r z)) (ring_mul r z x) =
            ring_mul r c x`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:X ring`; `z:X`] RING_MUL_RINV) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(RING_RULE
     `ring_mul r (z:X) z' = ring_1 r
      ==> ring_mul r (ring_mul r c z') (ring_mul r z x) = ring_mul r c x`) THEN
    ASM_MESON_TAC[ring_unit; RING_INV])
  and lemma2 = prove
   (`!r (x:X) g h.
        x IN ring_carrier r /\ g IN ring_carrier r /\ h IN ring_carrier r
        ==> ring_mul r x (ring_inv r (ring_mul r g h)) =
            ring_mul r (ring_mul r x (ring_inv r h)) (ring_inv r g)`,
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_INV_MUL] THEN
    MATCH_MP_TAC(RING_RULE
     `ring_mul r (x:X) (ring_mul r g' h') =
      ring_mul r (ring_mul r x h') g'`) THEN
    ASM_SIMP_TAC[RING_INV]) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `b:real` (LABEL_TAC "bd")))))) THEN
  SUBGOAL_THEN
   `principal_ideles (k:A ring) subgroup_of unit_group (adele_ring k) /\
    COUNTABLE(principal_ideles k) /\
    IMAGE (adele_map (k:A ring)) (ring_carrier k DELETE ring_0 k) =
    principal_ideles k /\
    (!x y. x IN ring_carrier k /\ y IN ring_carrier k /\
           adele_map k x = adele_map k y ==> x = y)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[PRINCIPAL_IDELES_SUBGROUP; COUNTABLE_PRINCIPAL_IDELES] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[principal_ideles] THEN AP_TERM_TAC THEN
      ASM_SIMP_TAC[EXTENSION; IN_ELIM_THM; IN_DELETE; FIELD_UNIT;
                   NUMBER_FIELD_IMP_FIELD];
      FIRST_ASSUM(MP_TAC o MATCH_MP RING_MONOMORPHISM_ADELE_MAP) THEN
      REWRITE_TAC[ring_monomorphism] THEN
      DISCH_THEN(ACCEPT_TAC o CONJUNCT2)];
    ALL_TAC] THEN
  ABBREV_TAC `ar = adele_ring (k:A ring)` THEN
  ABBREV_TAC `gam = principal_ideles (k:A ring)` THEN
  SUBGOAL_THEN
   `measure_carrier (mi:(tgz_ad)measure_space) = {x | ring_unit ar x} /\
    (!z. ring_unit ar z
         ==> pushforward_measure (ring_mul ar z) {x | ring_unit ar x} mi =
             mi)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `haar_measure (unit_group ar) (idele_topology (k:A ring))
                   (mi:(tgz_ad)measure_space)` THEN
    REWRITE_TAC[haar_measure; left_invariant_measure; UNIT_GROUP;
                IN_ELIM_THM] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{x:tgz_ad | ring_unit ar x} IN measure_sets mi`
  ASSUME_TAC THENL
   [MP_TAC(ISPEC `mi:(tgz_ad)measure_space` MEASURE_SETS_CARRIER) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_unit ar (ring_1 ar:tgz_ad) /\ (ring_1 ar:tgz_ad) IN gam /\
    (!z:tgz_ad. z IN gam ==> ring_unit ar z) /\
    (!z:tgz_ad. z IN gam ==> ring_inv ar z IN gam) /\
    (!z w:tgz_ad. z IN gam /\ w IN gam ==> ring_mul ar z w IN gam) /\
    (!z:tgz_ad. ring_unit ar z ==> z IN ring_carrier ar)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[RING_UNIT_1] THEN
    UNDISCH_TAC `(gam:tgz_ad->bool) subgroup_of unit_group ar` THEN
    REWRITE_TAC[subgroup_of; UNIT_GROUP; SUBSET; IN_ELIM_THM] THEN
    SIMP_TAC[] THEN MESON_TAC[ring_unit];
    ALL_TAC] THEN
  (* The translates of ph and the reindexing of the sum. *)
  SUBGOAL_THEN
   `(!x. x IN measure_carrier mi
         ==> (ph:tgz_ad->complex)(ring_mul ar (ring_1 ar) x) = ph x) /\
    (!c. c IN gam ==> measure_measurable mi (\x. ph(ring_mul ar c x))) /\
    (!x. family_sum gam (\c. ph(ring_mul ar c x)) =
         family_sum (ring_carrier (k:A ring) DELETE ring_0 k)
              (\a. ph(ring_mul ar (adele_map k a) x)))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[IN_ELIM_THM; RING_MUL_LID];
      X_GEN_TAC `c:tgz_ad` THEN DISCH_TAC THEN
      MP_TAC(ISPECL
       [`ring_mul ar (c:tgz_ad)`; `{x:tgz_ad | ring_unit ar x}`;
        `mi:(tgz_ad)measure_space`; `ph:tgz_ad->complex`]
       MEASURE_MEASURABLE_PUSHFORWARD) THEN
      ASM_SIMP_TAC[IN_ELIM_THM; RING_UNIT_MUL; o_DEF];
      X_GEN_TAC `x:tgz_ad` THEN
      UNDISCH_THEN
       `IMAGE (adele_map (k:A ring)) (ring_carrier k DELETE ring_0 k) = gam`
       (SUBST1_TAC o SYM) THEN
      MP_TAC(ISPECL
       [`adele_map (k:A ring)`; `ring_carrier (k:A ring) DELETE ring_0 k`;
        `\c. (ph:tgz_ad->complex)(ring_mul ar c x)`] FAMILY_SUM_REINDEX) THEN
      REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_SMT_TAC[IN_DELETE]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`unit_group (ar:(tgz_ad)ring)`; `ring_mul (ar:(tgz_ad)ring)`;
    `mi:(tgz_ad)measure_space`; `gam:tgz_ad->bool`;
    `dom:tgz_ad->bool`; `gam:tgz_ad->bool`;
    `\(z:tgz_ad) (c:tgz_ad). ring_mul ar c (ring_inv ar z)`;
    `{ring_1 ar:tgz_ad}`;
    `\r:tgz_ad. {x:tgz_ad | ring_unit ar x}`;
    `\(c:tgz_ad) (x:tgz_ad). (ph:tgz_ad->complex)(ring_mul ar c x)`]
   FUNDAMENTAL_DOMAIN_UNFOLD) THEN
  ASM_REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM; FORALL_IN_INSERT; NOT_IN_EMPTY;
                  SING_SUBSET] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REWRITE_TAC[group_action; UNIT_GROUP; IN_ELIM_THM] THEN
      ASM_SIMP_TAC[RING_UNIT_MUL; RING_MUL_LID; RING_MUL_ASSOC];
      ASM_SIMP_TAC[group_action; CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                   CONJUNCT2 SUBGROUP_GENERATED; UNIT_GROUP; RING_INV_1;
                   RING_MUL_RID] THEN
      REPEAT STRIP_TAC THEN MATCH_MP_TAC lemma2 THEN ASM_SIMP_TAC[];
      REPEAT STRIP_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC lemma THEN
      ASM_SIMP_TAC[];
      UNDISCH_THEN
       `IMAGE (adele_map (k:A ring)) (ring_carrier k DELETE ring_0 k) = gam`
       (SUBST1_TAC o SYM) THEN
      EXISTS_TAC `b:real` THEN REWRITE_TAC[FINITE_SUBSET_IMAGE] THEN
      X_GEN_TAC `t:tgz_ad->bool` THEN
      DISCH_THEN(X_CHOOSE_THEN `u:A->bool` STRIP_ASSUME_TAC) THEN
      FIRST_X_ASSUM SUBST1_TAC THEN
      SUBGOAL_THEN
       `!g. sum (IMAGE (adele_map (k:A ring)) u) g =
            sum u (g o adele_map k)`
      (fun th -> REWRITE_TAC[th]) THENL
       [GEN_TAC THEN MATCH_MP_TAC SUM_IMAGE THEN
        REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
        ASM SET_TAC[];
        ALL_TAC] THEN
      REWRITE_TAC[o_DEF] THEN USE_THEN "bd" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      X_GEN_TAC `c:tgz_ad` THEN DISCH_TAC THEN
      REWRITE_TAC[EXISTS_UNIQUE_THM; IN_SING] THEN CONJ_TAC THENL
       [EXISTS_TAC `ring_1 ar:tgz_ad` THEN REWRITE_TAC[] THEN
        EXISTS_TAC `ring_inv ar (c:tgz_ad)` THEN
        ASM_SIMP_TAC[RING_INV_INV; RING_MUL_LID];
        MESON_TAC[]];
      ASM_REWRITE_TAC[fundamental_domain] THEN CONJ_TAC THENL
       [MATCH_MP_TAC MEASURE_AE_TRIVIAL THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
        X_GEN_TAC `x:tgz_ad` THEN DISCH_TAC THEN
        EXISTS_TAC `ring_1 ar:tgz_ad` THEN
        ASM_SIMP_TAC[RING_INV_1; RING_MUL_LID; RING_1];
        REWRITE_TAC[IN_ELIM_THM] THEN
        SUBGOAL_THEN
         `!z:tgz_ad. z IN gam /\
                     ring_mul ar (ring_1 ar) (ring_inv ar z) = ring_1 ar
                     ==> z = ring_1 ar`
         (fun th -> MESON_TAC[th]) THEN
        X_GEN_TAC `z:tgz_ad` THEN STRIP_TAC THEN
        SUBGOAL_THEN `ring_inv ar (z:tgz_ad) = ring_1 ar` MP_TAC THENL
         [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN CONV_TAC SYM_CONV THEN
          MATCH_MP_TAC RING_MUL_LID THEN ASM_SIMP_TAC[RING_INV];
          DISCH_THEN(MP_TAC o AP_TERM `ring_inv (ar:(tgz_ad)ring)`) THEN
          ASM_SIMP_TAC[RING_INV_INV; RING_INV_1]]]];
    ALL_TAC] THEN
  SIMP_TAC[FAMILY_SUM_FINITE; FINITE_SING; VSUM_SING] THEN
  MP_TAC(ISPECL
   [`mi:(tgz_ad)measure_space`; `{x:tgz_ad | ring_unit ar x}`;
    `\x. (ph:tgz_ad->complex)(ring_mul ar (ring_1 ar) x)`]
   MEASURE_INTEGRAL_RESTRICT) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`mi:(tgz_ad)measure_space`;
    `\x. if x IN {x:tgz_ad | ring_unit ar x}
         then (ph:tgz_ad->complex)(ring_mul ar (ring_1 ar) x) else vec 0`;
    `ph:tgz_ad->complex`] MEASURE_INTEGRAL_EQ_ON) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[IN_ELIM_THM] THEN ASM_SIMP_TAC[RING_MUL_LID]; ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN SIMP_TAC[]);;


(* ------------------------------------------------------------------------- *)
(* The translate of a measurable function by an idele, and the unfolding     *)
(* with a majorant of the partial sums on the domain.                        *)
(* ------------------------------------------------------------------------- *)

let IDELE_TRANSLATE_MEASURABLE = prove
 (`!(k:A ring) mi (ph:tgz_ad->real^N) c.
     haar_measure (unit_group(adele_ring k)) (idele_topology k) mi /\
     ring_unit (adele_ring k) c /\ measure_measurable mi ph
     ==> measure_measurable mi (\x. ph(ring_mul (adele_ring k) c x))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[haar_measure; left_invariant_measure; UNIT_GROUP;
              IN_ELIM_THM] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`ring_mul (adele_ring (k:A ring)) c`;
    `{x:tgz_ad | ring_unit (adele_ring (k:A ring)) x}`;
    `mi:(tgz_ad)measure_space`; `ph:tgz_ad->real^N`]
   MEASURE_MEASURABLE_PUSHFORWARD) THEN
  ASM_SIMP_TAC[IN_ELIM_THM; RING_UNIT_MUL; o_DEF]);;

let IDELE_INTEGRAL_UNFOLD_DOMINATED = prove
 (`!(k:A ring) mi dom (ph:tgz_ad->complex) (mj:tgz_ad->real).
     number_field k /\
     haar_measure (unit_group(adele_ring k)) (idele_topology k) mi /\
     fundamental_domain (principal_ideles k) (ring_mul (adele_ring k))
                        mi dom /\
     measure_measurable mi ph /\
     measure_real_integrable (restrict_measure mi dom) mj /\
     (!x t. x IN dom /\ FINITE t /\
            t SUBSET ring_carrier k DELETE ring_0 k
            ==> sum t (\a. norm(ph(ring_mul (adele_ring k)
                                     (adele_map k a) x))) <= mj x)
     ==> measure_integrable mi ph /\
         measure_integrable (restrict_measure mi dom)
           (\x. family_sum (ring_carrier k DELETE ring_0 k)
                  (\a. ph(ring_mul (adele_ring k) (adele_map k a) x))) /\
         measure_integral (restrict_measure mi dom)
           (\x. family_sum (ring_carrier k DELETE ring_0 k)
                  (\a. ph(ring_mul (adele_ring k) (adele_map k a) x))) =
         measure_integral mi ph`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC IDELE_INTEGRAL_UNFOLD THEN ASM_REWRITE_TAC[] THEN
  EXISTS_TAC `measure_real_integral (restrict_measure mi dom)
                (mj:tgz_ad->real)` THEN
  X_GEN_TAC `t:A->bool` THEN STRIP_TAC THEN
  SUBGOAL_THEN `(dom:tgz_ad->bool) IN measure_sets mi` ASSUME_TAC THENL
   [ASM_SMT_TAC[fundamental_domain]; ALL_TAC] THEN
  MATCH_MP_TAC MEASURE_REAL_INTEGRABLE_POS_MONO THEN
  ASM_SIMP_TAC[RESTRICT_MEASURE; SUM_POS_LE; NORM_POS_LE] THEN
  MATCH_MP_TAC MEASURE_MEASURABLE_RESTRICT_IMP THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[o_DEF; LIFT_SUM] THEN
  MATCH_MP_TAC MEASURE_MEASURABLE_VSUM THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `a:A` THEN DISCH_TAC THEN REWRITE_TAC[o_DEF] THEN
  MP_TAC(ISPECL
   [`mi:(tgz_ad)measure_space`;
    `\x. (ph:tgz_ad->complex)
           (ring_mul (adele_ring (k:A ring)) (adele_map k a) x)`;
    `lift o (norm:complex->real)`] MEASURE_MEASURABLE_COMPOSE_CONTINUOUS) THEN
  REWRITE_TAC[o_DEF; CONTINUOUS_AT_LIFT_NORM] THEN
  DISCH_THEN MATCH_MP_TAC THEN MATCH_MP_TAC IDELE_TRANSLATE_MEASURABLE THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_UNIT_ADELE_MAP THEN
  ASM_SIMP_TAC[FIELD_UNIT; NUMBER_FIELD_IMP_FIELD] THEN ASM SET_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The zeta integrand f x * om x * |x|^s on the ideles with norm in a set u: *)
(* measurable; its translates by the principal ideles; integrable for every  *)
(* s when u lies above 1 (the upper part).                                   *)
(* ------------------------------------------------------------------------- *)

let IDELE_HAAR_MEASURE_CARRIER = prove
 (`!(k:A ring) mi.
     haar_measure (unit_group(adele_ring k)) (idele_topology k) mi
     ==> measure_carrier mi = {x | ring_unit (adele_ring k) x}`,
  SIMP_TAC[haar_measure; left_invariant_measure; UNIT_GROUP]);;

let TATE_ZETA_INTEGRAND_MEASURABLE = prove
 (`!(k:A ring) mi (om:tgz_ad->complex) (f:tgz_ad->complex) u s.
     number_field k /\
     haar_measure (unit_group(adele_ring k)) (idele_topology k) mi /\
     hecke_character k om /\ f IN adelic_schwartz_bruhat k /\
     {x | ring_unit (adele_ring k) x /\ idele_norm k x IN u}
     IN measure_sets mi
     ==> measure_measurable mi
          (\x. if idele_norm k x IN u
               then f x * om x * Cx(idele_norm k x) cpow s else Cx(&0))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC MEASURE_MEASURABLE_EQ_ON THEN
  EXISTS_TAC
   `\x:tgz_ad.
       if x IN {x | ring_unit (adele_ring (k:A ring)) x /\
                    idele_norm k x IN u}
       then (f:tgz_ad->complex) x * om x * Cx(idele_norm k x) cpow s
       else vec 0` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC MEASURE_MEASURABLE_CASES_ZERO THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MEASURE_MEASURABLE_RADON_CONTINUOUS_MAP THEN
    EXISTS_TAC `idele_topology (k:A ring)` THEN
    CONJ_TAC THENL [ASM_MESON_TAC[haar_measure]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL THEN
    ASM_SIMP_TAC[ADELIC_SCHWARTZ_BRUHAT_CONTINUOUS_MAP_IDELES] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL THEN
    ASM_SIMP_TAC[CONTINUOUS_MAP_IDELE_NORM_CPOW] THEN
    ASM_SMT_TAC[hecke_character];
    FIRST_ASSUM(SUBST1_TAC o MATCH_MP IDELE_HAAR_MEASURE_CARRIER) THEN
    SIMP_TAC[IN_ELIM_THM; COMPLEX_VEC_0]]);;

let TATE_ZETA_INTEGRAND_TRANSLATE = prove
 (`!(k:A ring) (om:tgz_ad->complex) (f:tgz_ad->complex) u s a x.
     number_field k /\ unitary_hecke_character k om /\
     a IN ring_carrier k /\ ~(a = ring_0 k) /\ ring_unit (adele_ring k) x
     ==> (if idele_norm k (ring_mul (adele_ring k) (adele_map k a) x) IN u
          then f(ring_mul (adele_ring k) (adele_map k a) x) *
               om(ring_mul (adele_ring k) (adele_map k a) x) *
               Cx(idele_norm k (ring_mul (adele_ring k) (adele_map k a) x))
               cpow s
          else Cx(&0)) =
         (if idele_norm k x IN u
          then om x * Cx(idele_norm k x) cpow s else Cx(&0)) *
         f(ring_mul (adele_ring k) (adele_map k a) x) /\
         norm(if idele_norm k (ring_mul (adele_ring k) (adele_map k a) x) IN u
              then f(ring_mul (adele_ring k) (adele_map k a) x) *
                   om(ring_mul (adele_ring k) (adele_map k a) x) *
                   Cx(idele_norm k
                       (ring_mul (adele_ring k) (adele_map k a) x)) cpow s
              else Cx(&0)) =
         (if idele_norm k x IN u then idele_norm k x rpow (Re s) else &0) *
         norm(f(ring_mul (adele_ring k) (adele_map k a) x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_unit (adele_ring k) (adele_map (k:A ring) a) /\
    idele_norm k (adele_map k a) = &1 /\
    adele_map k a IN principal_ideles k`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[IDELE_NORM_ADELE_MAP; RING_UNIT_ADELE_MAP; FIELD_UNIT;
                 NUMBER_FIELD_IMP_FIELD] THEN
    REWRITE_TAC[principal_ideles] THEN MATCH_MP_TAC FUN_IN_IMAGE THEN
    ASM_SIMP_TAC[IN_ELIM_THM; FIELD_UNIT; NUMBER_FIELD_IMP_FIELD];
    ALL_TAC] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
   [unitary_hecke_character]) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [HECKE_CHARACTER]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[UNIT_GROUP; IN_ELIM_THM]) THEN
  SUBGOAL_THEN `&0 < idele_norm (k:A ring) x` ASSUME_TAC THENL
   [ASM_SIMP_TAC[IDELE_NORM_POS]; ALL_TAC] THEN
  ASM_SIMP_TAC[IDELE_NORM_MUL; REAL_MUL_LID; COMPLEX_MUL_LID] THEN
  COND_CASES_TAC THEN
  ASM_REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_NORM_0; REAL_MUL_LZERO] THEN
  CONJ_TAC THENL [CONV_TAC COMPLEX_RING; ALL_TAC] THEN
  ASM_SIMP_TAC[COMPLEX_NORM_MUL; NORM_CPOW; REAL_CX; RE_CX;
               COMPLEX_NORM_CX; REAL_MUL_LID] THEN
  ASM_SIMP_TAC[REAL_ARITH `&0 < x ==> abs x = x`] THEN REAL_ARITH_TAC);;

let TATE_ZETA_UPPER_ARITH = prove
 (`!sg r y n b.
     &1 <= y /\ sg + &1 <= r /\ &0 <= b /\ n <= b * y rpow (--r)
     ==> y rpow sg * n <= (&2 * b) * y * inv(&1 + y pow 2)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < y` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `y rpow sg * b * y rpow (--r)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_SIMP_TAC[RPOW_POS_LE; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `y rpow sg * y rpow (--r) <= &2 * y * inv(&1 + y pow 2)`
  MP_TAC THENL
   [ALL_TAC;
    DISCH_THEN(MP_TAC o SPEC `b:real` o MATCH_MP
     (ONCE_REWRITE_RULE[IMP_CONJ_ALT] REAL_LE_LMUL)) THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC] THEN
  ASM_SIMP_TAC[GSYM RPOW_ADD] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `y rpow (-- &1)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RPOW_MONO_LE THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[RPOW_NEG; RPOW_POW; REAL_POW_1] THEN
  SUBGOAL_THEN `&0 < &1 + y pow 2 /\ &1 <= y pow 2` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH `&1 <= x ==> &0 < &1 + x /\ &1 <= x`) THEN
    MATCH_MP_TAC REAL_POW_LE_1 THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_ARITH `&2 * y * inv z = (&2 * y) / z`] THEN
  ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN
  REWRITE_TAC[REAL_ARITH `inv y * z = z / y`] THEN
  ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN ASM_REAL_ARITH_TAC);;

let TATE_ZETA_UPPER_INTEGRABLE = prove
 (`!(k:A ring) mi (om:tgz_ad->complex) (f:tgz_ad->complex) c hh u s.
     number_field k /\
     haar_measure (unit_group(adele_ring k)) (idele_topology k) mi /\
     unitary_hecke_character k om /\ f IN adelic_schwartz_bruhat k /\
     &0 < c /\ (!y. &0 <= hh y) /\
     schwartz_bruhat (finite_adele_topology (ring_of_integers k))
                     (\y. Cx(hh y)) /\
     (!x. x IN ring_carrier(adele_ring k)
          ==> norm(f x) <=
              exp(--c * sum (complex_embeddings k)
                            (\e. norm(FST x e) pow 2)) * hh(SND x)) /\
     {x | ring_unit (adele_ring k) x /\ idele_norm k x IN u}
     IN measure_sets mi /\
     (!r. &0 < r /\ r IN u ==> &1 <= r)
     ==> measure_integrable mi
          (\x. if idele_norm k x IN u
               then f x * om x * Cx(idele_norm k x) cpow s else Cx(&0))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `mi:(tgz_ad)measure_space`]
    EXISTS_FUNDAMENTAL_DOMAIN_PRINCIPAL_IDELES_INTEGRABLE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `dom:tgz_ad->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `mi:(tgz_ad)measure_space`; `dom:tgz_ad->bool`]
    RSEB_NORM_INTEGRALS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `vo:real` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `f:tgz_ad->complex`; `c:real`; `hh:tgz_fa->real`;
    `abs(Re s) + &1`] TATE_GLOBAL_THETA_BOUND) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:real` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `mi:(tgz_ad)measure_space`; `dom:tgz_ad->bool`;
    `\x:tgz_ad. if idele_norm (k:A ring) x IN u
                then (f:tgz_ad->complex) x * om x *
                     Cx(idele_norm k x) cpow s
                else Cx(&0)`;
    `\x:tgz_ad. (&2 * b) * idele_norm (k:A ring) x *
                inv(&1 + idele_norm k x pow 2)`]
   IDELE_INTEGRAL_UNFOLD_DOMINATED) THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_LMUL] THEN CONJ_TAC THENL
   [MATCH_MP_TAC TATE_ZETA_INTEGRAND_MEASURABLE THEN
    ASM_SMT_TAC[unitary_hecke_character];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:tgz_ad`; `t:A->bool`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_unit (adele_ring (k:A ring)) x` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP IDELE_HAAR_MEASURE_CARRIER) THEN
    UNDISCH_TAC `(dom:tgz_ad->bool) IN measure_sets mi` THEN
    UNDISCH_TAC `(x:tgz_ad) IN dom` THEN
    REWRITE_TAC[measure_carrier] THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < idele_norm (k:A ring) x` ASSUME_TAC THENL
   [ASM_SIMP_TAC[IDELE_NORM_POS]; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC
   `sum t (\a. (if idele_norm (k:A ring) x IN u
                then idele_norm k x rpow (Re s) else &0) *
               norm((f:tgz_ad->complex)
                     (ring_mul (adele_ring k) (adele_map k a) x)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_EQ_IMP_LE THEN MATCH_MP_TAC SUM_EQ THEN
    X_GEN_TAC `a:A` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `om:tgz_ad->complex`; `f:tgz_ad->complex`; `u:real->bool`;
      `s:complex`; `a:A`; `x:tgz_ad`] TATE_ZETA_INTEGRAND_TRANSLATE) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM SET_TAC[]; SIMP_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[SUM_LMUL] THEN COND_CASES_TAC THENL
   [MATCH_MP_TAC TATE_ZETA_UPPER_ARITH THEN
    EXISTS_TAC `abs(Re s) + &1` THEN ASM_SIMP_TAC[] THEN REAL_ARITH_TAC;
    REWRITE_TAC[REAL_MUL_LZERO] THEN
    REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_LE_INV_EQ] THEN
    TRY REAL_ARITH_TAC THEN
    MATCH_MP_TAC(REAL_ARITH `&0 <= x ==> &0 <= &1 + x`) THEN
    REWRITE_TAC[REAL_LE_POW_2]]);;

let TATE_ZETA_UPPER_HOLOMORPHIC = prove
 (`!(k:A ring) mi (om:tgz_ad->complex) (f:tgz_ad->complex) c hh u.
     number_field k /\
     haar_measure (unit_group(adele_ring k)) (idele_topology k) mi /\
     unitary_hecke_character k om /\ f IN adelic_schwartz_bruhat k /\
     &0 < c /\ (!y. &0 <= hh y) /\
     schwartz_bruhat (finite_adele_topology (ring_of_integers k))
                     (\y. Cx(hh y)) /\
     (!x. x IN ring_carrier(adele_ring k)
          ==> norm(f x) <=
              exp(--c * sum (complex_embeddings k)
                            (\e. norm(FST x e) pow 2)) * hh(SND x)) /\
     {x | ring_unit (adele_ring k) x /\ idele_norm k x IN u}
     IN measure_sets mi /\
     (!r. &0 < r /\ r IN u ==> &1 <= r)
     ==> (\s. measure_integral mi
               (\x. if idele_norm k x IN u
                    then f x * om x * Cx(idele_norm k x) cpow s
                    else Cx(&0)))
         holomorphic_on (:complex)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`mi:(tgz_ad)measure_space`;
    `\(s:complex) (x:tgz_ad).
        if idele_norm (k:A ring) x IN u
        then (f:tgz_ad->complex) x * om x * Cx(idele_norm k x) cpow s
        else Cx(&0)`;
    `(:complex)`] HOLOMORPHIC_ON_MEASURE_INTEGRAL_OF_LOCALLY_DOMINATED) THEN
  REWRITE_TAC[OPEN_UNIV; IN_UNIV] THEN DISCH_THEN MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC TATE_ZETA_INTEGRAND_MEASURABLE THEN
    ASM_SMT_TAC[unitary_hecke_character];
    X_GEN_TAC `a:tgz_ad` THEN DISCH_TAC THEN
    ASM_CASES_TAC `idele_norm (k:A ring) a IN u` THEN
    ASM_REWRITE_TAC[HOLOMORPHIC_ON_CONST] THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN REWRITE_TAC[HOLOMORPHIC_ON_CONST] THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN REWRITE_TAC[HOLOMORPHIC_ON_CONST] THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_CPOW_RIGHT THEN
    REWRITE_TAC[HOLOMORPHIC_ON_ID];
    X_GEN_TAC `z0:complex` THEN EXISTS_TAC `&1` THEN
    EXISTS_TAC
     `\x:tgz_ad.
        norm(if idele_norm (k:A ring) x IN u
             then (f:tgz_ad->complex) x * om x *
                  Cx(idele_norm k x) cpow Cx(Re z0 + &1)
             else Cx(&0))` THEN
    REWRITE_TAC[REAL_LT_01] THEN CONJ_TAC THENL
     [MATCH_MP_TAC MEASURE_REAL_INTEGRABLE_NORM_OF_INTEGRABLE THEN
      MATCH_MP_TAC TATE_ZETA_UPPER_INTEGRABLE THEN
      MAP_EVERY EXISTS_TAC [`c:real`; `hh:tgz_fa->real`] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`z:complex`; `a:tgz_ad`] THEN
    REWRITE_TAC[IN_BALL] THEN STRIP_TAC THEN
    ASM_CASES_TAC `idele_norm (k:A ring) a IN u` THEN
    ASM_REWRITE_TAC[REAL_LE_REFL] THEN
    SUBGOAL_THEN `&0 < idele_norm (k:A ring) a /\ &1 <= idele_norm k a`
    STRIP_ASSUME_TAC THENL
     [MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
       [MATCH_MP_TAC IDELE_NORM_POS THEN ASM_REWRITE_TAC[] THEN
        FIRST_ASSUM(MP_TAC o MATCH_MP IDELE_HAAR_MEASURE_CARRIER) THEN
        UNDISCH_TAC `(a:tgz_ad) IN measure_carrier mi` THEN SET_TAC[];
        ASM_SMT_TAC[]];
      ALL_TAC] THEN
    REWRITE_TAC[COMPLEX_NORM_MUL] THEN
    REPEAT(MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[NORM_POS_LE]) THEN
    ASM_SIMP_TAC[NORM_CPOW; REAL_CX; RE_CX; COMPLEX_NORM_CX;
                 REAL_ARITH `&0 < x ==> abs x = x`] THEN
    MATCH_MP_TAC RPOW_MONO_LE THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPEC `z0 - z:complex` COMPLEX_NORM_GE_RE_IM) THEN
    UNDISCH_TAC `dist(z0:complex,z) < &1` THEN
    REWRITE_TAC[dist; RE_SUB] THEN REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The theta inversion for a pair: f^ w = cf * g(e w) with e a nonzero       *)
(* element of k (e = 1, and e = -1 for the transform of the transform).      *)
(* ------------------------------------------------------------------------- *)

let TATE_GLOBAL_THETA_PAIR = prove
 (`!(k:A ring) (wb:num->A) m (psi:tgz_ad->complex) (f:tgz_ad->complex)
    (g:tgz_ad->complex) cf e t.
     number_field k /\
     free_basis (integer_ring,ring_of_integers k) (ring_of_int k)
       (extension_degree (subfield_generated k {},k) I) wb /\
     haar_measure (ring_additive_group(adele_ring k)) (adele_topology k) m /\
     adelic_additive_character k psi /\
     ~(!x. x IN ring_carrier(adele_ring k) ==> psi x = Cx(&1)) /\
     f IN adelic_schwartz_bruhat k /\ g IN adelic_schwartz_bruhat k /\
     e IN ring_carrier k /\ ~(e = ring_0 k) /\
     (!w. w IN ring_carrier(adele_ring k)
          ==> measure_integral m
                (\v. psi(ring_neg (adele_ring k)
                           (ring_mul (adele_ring k) v w)) * f v) =
              cf * g(ring_mul (adele_ring k) (adele_map k e) w)) /\
     ring_unit (adele_ring k) t
     ==> family_summable (ring_carrier k DELETE ring_0 k)
           (\a. f(ring_mul (adele_ring k) (adele_map k a) t)) /\
         family_summable (ring_carrier k DELETE ring_0 k)
           (\a. g(ring_mul (adele_ring k) (adele_map k a)
                           (ring_inv (adele_ring k) t))) /\
         family_sum (ring_carrier k DELETE ring_0 k)
           (\a. f(ring_mul (adele_ring k) (adele_map k a) t)) +
         f(ring_0(adele_ring k)) =
         cf * inv(Cx(measure_value m (adelic_box k wb))) *
         Cx(inv(idele_norm k t)) *
         (family_sum (ring_carrier k DELETE ring_0 k)
            (\a. g(ring_mul (adele_ring k) (adele_map k a)
                            (ring_inv (adele_ring k) t))) +
          g(ring_0(adele_ring k)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(t:tgz_ad) IN ring_carrier(adele_ring(k:A ring)) /\
    ring_unit (adele_ring k) (ring_inv (adele_ring k) t) /\
    ring_inv (adele_ring k) t IN ring_carrier(adele_ring k) /\
    ring_0 k IN ring_carrier (k:A ring) /\ field k /\
    ring_homomorphism (k,adele_ring k) (adele_map k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_0; NUMBER_FIELD_IMP_FIELD; RING_UNIT_INV] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP RING_MONOMORPHISM_ADELE_MAP) THEN
    SIMP_TAC[ring_monomorphism] THEN ASM_SMT_TAC[ring_unit; RING_INV];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `wb:num->A`; `m:(tgz_ad)measure_space`;
    `psi:tgz_ad->complex`; `f:tgz_ad->complex`; `t:tgz_ad`]
   TATE_GLOBAL_THETA_INVERSION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `wb:num->A`; `m:(tgz_ad)measure_space`;
    `psi:tgz_ad->complex`; `g:tgz_ad->complex`;
    `ring_inv (adele_ring (k:A ring)) t`]
   TATE_GLOBAL_THETA_INVERSION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  (* The sum of the transforms is cf times the sum of g. *)
  SUBGOAL_THEN
   `family_sum (ring_carrier (k:A ring))
      (\a. measure_integral m
             (\v. (psi:tgz_ad->complex)
                    (ring_neg (adele_ring k)
                      (ring_mul (adele_ring k) v
                        (ring_mul (adele_ring k) (adele_map k a)
                          (ring_inv (adele_ring k) t)))) *
                  (f:tgz_ad->complex) v)) =
    cf * family_sum (ring_carrier k)
           (\a. (g:tgz_ad->complex)
                  (ring_mul (adele_ring k) (adele_map k a)
                            (ring_inv (adele_ring k) t)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `e:A`;
      `\a. (g:tgz_ad->complex)
             (ring_mul (adele_ring (k:A ring)) (adele_map k a)
                       (ring_inv (adele_ring k) t))`]
     USUM_FIELD_MUL_REINDEX) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC(TAUT `!a. a /\ b ==> b`) THEN
    EXISTS_TAC
     `family_summable (ring_carrier (k:A ring))
        (\a. measure_integral m
               (\v. (psi:tgz_ad->complex)
                      (ring_neg (adele_ring k)
                        (ring_mul (adele_ring k) v
                          (ring_mul (adele_ring k) (adele_map k a)
                            (ring_inv (adele_ring k) t)))) *
                    (f:tgz_ad->complex) v))` THEN
    MATCH_MP_TAC USUM_COMPLEX_LMUL_EQ_ON THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `a:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `adele_map (k:A ring) a IN ring_carrier(adele_ring k) /\
      adele_map k e IN ring_carrier(adele_ring k)`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[APSB_ADELE_MAP_CARRIER]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MUL] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th]) THEN
    ASM_SIMP_TAC[RING_MUL_ASSOC];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`ring_carrier(k:A ring)`;
    `\a. (f:tgz_ad->complex)
           (ring_mul (adele_ring (k:A ring)) (adele_map k a) t)`;
    `ring_0(k:A ring)`] APSB_USUM_DELETE_POINT) THEN
  MP_TAC(ISPECL
   [`ring_carrier(k:A ring)`;
    `\a. (g:tgz_ad->complex)
           (ring_mul (adele_ring (k:A ring)) (adele_map k a)
                     (ring_inv (adele_ring k) t))`;
    `ring_0(k:A ring)`] APSB_USUM_DELETE_POINT) THEN
  ASM_SIMP_TAC[RSEB_ADELE_MAP_0; RING_MUL_LZERO] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* Auxiliary facts for the lower part: a continuous function cut by a set of *)
(* norms is measurable, the inversion x |-> 1 / x preserves the Haar measure *)
(* of the ideles, complex powers of inverse norms, the inverse character.    *)
(* ------------------------------------------------------------------------- *)

let IDELE_NORM_CASES_MEASURABLE = prove
 (`!(k:A ring) mi (ff:tgz_ad->complex) u.
     haar_measure (unit_group(adele_ring k)) (idele_topology k) mi /\
     continuous_map (idele_topology k,euclidean) ff /\
     {x | ring_unit (adele_ring k) x /\ idele_norm k x IN u}
     IN measure_sets mi
     ==> measure_measurable mi
          (\x. if idele_norm k x IN u then ff x else Cx(&0))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC MEASURE_MEASURABLE_EQ_ON THEN
  EXISTS_TAC
   `\x:tgz_ad.
       if x IN {x | ring_unit (adele_ring (k:A ring)) x /\
                    idele_norm k x IN u}
       then (ff:tgz_ad->complex) x else vec 0` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC MEASURE_MEASURABLE_CASES_ZERO THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MEASURE_MEASURABLE_RADON_CONTINUOUS_MAP THEN
    EXISTS_TAC `idele_topology (k:A ring)` THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[haar_measure];
    FIRST_ASSUM(SUBST1_TAC o MATCH_MP IDELE_HAAR_MEASURE_CARRIER) THEN
    SIMP_TAC[IN_ELIM_THM; COMPLEX_VEC_0]]);;

let IDELE_HAAR_PUSHFORWARD_INV = prove
 (`!(k:A ring) mi.
     number_field k /\
     haar_measure (unit_group(adele_ring k)) (idele_topology k) mi
     ==> pushforward_measure (ring_inv (adele_ring k))
           {x | ring_unit (adele_ring k) x} mi = mi`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`unit_group(adele_ring (k:A ring))`; `idele_topology (k:A ring)`;
    `mi:(tgz_ad)measure_space`] HAAR_MEASURE_PUSHFORWARD_INV) THEN
  ASM_SIMP_TAC[SECOND_COUNTABLE_IDELE_TOPOLOGY; UNIT_GROUP] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  MATCH_MP_TAC LEFT_INVARIANT_ABELIAN_IMP_RIGHT_INVARIANT_MEASURE THEN
  REWRITE_TAC[ABELIAN_UNIT_GROUP] THEN ASM_MESON_TAC[haar_measure]);;

let IDELE_INTEGRAL_INV = prove
 (`!(k:A ring) mi (h:tgz_ad->real^N).
     number_field k /\
     haar_measure (unit_group(adele_ring k)) (idele_topology k) mi
     ==> (measure_measurable mi (\x. h(ring_inv (adele_ring k) x)) <=>
          measure_measurable mi h) /\
         (measure_integrable mi (\x. h(ring_inv (adele_ring k) x)) <=>
          measure_integrable mi h) /\
         measure_integral mi (\x. h(ring_inv (adele_ring k) x)) =
         measure_integral mi h`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP IDELE_HAAR_MEASURE_CARRIER) THEN
  MP_TAC(ISPECL [`k:A ring`; `mi:(tgz_ad)measure_space`]
    IDELE_HAAR_PUSHFORWARD_INV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`ring_inv (adele_ring (k:A ring))`;
    `{x:tgz_ad | ring_unit (adele_ring (k:A ring)) x}`;
    `mi:(tgz_ad)measure_space`; `h:tgz_ad->real^N`]
   MEASURE_INTEGRAL_PUSHFORWARD) THEN
  MP_TAC(ISPECL
   [`ring_inv (adele_ring (k:A ring))`;
    `{x:tgz_ad | ring_unit (adele_ring (k:A ring)) x}`;
    `mi:(tgz_ad)measure_space`; `h:tgz_ad->real^N`]
   MEASURE_MEASURABLE_PUSHFORWARD) THEN
  ASM_SIMP_TAC[IN_ELIM_THM; RING_UNIT_INV; o_DEF]);;

let CX_INV_CPOW_SHIFT = prove
 (`!r s. &0 < r
         ==> Cx(inv r) cpow (Cx(&1) - s) = Cx r cpow s * Cx(inv r)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < inv r` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_LT_INV_EQ]; ALL_TAC] THEN
  ASM_SIMP_TAC[cpow; CX_INJ; REAL_LT_IMP_NZ; GSYM CX_LOG; LOG_INV] THEN
  REWRITE_TAC[CX_NEG; COMPLEX_RING `(Cx(&1) - s) * --l = s * l + --l`;
              CEXP_ADD] THEN
  AP_TERM_TAC THEN REWRITE_TAC[CEXP_NEG; GSYM CX_EXP] THEN
  ASM_SIMP_TAC[EXP_LOG; CX_INV]);;

let UNITARY_HECKE_CHARACTER_INV = prove
 (`!(k:A ring) (om:tgz_ad->complex).
     number_field k /\ unitary_hecke_character k om
     ==> unitary_hecke_character k (\x. inv(om x)) /\
         (!x. ring_unit (adele_ring k) x
              ==> om(ring_inv (adele_ring k) x) = inv(om x))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[unitary_hecke_character] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[HECKE_CHARACTER_INV; COMPLEX_NORM_INV; REAL_INV_1] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [HECKE_CHARACTER]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[UNIT_GROUP; IN_ELIM_THM]) THEN
  X_GEN_TAC `x:tgz_ad` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(om:tgz_ad->complex) (ring_inv (adele_ring (k:A ring)) x) * om x =
    Cx(&1)`
  MP_TAC THENL
   [FIRST_X_ASSUM(fun th ->
      MP_TAC(SPECL [`ring_inv (adele_ring (k:A ring)) x`; `x:tgz_ad`] th)) THEN
    ASM_SIMP_TAC[RING_UNIT_INV; RING_MUL_LINV] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    MP_TAC(ISPEC `k:A ring` PRINCIPAL_IDELES_SUBGROUP) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP IN_SUBGROUP_ID) THEN
    REWRITE_TAC[UNIT_GROUP];
    FIRST_X_ASSUM(MP_TAC o SPEC `x:tgz_ad` o check
     (fun th -> is_forall(concl th) &&
                is_imp(snd(dest_forall(concl th))) &&
                is_neg(rand(snd(dest_forall(concl th)))))) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* The lower part: arithmetic of the majorants, the dual integrand at the    *)
(* inverse of a translate.                                                   *)
(* ------------------------------------------------------------------------- *)

let TATE_ZETA_LOWER_ARITH = prove
 (`!sg y n b.
     &0 < y /\ n <= b * y rpow (-- &1)
     ==> y rpow sg * n <= b * y rpow (sg - &1)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `y rpow sg * b * y rpow (-- &1)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_SIMP_TAC[RPOW_POS_LE; REAL_LT_IMP_LE];
    ASM_SIMP_TAC[real_sub; RPOW_ADD] THEN REAL_ARITH_TAC]);;

let TATE_ZETA_DUAL_ARITH = prove
 (`!sg y n b.
     &0 < y /\ n <= b * inv y rpow (-- &1)
     ==> inv y rpow (&1 - sg) * n <= b * y rpow sg`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`&1 - sg`; `inv y:real`; `n:real`; `b:real`]
    TATE_ZETA_LOWER_ARITH) THEN
  ASM_REWRITE_TAC[REAL_LT_INV_EQ] THEN
  REWRITE_TAC[REAL_ARITH `(&1 - sg) - &1 = --sg`; RPOW_NEG; RPOW_INV;
              REAL_INV_INV]);;

let TATE_ZETA_DUAL_TRANSLATE = prove
 (`!(k:A ring) (om:tgz_ad->complex) (g:tgz_ad->complex) vl s a x.
     number_field k /\ unitary_hecke_character k om /\
     a IN ring_carrier k /\ ~(a = ring_0 k) /\ ring_unit (adele_ring k) x
     ==> (if inv(idele_norm k
                  (ring_inv (adele_ring k)
                     (ring_mul (adele_ring k) (adele_map k a) x))) IN vl
          then g(ring_inv (adele_ring k)
                   (ring_mul (adele_ring k) (adele_map k a) x)) *
               inv(om(ring_inv (adele_ring k)
                        (ring_mul (adele_ring k) (adele_map k a) x))) *
               Cx(idele_norm k
                   (ring_inv (adele_ring k)
                      (ring_mul (adele_ring k) (adele_map k a) x)))
               cpow (Cx(&1) - s)
          else Cx(&0)) =
         ((if idele_norm k x IN vl
           then om x * Cx(idele_norm k x) cpow s else Cx(&0)) *
          Cx(inv(idele_norm k x))) *
         g(ring_mul (adele_ring k) (adele_map k (ring_inv k a))
                    (ring_inv (adele_ring k) x)) /\
         norm(if inv(idele_norm k
                      (ring_inv (adele_ring k)
                         (ring_mul (adele_ring k) (adele_map k a) x))) IN vl
              then g(ring_inv (adele_ring k)
                       (ring_mul (adele_ring k) (adele_map k a) x)) *
                   inv(om(ring_inv (adele_ring k)
                            (ring_mul (adele_ring k) (adele_map k a) x))) *
                   Cx(idele_norm k
                       (ring_inv (adele_ring k)
                          (ring_mul (adele_ring k) (adele_map k a) x)))
                   cpow (Cx(&1) - s)
              else Cx(&0)) =
         (if idele_norm k x IN vl
          then inv(idele_norm k x) rpow (&1 - Re s) else &0) *
         norm(g(ring_mul (adele_ring k) (adele_map k (ring_inv k a))
                         (ring_inv (adele_ring k) x)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_unit k (a:A) /\ ring_inv k a IN ring_carrier k /\
    ~(ring_inv k a = ring_0 k) /\
    ring_homomorphism (k,adele_ring k) (adele_map k)`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[FIELD_UNIT; NUMBER_FIELD_IMP_FIELD]; DISCH_TAC] THEN
    ASM_SIMP_TAC[RING_INV] THEN CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP RING_UNIT_INV) THEN
      ASM_SIMP_TAC[FIELD_UNIT; NUMBER_FIELD_IMP_FIELD];
      FIRST_ASSUM(MP_TAC o MATCH_MP RING_MONOMORPHISM_ADELE_MAP) THEN
      SIMP_TAC[ring_monomorphism]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_inv (adele_ring k) (ring_mul (adele_ring k) (adele_map k a) x) =
    ring_mul (adele_ring k) (adele_map (k:A ring) (ring_inv k a))
             (ring_inv (adele_ring k) x)`
  SUBST1_TAC THENL
   [FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_INV th]) THEN
    MATCH_MP_TAC RING_INV_MUL THEN
    ASM_SIMP_TAC[APSB_ADELE_MAP_CARRIER] THEN ASM_MESON_TAC[ring_unit];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `\x:tgz_ad. inv((om:tgz_ad->complex) x)`;
    `g:tgz_ad->complex`; `{r:real | inv r IN vl}`; `Cx(&1) - s`;
    `ring_inv k (a:A)`; `ring_inv (adele_ring (k:A ring)) x`]
   TATE_ZETA_INTEGRAND_TRANSLATE) THEN
  ASM_SIMP_TAC[UNITARY_HECKE_CHARACTER_INV; RING_UNIT_INV; IN_ELIM_THM] THEN
  DISCH_THEN(K ALL_TAC) THEN
  SUBGOAL_THEN `&0 < idele_norm (k:A ring) x` ASSUME_TAC THENL
   [ASM_SIMP_TAC[IDELE_NORM_POS]; ALL_TAC] THEN
  ASM_SIMP_TAC[RSEB_IDELE_NORM_INV; REAL_INV_INV; COMPLEX_INV_INV; RE_SUB;
               RE_CX; CX_INV_CPOW_SHIFT] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[COMPLEX_MUL_LZERO] THEN
  CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* The lower part, pointwise on the ideles: the sum over the nonzero a of k  *)
(* of the integrand at a x is (cf / vol) times the sum of the dual integrand *)
(* at 1 / (a x), up to the two terms that come from f 0 and g 0.             *)
(* ------------------------------------------------------------------------- *)

let TATE_ZETA_LOWER_POINTWISE = prove
 (`!(k:A ring) (wb:num->A) m (psi:tgz_ad->complex) (om:tgz_ad->complex)
    (f:tgz_ad->complex) (g:tgz_ad->complex) cf e0 vl s x.
     number_field k /\
     free_basis (integer_ring,ring_of_integers k) (ring_of_int k)
       (extension_degree (subfield_generated k {},k) I) wb /\
     haar_measure (ring_additive_group(adele_ring k)) (adele_topology k) m /\
     adelic_additive_character k psi /\
     ~(!x. x IN ring_carrier(adele_ring k) ==> psi x = Cx(&1)) /\
     unitary_hecke_character k om /\
     f IN adelic_schwartz_bruhat k /\ g IN adelic_schwartz_bruhat k /\
     e0 IN ring_carrier k /\ ~(e0 = ring_0 k) /\
     (!w. w IN ring_carrier(adele_ring k)
          ==> measure_integral m
                (\v. psi(ring_neg (adele_ring k)
                           (ring_mul (adele_ring k) v w)) * f v) =
              cf * g(ring_mul (adele_ring k) (adele_map k e0) w)) /\
     ring_unit (adele_ring k) x
     ==> family_sum (ring_carrier k DELETE ring_0 k)
           (\a. if idele_norm k (ring_mul (adele_ring k) (adele_map k a) x)
                   IN vl
                then f(ring_mul (adele_ring k) (adele_map k a) x) *
                     om(ring_mul (adele_ring k) (adele_map k a) x) *
                     Cx(idele_norm k
                         (ring_mul (adele_ring k) (adele_map k a) x)) cpow s
                else Cx(&0)) =
         (cf * inv(Cx(measure_value m (adelic_box k wb)))) *
         family_sum (ring_carrier k DELETE ring_0 k)
           (\a. if inv(idele_norm k
                        (ring_inv (adele_ring k)
                           (ring_mul (adele_ring k) (adele_map k a) x)))
                   IN vl
                then g(ring_inv (adele_ring k)
                         (ring_mul (adele_ring k) (adele_map k a) x)) *
                     inv(om(ring_inv (adele_ring k)
                              (ring_mul (adele_ring k) (adele_map k a) x))) *
                     Cx(idele_norm k
                         (ring_inv (adele_ring k)
                            (ring_mul (adele_ring k) (adele_map k a) x)))
                     cpow (Cx(&1) - s)
                else Cx(&0)) +
         ((cf * inv(Cx(measure_value m (adelic_box k wb))) *
           g(ring_0(adele_ring k))) *
          ((if idele_norm k x IN vl
            then om x * Cx(idele_norm k x) cpow s else Cx(&0)) *
           Cx(inv(idele_norm k x))) -
          f(ring_0(adele_ring k)) *
          (if idele_norm k x IN vl
           then om x * Cx(idele_norm k x) cpow s else Cx(&0)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `wb:num->A`; `m:(tgz_ad)measure_space`;
    `psi:tgz_ad->complex`; `f:tgz_ad->complex`; `g:tgz_ad->complex`;
    `cf:complex`; `e0:A`; `x:tgz_ad`] TATE_GLOBAL_THETA_PAIR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (LABEL_TAC "th"))) THEN
  ABBREV_TAC
   `wt = if idele_norm (k:A ring) x IN vl
         then (om:tgz_ad->complex) x * Cx(idele_norm k x) cpow s
         else Cx(&0)` THEN
  (* The sum of the lower integrand. *)
  MP_TAC(ISPECL
   [`ring_carrier (k:A ring) DELETE ring_0 k`;
    `\a. (f:tgz_ad->complex)
           (ring_mul (adele_ring (k:A ring)) (adele_map k a) x)`;
    `\a. if idele_norm k (ring_mul (adele_ring (k:A ring)) (adele_map k a) x)
            IN vl
         then (f:tgz_ad->complex)
                (ring_mul (adele_ring k) (adele_map k a) x) *
              om(ring_mul (adele_ring k) (adele_map k a) x) *
              Cx(idele_norm k
                  (ring_mul (adele_ring k) (adele_map k a) x)) cpow s
         else Cx(&0)`;
    `wt:complex`] USUM_COMPLEX_LMUL_EQ_ON) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[IN_DELETE] THEN X_GEN_TAC `a:A` THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `om:tgz_ad->complex`; `f:tgz_ad->complex`;
      `vl:real->bool`; `s:complex`; `a:A`; `x:tgz_ad`]
     TATE_ZETA_INTEGRAND_TRANSLATE) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
  SUBGOAL_THEN
   `field (k:A ring) /\
    (!a:A. a IN ring_carrier k DELETE ring_0 k
           ==> ring_unit k a /\
               ring_inv k a IN ring_carrier k DELETE ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; DISCH_TAC] THEN
    X_GEN_TAC `a:A` THEN REWRITE_TAC[IN_DELETE] THEN STRIP_TAC THEN
    MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[FIELD_UNIT]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o MATCH_MP RING_UNIT_INV) THEN
    ASM_SIMP_TAC[FIELD_UNIT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!a b:A. a IN ring_carrier k DELETE ring_0 k /\
             b IN ring_carrier k DELETE ring_0 k /\
             ring_inv k a = ring_inv k b ==> a = b) /\
    IMAGE (ring_inv k) (ring_carrier (k:A ring) DELETE ring_0 k) =
    ring_carrier k DELETE ring_0 k`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o AP_TERM `ring_inv (k:A ring)`) THEN
      ASM_SIMP_TAC[RING_INV_INV];
      DISCH_TAC] THEN
    MATCH_MP_TAC SUBSET_ANTISYM THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[] THEN
    X_GEN_TAC `a:A` THEN DISCH_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC `ring_inv k (a:A)` THEN ASM_SIMP_TAC[RING_INV_INV];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`ring_inv (k:A ring)`; `ring_carrier (k:A ring) DELETE ring_0 k`;
    `\a. (g:tgz_ad->complex)
           (ring_mul (adele_ring (k:A ring)) (adele_map k a)
                     (ring_inv (adele_ring k) x))`] FAMILY_SUM_REINDEX) THEN
  MP_TAC(ISPECL
   [`ring_inv (k:A ring)`; `ring_carrier (k:A ring) DELETE ring_0 k`;
    `\a. (g:tgz_ad->complex)
           (ring_mul (adele_ring (k:A ring)) (adele_map k a)
                     (ring_inv (adele_ring k) x))`] FAMILY_SUMMABLE_REINDEX)
                     THEN
  ASM_REWRITE_TAC[o_DEF] THEN DISCH_TAC THEN DISCH_THEN(LABEL_TAC "re") THEN
  MP_TAC(ISPECL
   [`ring_carrier (k:A ring) DELETE ring_0 k`;
    `\a. (g:tgz_ad->complex)
           (ring_mul (adele_ring (k:A ring)) (adele_map k (ring_inv k a))
                     (ring_inv (adele_ring k) x))`;
    `\a. if inv(idele_norm k
                 (ring_inv (adele_ring k)
                    (ring_mul (adele_ring (k:A ring)) (adele_map k a) x)))
            IN vl
         then (g:tgz_ad->complex)
                (ring_inv (adele_ring k)
                   (ring_mul (adele_ring k) (adele_map k a) x)) *
              inv(om(ring_inv (adele_ring k)
                       (ring_mul (adele_ring k) (adele_map k a) x))) *
              Cx(idele_norm k
                  (ring_inv (adele_ring k)
                     (ring_mul (adele_ring k) (adele_map k a) x)))
              cpow (Cx(&1) - s)
         else Cx(&0)`;
    `wt * Cx(inv(idele_norm (k:A ring) x))`] USUM_COMPLEX_LMUL_EQ_ON) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[IN_DELETE] THEN X_GEN_TAC `a:A` THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `om:tgz_ad->complex`; `g:tgz_ad->complex`;
      `vl:real->bool`; `s:complex`; `a:A`; `x:tgz_ad`]
     TATE_ZETA_DUAL_TRANSLATE) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
  USE_THEN "re" (fun th -> REWRITE_TAC[GSYM th]) THEN
  USE_THEN "th" MP_TAC THEN CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* The polar terms: for a character om that is not 1 on the ideles of norm 1 *)
(* the integral over the domain of om x * h(|x|), cut to norms in a set      *)
(* below 1, exists and is 0 (h continuous in the norm and at most |x|^p).    *)
(* ------------------------------------------------------------------------- *)

let TATE_ZETA_POLAR_ZERO = prove
 (`!(k:A ring) mi dom (om:tgz_ad->complex) vl (h:real->complex) p.
     number_field k /\
     haar_measure (unit_group(adele_ring k)) (idele_topology k) mi /\
     fundamental_domain (principal_ideles k) (ring_mul (adele_ring k))
                        mi dom /\
     unitary_hecke_character k om /\
     (?u. ring_unit (adele_ring k) u /\ idele_norm k u = &1 /\
          ~(om u = Cx(&1))) /\
     {x | ring_unit (adele_ring k) x /\ idele_norm k x IN vl}
     IN measure_sets mi /\
     (!r. &0 < r /\ r IN vl ==> r <= &1) /\
     continuous_map (idele_topology k,euclidean)
       (\x. h(idele_norm k x)) /\
     &0 < p /\ (!r. &0 < r ==> norm(h r) <= r rpow p)
     ==> measure_integrable (restrict_measure mi dom)
           (\x. if idele_norm k x IN vl
                then om x * h(idele_norm k x) else Cx(&0)) /\
         measure_integral (restrict_measure mi dom)
           (\x. if idele_norm k x IN vl
                then om x * h(idele_norm k x) else Cx(&0)) = Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
   [unitary_hecke_character]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [hecke_character]) THEN
  SUBGOAL_THEN `(dom:tgz_ad->bool) IN measure_sets mi` ASSUME_TAC THENL
   [ASM_SMT_TAC[fundamental_domain]; ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `a /\ b ==> a /\ b`) THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `mi:(tgz_ad)measure_space`;
                   `dom:tgz_ad->bool`] RSEB_NORM_INTEGRALS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `vo:real`
     (MP_TAC o SPEC `p:real` o last o CONJUNCTS)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    MATCH_MP_TAC MEASURE_INTEGRABLE_NORM_DOMINATED THEN
    EXISTS_TAC `\t:tgz_ad. if idele_norm (k:A ring) t <= &1
                           then idele_norm k t rpow p else &0` THEN
    ASM_SIMP_TAC[RESTRICT_MEASURE] THEN CONJ_TAC THENL
     [MATCH_MP_TAC MEASURE_MEASURABLE_RESTRICT_IMP THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC IDELE_NORM_CASES_MEASURABLE THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL THEN ASM_REWRITE_TAC[];
      ALL_TAC];
    ALL_TAC] THENL
   [X_GEN_TAC `x:tgz_ad` THEN DISCH_TAC THEN
      SUBGOAL_THEN `ring_unit (adele_ring (k:A ring)) x` ASSUME_TAC THENL
       [FIRST_ASSUM(MP_TAC o MATCH_MP IDELE_HAAR_MEASURE_CARRIER) THEN
        UNDISCH_TAC `(dom:tgz_ad->bool) IN measure_sets mi` THEN
        UNDISCH_TAC `(x:tgz_ad) IN dom` THEN
        REWRITE_TAC[measure_carrier] THEN SET_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `&0 < idele_norm (k:A ring) x` ASSUME_TAC THENL
       [ASM_SIMP_TAC[IDELE_NORM_POS]; ALL_TAC] THEN
      COND_CASES_TAC THENL
       [SUBGOAL_THEN `idele_norm (k:A ring) x <= &1` ASSUME_TAC THENL
         [ASM_SMT_TAC[]; ALL_TAC] THEN
        ASM_REWRITE_TAC[COMPLEX_NORM_MUL] THEN
        SUBGOAL_THEN `norm((om:tgz_ad->complex) x) = &1` SUBST1_TAC THENL
         [FIRST_X_ASSUM MATCH_MP_TAC THEN
          ASM_REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM];
          ASM_SIMP_TAC[REAL_MUL_LID]];
        REWRITE_TAC[COMPLEX_NORM_0] THEN COND_CASES_TAC THEN
        ASM_SIMP_TAC[RPOW_POS_LE; REAL_LT_IMP_LE; REAL_LE_REFL]];
    SUBGOAL_THEN
   `(\x:tgz_ad. if idele_norm (k:A ring) x IN vl
                then (om:tgz_ad->complex) x * h(idele_norm k x) else Cx(&0)) =
    (\a. om a * (\r. if r IN vl then h r else Cx(&0)) (idele_norm k a))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:tgz_ad` THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[COMPLEX_MUL_RZERO];
    ALL_TAC] THEN
  MATCH_MP_TAC IDELE_FUNDAMENTAL_DOMAIN_CHARACTER_INTEGRAL_ZERO THEN
  ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [ASM_SMT_TAC[haar_measure]; ALL_TAC] THEN
  CONJ_TAC THENL [ALL_TAC; ASM_SMT_TAC[]] THEN
  X_GEN_TAC `y:A` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  REWRITE_TAC[principal_ideles] THEN MATCH_MP_TAC FUN_IN_IMAGE THEN
  ASM_REWRITE_TAC[IN_ELIM_THM]]);;

(* ------------------------------------------------------------------------- *)
(* The lower part of the zeta integral: for a set vl of norms below 1 and    *)
(* Re s > 1 the integral over the ideles with norm in vl is cf / vol times   *)
(* the integral of the dual integrand g x * inv(om x) * |x|^(1 - s) over the *)
(* ideles with 1 / |x| in vl.                                                *)
(* ------------------------------------------------------------------------- *)

let TATE_ZETA_LOWER = prove
 (`!(k:A ring) (wb:num->A) m mi (psi:tgz_ad->complex) (om:tgz_ad->complex)
    (f:tgz_ad->complex) (g:tgz_ad->complex) cf e0 (c:real) (hh:tgz_fa->real)
    vl s.
     number_field k /\
     free_basis (integer_ring,ring_of_integers k) (ring_of_int k)
       (extension_degree (subfield_generated k {},k) I) wb /\
     haar_measure (ring_additive_group(adele_ring k)) (adele_topology k) m /\
     haar_measure (unit_group(adele_ring k)) (idele_topology k) mi /\
     adelic_additive_character k psi /\
     ~(!x. x IN ring_carrier(adele_ring k) ==> psi x = Cx(&1)) /\
     unitary_hecke_character k om /\
     (?u. ring_unit (adele_ring k) u /\ idele_norm k u = &1 /\
          ~(om u = Cx(&1))) /\
     f IN adelic_schwartz_bruhat k /\ g IN adelic_schwartz_bruhat k /\
     &0 < c /\ (!y. &0 <= hh y) /\
     schwartz_bruhat (finite_adele_topology (ring_of_integers k))
                     (\y. Cx(hh y)) /\
     (!x. x IN ring_carrier(adele_ring k)
          ==> norm(f x) <=
              exp(--c * sum (complex_embeddings k)
                            (\e. norm(FST x e) pow 2)) * hh(SND x) /\
              norm(g x) <=
              exp(--c * sum (complex_embeddings k)
                            (\e. norm(FST x e) pow 2)) * hh(SND x)) /\
     e0 IN ring_carrier k /\ ~(e0 = ring_0 k) /\
     (!w. w IN ring_carrier(adele_ring k)
          ==> measure_integral m
                (\v. psi(ring_neg (adele_ring k)
                           (ring_mul (adele_ring k) v w)) * f v) =
              cf * g(ring_mul (adele_ring k) (adele_map k e0) w)) /\
     {x | ring_unit (adele_ring k) x /\ idele_norm k x IN vl}
     IN measure_sets mi /\
     {x | ring_unit (adele_ring k) x /\ inv(idele_norm k x) IN vl}
     IN measure_sets mi /\
     (!r. &0 < r /\ r IN vl ==> r <= &1) /\
     &1 < Re s
     ==> measure_integrable mi
          (\x. if idele_norm k x IN vl
               then f x * om x * Cx(idele_norm k x) cpow s else Cx(&0)) /\
         measure_integral mi
          (\x. if idele_norm k x IN vl
               then f x * om x * Cx(idele_norm k x) cpow s else Cx(&0)) =
         cf * inv(Cx(measure_value m (adelic_box k wb))) *
         measure_integral mi
          (\x. if inv(idele_norm k x) IN vl
               then g x * inv(om x) * Cx(idele_norm k x) cpow (Cx(&1) - s)
               else Cx(&0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  (* A fundamental domain, the norm integrals, the two bounds. *)
  MP_TAC(ISPECL [`k:A ring`; `mi:(tgz_ad)measure_space`]
    EXISTS_FUNDAMENTAL_DOMAIN_PRINCIPAL_IDELES_INTEGRABLE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `dom:tgz_ad->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `mi:(tgz_ad)measure_space`; `dom:tgz_ad->bool`]
    RSEB_NORM_INTEGRALS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `vo:real` (MP_TAC o last o CONJUNCTS)) THEN
  DISCH_THEN(LABEL_TAC "low") THEN
  MP_TAC(ISPECL
   [`k:A ring`; `f:tgz_ad->complex`; `c:real`; `hh:tgz_fa->real`; `&1`]
   TATE_GLOBAL_THETA_BOUND) THEN
  ASM_SIMP_TAC[REAL_LE_REFL] THEN
  DISCH_THEN(X_CHOOSE_THEN `b1:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "bf"))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `g:tgz_ad->complex`; `c:real`; `hh:tgz_fa->real`; `&1`]
   TATE_GLOBAL_THETA_BOUND) THEN
  ASM_SIMP_TAC[REAL_LE_REFL] THEN
  DISCH_THEN(X_CHOOSE_THEN `b2:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "bg"))) THEN
  ABBREV_TAC `ar = adele_ring (k:A ring)` THEN
  ABBREV_TAC `mu = restrict_measure (mi:(tgz_ad)measure_space) dom` THEN
  SUBGOAL_THEN
   `measure_carrier (mu:(tgz_ad)measure_space) = dom /\
    (!x:tgz_ad. x IN dom ==> ring_unit ar x) /\
    hecke_character (k:A ring) om`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "mu" THEN ASM_SIMP_TAC[RESTRICT_MEASURE] THEN
    CONJ_TAC THENL
     [UNDISCH_TAC
       `haar_measure (unit_group ar) (idele_topology (k:A ring))
                     (mi:(tgz_ad)measure_space)` THEN
      EXPAND_TAC "ar" THEN
      DISCH_THEN(MP_TAC o MATCH_MP IDELE_HAAR_MEASURE_CARRIER) THEN
      UNDISCH_TAC `(dom:tgz_ad->bool) IN measure_sets mi` THEN
      REWRITE_TAC[measure_carrier] THEN ASM SET_TAC[];
      ASM_SMT_TAC[unitary_hecke_character]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `mi:(tgz_ad)measure_space`; `dom:tgz_ad->bool`;
    `\x:tgz_ad. if idele_norm (k:A ring) x IN vl
                then (f:tgz_ad->complex) x * om x *
                     Cx(idele_norm k x) cpow s
                else Cx(&0)`;
    `\x:tgz_ad. b1 * (if idele_norm (k:A ring) x <= &1
                      then idele_norm k x rpow (Re s - &1) else &0)`]
   IDELE_INTEGRAL_UNFOLD_DOMINATED) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`k:A ring`; `mi:(tgz_ad)measure_space`; `om:tgz_ad->complex`;
        `f:tgz_ad->complex`; `vl:real->bool`; `s:complex`]
       TATE_ZETA_INTEGRAND_MEASURABLE) THEN
      ASM_REWRITE_TAC[];
      USE_THEN "low" (MP_TAC o SPEC `Re s - &1`) THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o SPEC `b1:real` o
        MATCH_MP MEASURE_REAL_INTEGRAL_LMUL o CONJUNCT1) THEN
      SIMP_TAC[];
      MAP_EVERY X_GEN_TAC [`x:tgz_ad`; `t:A->bool`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `ring_unit ar (x:tgz_ad)` ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `&0 < idele_norm (k:A ring) x` ASSUME_TAC THENL
       [MATCH_MP_TAC IDELE_NORM_POS THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC
       `sum t (\a. (if idele_norm (k:A ring) x IN vl
                    then idele_norm k x rpow (Re s) else &0) *
                   norm((f:tgz_ad->complex)
                         (ring_mul ar (adele_map k a) x)))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC REAL_EQ_IMP_LE THEN MATCH_MP_TAC SUM_EQ THEN
        X_GEN_TAC `a:A` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
        MP_TAC(ISPECL
         [`k:A ring`; `om:tgz_ad->complex`; `f:tgz_ad->complex`;
          `vl:real->bool`; `s:complex`; `a:A`; `x:tgz_ad`]
         TATE_ZETA_INTEGRAND_TRANSLATE) THEN
        ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM SET_TAC[]; SIMP_TAC[]];
        ALL_TAC] THEN
      REWRITE_TAC[SUM_LMUL] THEN COND_CASES_TAC THENL
       [SUBGOAL_THEN `idele_norm (k:A ring) x <= &1` ASSUME_TAC THENL
         [ASM_SMT_TAC[]; ALL_TAC] THEN
        ASM_REWRITE_TAC[] THEN MATCH_MP_TAC TATE_ZETA_LOWER_ARITH THEN
        ASM_SIMP_TAC[];
        REWRITE_TAC[REAL_MUL_LZERO] THEN MATCH_MP_TAC REAL_LE_MUL THEN
        ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN
        ASM_SIMP_TAC[RPOW_POS_LE; REAL_LT_IMP_LE; REAL_LE_REFL]]];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "iP") (SUBST1_TAC o SYM))) THEN
  ASM_REWRITE_TAC[] THEN
  (* The dual integrand is integrable on the ideles (the upper part of g). *)
  SUBGOAL_THEN
   `measure_integrable mi
     (\x:tgz_ad. if inv(idele_norm (k:A ring) x) IN vl
                 then (g:tgz_ad->complex) x * inv(om x) *
                      Cx(idele_norm k x) cpow (Cx(&1) - s)
                 else Cx(&0))`
  (LABEL_TAC "iR") THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `mi:(tgz_ad)measure_space`;
      `\x:tgz_ad. inv((om:tgz_ad->complex) x)`; `g:tgz_ad->complex`;
      `c:real`; `hh:tgz_fa->real`; `{r:real | inv r IN vl}`;
      `Cx(&1) - s`] TATE_ZETA_UPPER_INTEGRABLE) THEN
    ASM_SIMP_TAC[UNITARY_HECKE_CHARACTER_INV; IN_ELIM_THM] THEN
    DISCH_THEN MATCH_MP_TAC THEN X_GEN_TAC `r:real` THEN STRIP_TAC THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_INV_INV] THEN
    MATCH_MP_TAC REAL_INV_1_LE THEN
    ASM_SIMP_TAC[REAL_LT_INV_EQ];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `mi:(tgz_ad)measure_space`;
    `\x:tgz_ad. if inv(idele_norm (k:A ring) x) IN vl
                then (g:tgz_ad->complex) x * inv(om x) *
                     Cx(idele_norm k x) cpow (Cx(&1) - s)
                else Cx(&0)`] IDELE_INTEGRAL_INV) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (LABEL_TAC "iQ") (SUBST1_TAC o SYM))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `mi:(tgz_ad)measure_space`; `dom:tgz_ad->bool`;
    `\x:tgz_ad. if inv(idele_norm (k:A ring) (ring_inv ar x)) IN vl
                then (g:tgz_ad->complex) (ring_inv ar x) *
                     inv(om (ring_inv ar x)) *
                     Cx(idele_norm k (ring_inv ar x)) cpow (Cx(&1) - s)
                else Cx(&0)`;
    `\x:tgz_ad. b2 * (if idele_norm (k:A ring) x <= &1
                      then idele_norm k x rpow (Re s) else &0)`]
   IDELE_INTEGRAL_UNFOLD_DOMINATED) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC MEASURE_INTEGRABLE_IMP_MEASURABLE THEN
      FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "low" (MP_TAC o SPEC `Re s`) THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o SPEC `b2:real` o
        MATCH_MP MEASURE_REAL_INTEGRAL_LMUL o CONJUNCT1) THEN
      SIMP_TAC[];
      MAP_EVERY X_GEN_TAC [`x:tgz_ad`; `t:A->bool`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `ring_unit ar (x:tgz_ad)` ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `&0 < idele_norm (k:A ring) x` ASSUME_TAC THENL
       [MATCH_MP_TAC IDELE_NORM_POS THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC
       `sum t (\a. (if idele_norm (k:A ring) x IN vl
                    then inv(idele_norm k x) rpow (&1 - Re s) else &0) *
                   norm((g:tgz_ad->complex)
                         (ring_mul ar (adele_map k (ring_inv k a))
                                      (ring_inv ar x))))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC REAL_EQ_IMP_LE THEN MATCH_MP_TAC SUM_EQ THEN
        X_GEN_TAC `a:A` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
        MP_TAC(ISPECL
         [`k:A ring`; `om:tgz_ad->complex`; `g:tgz_ad->complex`;
          `vl:real->bool`; `s:complex`; `a:A`; `x:tgz_ad`]
         TATE_ZETA_DUAL_TRANSLATE) THEN
        ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM SET_TAC[]; SIMP_TAC[]];
        ALL_TAC] THEN
      REWRITE_TAC[SUM_LMUL] THEN
      SUBGOAL_THEN
       `sum t (\a. norm((g:tgz_ad->complex)
                         (ring_mul ar (adele_map (k:A ring) (ring_inv k a))
                                      (ring_inv ar x)))) <=
        b2 * inv(idele_norm k x) rpow (-- &1)`
      ASSUME_TAC THENL
       [SUBGOAL_THEN
         `field (k:A ring) /\ (!a:A. a IN t ==> ring_unit k a)`
        STRIP_ASSUME_TAC THENL
         [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD; FIELD_UNIT] THEN
          ASM SET_TAC[];
          ALL_TAC] THEN
        MP_TAC(ISPECL
         [`ring_inv (k:A ring)`;
          `\a. norm((g:tgz_ad->complex)
                     (ring_mul ar (adele_map (k:A ring) a) (ring_inv ar x)))`;
          `t:A->bool`] SUM_IMAGE) THEN
        ANTS_TAC THENL
         [MAP_EVERY X_GEN_TAC [`a1:A`; `a2:A`] THEN STRIP_TAC THEN
          FIRST_X_ASSUM(MP_TAC o AP_TERM `ring_inv (k:A ring)`) THEN
          ASM_SIMP_TAC[RING_INV_INV];
          REWRITE_TAC[o_DEF] THEN DISCH_THEN(SUBST1_TAC o SYM)] THEN
        MP_TAC(ISPECL [`k:A ring`; `x:tgz_ad`] RSEB_IDELE_NORM_INV) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
        USE_THEN "bg" MATCH_MP_TAC THEN
        ASM_SIMP_TAC[RING_UNIT_INV; FINITE_IMAGE] THEN
        REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_DELETE] THEN
        X_GEN_TAC `a:A` THEN DISCH_TAC THEN
        SUBGOAL_THEN `ring_unit k (ring_inv k (a:A))` MP_TAC THENL
         [ASM_SIMP_TAC[RING_UNIT_INV]; ASM_SIMP_TAC[FIELD_UNIT]];
        COND_CASES_TAC THENL
         [SUBGOAL_THEN `idele_norm (k:A ring) x <= &1` ASSUME_TAC THENL
           [ASM_SMT_TAC[]; ALL_TAC] THEN
          ASM_REWRITE_TAC[] THEN MATCH_MP_TAC TATE_ZETA_DUAL_ARITH THEN
          ASM_REWRITE_TAC[];
          REWRITE_TAC[REAL_MUL_LZERO] THEN MATCH_MP_TAC REAL_LE_MUL THEN
          ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN
          ASM_SIMP_TAC[RPOW_POS_LE; REAL_LT_IMP_LE; REAL_LE_REFL]]]];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "iFQ") (SUBST1_TAC o SYM)) THEN
  ABBREV_TAC
   `fp = \x:tgz_ad.
          family_sum (ring_carrier (k:A ring) DELETE ring_0 k)
           (\a. if idele_norm k (ring_mul ar (adele_map k a) x) IN vl
                then (f:tgz_ad->complex) (ring_mul ar (adele_map k a) x) *
                     om (ring_mul ar (adele_map k a) x) *
                     Cx(idele_norm k (ring_mul ar (adele_map k a) x)) cpow s
                else Cx(&0))` THEN
  ABBREV_TAC
   `fq = \x:tgz_ad.
          family_sum (ring_carrier (k:A ring) DELETE ring_0 k)
           (\a. if inv(idele_norm k
                        (ring_inv ar (ring_mul ar (adele_map k a) x))) IN vl
                then (g:tgz_ad->complex)
                       (ring_inv ar (ring_mul ar (adele_map k a) x)) *
                     inv(om (ring_inv ar (ring_mul ar (adele_map k a) x))) *
                     Cx(idele_norm k
                         (ring_inv ar (ring_mul ar (adele_map k a) x)))
                     cpow (Cx(&1) - s)
                else Cx(&0))` THEN
  (* The two polar terms. *)
  MP_TAC(ISPECL
   [`k:A ring`; `mi:(tgz_ad)measure_space`; `dom:tgz_ad->bool`;
    `om:tgz_ad->complex`; `vl:real->bool`; `\r:real. Cx r cpow s`;
    `Re s`] TATE_ZETA_POLAR_ZERO) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `mi:(tgz_ad)measure_space`; `dom:tgz_ad->bool`;
    `om:tgz_ad->complex`; `vl:real->bool`;
    `\r:real. Cx r cpow s * Cx(inv r)`;
    `Re s - &1`] TATE_ZETA_POLAR_ZERO) THEN
  ASM_SIMP_TAC[CONTINUOUS_MAP_IDELE_NORM_CPOW; NORM_CPOW; REAL_CX; RE_CX;
               COMPLEX_NORM_CX; COMPLEX_NORM_MUL;
               REAL_ARITH `&0 < x ==> abs x = x`; REAL_LE_REFL;
               REAL_ARITH `&1 < x ==> &0 < x /\ &0 < x - &1`] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL THEN
      ASM_SIMP_TAC[CONTINUOUS_MAP_IDELE_NORM_CPOW] THEN
      MP_TAC(ISPECL [`k:A ring`; `-- &1`]
        RSEA_CONTINUOUS_MAP_IDELE_NORM_RPOW) THEN
      ASM_REWRITE_TAC[RPOW_NEG; RPOW_POW; REAL_POW_1];
      X_GEN_TAC `r:real` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[real_sub; RPOW_ADD; RPOW_NEG; RPOW_POW; REAL_POW_1;
                   REAL_ABS_INV; REAL_ARITH `&0 < r ==> abs r = r`;
                   REAL_LE_REFL]];
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "iE1") (LABEL_TAC "zE1"))] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[];
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "iE0") (LABEL_TAC "zE0"))] THEN
  ABBREV_TAC
   `eo = \x:tgz_ad.
          if idele_norm (k:A ring) x IN vl
          then (om:tgz_ad->complex) x * Cx(idele_norm k x) cpow s *
               Cx(inv(idele_norm k x))
          else Cx(&0)` THEN
  ABBREV_TAC
   `ez = \x:tgz_ad.
          if idele_norm (k:A ring) x IN vl
          then (om:tgz_ad->complex) x * Cx(idele_norm k x) cpow s
          else Cx(&0)` THEN
  SUBGOAL_THEN
   `measure_integral mu (fp:tgz_ad->complex) =
    measure_integral mu
     (\x. (cf * inv(Cx(measure_value m (adelic_box (k:A ring) wb)))) * fq x +
          ((cf * inv(Cx(measure_value m (adelic_box k wb))) *
            (g:tgz_ad->complex) (ring_0 ar)) * eo x -
           (f:tgz_ad->complex) (ring_0 ar) * ez x))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC RSEB_INTEGRAL_EQ_ON THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `x:tgz_ad` THEN DISCH_TAC THEN
    MAP_EVERY EXPAND_TAC ["fp"; "fq"; "eo"; "ez"] THEN REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `wb:num->A`; `m:(tgz_ad)measure_space`;
      `psi:tgz_ad->complex`; `om:tgz_ad->complex`; `f:tgz_ad->complex`;
      `g:tgz_ad->complex`; `cf:complex`; `e0:A`; `vl:real->bool`;
      `s:complex`; `x:tgz_ad`] TATE_ZETA_LOWER_POINTWISE) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`mu:(tgz_ad)measure_space`; `fq:tgz_ad->complex`;
    `cf * inv(Cx(measure_value m (adelic_box (k:A ring) wb)))`]
   MEASURE_INTEGRAL_COMPLEX_LMUL) THEN
  MP_TAC(ISPECL
   [`mu:(tgz_ad)measure_space`; `eo:tgz_ad->complex`;
    `cf * inv(Cx(measure_value m (adelic_box (k:A ring) wb))) *
     (g:tgz_ad->complex) (ring_0 ar)`]
   MEASURE_INTEGRAL_COMPLEX_LMUL) THEN
  MP_TAC(ISPECL
   [`mu:(tgz_ad)measure_space`; `ez:tgz_ad->complex`;
    `(f:tgz_ad->complex) (ring_0 ar)`]
   MEASURE_INTEGRAL_COMPLEX_LMUL) THEN
  ASM_REWRITE_TAC[COMPLEX_MUL_RZERO] THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`mu:(tgz_ad)measure_space`;
    `\x:tgz_ad. (cf * inv(Cx(measure_value m (adelic_box (k:A ring) wb))) *
                 (g:tgz_ad->complex) (ring_0 ar)) * eo x`;
    `\x:tgz_ad. (f:tgz_ad->complex) (ring_0 ar) * ez x`]
   MEASURE_INTEGRAL_SUB) THEN
  ASM_REWRITE_TAC[COMPLEX_SUB_REFL] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`mu:(tgz_ad)measure_space`;
    `\x:tgz_ad. (cf * inv(Cx(measure_value m (adelic_box (k:A ring) wb)))) *
                fq x`;
    `\x:tgz_ad. (cf * inv(Cx(measure_value m (adelic_box (k:A ring) wb))) *
                 (g:tgz_ad->complex) (ring_0 ar)) * eo x -
                (f:tgz_ad->complex) (ring_0 ar) * ez x`]
   MEASURE_INTEGRAL_ADD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* The four parts of the ideles cut at norm 1 are measurable; the elements   *)
(* 1 and -1 of k on the adeles; the constants of a pair of transforms.       *)
(* ------------------------------------------------------------------------- *)

let IDELE_NORM_SET_MEASURABLE = prove
 (`!(k:A ring) mi u.
     number_field k /\
     haar_measure (unit_group(adele_ring k)) (idele_topology k) mi /\
     (real_open u \/ real_closed u)
     ==> {x | ring_unit (adele_ring k) x /\ idele_norm k x IN u}
         IN measure_sets mi`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))
  THEN
  SUBGOAL_THEN
   `!s. borel_in (idele_topology (k:A ring)) s ==> s IN measure_sets mi`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[haar_measure; radon_measure]; ALL_TAC] THEN
  SUBGOAL_THEN
   `{x | ring_unit (adele_ring (k:A ring)) x /\ idele_norm k x IN u} =
    {x | x IN topspace(idele_topology k) /\ idele_norm k x IN u}`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[TOPSPACE_IDELE_TOPOLOGY; IN_ELIM_THM]; ALL_TAC] THEN
  REWRITE_TAC[REAL_OPEN_IN; REAL_CLOSED_IN] THEN STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THENL
   [MATCH_MP_TAC OPEN_IMP_BOREL_IN THEN
    MATCH_MP_TAC OPEN_IN_CONTINUOUS_MAP_PREIMAGE THEN
    EXISTS_TAC `euclideanreal` THEN
    ASM_SIMP_TAC[CONTINUOUS_MAP_IDELE_NORM; ETA_AX];
    MATCH_MP_TAC CLOSED_IMP_BOREL_IN THEN
    MATCH_MP_TAC CLOSED_IN_CONTINUOUS_MAP_PREIMAGE THEN
    EXISTS_TAC `euclideanreal` THEN
    ASM_SIMP_TAC[CONTINUOUS_MAP_IDELE_NORM; ETA_AX]]);;

let REAL_INV_CUT_1 = prove
 (`!r. &0 < r ==> (inv r < &1 <=> &1 < r) /\ (&1 <= inv r <=> r <= &1)`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC `r:real` REAL_INV_LT_1) THEN
  MP_TAC(SPEC `r:real` REAL_INV_1_LE) THEN
  ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC);;

let IDELE_NORM_CUT_MEASURABLE = prove
 (`!(k:A ring) mi.
     number_field k /\
     haar_measure (unit_group(adele_ring k)) (idele_topology k) mi
     ==> {x | ring_unit (adele_ring k) x /\ &1 <= idele_norm k x}
         IN measure_sets mi /\
         {x | ring_unit (adele_ring k) x /\ idele_norm k x < &1}
         IN measure_sets mi /\
         {x | ring_unit (adele_ring k) x /\ inv(idele_norm k x) < &1}
         IN measure_sets mi /\
         {x | ring_unit (adele_ring k) x /\ &1 <= inv(idele_norm k x)}
         IN measure_sets mi`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `{x | ring_unit (adele_ring (k:A ring)) x /\
         inv(idele_norm k x) < &1} =
    {x | ring_unit (adele_ring k) x /\ idele_norm k x IN {r | r > &1}} /\
    {x | ring_unit (adele_ring (k:A ring)) x /\
         &1 <= inv(idele_norm k x)} =
    {x | ring_unit (adele_ring k) x /\ idele_norm k x IN {r | r <= &1}} /\
    {x | ring_unit (adele_ring (k:A ring)) x /\ &1 <= idele_norm k x} =
    {x | ring_unit (adele_ring k) x /\ idele_norm k x IN {r | r >= &1}} /\
    {x | ring_unit (adele_ring (k:A ring)) x /\ idele_norm k x < &1} =
    {x | ring_unit (adele_ring k) x /\ idele_norm k x IN {r | r < &1}}`
  (REPEAT_TCL CONJUNCTS_THEN SUBST1_TAC) THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; real_gt; real_ge] THEN
    REPEAT CONJ_TAC THEN X_GEN_TAC `x:tgz_ad` THEN
    ASM_CASES_TAC `ring_unit (adele_ring (k:A ring)) x` THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPEC `idele_norm (k:A ring) x` REAL_INV_CUT_1) THEN
    ASM_SIMP_TAC[IDELE_NORM_POS];
    REPEAT CONJ_TAC THEN MATCH_MP_TAC IDELE_NORM_SET_MEASURABLE THEN
    ASM_REWRITE_TAC[REAL_CLOSED_HALFSPACE_GE; REAL_CLOSED_HALFSPACE_LE;
                    REAL_OPEN_HALFSPACE_LT; REAL_OPEN_HALFSPACE_GT]]);;

let ADELE_MAP_UNITS_MUL = prove
 (`!(k:A ring) w.
     number_field k /\ w IN ring_carrier(adele_ring k)
     ==> ring_1 k IN ring_carrier k /\ ~(ring_1 k = ring_0 k) /\
         ring_neg k (ring_1 k) IN ring_carrier k /\
         ~(ring_neg k (ring_1 k) = ring_0 k) /\
         ring_mul (adele_ring k) (adele_map k (ring_1 k)) w = w /\
         ring_mul (adele_ring k) (adele_map k (ring_neg k (ring_1 k))) w =
         ring_neg (adele_ring k) w`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism (k:A ring,adele_ring k) (adele_map k)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP RING_MONOMORPHISM_ADELE_MAP) THEN
    SIMP_TAC[ring_monomorphism];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    SIMP_TAC[RING_1; RING_NEG; RING_NEG_EQ_0;
             MATCH_MP RING_HOMOMORPHISM_NEG th;
             MATCH_MP RING_HOMOMORPHISM_1 th]) THEN
  ASM_SIMP_TAC[FIELD_NONTRIVIAL; NUMBER_FIELD_IMP_FIELD; RING_MUL_LID;
               RING_MUL_LNEG; RING_1]);;

let TATE_GLOBAL_FOURIER_CONSTANTS = prove
 (`!(k:A ring) (wb:num->A) m (psi:tgz_ad->complex) (f:tgz_ad->complex)
    (g:tgz_ad->complex) cf cg.
     number_field k /\
     free_basis (integer_ring,ring_of_integers k) (ring_of_int k)
       (extension_degree (subfield_generated k {},k) I) wb /\
     haar_measure (ring_additive_group(adele_ring k)) (adele_topology k) m /\
     adelic_additive_character k psi /\
     ~(!x. x IN ring_carrier(adele_ring k) ==> psi x = Cx(&1)) /\
     f IN adelic_schwartz_bruhat k /\ g IN adelic_schwartz_bruhat k /\
     (!w. w IN ring_carrier(adele_ring k)
          ==> measure_integral m
                (\v. psi(ring_neg (adele_ring k)
                           (ring_mul (adele_ring k) v w)) * f v) =
              cf * g w /\
              measure_integral m
                (\v. psi(ring_neg (adele_ring k)
                           (ring_mul (adele_ring k) v w)) * g v) =
              cg * f(ring_neg (adele_ring k) w)) /\
     ~(family_sum (ring_carrier k) (\a. f(adele_map k a)) = Cx(&0))
     ==> ~(Cx(measure_value m (adelic_box k wb)) = Cx(&0)) /\
         cf * cg = Cx(measure_value m (adelic_box k wb)) pow 2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `ar = adele_ring (k:A ring)` THEN
  SUBGOAL_THEN
   `ring_unit ar (ring_1 ar:tgz_ad) /\
    ring_inv ar (ring_1 ar:tgz_ad) = ring_1 ar /\
    idele_norm (k:A ring) (ring_1 ar) = &1 /\
    ring_0 k IN ring_carrier k /\
    (!a. a IN ring_carrier k ==> adele_map k a IN ring_carrier ar)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "ar" THEN
    ASM_SIMP_TAC[RING_UNIT_1; RING_INV_1; THSM_IDELE_NORM_1; RING_0;
                 APSB_ADELE_MAP_CARRIER];
    ALL_TAC] THEN
  (* The two theta inversions at the idele 1. *)
  MP_TAC(ISPECL
   [`k:A ring`; `wb:num->A`; `m:(tgz_ad)measure_space`;
    `psi:tgz_ad->complex`; `f:tgz_ad->complex`; `g:tgz_ad->complex`;
    `cf:complex`; `ring_1 (k:A ring)`; `ring_1 ar:tgz_ad`]
   TATE_GLOBAL_THETA_PAIR) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `wb:num->A`; `m:(tgz_ad)measure_space`;
    `psi:tgz_ad->complex`; `g:tgz_ad->complex`; `f:tgz_ad->complex`;
    `cg:complex`; `ring_neg k (ring_1 (k:A ring))`; `ring_1 ar:tgz_ad`]
   TATE_GLOBAL_THETA_PAIR) THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_1 ar:tgz_ad`] ADELE_MAP_UNITS_MUL) THEN
  ASM_REWRITE_TAC[RING_1] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!w. w IN ring_carrier ar
        ==> ring_mul ar (adele_map (k:A ring) (ring_1 k)) w = w /\
            ring_mul ar (adele_map k (ring_neg k (ring_1 k))) w =
            ring_neg ar w`
  ASSUME_TAC THENL
   [X_GEN_TAC `w:tgz_ad` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `w:tgz_ad`] ADELE_MAP_UNITS_MUL) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  (* The second inversion is used in the first by the simplifier: the sum *)
  (* X of f over k satisfies X = cf * cg * inv vol * inv vol * X.         *)
  ASM_SIMP_TAC[REAL_INV_1; COMPLEX_MUL_LID] THEN DISCH_THEN(K ALL_TAC) THEN
  (* The sum over all of k is the sum that is not 0. *)
  MP_TAC(ISPECL
   [`k:A ring`; `wb:num->A`; `m:(tgz_ad)measure_space`;
    `psi:tgz_ad->complex`; `f:tgz_ad->complex`; `ring_1 ar:tgz_ad`]
   TATE_GLOBAL_THETA_INVERSION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  DISCH_THEN(MP_TAC o SPEC `ring_0 (k:A ring)` o MATCH_MP
   (REWRITE_RULE[IMP_CONJ] APSB_USUM_DELETE_POINT)) THEN
  ASM_SIMP_TAC[RSEB_ADELE_MAP_0; RING_MUL_LZERO; RING_1] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN
   `family_sum (ring_carrier (k:A ring))
      (\a. (f:tgz_ad->complex) (ring_mul ar (adele_map k a) (ring_1 ar))) =
    family_sum (ring_carrier k) (\a. f (adele_map k a))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC APSB_USUM_EQ THEN ASM_SIMP_TAC[RING_MUL_RID]; ALL_TAC] THEN
  UNDISCH_TAC
   `~(family_sum (ring_carrier (k:A ring))
        (\a. (f:tgz_ad->complex) (adele_map k a)) = Cx(&0))` THEN
  ASM_CASES_TAC
   `Cx(measure_value m (adelic_box (k:A ring) wb)) = Cx(&0)` THEN
  ASM_REWRITE_TAC[COMPLEX_INV_0; COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO] THENL
   [CONV_TAC COMPLEX_RING; ALL_TAC] THEN
  POP_ASSUM MP_TAC THEN CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* Tate's global zeta integral: entire, with the functional equation.        *)
(* Z s = (the integral of f x * om x * |x|^s over |x| >= 1) + (cf / vol) *   *)
(* (the integral of g x * inv(om x) * |x|^(1 - s) over |x| > 1).             *)
(* ------------------------------------------------------------------------- *)

let TATE_GLOBAL_ZETA_FE = prove
 (`!(k:A ring) (wb:num->A) m mi (psi:tgz_ad->complex) (om:tgz_ad->complex)
   (f:tgz_ad->complex) (g:tgz_ad->complex) (cf:complex) (cg:complex)
   (c:real) (hh:tgz_fa->real).
     number_field k /\
     free_basis (integer_ring,ring_of_integers k) (ring_of_int k)
       (extension_degree (subfield_generated k {},k) I) wb /\
     haar_measure (ring_additive_group(adele_ring k)) (adele_topology k) m /\
     haar_measure (unit_group(adele_ring k)) (idele_topology k) mi /\
     adelic_additive_character k psi /\
     ~(!x. x IN ring_carrier(adele_ring k) ==> psi x = Cx(&1)) /\
     unitary_hecke_character k om /\
     (?u. ring_unit (adele_ring k) u /\ idele_norm k u = &1 /\
          ~(om u = Cx(&1))) /\
     f IN adelic_schwartz_bruhat k /\ g IN adelic_schwartz_bruhat k /\
     &0 < c /\ (!y. &0 <= hh y) /\
     schwartz_bruhat (finite_adele_topology (ring_of_integers k))
                     (\y. Cx(hh y)) /\
     (!x. x IN ring_carrier(adele_ring k)
          ==> norm(f x) <=
              exp(--c * sum (complex_embeddings k)
                            (\e. norm(FST x e) pow 2)) * hh(SND x) /\
              norm(g x) <=
              exp(--c * sum (complex_embeddings k)
                            (\e. norm(FST x e) pow 2)) * hh(SND x)) /\
     (!w. w IN ring_carrier(adele_ring k)
          ==> measure_integral m
                (\v. psi(ring_neg (adele_ring k)
                           (ring_mul (adele_ring k) v w)) * f v) =
              cf * g w /\
              measure_integral m
                (\v. psi(ring_neg (adele_ring k)
                           (ring_mul (adele_ring k) v w)) * g v) =
              cg * f(ring_neg (adele_ring k) w)) /\
     ~(family_sum (ring_carrier k) (\a. f(adele_map k a)) = Cx(&0))
     ==> ?Z. Z holomorphic_on (:complex) /\
             (!s. &1 < Re s
                  ==> measure_integrable mi
                        (\x. f x * om x * Cx(idele_norm k x) cpow s) /\
                      measure_integrable mi
                        (\x. g x * inv(om x) * Cx(idele_norm k x) cpow s) /\
                      Z s = measure_integral mi
                              (\x. f x * om x * Cx(idele_norm k x) cpow s) /\
                      Cx(measure_value m (adelic_box k wb)) *
                      Z(Cx(&1) - s) =
                      cf * measure_integral mi
                             (\x. g x * inv(om x) *
                                  Cx(idele_norm k x) cpow s))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `wb:num->A`; `m:(tgz_ad)measure_space`;
    `psi:tgz_ad->complex`; `f:tgz_ad->complex`; `g:tgz_ad->complex`;
    `cf:complex`; `cg:complex`] TATE_GLOBAL_FOURIER_CONSTANTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `mi:(tgz_ad)measure_space`]
    IDELE_NORM_CUT_MEASURABLE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `om:tgz_ad->complex`]
    UNITARY_HECKE_CHARACTER_INV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `(!x. x IN ring_carrier (adele_ring (k:A ring))
         ==> norm((f:tgz_ad->complex) x) <=
             exp(--c * sum (complex_embeddings k)
                           (\e. norm(FST x e) pow 2)) * hh(SND x)) /\
    (!x. x IN ring_carrier (adele_ring k)
         ==> norm((g:tgz_ad->complex) x) <=
             exp(--c * sum (complex_embeddings k)
                           (\e. norm(FST x e) pow 2)) * hh(SND x))`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!w. w IN ring_carrier (adele_ring (k:A ring))
         ==> measure_integral m
               (\v. (psi:tgz_ad->complex)
                      (ring_neg (adele_ring k)
                        (ring_mul (adele_ring k) v w)) *
                    (f:tgz_ad->complex) v) =
             cf * g(ring_mul (adele_ring k) (adele_map k (ring_1 k)) w)) /\
    (!w. w IN ring_carrier (adele_ring k)
         ==> measure_integral m
               (\v. psi(ring_neg (adele_ring k)
                          (ring_mul (adele_ring k) v w)) *
                    (g:tgz_ad->complex) v) =
             cg * f(ring_mul (adele_ring k)
                      (adele_map k (ring_neg k (ring_1 k))) w)) /\
    ring_1 k IN ring_carrier k /\ ~(ring_1 k = ring_0 k) /\
    ring_neg k (ring_1 k) IN ring_carrier k /\
    ~(ring_neg k (ring_1 k) = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `ring_0 (adele_ring (k:A ring)):tgz_ad`]
      ADELE_MAP_UNITS_MUL) THEN
    ASM_SIMP_TAC[RING_0] THEN DISCH_THEN(K ALL_TAC) THEN
    CONJ_TAC THEN X_GEN_TAC `w:tgz_ad` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `w:tgz_ad`] ADELE_MAP_UNITS_MUL) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `mi:(tgz_ad)measure_space`; `om:tgz_ad->complex`;
    `f:tgz_ad->complex`; `c:real`; `hh:tgz_fa->real`; `{r:real | &1 <= r}`]
   TATE_ZETA_UPPER_HOLOMORPHIC) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN
  ANTS_TAC THENL [SIMP_TAC[]; DISCH_THEN(LABEL_TAC "hf")] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `mi:(tgz_ad)measure_space`;
    `\x:tgz_ad. inv((om:tgz_ad->complex) x)`;
    `g:tgz_ad->complex`; `c:real`; `hh:tgz_fa->real`;
    `{r:real | inv r < &1}`]
   TATE_ZETA_UPPER_HOLOMORPHIC) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN
  ANTS_TAC THENL
   [X_GEN_TAC `r:real` THEN STRIP_TAC THEN
    MP_TAC(SPEC `r:real` REAL_INV_CUT_1) THEN ASM_REWRITE_TAC[] THEN
    ASM_REAL_ARITH_TAC;
    DISCH_THEN(LABEL_TAC "hg")] THEN
  EXISTS_TAC
   `\s. measure_integral mi
          (\x:tgz_ad. if &1 <= idele_norm (k:A ring) x
                      then (f:tgz_ad->complex) x * om x *
                           Cx(idele_norm k x) cpow s
                      else Cx(&0)) +
        cf * inv(Cx(measure_value m (adelic_box k wb))) *
        measure_integral mi
          (\x:tgz_ad. if inv(idele_norm k x) < &1
                      then (g:tgz_ad->complex) x * inv(om x) *
                           Cx(idele_norm k x) cpow (Cx(&1) - s)
                      else Cx(&0))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC HOLOMORPHIC_ON_ADD THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN REWRITE_TAC[HOLOMORPHIC_ON_CONST] THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN REWRITE_TAC[HOLOMORPHIC_ON_CONST] THEN
    MP_TAC(ISPECL
     [`\s:complex. Cx(&1) - s`;
      `\s. measure_integral mi
            (\x:tgz_ad. if inv(idele_norm (k:A ring) x) < &1
                        then (g:tgz_ad->complex) x * inv(om x) *
                             Cx(idele_norm k x) cpow s
                        else Cx(&0))`;
      `(:complex)`] HOLOMORPHIC_ON_COMPOSE) THEN
    REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC HOLOMORPHIC_ON_SUB THEN
      REWRITE_TAC[HOLOMORPHIC_ON_CONST; HOLOMORPHIC_ON_ID];
      MATCH_MP_TAC HOLOMORPHIC_ON_SUBSET THEN EXISTS_TAC `(:complex)` THEN
      ASM_REWRITE_TAC[SUBSET_UNIV]];
    ALL_TAC] THEN
  X_GEN_TAC `s:complex` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  REWRITE_TAC[COMPLEX_RING `Cx(&1) - (Cx(&1) - s) = s`] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `mi:(tgz_ad)measure_space`; `om:tgz_ad->complex`;
    `f:tgz_ad->complex`; `c:real`; `hh:tgz_fa->real`; `{r:real | &1 <= r}`;
    `s:complex`] TATE_ZETA_UPPER_INTEGRABLE) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN
  ANTS_TAC THENL [SIMP_TAC[]; DISCH_THEN(LABEL_TAC "i1")] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `wb:num->A`; `m:(tgz_ad)measure_space`;
    `mi:(tgz_ad)measure_space`; `psi:tgz_ad->complex`;
    `om:tgz_ad->complex`; `f:tgz_ad->complex`; `g:tgz_ad->complex`;
    `cf:complex`; `ring_1 (k:A ring)`; `c:real`; `hh:tgz_fa->real`;
    `{r:real | r < &1}`; `s:complex`] TATE_ZETA_LOWER) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [ASM_SMT_TAC[]; REAL_ARITH_TAC];
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "i3") (LABEL_TAC "e3"))] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `mi:(tgz_ad)measure_space`;
    `\x:tgz_ad. inv((om:tgz_ad->complex) x)`;
    `g:tgz_ad->complex`; `c:real`; `hh:tgz_fa->real`;
    `{r:real | inv r < &1}`; `s:complex`] TATE_ZETA_UPPER_INTEGRABLE) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN
  ANTS_TAC THENL
   [X_GEN_TAC `r:real` THEN STRIP_TAC THEN
    MP_TAC(SPEC `r:real` REAL_INV_CUT_1) THEN ASM_REWRITE_TAC[] THEN
    ASM_REAL_ARITH_TAC;
    DISCH_THEN(LABEL_TAC "i2")] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `wb:num->A`; `m:(tgz_ad)measure_space`;
    `mi:(tgz_ad)measure_space`; `psi:tgz_ad->complex`;
    `\x:tgz_ad. inv((om:tgz_ad->complex) x)`;
    `g:tgz_ad->complex`; `f:tgz_ad->complex`;
    `cg:complex`; `ring_neg k (ring_1 (k:A ring))`; `c:real`;
    `hh:tgz_fa->real`; `{r:real | &1 <= inv r}`; `s:complex`]
   TATE_ZETA_LOWER) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM; REAL_INV_INV; COMPLEX_INV_INV;
                  COMPLEX_INV_EQ_1] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[];
      ASM_SIMP_TAC[];
      X_GEN_TAC `r:real` THEN STRIP_TAC THEN
      MP_TAC(SPEC `r:real` REAL_INV_CUT_1) THEN ASM_REWRITE_TAC[] THEN
      ASM_REAL_ARITH_TAC];
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "i4") (LABEL_TAC "e4"))] THEN
  (* The two integrands are the sums of their two parts. *)
  MP_TAC(ISPECL
   [`mi:(tgz_ad)measure_space`;
    `\x:tgz_ad. if &1 <= idele_norm (k:A ring) x
                then (f:tgz_ad->complex) x * om x *
                     Cx(idele_norm k x) cpow s
                else Cx(&0)`;
    `\x:tgz_ad. if idele_norm (k:A ring) x < &1
                then (f:tgz_ad->complex) x * om x *
                     Cx(idele_norm k x) cpow s
                else Cx(&0)`] MEASURE_INTEGRAL_ADD) THEN
  MP_TAC(ISPECL
   [`mi:(tgz_ad)measure_space`;
    `\x:tgz_ad. if inv(idele_norm (k:A ring) x) < &1
                then (g:tgz_ad->complex) x * inv(om x) *
                     Cx(idele_norm k x) cpow s
                else Cx(&0)`;
    `\x:tgz_ad. if &1 <= inv(idele_norm (k:A ring) x)
                then (g:tgz_ad->complex) x * inv(om x) *
                     Cx(idele_norm k x) cpow s
                else Cx(&0)`] MEASURE_INTEGRAL_ADD) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(\x:tgz_ad. (if inv(idele_norm (k:A ring) x) < &1
                 then (g:tgz_ad->complex) x * inv(om x) *
                      Cx(idele_norm k x) cpow s
                 else Cx(&0)) +
                (if &1 <= inv(idele_norm k x)
                 then g x * inv(om x) * Cx(idele_norm k x) cpow s
                 else Cx(&0))) =
    (\x. g x * inv(om x) * Cx(idele_norm k x) cpow s) /\
    (\x:tgz_ad. (if &1 <= idele_norm (k:A ring) x
                 then (f:tgz_ad->complex) x * om x *
                      Cx(idele_norm k x) cpow s
                 else Cx(&0)) +
                (if idele_norm k x < &1
                 then f x * om x * Cx(idele_norm k x) cpow s
                 else Cx(&0))) =
    (\x. f x * om x * Cx(idele_norm k x) cpow s)`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [REWRITE_TAC[FUN_EQ_THM; GSYM REAL_NOT_LT] THEN
    CONJ_TAC THEN X_GEN_TAC `x:tgz_ad` THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC
   `cf * cg = Cx(measure_value m (adelic_box (k:A ring) wb)) pow 2` THEN
  UNDISCH_TAC
   `~(Cx(measure_value m (adelic_box (k:A ring) wb)) = Cx(&0))` THEN
  CONV_TAC COMPLEX_FIELD);;

remove_type_abbrev "tgz_ad";;
remove_type_abbrev "tgz_fa";;

the_interface := tateglobal_zeta_saved_interface;;
type_invention_error := tateglobal_zeta_saved_tie;;
