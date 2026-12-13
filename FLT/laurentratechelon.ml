(* ========================================================================== *)
(* q-integral echelon bases of finite Q-independent sets of Laurent series   *)
(* over Q (the node-localized coefficient descent).                          *)
(*                                                                            *)
(* Laurent series over Q are laurent_field rational_field                    *)
(* (FLT/laurentfield.ml) with the constants laurent_const rational_field     *)
(* (FLT/modcurve_laurent.ml); q-integral means in rat_localized_at           *)
(* rational_field q (FLT/qbar.ml); Q-independence is ring_independent over   *)
(* laurent_const (Library/fieldtheory.ml).                                   *)
(*                                                                            *)
(* Six general lemmas; no new definitions, overloads or infix. Local copies: *)
(* the rational forms of the coefficient of a constant multiple and of a     *)
(* difference. Numeral priority: real, pinned after the needs;               *)
(* prioritize_real at the end, then the interface is restored.               *)
(* ========================================================================== *)

needs "Library/binomial.ml";;
needs "Library/iter.ml";;
needs "Library/prime.ml";;
needs "Library/pocklington.ml";;
needs "Library/wo.ml";;
needs "Library/card.ml";;
needs "Library/ringtheory.ml";;
needs "Library/matroids.ml";;
needs "Library/permutations.ml";;
needs "Library/ring_det.ml";;
needs "Library/fieldtheory.ml";;
needs "Library/integer.ml";;
needs "Library/isum.ml";;
needs "Library/products.ml";;
needs "Library/multiplicative.ml";;
needs "Library/primitive.ml";;
needs "Library/frag.ml";;
needs "Library/grouptheory.ml";;
needs "EC/misc.ml";;
needs "EC/weierstrass.ml";;
needs "Library/floor.ml";;
needs "ANT/algmisc.ml";;
needs "ANT/ufd.ml";;
needs "ANT/integral.ml";;
needs "ANT/integral_primes.ml";;
needs "ANT/ideal_arith.ml";;
needs "ANT/hensel.ml";;
needs "ANT/dedekind.ml";;
needs "ANT/dedekind_struct.ml";;
needs "ANT/dedekind_local.ml";;
needs "ANT/dedekind_valuation.ml";;
needs "ANT/valuation_ring.ml";;
needs "ANT/ideal_norm.ml";;
needs "Library/ring_groups.ml";;
needs "Library/symmetric_group.ml";;
needs "Library/galois.ml";;
needs "Library/finite_fields.ml";;
needs "ANT/ideal_euler.ml";;
needs "ANT/dedekind_absolute.ml";;
needs "ANT/zlattice.ml";;
needs "ANT/linear_forms.ml";;
needs "ANT/hermite_inequality.ml";;
needs "ANT/numfield.ml";;
needs "ANT/dedekind_extension.ml";;
needs "ANT/ring_of_integers.ml";;
needs "ANT/norm_index.ml";;
needs "ANT/classgroup.ml";;
needs "ANT/nf_valuation.ml";;
needs "ANT/classgroup_group.ml";;
needs "ANT/fractional_ideals.ml";;
needs "ANT/dedekind_criteria.ml";;
needs "ANT/prime_split.ml";;
needs "ANT/discriminant.ml";;
needs "ANT/power_basis.ml";;
needs "ANT/trace_form.ml";;
needs "ANT/finite_field_trace.ml";;
needs "ANT/ramification.ml";;
needs "ANT/relative_split.ml";;
needs "ANT/relative_degree.ml";;
needs "ANT/integrality.ml";;
needs "ANT/different.ml";;
needs "ANT/dedekind_kummer.ml";;
needs "ANT/power_basis_index.ml";;
needs "ANT/different_extension.ml";;
needs "ANT/different_exponent.ml";;
needs "ANT/eisenstein.ml";;
needs "ANT/quadratic.ml";;
needs "ANT/quadratic_split.ml";;
needs "ANT/splitting_types.ml";;
needs "ANT/decomposition.ml";;
needs "ANT/nf_decomposition.ml";;
needs "ANT/decomposition_field.ml";;
needs "ANT/conjugate_ideals.ml";;
needs "ANT/quadratic_ideals.ml";;
needs "ANT/split_primes.ml";;
needs "ANT/ideal_norm_extension.ml";;
needs "ANT/discriminant_extension.ml";;
needs "ANT/class_group_maps.ml";;
needs "ANT/s_integers.ml";;
needs "ANT/unramified_outside.ml";;
needs "ANT/valuation_residue.ml";;
needs "ANT/fingen_group.ml";;
needs "ANT/cyclotomic_poly.ml";;
needs "ANT/cyclotomic_field.ml";;
needs "ANT/cyclotomic_integers.ml";;
needs "ANT/cyclotomic_split.ml";;
needs "Library/modmul_group.ml";;
needs "Library/cyclotomic.ml";;
needs "ANT/cyclotomic_galois.ml";;
needs "ANT/cyclotomic_frobenius.ml";;
needs "ANT/cyclotomic_subfields.ml";;
needs "ANT/cyclotomic_subfield_split.ml";;
needs "Library/jacobi.ml";;
needs "ANT/gauss_sum.ml";;
needs "ANT/cyclotomic_quadratic_split.ml";;
needs "Multivariate/misc.ml";;
needs "Multivariate/metric.ml";;
needs "Multivariate/homology.ml";;
needs "Multivariate/vectors.ml";;
needs "Multivariate/determinants.ml";;
needs "Multivariate/topology.ml";;
needs "Multivariate/convex.ml";;
needs "Multivariate/paths.ml";;
needs "Multivariate/polytope.ml";;
needs "Multivariate/degree.ml";;
needs "Multivariate/derivatives.ml";;
needs "Multivariate/integration.ml";;
needs "Multivariate/measure.ml";;
needs "Multivariate/complex_algebra.ml";;
needs "Multivariate/complexes.ml";;
needs "Multivariate/canal.ml";;
needs "Multivariate/transcendentals.ml";;
needs "Multivariate/realanalysis.ml";;
needs "Multivariate/moretop.ml";;
needs "Multivariate/cauchy.ml";;
needs "Multivariate/complex_ring.ml";;
needs "Multivariate/complex_field.ml";;
needs "ANT/complex_embeddings.ml";;
needs "ANT/complex_conjugation.ml";;
needs "ANT/cyclotomic_character.ml";;
needs "ANT/sunits.ml";;
needs "ANT/infinite_places.ml";;
needs "ANT/minkowski_theory.ml";;
needs "ANT/inertia_generators.ml";;
needs "ANT/discriminant_compositum.ml";;
needs "ANT/hermite.ml";;
needs "ANT/unit_theorem.ml";;
needs "ANT/regulator.ml";;
needs "ANT/roots_of_unity.ml";;
needs "ANT/quadratic_units.ml";;
needs "ANT/stickelberger.ml";;
needs "ANT/product_formula.ml";;
needs "ANT/sunit_rank.ml";;
needs "ANT/valuation_rank_one.ml";;
needs "ANT/absolute_values.ml";;
needs "ANT/places.ml";;
needs "ANT/ramification_groups.ml";;
needs "ANT/power_basis_extension.ml";;
needs "ANT/hilbert_formula.ml";;
needs "ANT/dedekind_zeta.ml";;
needs "ANT/frobenius_density.ml";;
needs "ANT/make.ml";;
needs "Multivariate/profinite_groups.ml";;
needs "Multivariate/infinite_galois.ml";;
needs "Library/modules.ml";;
needs "Library/matrix_groups.ml";;
needs "Library/tensor.ml";;
needs "Algebra/localization.ml";;
needs "Algebra/algebras.ml";;
needs "Algebra/primes.ml";;
needs "Algebra/completion.ml";;
needs "Library/vectorspaces.ml";;
needs "Algebra/primary.ml";;
needs "Algebra/artinian.ml";;
needs "Algebra/kahler.ml";;
needs "Library/group_cohomology.ml";;
needs "Library/pidmodules.ml";;
needs "Library/linear_algebra.ml";;
needs "Library/representations.ml";;
needs "Library/rational_field.ml";;
needs "Elliptic/elliptic_base.ml";;
needs "Elliptic/algebra.ml";;
needs "Elliptic/ecgroup.ml";;
needs "Elliptic/polytop.ml";;
needs "Elliptic/ratheight.ml";;
needs "Elliptic/echeight.ml";;
needs "Elliptic/ecmorph.ml";;
needs "Elliptic/hasse.ml";;
needs "Elliptic/eccomp.ml";;
needs "Elliptic/ecend.ml";;
needs "Elliptic/qheight.ml";;
needs "Elliptic/ecqheight.ml";;
needs "Elliptic/canheight.ml";;
needs "Elliptic/ectors.ml";;
needs "Elliptic/ecweil.ml";;
needs "Elliptic/ecdivisor.ml";;
needs "Algebra/integral.ml";;
needs "Algebra/nullstellensatz.ml";;
needs "FLT/laurentfield.ml";;
needs "FLT/modcurve_laurent.ml";;
needs "FLT/qbar.ml";;
needs "FLT/modcurve_basechangefix.ml";;

let laurentratechelon_saved_interface = !the_interface;;

prioritize_real();;

(* -------------------------------------------------------------------------- *)
(* q-adic pivots. RAT_LOCALIZED_AT_EXISTS_DIV_PRIME_POW_NOT_IN: a nonzero    *)
(* element of the localization of Z at the prime q stops being q-integral    *)
(* after division by a large power of q.                                     *)
(* RAT_LOCALIZED_AT_INV_IN_OF_DIV_PRIME_NOT_IN: a q-integral u with u / q not *)
(* q-integral is a unit there. LAURENT_RAT_LOCALIZED_MIN_COEFF: a nonzero     *)
(* Laurent series over Q with q-integral coefficients has a coefficient of    *)
(* minimal q-valuation: every coefficient divided by it is q-integral.        *)
(* -------------------------------------------------------------------------- *)
let RAT_LOCALIZED_AT_EXISTS_DIV_PRIME_POW_NOT_IN = prove
 (`!q c. prime q /\ c IN rat_localized_at rational_field q /\ ~(c = &0)
         ==> ?k. ~(c / &q pow k IN rat_localized_at rational_field q)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[rat_localized_at; IN_ELIM_THM; RATIONAL_FIELD_OF_INT] THEN
  SIMP_TAC[RATIONAL_FIELD_OPS; RATIONAL_INTEGER; INTEGER_REAL_OF_INT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
    (X_CHOOSE_THEN `a:int` (X_CHOOSE_THEN `b:int` STRIP_ASSUME_TAC))
    ASSUME_TAC)) THEN
  EXISTS_TAC `num_of_int(abs a)` THEN
  REWRITE_TAC[NOT_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`a':int`; `b':int`] THEN STRIP_TAC THEN
  ABBREV_TAC `K = num_of_int(abs a)` THEN
  SUBGOAL_THEN `~(b:int = &0) /\ ~(b':int = &0)` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `(&q:int) divides &0` ASSUME_TAC THENL
     [REWRITE_TAC[int_divides] THEN EXISTS_TAC `&0:int` THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    CONJ_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ASSUME `(&q:int) divides &0`]) THEN
    FIRST_ASSUM CONTR_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(a:int = &0)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~(c:real = &0)` THEN
    ASM_REWRITE_TAC[int_of_num_th; real_div; REAL_MUL_LZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN `(a:int) * b' = a' * b * &q pow K` ASSUME_TAC THENL
   [REWRITE_TAC[int_eq; int_mul_th; int_pow_th; int_of_num_th] THEN
    UNDISCH_TAC `c / &q pow K = real_of_int a' / real_of_int b'` THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `~(real_of_int b = &0) /\ ~(real_of_int b' = &0) /\
                  ~(&q pow K = &0:real)` MP_TAC THENL
     [ASM_REWRITE_TAC[GSYM int_of_num_th; GSYM int_eq; REAL_POW_EQ_0;
                      REAL_OF_NUM_EQ] THEN
      ASM_MESON_TAC[PRIME_IMP_NZ];
      CONV_TAC REAL_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN `((&q:int) pow K) divides (b' * a)` MP_TAC THENL
   [REWRITE_TAC[int_divides] THEN EXISTS_TAC `a' * b:int` THEN
    POP_ASSUM MP_TAC THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ] INT_COPRIME_DIVPROD))
    THEN
  ANTS_TAC THENL
   [REWRITE_TAC[INT_COPRIME_LPOW] THEN DISJ1_TAC THEN
    ASM_SIMP_TAC[INT_PRIME_COPRIME_EQ; INT_PRIME];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP INT_DIVIDES_LE) THEN
  ASM_REWRITE_TAC[INT_ABS_POW; INT_ABS_NUM; INT_OF_NUM_POW] THEN
  SUBGOAL_THEN `abs(a:int) = &K` SUBST1_TAC THENL
   [EXPAND_TAC "K" THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC INT_OF_NUM_OF_INT THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[INT_OF_NUM_LE; NOT_LE] THEN
  MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `2 EXP K` THEN
  REWRITE_TAC[LT_POW2_REFL; EXP_MONO_LE] THEN
  ASM_MESON_TAC[PRIME_GE_2]);;

let RAT_LOCALIZED_AT_INV_IN_OF_DIV_PRIME_NOT_IN = prove
 (`!q u. prime q /\ u IN rat_localized_at rational_field q /\
         ~(u / &q IN rat_localized_at rational_field q)
         ==> inv u IN rat_localized_at rational_field q`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[rat_localized_at; IN_ELIM_THM; RATIONAL_FIELD_OF_INT] THEN
  SIMP_TAC[RATIONAL_FIELD_OPS; RATIONAL_INTEGER; INTEGER_REAL_OF_INT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
    (X_CHOOSE_THEN `a:int` (X_CHOOSE_THEN `b:int` STRIP_ASSUME_TAC))
    ASSUME_TAC)) THEN
  SUBGOAL_THEN `~(b:int = &0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `~((&q:int) divides &0)` THEN REWRITE_TAC[] THEN
    REWRITE_TAC[int_divides] THEN EXISTS_TAC `&0:int` THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~((&q:int) divides a)` ASSUME_TAC THENL
   [REWRITE_TAC[int_divides] THEN DISCH_THEN(X_CHOOSE_TAC `d:int`) THEN
    UNDISCH_TAC `~(?a b. ~((&q:int) divides b) /\
                         u / &q = real_of_int a / real_of_int b)` THEN
    REWRITE_TAC[] THEN MAP_EVERY EXISTS_TAC [`d:int`; `b:int`] THEN
    ASM_REWRITE_TAC[int_mul_th; int_of_num_th] THEN
    SUBGOAL_THEN `~(&q = &0:real) /\ ~(real_of_int b = &0)` MP_TAC THENL
     [REWRITE_TAC[REAL_OF_NUM_EQ; GSYM int_of_num_th; GSYM int_eq] THEN
      ASM_MESON_TAC[PRIME_IMP_NZ];
      CONV_TAC REAL_FIELD];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`b:int`; `a:int`] THEN
  ASM_REWRITE_TAC[REAL_INV_DIV]);;

let LAURENT_RAT_LOCALIZED_MIN_COEFF = prove
 (`!q x. prime q /\ x IN ring_carrier(laurent_field rational_field) /\
         ~(x = ring_0(laurent_field rational_field)) /\
         (!m. laurent_coeff rational_field m x IN
              rat_localized_at rational_field q)
         ==> ?i. ~(laurent_coeff rational_field i x = &0) /\
                 !m. ring_div rational_field (laurent_coeff rational_field m x)
                       (laurent_coeff rational_field i x) IN
                     rat_localized_at rational_field q`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`rational_field`; `q:num`] RAT_LOCALIZED_AT_DVR) THEN
  REWRITE_TAC[FIELD_RATIONAL_FIELD;
    (REWRITE_RULE[] (prove(`ring_char rational_field = 0`,
    REWRITE_TAC[RING_CHAR_EQ_0; RATIONAL_FIELD_OPS; RATIONAL_FIELD_CLAUSES;
                REAL_OF_NUM_EQ])))] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  REWRITE_TAC[subring_of; RATIONAL_FIELD_CLAUSES] THEN STRIP_TAC THEN
  SUBGOAL_THEN `?i0. ~(laurent_coeff rational_field i0 x = &0)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM NOT_FORALL_THM] THEN DISCH_TAC THEN
    UNDISCH_TAC `~(x = ring_0(laurent_field rational_field))` THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC(ISPEC `rational_field` LAURENT_COEFF_EQ)
      THEN
    ASM_SIMP_TAC[LRF_COEFF_0; FIELD_RATIONAL_FIELD; RING_0;
                 RATIONAL_FIELD_CLAUSES];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?k m. ~(laurent_coeff rational_field m x = &0) /\
          ~(laurent_coeff rational_field m x / &q pow (k + 1) IN
            rat_localized_at rational_field q)`
  MP_TAC THENL
   [MP_TAC(SPECL [`q:num`; `laurent_coeff rational_field i0 x`]
     RAT_LOCALIZED_AT_EXISTS_DIV_PRIME_POW_NOT_IN) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `k:num`) THEN
    ASM_CASES_TAC `k = 0` THENL
     [UNDISCH_TAC `~(laurent_coeff rational_field i0 x / &q pow k IN
                     rat_localized_at rational_field q)` THEN
      ASM_REWRITE_TAC[real_pow; REAL_DIV_1];
      MAP_EVERY EXISTS_TAC [`k - 1`; `i0:int`] THEN
      ASM_SIMP_TAC[ARITH_RULE `~(k = 0) ==> k - 1 + 1 = k`]];
    ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [num_WOP] THEN
  DISCH_THEN(X_CHOOSE_THEN `k0:num` (CONJUNCTS_THEN2
    (X_CHOOSE_THEN `m0:int` STRIP_ASSUME_TAC) ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `!m. laurent_coeff rational_field m x / &q pow k0 IN
        rat_localized_at rational_field q`
  ASSUME_TAC THENL
   [X_GEN_TAC `m:int` THEN
    ASM_CASES_TAC `laurent_coeff rational_field m x = &0` THENL
     [ASM_REWRITE_TAC[real_div; REAL_MUL_LZERO]; ALL_TAC] THEN
    ASM_CASES_TAC `k0 = 0` THENL
     [ASM_REWRITE_TAC[real_pow; REAL_DIV_1]; ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o SPEC `k0 - 1`) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[NOT_EXISTS_THM] THEN DISCH_THEN(MP_TAC o SPEC `m:int`) THEN
    ASM_SIMP_TAC[ARITH_RULE `~(k0 = 0) ==> k0 - 1 + 1 = k0`];
    ALL_TAC] THEN
  EXISTS_TAC `m0:int` THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `m:int` THEN
  MP_TAC(SPECL [`q:num`; `laurent_coeff rational_field m0 x / &q pow k0`]
    RAT_LOCALIZED_AT_INV_IN_OF_DIV_PRIME_NOT_IN) THEN
  ASM_REWRITE_TAC[real_div; GSYM REAL_MUL_ASSOC; GSYM REAL_INV_MUL] THEN
  REWRITE_TAC[GSYM(REWRITE_RULE[REAL_POW_1]
    (SPECL [`&q:real`; `k0:num`; `1`] REAL_POW_ADD))] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[real_div]) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `rational(laurent_coeff rational_field m0 x)` ASSUME_TAC THENL
   [MP_TAC(ISPEC `laurent_coeff rational_field m0 x` (REWRITE_RULE[SUBSET]
      (ASSUME `rat_localized_at rational_field q SUBSET {x | rational x}`)))
        THEN
    ASM_REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RATIONAL_FIELD_OPS; real_div] THEN
  SUBGOAL_THEN
   `laurent_coeff rational_field m x * inv(laurent_coeff rational_field m0 x) =
    (laurent_coeff rational_field m x * inv(&q pow k0)) *
    inv(laurent_coeff rational_field m0 x * inv(&q pow k0))`
  SUBST1_TAC THENL
   [UNDISCH_TAC `~(laurent_coeff rational_field m0 x = &0)` THEN
    SUBGOAL_THEN `~(&q pow k0 = &0:real)` MP_TAC THENL
     [ASM_SIMP_TAC[REAL_POW_EQ_0; REAL_OF_NUM_EQ; PRIME_IMP_NZ]; ALL_TAC] THEN
    CONV_TAC REAL_FIELD;
    MATCH_MP_TAC(ASSUME `!(x:real) (y:real). x IN rat_localized_at
      rational_field q /\
                               y IN rat_localized_at rational_field q
                               ==> x * y IN rat_localized_at rational_field
                                 q`) THEN
    ASM_REWRITE_TAC[]]);;

(* -------------------------------------------------------------------------- *)
(* LAURENT_COEFF_PIVOT_SUM: over any field k, for Laurent series e j (j < n) *)
(* with pivot indices kappa i, laurent_coeff k (kappa i) (e j) = delta_ij,   *)
(* the kappa i coefficient of the sum of laurent_const k (c j) * e j is c i. *)
(* -------------------------------------------------------------------------- *)
let LAURENT_COEFF_PIVOT_SUM = prove
 (`!(k:A ring) n (kappa:num->int)
    (e:num->((1->num)->A)#((1->num)->A)->bool) c i.
     field k /\
     (!j. j < n ==> e j IN ring_carrier(laurent_field k)) /\
     (!i j. i < n /\ j < n
            ==> laurent_coeff k (kappa i) (e j) =
                if i = j then ring_1 k else ring_0 k) /\
     (!j. j < n ==> c j IN ring_carrier k) /\ i < n
     ==> laurent_coeff k (kappa i)
           (ring_sum (laurent_field k) {j | j < n}
              (\j. ring_mul (laurent_field k) (laurent_const k (c j))
                     (e j))) = c i`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LAURENT_CONST) THEN
  W(MP_TAC o PART_MATCH (lhs o rand) LAURENT_COEFF_SUM_FINITE o lhs o snd) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; RING_MUL] THEN
  DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC `ring_sum k {j | j < n} (\j. if j = i then (c:num->A) i
                                          else ring_0 k)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[LAURENT_COEFF_CONST_MUL_FIELD] THEN
    ASM_CASES_TAC `i:num = j` THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[RING_MUL_RID; RING_MUL_RZERO] THEN
    COND_CASES_TAC THEN ASM_MESON_TAC[];
    REWRITE_TAC[RING_SUM_DELTA; IN_ELIM_THM] THEN ASM_SIMP_TAC[]]);;

(* -------------------------------------------------------------------------- *)
(* LAURENT_SPAN_PIVOT_REP: for such a family, every z in the k-span of the e *)
(* j is the sum of laurent_const k (laurent_coeff k (kappa j)                *)
(* z) * e j.                                                                  *)
(* -------------------------------------------------------------------------- *)
let LAURENT_SPAN_PIVOT_REP = prove
 (`!(k:A ring) n (kappa:num->int)
    (e:num->((1->num)->A)#((1->num)->A)->bool) z.
     field k /\
     (!j. j < n ==> e j IN ring_carrier(laurent_field k)) /\
     (!i j. i < n /\ j < n
            ==> laurent_coeff k (kappa i) (e j) =
                if i = j then ring_1 k else ring_0 k) /\
     z IN ring_span (k,laurent_field k) (laurent_const k)
            (IMAGE e {j | j < (n:num)})
     ==> z = ring_sum (laurent_field k) {j | j < (n:num)}
               (\j. ring_mul (laurent_field k)
                      (laurent_const k (laurent_coeff k (kappa j) z))
                      (e j))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LAURENT_CONST) THEN
  SUBGOAL_THEN `!i j. i < n /\ j < n /\
                      (e:num->((1->num)->A)#((1->num)->A)->bool) i = e j
                      ==> i = j` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
    DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPECL [`i:num`; `j:num`]) THEN
    FIRST_ASSUM(MP_TAC o SPECL [`i:num`; `i:num`]) THEN
    ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  UNDISCH_TAC `z IN ring_span (k,laurent_field k) (laurent_const k)
                 (IMAGE (e:num->((1->num)->A)#((1->num)->A)->bool)
                    {j | j < (n:num)})` THEN
  MP_TAC(ISPECL [`laurent_const (k:A ring)`; `k:A ring`; `laurent_field(k:A
    ring)`;
    `IMAGE (e:num->((1->num)->A)#((1->num)->A)->bool) {j | j < (n:num)}`]
    RING_SPAN_FINITE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG_LT; SUBSET; FORALL_IN_IMAGE;
                 IN_ELIM_THM];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[IN_ELIM_THM; FORALL_IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:(((1->num)->A)#((1->num)->A)->bool)->A`
    (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  MP_TAC(ISPECL [`laurent_field(k:A ring)`;
    `e:num->((1->num)->A)#((1->num)->A)->bool`;
    `\x. ring_mul (laurent_field k) (laurent_const k
           ((c:(((1->num)->A)#((1->num)->A)->bool)->A) x)) x`;
    `{j:num | j < n}`] RING_SUM_IMAGE) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN ASM_MESON_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[o_DEF] THEN MATCH_MP_TAC RING_SUM_EQ THEN
  X_GEN_TAC `i:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `n:num`; `kappa:num->int`;
    `e:num->((1->num)->A)#((1->num)->A)->bool`;
    `\j. (c:(((1->num)->A)#((1->num)->A)->bool)->A)
           ((e:num->((1->num)->A)#((1->num)->A)->bool) j)`;
    `i:num`] LAURENT_COEFF_PIVOT_SUM) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[IN_ELIM_THM]) THEN
  ASM_SIMP_TAC[]);;

(* -------------------------------------------------------------------------- *)
(* LAURENT_RAT_LOCALIZED_ECHELON: a finite Q-independent set Y of Laurent    *)
(* series over Q with q-integral coefficients has a q-integral echelon       *)
(* basis: e j (j < CARD Y) in the span of Y with q-integral coefficients and *)
(* pivots kappa i (coefficient kappa i of e j is delta_ij), and every y in Y *)
(* is the sum of laurent_const (laurent_coeff (kappa j) y) * e j. Induction  *)
(* on Y: the new element minus its expansion is nonzero by independence, its *)
(* pivot is a coefficient of minimal q-valuation                             *)
(* (LAURENT_RAT_LOCALIZED_MIN_COEFF), and elimination keeps q-integrality.   *)
(* -------------------------------------------------------------------------- *)
let LAURENT_RAT_LOCALIZED_ECHELON = prove
 (`!q Y. prime q /\ FINITE Y /\
         ring_independent (rational_field,laurent_field rational_field)
           (laurent_const rational_field) Y /\
         (!y m. y IN Y
                ==> laurent_coeff rational_field m y IN
                    rat_localized_at rational_field q)
         ==> ?kappa e.
               (!j. j < CARD Y
                    ==> e j IN ring_span
                                 (rational_field,laurent_field rational_field)
                                 (laurent_const rational_field) Y /\
                        !m. laurent_coeff rational_field m (e j) IN
                            rat_localized_at rational_field q) /\
               (!i j. i < CARD Y /\ j < CARD Y
                      ==> laurent_coeff rational_field (kappa i) (e j) =
                          (if i = j then &1 else &0)) /\
               (!y. y IN Y
                    ==> y = ring_sum (laurent_field rational_field)
                              {j | j < CARD Y}
                              (\j. ring_mul (laurent_field rational_field)
                                     (laurent_const rational_field
                                       (laurent_coeff rational_field
                                          (kappa j) y))
                                     (e j)))`,
  X_GEN_TAC `q:num` THEN ASM_CASES_TAC `prime q` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`rational_field`; `q:num`] RAT_LOCALIZED_AT_DVR) THEN
  ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD;
    (REWRITE_RULE[] (prove(`ring_char rational_field = 0`,
    REWRITE_TAC[RING_CHAR_EQ_0; RATIONAL_FIELD_OPS; RATIONAL_FIELD_CLAUSES;
                REAL_OF_NUM_EQ])))] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN MP_TAC th) THEN
  REWRITE_TAC[subring_of; RATIONAL_FIELD_CLAUSES] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!(a:real) (b:real) (c:real). a IN rat_localized_at rational_field q /\
            b IN rat_localized_at rational_field q /\
            c IN rat_localized_at rational_field q
            ==> a - b * c IN rat_localized_at rational_field q`
  ASSUME_TAC THENL [REWRITE_TAC[real_sub] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPEC `rational_field` LAURENT_CONST) THEN
  REWRITE_TAC[FIELD_RATIONAL_FIELD; RATIONAL_FIELD_CLAUSES; IN_ELIM_THM] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!z m. z IN ring_carrier(laurent_field rational_field)
          ==> rational(laurent_coeff rational_field m z)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`rational_field`;
      `z:(((1->num)->real)#((1->num)->real)->bool)`; `m:int`]
      LAURENT_COEFF_IN_CARRIER) THEN
    ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD; RATIONAL_FIELD_CLAUSES;
                    IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c z m. rational c /\ z IN ring_carrier(laurent_field rational_field)
            ==> laurent_coeff rational_field m
                  (ring_mul (laurent_field rational_field)
                     (laurent_const rational_field c) z) =
                c * laurent_coeff rational_field m z`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`rational_field`; `c:real`;
      `z:(((1->num)->real)#((1->num)->real)->bool)`; `m:int`]
      LAURENT_COEFF_CONST_MUL_FIELD) THEN
    ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD; RATIONAL_FIELD_CLAUSES;
                    IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a b m. a IN ring_carrier(laurent_field rational_field) /\
            b IN ring_carrier(laurent_field rational_field)
            ==> laurent_coeff rational_field m
                  (ring_sub (laurent_field rational_field) a b) =
                laurent_coeff rational_field m a -
                laurent_coeff rational_field m b`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[ring_sub] THEN
    ASM_SIMP_TAC[LAURENT_COEFF_ADD; LAURENT_COEFF_NEG; RING_NEG;
                 FIELD_RATIONAL_FIELD] THEN
    REWRITE_TAC[RATIONAL_FIELD_CLAUSES; real_sub];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!Y. FINITE Y
        ==> ring_independent (rational_field,laurent_field rational_field)
              (laurent_const rational_field) Y /\
            (!y m. y IN Y
                   ==> laurent_coeff rational_field m y IN
                       rat_localized_at rational_field q)
            ==> ?kappa e.
                  (!j. j < CARD Y
                       ==> e j IN ring_span
                             (rational_field,laurent_field rational_field)
                             (laurent_const rational_field) Y /\
                           !m. laurent_coeff rational_field m (e j) IN
                               rat_localized_at rational_field q) /\
                  (!i j. i < CARD Y /\ j < CARD Y
                         ==> laurent_coeff rational_field (kappa i) (e j) =
                             (if i = j then &1 else &0)) /\
                  Y SUBSET
                  ring_span (rational_field,laurent_field rational_field)
                    (laurent_const rational_field) (IMAGE e {j | j < CARD Y})`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
     [REWRITE_TAC[CARD_CLAUSES; LT; EMPTY_SUBSET] THEN MESON_TAC[];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`y:(((1->num)->real)#((1->num)->real)->bool)`;
      `Y0:(((1->num)->real)#((1->num)->real)->bool)->bool`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
    ASM_SIMP_TAC[CARD_CLAUSES] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!m. laurent_coeff rational_field m y IN rat_localized_at rational_field q`
    ASSUME_TAC THENL [ASM_SMT_TAC[IN_INSERT]; ALL_TAC] THEN
    SUBGOAL_THEN
     `y IN ring_carrier(laurent_field rational_field) /\
      Y0 SUBSET ring_carrier(laurent_field rational_field)`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[GSYM INSERT_SUBSET] THEN
      ASM_SMT_TAC[RING_INDEPENDENT_IMP_SUBSET];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`laurent_const rational_field`; `rational_field`;
      `laurent_field rational_field`;
        `Y0:(((1->num)->real)#((1->num)->real)->bool)->bool`;
          `y:(((1->num)->real)#((1->num)->real)->bool)`]
      RING_INDEPENDENT_INSERT) THEN
    ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD] THEN STRIP_TAC THEN
    REMOVE_THEN "ih" MP_TAC THEN ANTS_TAC THENL
     [ASM_SMT_TAC[IN_INSERT]; ALL_TAC] THEN
    ABBREV_TAC `n0 = CARD(Y0:(((1->num)->real)#((1->num)->real)->bool)->bool)`
      THEN
    DISCH_THEN(X_CHOOSE_THEN `kappa0:num->int`
      (X_CHOOSE_THEN `e0:num->(((1->num)->real)#((1->num)->real)->bool)`
        STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN
     `!j. j < (n0:num) ==> e0 j IN ring_carrier(laurent_field rational_field)`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_SPAN_SUBSET; SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(!j. j < (n0:num)
           ==> e0 j IN ring_span (rational_field,laurent_field rational_field)
                         (laurent_const rational_field) Y0) /\
      (!j m. j < (n0:num)
             ==> laurent_coeff rational_field m (e0 j) IN
                 rat_localized_at rational_field q)`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    ABBREV_TAC
     `s = ring_sum (laurent_field rational_field) {j | j < (n0:num)}
            (\j. ring_mul (laurent_field rational_field)
                   (laurent_const rational_field
                      (laurent_coeff rational_field (kappa0 j) y))
                   (e0 j))` THEN
    ABBREV_TAC `r = ring_sub (laurent_field rational_field) y s` THEN
    SUBGOAL_THEN
     `s IN ring_span (rational_field,laurent_field rational_field)
             (laurent_const rational_field) Y0`
    ASSUME_TAC THENL
     [EXPAND_TAC "s" THEN MATCH_MP_TAC RING_SPAN_SUM THEN
      X_GEN_TAC `j:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
      MATCH_MP_TAC RING_SPAN_MUL THEN
      ASM_SIMP_TAC[RATIONAL_FIELD_CLAUSES; IN_ELIM_THM];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `s IN ring_carrier(laurent_field rational_field) /\
      r IN ring_carrier(laurent_field rational_field)`
    STRIP_ASSUME_TAC THENL
     [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
       [ASM_SMT_TAC[RING_SPAN_SUBSET; SUBSET];
        EXPAND_TAC "r" THEN ASM_SIMP_TAC[RING_SUB]];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(r = ring_0(laurent_field rational_field))` ASSUME_TAC
    THENL
     [EXPAND_TAC "r" THEN ASM_SIMP_TAC[RING_SUB_EQ_0] THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!m. laurent_coeff rational_field m s IN
          rat_localized_at rational_field q`
    ASSUME_TAC THENL
     [X_GEN_TAC `m:int` THEN EXPAND_TAC "s" THEN
      W(MP_TAC o PART_MATCH (lhs o rand) LAURENT_COEFF_SUM_FINITE o
        lhand o snd) THEN
      ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; RING_MUL;
                   FIELD_RATIONAL_FIELD] THEN
      DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC IN_SUBRING_SUM THEN
      ASM_REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `j:num` THEN
      DISCH_TAC THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!m. laurent_coeff rational_field m r IN
          rat_localized_at rational_field q`
    ASSUME_TAC THENL
     [X_GEN_TAC `m:int` THEN EXPAND_TAC "r" THEN
      ASM_SIMP_TAC[real_sub];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!i. i < (n0:num) ==> laurent_coeff rational_field (kappa0 i) r = &0`
    ASSUME_TAC THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN EXPAND_TAC "r" THEN
      ASM_SIMP_TAC[] THEN EXPAND_TAC "s" THEN
      MP_TAC(ISPECL [`rational_field`; `n0:num`; `kappa0:num->int`;
        `e0:num->(((1->num)->real)#((1->num)->real)->bool)`;
        `\j. laurent_coeff rational_field ((kappa0:num->int) j) y`;
        `i:num`] LAURENT_COEFF_PIVOT_SUM) THEN
      ASM_SIMP_TAC[FIELD_RATIONAL_FIELD; RATIONAL_FIELD_CLAUSES;
                   IN_ELIM_THM] THEN
      DISCH_THEN SUBST1_TAC THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(SPECL [`q:num`; `r:(((1->num)->real)#((1->num)->real)->bool)`]
      LAURENT_RAT_LOCALIZED_MIN_COEFF) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `p:int` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `rational(laurent_coeff rational_field p r)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!m. laurent_coeff rational_field m r / laurent_coeff rational_field p r
          IN rat_localized_at rational_field q`
    ASSUME_TAC THENL
     [X_GEN_TAC `m:int` THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `m:int` o
        check (can (find_term ((=) `ring_div rational_field`)) o concl)) THEN
      ASM_SIMP_TAC[RATIONAL_FIELD_OPS];
      ALL_TAC] THEN
    ABBREV_TAC
     `en = ring_mul (laurent_field rational_field)
             (laurent_const rational_field
                (inv(laurent_coeff rational_field p r))) r` THEN
    SUBGOAL_THEN `en IN ring_carrier(laurent_field rational_field)`
    ASSUME_TAC THENL
     [EXPAND_TAC "en" THEN ASM_SIMP_TAC[RING_MUL; RATIONAL_INV]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!m. laurent_coeff rational_field m en =
          laurent_coeff rational_field m r / laurent_coeff rational_field p r`
    ASSUME_TAC THENL
     [X_GEN_TAC `m:int` THEN EXPAND_TAC "en" THEN
      ASM_SIMP_TAC[RATIONAL_INV] THEN REWRITE_TAC[real_div; REAL_MUL_SYM];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_span (rational_field,laurent_field rational_field)
        (laurent_const rational_field) Y0 SUBSET
      ring_span (rational_field,laurent_field rational_field)
        (laurent_const rational_field) (y INSERT Y0)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RING_SPAN_MONO THEN SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `en IN ring_span (rational_field,laurent_field rational_field)
             (laurent_const rational_field) (y INSERT Y0)`
    ASSUME_TAC THENL
     [EXPAND_TAC "en" THEN MATCH_MP_TAC RING_SPAN_MUL THEN
      ASM_SIMP_TAC[RATIONAL_FIELD_CLAUSES; IN_ELIM_THM; RATIONAL_INV] THEN
      EXPAND_TAC "r" THEN MATCH_MP_TAC RING_SPAN_SUB THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MATCH_MP_TAC RING_SPAN_INC THEN ASM_REWRITE_TAC[IN_INSERT];
        ASM SET_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!j. j < (n0:num) ==> rational(laurent_coeff rational_field p
       ((e0:num->(((1->num)->real)#((1->num)->real)->bool)) j))`
    ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!j. j < (n0:num)
          ==> ring_mul (laurent_field rational_field)
                (laurent_const rational_field
                   (laurent_coeff rational_field p
                     ((e0:num->(((1->num)->real)#((1->num)->real)->bool)) j)))
                       en IN
              ring_carrier(laurent_field rational_field)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_MUL THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!j. j < (n0:num)
          ==> ring_sub (laurent_field rational_field)
            ((e0:num->(((1->num)->real)#((1->num)->real)->bool)) j)
                (ring_mul (laurent_field rational_field)
                   (laurent_const rational_field
                      (laurent_coeff rational_field p (e0 j))) en) IN
              ring_carrier(laurent_field rational_field)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_SUB THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!j m. j < (n0:num)
            ==> laurent_coeff rational_field m
                  (ring_sub (laurent_field rational_field) (e0 j)
                     (ring_mul (laurent_field rational_field)
                        (laurent_const rational_field
                           (laurent_coeff rational_field p (e0 j))) en)) =
                laurent_coeff rational_field m (e0 j) -
                laurent_coeff rational_field p (e0 j) *
                laurent_coeff rational_field m en`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    ABBREV_TAC
     `e1 = \j. if j < (n0:num)
              then ring_sub (laurent_field rational_field) (e0 j)
                     (ring_mul (laurent_field rational_field)
                        (laurent_const rational_field
                           (laurent_coeff rational_field p (e0 j))) en)
              else en` THEN
    FIRST_X_ASSUM(fun th ->
      if rhs(concl th) = `e1:num->(((1->num)->real)#((1->num)->real)->bool)`
      then ASSUME_TAC(GEN `j:num` (SYM(BETA_RULE(AP_THM th `j:num`))))
      else failwith "e1") THEN
    EXISTS_TAC `\i. if i < (n0:num) then (kappa0:num->int) i else p` THEN
    EXISTS_TAC `e1:num->(((1->num)->real)#((1->num)->real)->bool)` THEN
    REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [X_GEN_TAC `j:num` THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
      COND_CASES_TAC THENL
       [CONJ_TAC THENL
         [MATCH_MP_TAC RING_SPAN_SUB THEN ASM_REWRITE_TAC[] THEN
          CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
          MATCH_MP_TAC RING_SPAN_MUL THEN
          ASM_SIMP_TAC[RATIONAL_FIELD_CLAUSES; IN_ELIM_THM];
          X_GEN_TAC `m:int` THEN ASM_SIMP_TAC[]];
        ASM_SIMP_TAC[]];
      MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
      ASM_CASES_TAC `i < (n0:num)` THEN ASM_CASES_TAC `j < (n0:num)` THEN
      ASM_REWRITE_TAC[] THENL
       [ASM_SIMP_TAC[real_div; REAL_MUL_LZERO; REAL_MUL_RZERO;
                     REAL_SUB_RZERO];
        SUBGOAL_THEN `~(i:num = j)` (fun th -> REWRITE_TAC[th]) THENL
         [ASM_ARITH_TAC; ASM_SIMP_TAC[real_div; REAL_MUL_LZERO]];
        SUBGOAL_THEN `~(i:num = j)` (fun th -> REWRITE_TAC[th]) THENL
         [ASM_ARITH_TAC; ASM_SIMP_TAC[REAL_DIV_REFL]] THEN
        REAL_ARITH_TAC;
        SUBGOAL_THEN `i:num = j` (fun th -> REWRITE_TAC[th]) THENL
         [ASM_ARITH_TAC; ASM_SIMP_TAC[REAL_DIV_REFL]]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!j. j < SUC n0
          ==> e1 j IN ring_span (rational_field,laurent_field rational_field)
                        (laurent_const rational_field)
                        (IMAGE
                          (e1:num->(((1->num)->real)#((1->num)->real)->bool)) {j
                            | j < SUC n0})`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_SPAN_INC THEN CONJ_TAC THENL
       [REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN ASM_SMT_TAC[];
        ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN
        ASM_SIMP_TAC[RING_SUB; RING_MUL]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `en IN ring_span (rational_field,laurent_field rational_field)
              (laurent_const rational_field)
              (IMAGE (e1:num->(((1->num)->real)#((1->num)->real)->bool)) {j | j
                < SUC n0})`
    ASSUME_TAC THENL
     [SUBGOAL_THEN `en = (e1:num->(((1->num)->real)#((1->num)->real)->bool)) n0`
       SUBST1_TAC THENL
       [ASM_REWRITE_TAC[LT_REFL]; FIRST_ASSUM MATCH_MP_TAC THEN ARITH_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!j. j < (n0:num)
          ==> e0 j IN ring_span (rational_field,laurent_field rational_field)
                        (laurent_const rational_field)
                        (IMAGE
                          (e1:num->(((1->num)->real)#((1->num)->real)->bool)) {j
                            | j < SUC n0})`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      SUBGOAL_THEN
       `(e0:num->(((1->num)->real)#((1->num)->real)->bool)) j = ring_add
         (laurent_field rational_field) (e1 j)
                 (ring_mul (laurent_field rational_field)
                    (laurent_const rational_field
                       (laurent_coeff rational_field p (e0 j))) en)`
      SUBST1_TAC THENL
       [ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
        MATCH_MP_TAC(REWRITE_RULE[IMP_IMP]
          (RING_RULE `ring_add r (ring_sub r a b) b = a:A`)) THEN
        ASM_SIMP_TAC[RING_MUL];
        ALL_TAC] THEN
      MATCH_MP_TAC RING_SPAN_ADD THEN CONJ_TAC THENL
       [FIRST_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
        MATCH_MP_TAC RING_SPAN_MUL THEN
        ASM_SIMP_TAC[RATIONAL_FIELD_CLAUSES; IN_ELIM_THM]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_span (rational_field,laurent_field rational_field)
        (laurent_const rational_field) (IMAGE
          (e0:num->(((1->num)->real)#((1->num)->real)->bool)) {j | j <
            (n0:num)})
      SUBSET
      ring_span (rational_field,laurent_field rational_field)
        (laurent_const rational_field)
        (IMAGE (e1:num->(((1->num)->real)#((1->num)->real)->bool)) {j | j < SUC
          n0})`
    ASSUME_TAC THENL
     [MATCH_MP_TAC SUBSET_TRANS THEN
      EXISTS_TAC
       `ring_span (rational_field,laurent_field rational_field)
          (laurent_const rational_field)
          (ring_span (rational_field,laurent_field rational_field)
             (laurent_const rational_field)
             (IMAGE (e1:num->(((1->num)->real)#((1->num)->real)->bool)) {j | j <
               SUC n0}))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RING_SPAN_MONO THEN
        REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
        ASM_SIMP_TAC[];
        REWRITE_TAC[RING_SPAN_SPAN; SUBSET_REFL]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `r = ring_mul (laurent_field rational_field)
            (laurent_const rational_field (laurent_coeff rational_field p r))
            en`
    ASSUME_TAC THENL
     [EXPAND_TAC "en" THEN
      SUBGOAL_THEN
       `ring_mul (laurent_field rational_field)
          (laurent_const rational_field (laurent_coeff rational_field p r))
          (laurent_const rational_field
             (inv(laurent_coeff rational_field p r))) =
        ring_1(laurent_field rational_field)`
      ASSUME_TAC THENL
       [MP_TAC(ISPECL [`rational_field`; `laurent_field rational_field`;
          `laurent_const rational_field`] RING_HOMOMORPHISM_MUL) THEN
        ASM_REWRITE_TAC[] THEN
        DISCH_THEN(MP_TAC o SPECL [`laurent_coeff rational_field p r`;
          `inv(laurent_coeff rational_field p r)`]) THEN
        ASM_SIMP_TAC[RATIONAL_FIELD_CLAUSES; IN_ELIM_THM; RATIONAL_INV;
                     REAL_MUL_RINV] THEN
        DISCH_THEN(SUBST1_TAC o SYM) THEN
        MP_TAC(ISPECL [`rational_field`; `laurent_field rational_field`;
          `laurent_const rational_field`] RING_HOMOMORPHISM_1) THEN
        ASM_REWRITE_TAC[RATIONAL_FIELD_CLAUSES];
        ALL_TAC] THEN
      ASM_SIMP_TAC[RING_MUL_ASSOC; RATIONAL_INV; RING_MUL_LID];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `s IN ring_span (rational_field,laurent_field rational_field)
             (laurent_const rational_field)
             (IMAGE (e0:num->(((1->num)->real)#((1->num)->real)->bool)) {j | j <
               (n0:num)})`
    ASSUME_TAC THENL
     [EXPAND_TAC "s" THEN MATCH_MP_TAC RING_SPAN_SUM THEN
      X_GEN_TAC `j:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
      MATCH_MP_TAC RING_SPAN_MUL THEN
      ASM_SIMP_TAC[RATIONAL_FIELD_CLAUSES; IN_ELIM_THM] THEN
      MATCH_MP_TAC RING_SPAN_INC THEN ASM_SIMP_TAC[] THEN
      REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[INSERT_SUBSET] THEN CONJ_TAC THENL
     [SUBGOAL_THEN `ring_add (laurent_field rational_field) r s = y`
      (SUBST1_TAC o SYM) THENL
       [EXPAND_TAC "r" THEN
        MATCH_MP_TAC(REWRITE_RULE[IMP_IMP]
          (RING_RULE `ring_add r (ring_sub r a b) b = a:A`)) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      MATCH_MP_TAC RING_SPAN_ADD THEN CONJ_TAC THENL
       [UNDISCH_TAC
         `r = ring_mul (laurent_field rational_field)
                (laurent_const rational_field (laurent_coeff rational_field p
                  r))
                en` THEN
        DISCH_THEN(fun th -> GEN_REWRITE_TAC LAND_CONV [th]) THEN
        MATCH_MP_TAC RING_SPAN_MUL THEN
        ASM_SIMP_TAC[RATIONAL_FIELD_CLAUSES; IN_ELIM_THM];
        ASM SET_TAC[]];
      ASM SET_TAC[]];
    ALL_TAC] THEN
  X_GEN_TAC `Y:(((1->num)->real)#((1->num)->real)->bool)->bool` THEN STRIP_TAC
    THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
    `Y:(((1->num)->real)#((1->num)->real)->bool)->bool`) THEN ASM_REWRITE_TAC[]
      THEN
  DISCH_THEN(X_CHOOSE_THEN `kappa:num->int`
    (X_CHOOSE_THEN `e:num->(((1->num)->real)#((1->num)->real)->bool)`
      STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`kappa:num->int`;
    `e:num->(((1->num)->real)#((1->num)->real)->bool)`] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  X_GEN_TAC `y:(((1->num)->real)#((1->num)->real)->bool)` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`rational_field`;
    `CARD(Y:(((1->num)->real)#((1->num)->real)->bool)->bool)`; `kappa:num->int`;
    `e:num->(((1->num)->real)#((1->num)->real)->bool)`;
      `y:(((1->num)->real)#((1->num)->real)->bool)`] LAURENT_SPAN_PIVOT_REP)
        THEN
  REWRITE_TAC[FIELD_RATIONAL_FIELD; RATIONAL_FIELD_CLAUSES] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[RING_SPAN_SUBSET; SUBSET]; ASM SET_TAC[]]);;

prioritize_real();;

the_interface := laurentratechelon_saved_interface;;
