(* ========================================================================= *)
(* Separating q-expansions after a slash by a level-M matrix. For a subgroup *)
(* H of the units mod M (zmod_unit_subgroup, FLT/mf_gammah.ml) and A in      *)
(* Gamma_0(M) whose lower right entry is not +-h for any h in H, there are   *)
(* modular forms f, g, f1, g1 of one weight for gammaH M H with integral     *)
(* q-expansions such that f1 and g1 are the slashes of f and g by A (c = 1)  *)
(* and the q-expansion cross products differ in k((q)) for every field k.    *)
(* Here f is half the sum over +-H of the weight-4 Eisenstein family of      *)
(* FLT/mf_gamma1eisint.ml indexed by inverses t^(phi M - 1), and g = g1 =    *)
(* E4. General lemmas:                                                       *)
(* ZMOD_UNIT_SUBGROUP_PLUS_MINUS, ISUM_PAIRED_COMPLEMENT_EVEN,               *)
(* GAMMA0_MAT2_A_CONG_D_RESIDUE_POW, IS_INTEGRAL_QEXP_EISNORM_4,             *)
(* INT_SERIES_C_EQ and INT_SERIES_C_EQ_0.                                    *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Library/binomial.ml";;
needs "Library/iter.ml";;
needs "Library/frag.ml";;
needs "Library/wo.ml";;
needs "Library/card.ml";;
needs "Library/prime.ml";;
needs "Library/grouptheory.ml";;
needs "Library/products.ml";;
needs "Library/floor.ml";;
needs "Multivariate/misc.ml";;
needs "Multivariate/metric.ml";;
needs "Multivariate/homology.ml";;
needs "Library/matroids.ml";;
needs "Multivariate/vectors.ml";;
needs "Library/permutations.ml";;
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
needs "Multivariate/gamma.ml";;
needs "Library/agm.ml";;
needs "Library/pocklington.ml";;
needs "Library/multiplicative.ml";;
needs "Examples/mangoldt.ml";;
needs "100/dirichlet.ml";;
needs "Library/ringtheory.ml";;
needs "Library/ring_groups.ml";;
needs "Library/integer.ml";;
needs "Library/ring_det.ml";;
needs "Library/fieldtheory.ml";;
needs "Library/symmetric_group.ml";;
needs "Library/galois.ml";;
needs "Library/finite_fields.ml";;
needs "ANT/ideal_arith.ml";;
needs "ANT/algmisc.ml";;
needs "ANT/integral.ml";;
needs "ANT/dedekind.ml";;
needs "ANT/dedekind_struct.ml";;
needs "ANT/dedekind_local.ml";;
needs "ANT/dedekind_valuation.ml";;
needs "ANT/valuation_ring.ml";;
needs "Library/modules.ml";;
needs "Library/vectorspaces.ml";;
needs "Library/pidmodules.ml";;
needs "Library/matrix_groups.ml";;
needs "Library/linear_algebra.ml";;
needs "Library/tensor.ml";;
needs "Algebra/localization.ml";;
needs "Algebra/algebras.ml";;
needs "Algebra/primes.ml";;
needs "Algebra/integral.ml";;
needs "Algebra/completion.ml";;
needs "Algebra/primary.ml";;
needs "Algebra/artinian.ml";;
needs "Algebra/nullstellensatz.ml";;
needs "Algebra/dimension.ml";;
needs "Permutation/morelist.ml";;
needs "Permutation/permuted.ml";;
needs "Algebra/regular.ml";;
needs "Algebra/completelocal.ml";;
needs "Algebra/dvr.ml";;
needs "Algebra/flatness.ml";;
needs "Library/isum.ml";;
needs "Library/primitive.ml";;
needs "EC/misc.ml";;
needs "EC/weierstrass.ml";;
needs "ANT/ufd.ml";;
needs "ANT/integral_primes.ml";;
needs "ANT/hensel.ml";;
needs "ANT/ideal_norm.ml";;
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
needs "Algebra/kahler.ml";;
needs "Library/group_cohomology.ml";;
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
needs "FLT/mf_gammahhecke.ml";;
needs "FLT/mf_gamma1eisint.ml";;
type_invention_error := true;;

let modcurve_gamma0unitsfaith_saved_interface = !the_interface;;

prioritize_num();;

(* For M >= 2 the set +-H of residues congruent to +-h, h in H, is again a   *)
(* subgroup of the units mod M.                                              *)
let ZMOD_UNIT_SUBGROUP_PLUS_MINUS = prove
 (`!M (H:num->bool).
        2 <= M /\ zmod_unit_subgroup M H
        ==> zmod_unit_subgroup M
              {j | j < M /\
                   ?h. h IN H /\
                       ((&j:int == &h) (mod &M) \/
                        (&j:int == -- &h) (mod &M))}`,
  REPEAT GEN_TAC THEN REWRITE_TAC[zmod_unit_subgroup; IN_ELIM_THM] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `~(&M:int = &0)` ASSUME_TAC THENL
   [REWRITE_TAC[INT_OF_NUM_EQ] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:int. &(num_of_int(x rem &M)) = x rem &M /\
            num_of_int(x rem &M) < M /\ (&(num_of_int(x rem &M)) == x) (mod &M)`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:int` THEN
    MP_TAC(SPECL [`x:int`; `&M:int`] INT_DIVISION) THEN
    ASM_REWRITE_TAC[INT_ABS_NUM] THEN STRIP_TAC THEN
    SUBGOAL_THEN `&(num_of_int(x rem &M)):int = x rem &M` ASSUME_TAC THENL
     [MATCH_MP_TAC INT_OF_NUM_OF_INT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[GSYM INT_OF_NUM_LT; INT_CONG_LREM; INT_CONG_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:int h. (x == &h) (mod &M) \/ (x == -- &h) (mod &M) <=>
              ?e. (e = &1 \/ e = -- &1) /\ (x == e * &h) (mod &M)`
  (fun th -> REWRITE_TAC[th]) THENL
   [REPEAT GEN_TAC THEN EQ_TAC THENL
     [STRIP_TAC THENL
       [EXISTS_TAC `&1:int`; EXISTS_TAC `-- &1:int`] THEN
      ASM_REWRITE_TAC[INT_MUL_LID; INT_MUL_LNEG];
      STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
      RULE_ASSUM_TAC(REWRITE_RULE[INT_MUL_LID; INT_MUL_LNEG]) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_ARITH_TAC;
    EXISTS_TAC `1` THEN ASM_REWRITE_TAC[] THEN EXISTS_TAC `&1:int` THEN
    REWRITE_TAC[INT_MUL_LID; INT_CONG_REFL];
    MAP_EVERY X_GEN_TAC [`a:num`; `b:num`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `h1:num`
       (CONJUNCTS_THEN2 ASSUME_TAC
         (X_CHOOSE_THEN `e1:int` (CONJUNCTS_THEN ASSUME_TAC)))))
     (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `h2:num`
       (CONJUNCTS_THEN2 ASSUME_TAC
         (X_CHOOSE_THEN `e2:int` (CONJUNCTS_THEN ASSUME_TAC)))))) THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`h1:num`; `h2:num`]) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:num` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `num_of_int((&a * &b) rem &M)` THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `c:num` THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `e1 * e2:int` THEN CONJ_TAC THENL
     [REPEAT(FIRST_X_ASSUM DISJ_CASES_TAC) THEN ASM_REWRITE_TAC[] THEN
      INT_ARITH_TAC;
      UNDISCH_TAC `(&c:int == &h1 * &h2) (mod &M)` THEN
      UNDISCH_TAC `(&a:int == e1 * &h1) (mod &M)` THEN
      UNDISCH_TAC `(&b:int == e2 * &h2) (mod &M)` THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `&a * &b:int`) THEN
      INTEGER_TAC];
    X_GEN_TAC `a:num` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `h:num`
       (CONJUNCTS_THEN2 ASSUME_TAC
         (X_CHOOSE_THEN `e:int` (CONJUNCTS_THEN ASSUME_TAC))))) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `h:num`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `b:num` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `num_of_int((e * &b) rem &M)` THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [EXISTS_TAC `b:num` THEN ASM_REWRITE_TAC[] THEN EXISTS_TAC `e:int` THEN
      ASM_REWRITE_TAC[INT_CONG_LREM; INT_CONG_REFL];
      UNDISCH_TAC `(&h * &b:int == &1) (mod &M)` THEN
      UNDISCH_TAC `(&a:int == e * &h) (mod &M)` THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `e * &b:int`) THEN
      SUBGOAL_THEN `e * e:int = &1` MP_TAC THENL
       [FIRST_X_ASSUM DISJ_CASES_TAC THEN ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
        INTEGER_TAC]]]);;

(* Halving an integer sum over a set of residues closed under j -> M - j (no *)
(* fixed point) when the summand is invariant.                               *)
let ISUM_PAIRED_COMPLEMENT_EVEN = prove
 (`!M (s:num->bool) (f:num->int).
        FINITE s /\
        (!j. j IN s ==> j < M /\ ~(2 * j = M) /\ M - j IN s /\ f(M - j) = f j)
        ==> isum s f = &2 * isum {j | j IN s /\ 2 * j < M} f`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `isum s (f:num->int) =
    isum ({j | j IN s /\ 2 * j < M} UNION {j | j IN s /\ ~(2 * j < M)}) f`
  SUBST1_TAC THENL
   [AP_THM_TAC THEN AP_TERM_TAC THEN SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:num->int`; `{j | j IN s /\ 2 * j < M}`;
                 `{j | j IN s /\ ~(2 * j < M)}`] ISUM_UNION) THEN
  ASM_SIMP_TAC[FINITE_RESTRICT] THEN
  ANTS_TAC THENL [SET_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC(INT_ARITH `b:int = a ==> a + b = &2 * a`) THEN
  MATCH_MP_TAC ISUM_EQ_GENERAL_INVERSES THEN
  MAP_EVERY EXISTS_TAC [`\j:num. M - j`; `\j:num. M - j`] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THEN X_GEN_TAC `j:num` THEN
  STRIP_TAC THEN FIRST_ASSUM(MP_TAC o SPEC `j:num`) THEN
  REWRITE_TAC[ASSUME `(j:num) IN s`] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

(* For A in Gamma_0(M) the upper left entry is the inverse of the lower      *)
(* right entry mod M, written as a power of its residue.                     *)
let GAMMA0_MAT2_A_CONG_D_RESIDUE_POW = prove
 (`!M A. ~(M = 0) /\ A IN congruence_subgroup_0 M
         ==> (A$1$1 == &(num_of_int(A$2$2 rem &M) EXP (phi M - 1)))
             (mod &M)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`M:num`; `A:mat2`] GAMMA0_D_RESIDUE) THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`num_of_int((A:mat2)$2$2 rem &M)`,`d0:num`) THEN
  GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`d0:num`; `M:num`] FERMAT_LITTLE) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `d0 EXP phi M = d0 * d0 EXP (phi M - 1)` SUBST1_TAC THENL
   [MP_TAC(SPEC `M:num` PHI_LOWERBOUND_1_STRONG) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    SIMP_TAC[GSYM(CONJUNCT2 EXP); ARITH_RULE `1 <= n ==> SUC(n - 1) = n`];
    ALL_TAC] THEN
  REWRITE_TAC[num_congruent; GSYM INT_OF_NUM_MUL] THEN
  SPEC_TAC(`&(d0 EXP (phi M - 1)):int`,`x:int`) THEN GEN_TAC THEN
  UNDISCH_TAC `(&d0 == (A:mat2)$2$2) (mod &M)` THEN
  UNDISCH_TAC `A IN congruence_subgroup_0 M` THEN
  SPEC_TAC(`A:mat2`,`A:mat2`) THEN
  REWRITE_TAC[FORALL_MAT2; IN_CONGRUENCE_SUBGROUP_0_MAT2; RING_MAT2_COMPONENT]
  THEN
  REPEAT GEN_TAC THEN CONV_TAC INTEGER_RULE);;

(* The q-expansion of E4 = eisenstein_e 4 is integral: 1 + 240 sum           *)
(* sigma_3(n) q^n.                                                           *)
let IS_INTEGRAL_QEXP_EISNORM_4 = prove
 (`is_integral_qexp (eisenstein_e 4)
     (\m:1->num. if m one = 0 then &1 else &240 * &(divisor_sum 3 (m one)))`,
  MP_TAC(ISPECL [`&1:real`; `eisenstein_e 4`;
    `\n. Cx(if n = 0 then &1 else &240 * &(divisor_sum 3 n))`] QCOEFF_UNIQUE)
    THEN
  REWRITE_TAC[REAL_LT_01] THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  REWRITE_TAC[EISNORM_4_QEXPANSION_SIGMA] THEN
  DISCH_TAC THEN ASM_REWRITE_TAC[IS_INTEGRAL_QEXP] THEN
  GEN_TAC THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN COND_CASES_TAC THEN
  REWRITE_TAC[int_of_num_th; int_mul_th]);;

(* Two integer power series have equal images in k((q)) exactly when their   *)
(* coefficients agree in the field k.                                        *)
let INT_SERIES_C_EQ = prove
 (`!(k:A ring) (p:(1->num)->int) q.
      field k
      ==> (int_series_c k p = int_series_c k q <=>
           !m. ring_of_int k (p m) = ring_of_int k (q m))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[INT_SERIES_C] THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o
    MATCH_MP LRF_BASICS) THEN
  REWRITE_TAC[ring_monomorphism] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN DISCH_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN
     `(\m:1->num. ring_of_int (k:A ring) ((p:(1->num)->int) m)) =
      (\m. ring_of_int k ((q:(1->num)->int) m))`
    (fun th -> REWRITE_TAC[REWRITE_RULE[FUN_EQ_THM] th]) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[LRW_POWSER1_CARRIER; COEFF; RING_OF_INT];
    DISCH_TAC THEN AP_TERM_TAC THEN ASM_REWRITE_TAC[FUN_EQ_THM]]);;

(* An integer power series maps to zero in k((q)) exactly when all its       *)
(* coefficients vanish in k.                                                 *)
let INT_SERIES_C_EQ_0 = prove
 (`!(k:A ring) (p:(1->num)->int).
      field k
      ==> (int_series_c k p = ring_0(laurent_field k) <=>
           !m. ring_of_int k (p m) = ring_0 k)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_0(laurent_field (k:A ring)) = int_series_c k (\m. &0)`
  SUBST1_TAC THENL
   [REWRITE_TAC[INT_SERIES_C; RING_OF_INT_OF_NUM; RING_OF_NUM_0] THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o MATCH_MP LRF_EMBED) THEN
    REWRITE_TAC[poly_0; poly_const; COND_ID] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[FUN_EQ_THM];
    ASM_SIMP_TAC[INT_SERIES_C_EQ; RING_OF_INT_OF_NUM; RING_OF_NUM_0]]);;

(* The main statement: integral forms for gammaH M H whose q-expansion cross *)
(* products after the slash by A differ in k((q)).                           *)
let EXISTS_INT_SERIES_C_MUL_NE_OF_GAMMA0_UNITS_NOT_MEM = prove
 (`!(k:A ring) M (H:num->bool) A.
     field k /\ ~(M = 0) /\ zmod_unit_subgroup M H /\
     (!j. j IN H ==> j < M) /\ A IN congruence_subgroup_0 M /\
     ~(?h. h IN H /\
           ((A$2$2 == &h) (mod &M) \/ (A$2$2 == -- &h) (mod &M)))
     ==> ?w f g f1 g1 (pf:(1->num)->int) pg pf1 pg1 c.
           ~(c = Cx(&0)) /\
           modular_form w (gammaH M H) f /\ modular_form w (gammaH M H) g /\
           modular_form w (gammaH M H) f1 /\
           modular_form w (gammaH M H) g1 /\
           is_integral_qexp f pf /\ is_integral_qexp g pg /\
           is_integral_qexp f1 pf1 /\ is_integral_qexp g1 pg1 /\
           (!z. z IN upper_halfplane ==> f1 z = c * modular_slash (&w) A f z)
               /\
           (!z. z IN upper_halfplane ==> g1 z = c * modular_slash (&w) A g z)
               /\
           ~(int_series_c k pg = ring_0(laurent_field k)) /\
           ~(int_series_c k pg1 = ring_0(laurent_field k)) /\
           ~(ring_mul (laurent_field k) (int_series_c k pf)
               (int_series_c k pg1) =
             ring_mul (laurent_field k) (int_series_c k pg)
               (int_series_c k pf1))`,
  let g0u_sign = prove
 (`!c m J d K B D:int.
     (c * d * J == &1) (mod m)
     ==> (J * B == &1) (mod m)
     ==> (d == D) (mod m)
     ==> ~((D == K) (mod m) \/ (D == --K) (mod m))
     ==> (B == K) (mod m) \/ (B == --K) (mod m)
     ==> ~((&1 == c) (mod m)) /\ ~((&1 == --c) (mod m))`,
  let l1 = INTEGER_RULE
   `!c m J d B D:int. (c * d * J == &1) (mod m) /\ (J * B == &1) (mod m) /\
       (d == D) (mod m) /\ (&1 == c) (mod m) ==> (D == B) (mod m)`
  and l2 = INTEGER_RULE
   `!c m J d B D:int. (c * d * J == &1) (mod m) /\ (J * B == &1) (mod m) /\
       (d == D) (mod m) /\ (&1 == --c) (mod m) ==> (D == --B) (mod m)`
  and l3 = INTEGER_RULE
   `!m B K D:int. ((D == B) (mod m) /\ (B == K) (mod m) ==> (D == K) (mod m)) /\
       ((D == B) (mod m) /\ (B == --K) (mod m) ==> (D == --K) (mod m)) /\
       ((D == --B) (mod m) /\ (B == K) (mod m) ==> (D == --K) (mod m)) /\
       ((D == --B) (mod m) /\ (B == --K) (mod m) ==> (D == K) (mod m))` in
  MESON_TAC[l1; l2; l3]) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(LABEL_TAC "hd" o check (is_neg o concl)) THEN
SUBGOAL_THEN `3 <= M` ASSUME_TAC THENL
   [MP_TAC(SPECL [`M:num`; `A:mat2`] GAMMA0_D_RESIDUE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    USE_THEN "hd" (MP_TAC o SPEC `1` o REWRITE_RULE[NOT_EXISTS_THM]) THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[CONJUNCT1(GEN_REWRITE_RULE I
      [zmod_unit_subgroup] th)]) THEN
    REWRITE_TAC[DE_MORGAN_THM] THEN STRIP_TAC THEN
    ASM_CASES_TAC `M = 1` THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN
      UNDISCH_TAC `~(((A:mat2)$2$2 == &1) (mod &1))` THEN
      REWRITE_TAC[INTEGER_RULE `!x y:int. (x == y) (mod &1)`];
      ALL_TAC] THEN
    ASM_CASES_TAC `M = 2` THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN
      SUBGOAL_THEN `num_of_int((A:mat2)$2$2 rem &2) = 1` ASSUME_TAC THENL
       [MATCH_MP_TAC(ARITH_RULE `n < 2 /\ ~(n = 0) ==> n = 1`) THEN
        ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
        UNDISCH_TAC `coprime(num_of_int((A:mat2)$2$2 rem &2),2)` THEN
        ASM_REWRITE_TAC[COPRIME_0] THEN ARITH_TAC;
        ALL_TAC] THEN
      UNDISCH_TAC `(&(num_of_int((A:mat2)$2$2 rem &2)) == A$2$2) (mod &2)` THEN
      ASM_REWRITE_TAC[] THEN ONCE_REWRITE_TAC[INT_CONG_SYM] THEN
      ASM_REWRITE_TAC[];
      ASM_ARITH_TAC];
    ALL_TAC] THEN
MP_TAC(SPECL [`M:num`; `4`] GAMMA1_EISENSTEIN_INTEGRAL_QEXP_SLASH) THEN
  ASM_REWRITE_TAC[ARITH] THEN CONV_TAC(ONCE_DEPTH_CONV NUM_SUB_CONV) THEN
  DISCH_THEN(X_CHOOSE_THEN `G:int->complex->complex`
    (CONJUNCTS_THEN2 (LABEL_TAC "Gm") (CONJUNCTS_THEN2 (LABEL_TAC "Gc")
      (CONJUNCTS_THEN2 (LABEL_TAC "Gq") (LABEL_TAC "Gs"))))) THEN
  ABBREV_TAC `Ap = {j | j < M /\ ?h. h IN H /\
     ((&j:int == &h) (mod &M) \/ (&j:int == -- &h) (mod &M))}` THEN
  SUBGOAL_THEN `zmod_unit_subgroup M Ap` (LABEL_TAC "Apz") THENL
   [EXPAND_TAC "Ap" THEN MATCH_MP_TAC ZMOD_UNIT_SUBGROUP_PLUS_MINUS THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `!j. j IN (Ap:num->bool) ==> j < M` (LABEL_TAC "Apl") THENL
   [EXPAND_TAC "Ap" THEN SIMP_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `FINITE (Ap:num->bool)` (LABEL_TAC "Apf") THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{j:num | j < M}` THEN
    ASM_SIMP_TAC[FINITE_NUMSEG_LT; SUBSET; IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `gammaH M H SUBSET gammaH M Ap` (LABEL_TAC "Hsub") THENL
   [EXPAND_TAC "Ap" THEN REWRITE_TAC[gammaH; SUBSET; IN_ELIM_THM] THEN
    X_GEN_TAC `B:mat2` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `h:num` THEN ASM_SIMP_TAC[] THEN EXISTS_TAC `h:num` THEN
    ASM_REWRITE_TAC[INT_CONG_REFL]; ALL_TAC] THEN
SUBGOAL_THEN
   `!t B z. B IN congruence_subgroup_0 M /\ z IN upper_halfplane
            ==> modular_slash (&4) B
                ((G:int->complex->complex) (&(t EXP (phi M - 1)))) z =
                G (&(((t * num_of_int(B$2$2 rem &M)) MOD M) EXP
                     (phi M - 1))) z`
  (LABEL_TAC "hs") THENL
   [REPEAT STRIP_TAC THEN USE_THEN "Gs" (fun th -> ASM_SIMP_TAC[th]) THEN
    AP_THM_TAC THEN USE_THEN "Gc" MATCH_MP_TAC THEN
    MP_TAC(SPECL [`M:num`; `B:mat2`] GAMMA0_MAT2_A_CONG_D_RESIDUE_POW) THEN
    ASM_REWRITE_TAC[] THEN
    SPEC_TAC(`num_of_int((B:mat2)$2$2 rem &M)`,`d0:num`) THEN GEN_TAC THEN
    SPEC_TAC(`(B:mat2)$1$1`,`a:int`) THEN GEN_TAC THEN
    SUBGOAL_THEN
     `(&(((t * d0) MOD M) EXP (phi M - 1)):int ==
       &(t EXP (phi M - 1)) * &(d0 EXP (phi M - 1))) (mod &M)`
    MP_TAC THENL
     [REWRITE_TAC[INT_OF_NUM_MUL; GSYM num_congruent; GSYM MULT_EXP] THEN
      MATCH_MP_TAC CONG_EXP THEN REWRITE_TAC[CONG_LMOD; CONG_REFL];
      ALL_TAC] THEN
    SPEC_TAC(`&(t EXP (phi M - 1)):int`,`x:int`) THEN
    SPEC_TAC(`&(d0 EXP (phi M - 1)):int`,`y:int`) THEN
    SPEC_TAC(`&(((t * d0) MOD M) EXP (phi M - 1)):int`,`u:int`) THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
MP_TAC(ISPECL [`M:num`; `Ap:num->bool`; `4`;
    `\t. (G:int->complex->complex) (&(t EXP (phi M - 1)))`]
    GAMMAH_FAMILY_VSUM_SLASH_GAMMA0) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `V:num->complex->complex`
    (CONJUNCTS_THEN2 (LABEL_TAC "Vm") (CONJUNCTS_THEN2 (LABEL_TAC "Vv")
      (LABEL_TAC "Vs")))) THEN
  ABBREV_TAC `pE = \c:int. \i:1->num.
     if i one = 0 then &0
     else isum {m | m divides i one /\ (&(i one DIV m) == c) (mod &M)}
               (\m. &m pow 3) +
          isum {m | m divides i one /\ (&(i one DIV m) == --c) (mod &M)}
               (\m. &m pow 3)` THEN
  SUBGOAL_THEN
   `!c. ~((c == &0) (mod &M))
        ==> is_integral_qexp ((G:int->complex->complex) c) (pE c)`
  (LABEL_TAC "Gq2") THENL
   [EXPAND_TAC "pE" THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
    USE_THEN "Gq" (ACCEPT_TAC o
      REWRITE_RULE[INT_REDUCE_CONV `(-- &1:int) pow 4`; INT_MUL_LID]);
    ALL_TAC] THEN
SUBGOAL_THEN
   `!c c'. (c == c') (mod &M) \/ (c == --c') (mod &M)
           ==> (pE:int->(1->num)->int) c = pE c'`
  (LABEL_TAC "pEs") THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN EXPAND_TAC "pE" THEN
    CONV_TAC(DEPTH_CONV BETA_CONV) THEN
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `i:1->num` THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN
    FIRST_X_ASSUM DISJ_CASES_TAC THENL
     [SUBGOAL_THEN
       `!x:int. ((x == c) (mod &M) <=> (x == c') (mod &M)) /\
                ((x == --c) (mod &M) <=> (x == --c') (mod &M))`
       (fun th -> REWRITE_TAC[th]) THEN
      UNDISCH_TAC `(c:int == c') (mod &M)` THEN CONV_TAC INTEGER_RULE;
      SUBGOAL_THEN
       `!x:int. ((x == c) (mod &M) <=> (x == --c') (mod &M)) /\
                ((x == --c) (mod &M) <=> (x == c') (mod &M))`
       (fun th -> REWRITE_TAC[th] THEN MATCH_ACCEPT_TAC INT_ADD_SYM) THEN
      UNDISCH_TAC `(c:int == --c') (mod &M)` THEN CONV_TAC INTEGER_RULE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c. (pE:int->(1->num)->int) c (\i. 1) =
        (if (&1 == c) (mod &M) then &1 else &0) +
        (if (&1 == --c) (mod &M) then &1 else &0)`
  (LABEL_TAC "pE1") THENL
   [GEN_TAC THEN EXPAND_TAC "pE" THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
    REWRITE_TAC[ARITH_RULE `~(1 = 0)`; DIVIDES_ONE] THEN
    SUBGOAL_THEN `!P. {m:num | m = 1 /\ P m} = if P 1 then {1} else {}`
     (fun th -> REWRITE_TAC[th]) THENL
     [GEN_TAC THEN COND_CASES_TAC THEN
      REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING; NOT_IN_EMPTY] THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[DIV_1] THEN BINOP_TAC THEN COND_CASES_TAC THEN
    REWRITE_TAC[ISUM_SING; ISUM_CLAUSES; INT_POW_ONE];
    ALL_TAC] THEN
SUBGOAL_THEN `~((&1:int == &0) (mod &M))` (LABEL_TAC "n10") THENL
   [REWRITE_TAC[GSYM num_congruent] THEN
    REWRITE_TAC[NUMBER_RULE `(1 == 0) (mod n) <=> n divides 1`;
                DIVIDES_ONE] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. coprime(x,M)
        ==> (&((x MOD M) EXP (phi M - 1)) * &x == &1:int) (mod &M)`
  (LABEL_TAC "Cx") THENL
   [X_GEN_TAC `x:num` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`x MOD M`; `M:num`] FERMAT_LITTLE) THEN
    ASM_REWRITE_TAC[COPRIME_LMOD] THEN
    SUBGOAL_THEN
     `(x MOD M) EXP phi M = (x MOD M) * (x MOD M) EXP (phi M - 1)`
    SUBST1_TAC THENL
     [MP_TAC(SPEC `M:num` PHI_LOWERBOUND_1_STRONG) THEN
      ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      SIMP_TAC[GSYM(CONJUNCT2 EXP); ARITH_RULE `1 <= n ==> SUC(n - 1) = n`];
      ALL_TAC] THEN
    REWRITE_TAC[num_congruent; GSYM INT_OF_NUM_MUL] THEN
    SUBGOAL_THEN `(&(x MOD M):int == &x) (mod &M)` MP_TAC THENL
     [REWRITE_TAC[GSYM num_congruent; CONG_LMOD; CONG_REFL]; ALL_TAC] THEN
    SPEC_TAC(`&((x MOD M) EXP (phi M - 1)):int`,`y:int`) THEN
    SPEC_TAC(`&(x MOD M):int`,`u:int`) THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN `!j. j IN (Ap:num->bool) ==> coprime(j,M)`
  (LABEL_TAC "Apc") THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    USE_THEN "Apz" (MP_TAC o CONJUNCT2 o CONJUNCT2 o
      GEN_REWRITE_RULE I [zmod_unit_subgroup]) THEN
    DISCH_THEN(MP_TAC o SPEC `j:num`) THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[INT_OF_NUM_MUL; GSYM num_congruent] THEN
    MESON_TAC[NUMBER_RULE `(j * b == 1) (mod M) ==> coprime(j,M)`];
    ALL_TAC] THEN
SUBGOAL_THEN `!j. j IN Ap ==> ~(2 * j = M) /\ M - j IN Ap`
  (LABEL_TAC "Hc") THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `coprime(j:num,M) /\ j < M` STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `coprime(j:num,M)` THEN
      FIRST_ASSUM(SUBST1_TAC o SYM) THEN
      REWRITE_TAC[COPRIME_RMUL; COPRIME_REFL] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `~(j = 0)` ASSUME_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN UNDISCH_TAC `coprime(0,M)` THEN
      REWRITE_TAC[COPRIME_0] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    UNDISCH_TAC `j IN (Ap:num->bool)` THEN EXPAND_TAC "Ap" THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `h:num` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
    DISCH_TAC THEN CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    EXISTS_TAC `h:num` THEN ASM_SIMP_TAC[GSYM INT_OF_NUM_SUB; LT_IMP_LE] THEN
    UNDISCH_TAC `(&j:int == &h) (mod &M) \/ (&j:int == -- &h) (mod &M)` THEN
    DISCH_THEN DISJ_CASES_TAC THENL [DISJ2_TAC; DISJ1_TAC] THEN
    POP_ASSUM MP_TAC THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
SUBGOAL_THEN
   `!t j. coprime(t,M) /\ j IN Ap
          ==> (&(((t * (M - j)) MOD M) EXP (phi M - 1)) ==
               --(&(((t * j) MOD M) EXP (phi M - 1))):int) (mod &M)`
  (LABEL_TAC "Hn") THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `coprime(t * j:num,M) /\ coprime(t * (M - j),M) /\ j < M`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[COPRIME_LMUL]; ALL_TAC] THEN
    SUBGOAL_THEN `&(M - j):int = &M - &j` ASSUME_TAC THENL
     [ASM_SIMP_TAC[GSYM INT_OF_NUM_SUB; LT_IMP_LE]; ALL_TAC] THEN
    USE_THEN "Cx" (MP_TAC o SPEC `t * j:num`) THEN
    USE_THEN "Cx" (MP_TAC o SPEC `t * (M - j):num`) THEN
    REWRITE_TAC[ASSUME `coprime(t * j:num,M)`;
                ASSUME `coprime(t * (M - j:num),M)`] THEN
    REWRITE_TAC[GSYM INT_OF_NUM_MUL; ASSUME `&(M - j):int = &M - &j`] THEN
    SPEC_TAC(`&(((t * (M - j)) MOD M) EXP (phi M - 1)):int`,`a:int`) THEN
    SPEC_TAC(`&(((t * j) MOD M) EXP (phi M - 1)):int`,`b:int`) THEN
    REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC(INTEGER_RULE
     `!a b t j m:int. (a * (t * (m - j)) == &1) (mod m)
                      ==> (b * (t * j) == &1) (mod m) ==> (a == --b) (mod m)`);
    ALL_TAC] THEN
SUBGOAL_THEN
   `!t. coprime(t,M)
        ==> is_integral_qexp (\z. Cx(inv(&2)) * (V:num->complex->complex) t z)
              (\i. isum {j | j IN Ap /\ 2 * j < M}
                     (\j. (pE:int->(1->num)->int)
                            (&(((t * j) MOD M) EXP (phi M - 1))) i))`
  (LABEL_TAC "Vq") THENL
   [X_GEN_TAC `t:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `!j. j IN Ap
          ==> qcoefficient (&1) ((G:int->complex->complex)
                            (&(((t * j) MOD M) EXP (phi M - 1)))) =
              (\n. Cx(real_of_int((pE:int->(1->num)->int)
                     (&(((t * j) MOD M) EXP (phi M - 1))) (\i. n))))`
    (LABEL_TAC "qj") THENL
     [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      SUBGOAL_THEN `coprime(t * j:num,M)` ASSUME_TAC THENL
       [ASM_SIMP_TAC[COPRIME_LMUL]; ALL_TAC] THEN
      USE_THEN "Gq2"
        (MP_TAC o SPEC `&(((t * j) MOD M) EXP (phi M - 1)):int`) THEN
      ANTS_TAC THENL
       [DISCH_TAC THEN USE_THEN "n10" MP_TAC THEN REWRITE_TAC[] THEN
        MATCH_MP_TAC(INTEGER_RULE
         `!x c m:int. (c == &0) (mod m) /\ (c * x == &1) (mod m)
                      ==> (&1 == &0) (mod m)`) THEN
        EXISTS_TAC `&(t * j):int` THEN
        EXISTS_TAC `&(((t * j) MOD M) EXP (phi M - 1)):int` THEN
        CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
        USE_THEN "Cx" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        REWRITE_TAC[IS_INTEGRAL_QEXP] THEN
        DISCH_THEN(fun th -> REWRITE_TAC[FUN_EQ_THM; th])];
      ALL_TAC] THEN
    REWRITE_TAC[IS_INTEGRAL_QEXP] THEN X_GEN_TAC `n:num` THEN
    USE_THEN "Vv" (fun th -> REWRITE_TAC[th]) THEN
    SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; ASSUME `FINITE (Ap:num->bool)`] THEN
    MP_TAC(ISPECL
     [`\j. (G:int->complex->complex) (&(((t * j) MOD M) EXP (phi M - 1)))`;
      `\j:num. Cx(inv(&2))`; `Ap:num->bool`] QCOEFF_VSUM_QEXP1) THEN
    REWRITE_TAC[ASSUME `FINITE (Ap:num->bool)`] THEN ANTS_TAC THENL
     [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      MATCH_MP_TAC QEXP1_MODULAR_FORM_TPOW THEN
      MAP_EVERY EXISTS_TAC [`4`; `congruence_subgroup_1 M`] THEN
      REWRITE_TAC[CONGRUENCE_SUBGROUP_1_TRANSLATION] THEN
      USE_THEN "Gm" (fun th -> REWRITE_TAC[th]);
      DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
    SUBGOAL_THEN
     `vsum Ap (\j. Cx(inv(&2)) * qcoefficient (&1) ((G:int->complex->complex)
                     (&(((t * j) MOD M) EXP (phi M - 1)))) n) =
      vsum Ap (\j. Cx(inv(&2) * real_of_int((pE:int->(1->num)->int)
                     (&(((t * j) MOD M) EXP (phi M - 1))) (\i. n))))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      USE_THEN "qj" (fun th ->
        REWRITE_TAC[MATCH_MP th (ASSUME `j IN (Ap:num->bool)`)]) THEN
      REWRITE_TAC[CX_MUL];
      ALL_TAC] THEN
    REWRITE_TAC[VSUM_CX; CX_INJ; SUM_LMUL; GSYM int_isum] THEN
    MP_TAC(ISPECL [`M:num`; `Ap:num->bool`;
      `\j. (pE:int->(1->num)->int) (&(((t * j) MOD M) EXP (phi M - 1)))
             (\i. n)`] ISUM_PAIRED_COMPLEMENT_EVEN) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[ASSUME `FINITE (Ap:num->bool)`] THEN
      X_GEN_TAC `j:num` THEN DISCH_TAC THEN REPEAT CONJ_TAC THENL
       [USE_THEN "Apl" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        USE_THEN "Hc" (fun th ->
          REWRITE_TAC[MATCH_MP th (ASSUME `j IN (Ap:num->bool)`)]);
        USE_THEN "Hc" (fun th ->
          REWRITE_TAC[MATCH_MP th (ASSUME `j IN (Ap:num->bool)`)]);
        REWRITE_TAC[] THEN AP_THM_TAC THEN USE_THEN "pEs" MATCH_MP_TAC THEN
        DISJ2_TAC THEN USE_THEN "Hn" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[int_mul_th; int_of_num_th] THEN
      MATCH_ACCEPT_TAC(REAL_FIELD `!x:real. inv(&2) * &2 * x = x`)];
    ALL_TAC] THEN
SUBGOAL_THEN
   `isum {j | j IN Ap /\ 2 * j < M}
      (\j. (pE:int->(1->num)->int)
             (&(((num_of_int((A:mat2)$2$2 rem &M) * j) MOD M) EXP (phi M - 1)))
             (\i. 1)) = &0`
  (LABEL_TAC "P0") THENL
   [MATCH_MP_TAC ISUM_EQ_0 THEN X_GEN_TAC `j:num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    USE_THEN "pE1" (fun th -> REWRITE_TAC[th]) THEN
    MP_TAC(SPECL [`M:num`; `A:mat2`] GAMMA0_D_RESIDUE) THEN
    ASM_REWRITE_TAC[] THEN
    SPEC_TAC(`num_of_int((A:mat2)$2$2 rem &M)`,`d0:num`) THEN
    GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `coprime(d0 * j:num,M)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[COPRIME_LMUL]; ALL_TAC] THEN
    USE_THEN "Cx" (MP_TAC o SPEC `d0 * j:num`) THEN
    REWRITE_TAC[ASSUME `coprime(d0 * j:num,M)`; GSYM INT_OF_NUM_MUL] THEN
    SPEC_TAC(`&(((d0 * j) MOD M) EXP (phi M - 1)):int`,`c:int`) THEN
    GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `~((&1:int == c) (mod &M)) /\ ~((&1:int == --c) (mod &M))`
     (fun th -> REWRITE_TAC[th; INT_ADD_LID]) THEN
    USE_THEN "Apz" (MP_TAC o SPEC `j:num` o CONJUNCT2 o CONJUNCT2 o
      GEN_REWRITE_RULE I [zmod_unit_subgroup]) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `b:num` STRIP_ASSUME_TAC) THEN
    UNDISCH_TAC `b IN (Ap:num->bool)` THEN EXPAND_TAC "Ap" THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `h:num` MP_TAC o CONJUNCT2) THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
    USE_THEN "hd" (MP_TAC o SPEC `h:num` o REWRITE_RULE[NOT_EXISTS_THM]) THEN
    REWRITE_TAC[ASSUME `(h:num) IN H`] THEN
    UNDISCH_TAC `(&d0 == (A:mat2)$2$2) (mod &M)` THEN
    UNDISCH_TAC `(&j * &b == &1:int) (mod &M)` THEN
    UNDISCH_TAC `(c * &d0 * &j == &1:int) (mod &M)` THEN
    SPEC_TAC(`(A:mat2)$2$2`,`D:int`) THEN SPEC_TAC(`&b:int`,`B:int`) THEN
    SPEC_TAC(`&h:int`,`K:int`) THEN SPEC_TAC(`&d0:int`,`d:int`) THEN
    SPEC_TAC(`&j:int`,`J:int`) THEN SPEC_TAC(`&M:int`,`m:int`) THEN
    ACCEPT_TAC(SPEC `c:int` g0u_sign);
    ALL_TAC] THEN
SUBGOAL_THEN
   `isum {j | j IN Ap /\ 2 * j < M}
      (\j. (pE:int->(1->num)->int)
             (&(((1 * j) MOD M) EXP (phi M - 1))) (\i. 1)) = &1`
  (LABEL_TAC "P1") THENL
   [SUBGOAL_THEN
     `isum {j | j IN Ap /\ 2 * j < M}
        (\j. (pE:int->(1->num)->int)
               (&(((1 * j) MOD M) EXP (phi M - 1))) (\i. 1)) =
      isum {j | j IN Ap /\ 2 * j < M} (\j. if j = 1 then &1 else &0)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC ISUM_EQ THEN X_GEN_TAC `j:num` THEN
      REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
      USE_THEN "pE1" (fun th -> REWRITE_TAC[th]) THEN
      SUBGOAL_THEN `coprime(1 * j,M) /\ j < M` STRIP_ASSUME_TAC THENL
       [REWRITE_TAC[MULT_CLAUSES] THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
      USE_THEN "Cx" (MP_TAC o SPEC `1 * j`) THEN
      REWRITE_TAC[ASSUME `coprime(1 * j,M)`] THEN
      SPEC_TAC(`&(((1 * j) MOD M) EXP (phi M - 1)):int`,`c:int`) THEN
      GEN_TAC THEN REWRITE_TAC[MULT_CLAUSES] THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `((&1:int == c) (mod &M) <=> j = 1) /\ ~((&1:int == --c) (mod &M))`
       (fun th -> REWRITE_TAC[th; INT_ADD_RID]) THEN
      CONJ_TAC THENL
       [TRANS_TAC EQ_TRANS `(&j:int == &1) (mod &M)` THEN CONJ_TAC THENL
         [UNDISCH_TAC `(c * &j == &1:int) (mod &M)` THEN CONV_TAC INTEGER_RULE;
          REWRITE_TAC[GSYM num_congruent; CONG] THEN
          ASM_SIMP_TAC[MOD_LT; ARITH_RULE `3 <= M ==> 1 < M`]];
        DISCH_TAC THEN SUBGOAL_THEN `(&M:int) divides (&j + &1)` MP_TAC THENL
         [UNDISCH_TAC `(c * &j == &1:int) (mod &M)` THEN
          UNDISCH_TAC `(&1:int == --c) (mod &M)` THEN CONV_TAC INTEGER_RULE;
          ALL_TAC] THEN
        REWRITE_TAC[INT_OF_NUM_ADD; GSYM num_divides] THEN
        DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN ASM_ARITH_TAC];
      ALL_TAC] THEN
    REWRITE_TAC[ISUM_DELTA; IN_ELIM_THM] THEN
    SUBGOAL_THEN `(1:num) IN Ap /\ 2 * 1 < M` (fun th -> REWRITE_TAC[th]) THEN
    CONJ_TAC THENL [ALL_TAC; ASM_ARITH_TAC] THEN
    EXPAND_TAC "Ap" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    EXISTS_TAC `1` THEN REWRITE_TAC[INT_CONG_REFL] THEN
    FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [zmod_unit_subgroup]);
    ALL_TAC] THEN
SUBGOAL_THEN
   `~(int_series_c (k:A ring)
       (\m:1->num. if m one = 0 then &1 else &240 * &(divisor_sum 3 (m one))) =
      ring_0(laurent_field k))`
  (LABEL_TAC "E0") THENL
   [ASM_SIMP_TAC[INT_SERIES_C_EQ_0] THEN
    DISCH_THEN(MP_TAC o SPEC `(\i:1. 0)`) THEN
    REWRITE_TAC[RING_OF_INT_OF_NUM; RING_OF_NUM_1] THEN
    ASM_SIMP_TAC[FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  SUBGOAL_THEN `!p. int_series_c (k:A ring) p IN ring_carrier(laurent_field k)`
  (LABEL_TAC "Lc") THENL
   [REWRITE_TAC[INT_SERIES_C] THEN GEN_TAC THEN
    FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT1 o MATCH_MP LRF_EMBED) THEN
    REWRITE_TAC[LRW_POWSER1_CARRIER; COEFF; RING_OF_INT];
    ALL_TAC] THEN
  SUBGOAL_THEN `A IN group_carrier modular_group /\
      gammaH M H SUBSET group_carrier modular_group` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; gammaH; IN_ELIM_THM] THEN
    ASM_SMT_TAC[GAMMA0_IN_SL2Z];
    ALL_TAC] THEN
  MP_TAC(SPECL [`M:num`; `A:mat2`] GAMMA0_D_RESIDUE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
MAP_EVERY EXISTS_TAC
   [`4`; `\z. Cx(inv(&2)) * (V:num->complex->complex) 1 z`; `eisenstein_e 4`;
    `\z. Cx(inv(&2)) * (V:num->complex->complex)
                         (num_of_int((A:mat2)$2$2 rem &M)) z`;
    `eisenstein_e 4`;
    `\i. isum {j | j IN Ap /\ 2 * j < M}
           (\j. (pE:int->(1->num)->int)
                  (&(((1 * j) MOD M) EXP (phi M - 1))) i)`;
    `\m:1->num. if m one =
        0 then (&1:int) else &240 * &(divisor_sum 3 (m one))`;
    `\i. isum {j | j IN Ap /\ 2 * j < M}
           (\j. (pE:int->(1->num)->int)
                  (&(((num_of_int((A:mat2)$2$2 rem &M) * j) MOD M) EXP
                     (phi M - 1))) i)`;
    `\m:1->num. if m one =
        0 then (&1:int) else &240 * &(divisor_sum 3 (m one))`;
    `Cx(&1)`] THEN
  REWRITE_TAC[IS_INTEGRAL_QEXP_EISNORM_4] THEN
  USE_THEN "E0" (fun th -> REWRITE_TAC[th]) THEN
REPEAT CONJ_TAC THENL
   [REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ; ARITH_EQ];
    REWRITE_TAC[MODULAR_FORM_ALT] THEN
    MATCH_MP_TAC MODULAR_FORM_MULT_SUBSET THEN
    EXISTS_TAC `gammaH M Ap` THEN
    REWRITE_TAC[ASSUME `gammaH M H SUBSET gammaH M Ap`; GSYM MODULAR_FORM_ALT]
    THEN
    MATCH_MP_TAC MODULAR_FORM_CMUL THEN REWRITE_TAC[ETA_AX] THEN
    USE_THEN "Vm" (fun th -> REWRITE_TAC[th]);
    REWRITE_TAC[MODULAR_FORM_ALT] THEN
    MATCH_MP_TAC MODULAR_FORM_MULT_SUBSET THEN
    EXISTS_TAC `group_carrier modular_group` THEN
    REWRITE_TAC[ASSUME `gammaH M H SUBSET
                group_carrier modular_group`; GSYM MODULAR_FORM_ALT] THEN
    MATCH_MP_TAC EISNORM_MODULAR_FORM THEN REWRITE_TAC[ARITH];
    REWRITE_TAC[MODULAR_FORM_ALT] THEN
    MATCH_MP_TAC MODULAR_FORM_MULT_SUBSET THEN
    EXISTS_TAC `gammaH M Ap` THEN
    REWRITE_TAC[ASSUME `gammaH M H SUBSET gammaH M Ap`; GSYM MODULAR_FORM_ALT]
    THEN
    MATCH_MP_TAC MODULAR_FORM_CMUL THEN REWRITE_TAC[ETA_AX] THEN
    USE_THEN "Vm" (fun th -> REWRITE_TAC[th]);
    REWRITE_TAC[MODULAR_FORM_ALT] THEN
    MATCH_MP_TAC MODULAR_FORM_MULT_SUBSET THEN
    EXISTS_TAC `group_carrier modular_group` THEN
    REWRITE_TAC[ASSUME `gammaH M H SUBSET
                group_carrier modular_group`; GSYM MODULAR_FORM_ALT] THEN
    MATCH_MP_TAC EISNORM_MODULAR_FORM THEN REWRITE_TAC[ARITH];
    USE_THEN "Vq" MATCH_MP_TAC THEN REWRITE_TAC[COPRIME_1];
    USE_THEN "Vq" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    USE_THEN "Vs" (MP_TAC o SPECL [`1`; `A:mat2`; `z:complex`]) THEN
    REWRITE_TAC[MODULAR_SLASH_NUM; ASSUME `A IN
                congruence_subgroup_0 M`; ASSUME `z IN
                upper_halfplane`;
                MULT_CLAUSES] THEN
    SIMP_TAC[MOD_LT; ASSUME `num_of_int ((A:mat2)$2$2 rem &M) < M`] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN CONV_TAC COMPLEX_RING;
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    MP_TAC(SPEC `4` EISNORM_MODULAR_FORM) THEN
    REWRITE_TAC[ARITH; MODULAR_FORM_ALT; modular_form_mult] THEN
    DISCH_THEN(MP_TAC o SPECL [`A:mat2`; `z:complex`] o
      CONJUNCT1 o CONJUNCT2) THEN
    REWRITE_TAC[ASSUME `A IN group_carrier modular_group`; ASSUME `z IN
                upper_halfplane`; COMPLEX_MUL_LID] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]);
    DISCH_TAC THEN
    SUBGOAL_THEN
     `int_series_c (k:A ring)
        (\i. isum {j | j IN Ap /\ 2 * j < M}
               (\j. (pE:int->(1->num)->int)
                      (&(((1 * j) MOD M) EXP (phi M - 1))) i)) =
      int_series_c k
        (\i. isum {j | j IN Ap /\ 2 * j < M}
               (\j. pE (&(((num_of_int((A:mat2)$2$2 rem &M) * j) MOD M) EXP
                          (phi M - 1))) i))`
    MP_TAC THENL
     [MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_RCANCEL THEN
      MAP_EVERY EXISTS_TAC
       [`laurent_field (k:A ring)`;
        `int_series_c (k:A ring) (\m:1->num. if m one = 0 then (&1:int)
                                  else &240 * &(divisor_sum 3 (m one)))`] THEN
      USE_THEN "Lc" (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "E0" (fun th -> REWRITE_TAC[th]) THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC FIELD_IMP_INTEGRAL_DOMAIN THEN ASM_SIMP_TAC[LRF_BASICS];
        ALL_TAC] THEN
      FIRST_X_ASSUM(SUBST1_TAC o check (is_eq o concl)) THEN
      MATCH_MP_TAC RING_MUL_SYM THEN USE_THEN "Lc" (fun th -> REWRITE_TAC[th]);
      ALL_TAC] THEN
    SIMP_TAC[INT_SERIES_C_EQ; ASSUME `field (k:A ring)`] THEN
    DISCH_THEN(MP_TAC o SPEC `(\i:1. 1)`) THEN
    USE_THEN "P1" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "P0" (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[RING_OF_INT_OF_NUM; RING_OF_NUM_1; RING_OF_NUM_0] THEN
    ASM_SIMP_TAC[FIELD_NONTRIVIAL]]);;

the_interface := modcurve_gamma0unitsfaith_saved_interface;;
