(* ========================================================================= *)
(* Coset substitution and q-parameters. Part 1: the q-expansion              *)
(* coefficients of the coset substitution of a Laurent series S, summed      *)
(* at height N = a d, realize the q-expansion of S at height 1 at the        *)
(* point (a z + b) / d. Part 2: the q-expansion of z |-> f((a z + b) / d)    *)
(* at height N is the coset substitution of the q-expansion of f; the        *)
(* unconditional q-expansion sums and their uniqueness are general           *)
(* lemmas.                                                                   *)
(*                                                                           *)
(* No new definitions, overloads or infix. Numeral priority: real, pinned    *)
(* after the needs; the interface is restored at the end.                    *)
(* ========================================================================= *)
(* Pruned for this repository: 3 of the 6 theorems of this file are kept.    *)

needs "Multivariate/lpspaces.ml";;
needs "100/fourier.ml";;
needs "Library/wo.ml";;
needs "Library/card.ml";;
needs "Library/matroids.ml";;
needs "Library/binomial.ml";;
needs "Library/iter.ml";;
needs "Library/prime.ml";;
needs "Library/pocklington.ml";;
needs "Library/ringtheory.ml";;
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
needs "Algebra/dimension.ml";;
needs "Permutation/morelist.ml";;
needs "Permutation/permuted.ml";;
needs "Algebra/regular.ml";;
needs "Algebra/completelocal.ml";;
needs "Algebra/dvr.ml";;
needs "Algebra/flatness.ml";;
needs "Multivariate/gamma.ml";;
needs "Library/agm.ml";;
needs "Examples/mangoldt.ml";;
needs "100/dirichlet.ml";;
needs "FLT/modcurve_phigen.ml";;
needs "FLT/modcurve_phigensum.ml";;
needs "FLT/modcurve_unitseries.ml";;

let modcurve_cosetqparam_saved_interface = !the_interface;;

prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* If the q-expansion of S at height 1 sums to x at (a z + b) / d, where     *)
(* a d = N, then the coefficients of the coset substitution of S by          *)
(* c = exp(2 pi i / N), a and b sum to x at z at height N.                   *)
(* ------------------------------------------------------------------------- *)

let HASSUM_COSETSUBST_COEFF_MUL_QPARAM_POW = prove
 (`!N a b d (c:complex) S z x.
     ~(N = 0) /\ a * d = N /\ ~(a = 0) /\
     c = cexp(Cx(&2) * Cx pi * ii / Cx(&N)) /\
     S IN ring_carrier(laurent_field complex_ring) /\
     ((\m:int. laurent_coeff complex_ring m S *
               nome (&1) (Cx(real_of_int m) *
                           ((Cx(&a) * z + Cx(&b)) / Cx(&d)))) family_sums x)
      (:int)
     ==> ((\m:int. laurent_coeff complex_ring m
                     (laurent_cosetsubst complex_ring c a b S) *
                   nome (&N) (Cx(real_of_int m) * z)) family_sums x) (:int)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(a * a = 0) /\ ~(d = 0)` STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[MULT_EQ_0] THEN ASM_MESON_TAC[MULT_CLAUSES];
    ALL_TAC] THEN
  UNDISCH_TAC
   `((\m:int. laurent_coeff complex_ring m S *
              nome (&1) (Cx(real_of_int m) *
                          ((Cx(&a) * z + Cx(&b)) / Cx(&d)))) family_sums x)
     (:int)` THEN
  ASM_SIMP_TAC[LAURENT_COEFF_COSETSUBST; FIELD_COMPLEX_RING;
               COMPLEX_RING_CLAUSES; IN_UNIV; CEXP_NZ; COMPLEX_RING_POW;
               GSYM CEXP_N; CEXP_UNIT_GROUP_ZPOW] THEN
  W(MP_TAC o PART_MATCH (lhand o rand)
     (ISPECL [`(:int)`; `IMAGE (\n:int. &(a * a) * n) (:int)`]
       FAMILY_SUMS_SUPERSET) o rand o snd) THEN
  REWRITE_TAC[SUBSET_UNIV; IN_UNIV; IN_IMAGE] THEN ANTS_TAC THENL
   [X_GEN_TAC `m:int` THEN DISCH_TAC THEN
    SUBGOAL_THEN `~((&(a * a):int) divides m)` (fun th -> REWRITE_TAC[th]) THENL
     [REWRITE_TAC[int_divides] THEN ASM_MESON_TAC[INT_MUL_SYM]; ALL_TAC] THEN
    REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_VEC_0];
    DISCH_THEN SUBST1_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) FAMILY_SUMS_REINDEX o rand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[IN_UNIV] THEN REPEAT GEN_TAC THEN
    MATCH_MP_TAC(INT_RING `~(a:int = &0) ==> a * x = a * y ==> x = y`) THEN
    ASM_REWRITE_TAC[INT_OF_NUM_EQ];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC(ONCE_REWRITE_RULE[IMP_CONJ] FAMILY_SUMS_EQ) THEN
  REWRITE_TAC[IN_UNIV; o_THM] THEN X_GEN_TAC `n:int` THEN
  SUBGOAL_THEN `(&(a * a):int) divides &(a * a) * n /\
                (&(a * a) * n) div &(a * a) = n`
   (fun th -> REWRITE_TAC[th]) THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC INT_DIVIDES_RMUL THEN REWRITE_TAC[INT_DIVIDES_REFL];
      ASM_SIMP_TAC[INT_DIV_MUL; INT_OF_NUM_EQ]];
    ALL_TAC] THEN
  MATCH_MP_TAC(COMPLEX_RING
   `e1 * e2 = e:complex ==> s * e = (e1 * s) * e2`) THEN
  REWRITE_TAC[nome; GSYM CEXP_ADD] THEN AP_TERM_TAC THEN
  REWRITE_TAC[int_mul_th; int_of_num_th; CX_MUL] THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check
    (fun th -> is_eq(concl th) && is_var(rand(concl th)) &&
               fst(dest_var(rand(concl th))) = "N")) THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_MUL; CX_MUL] THEN
  SUBGOAL_THEN `~(Cx(&a) = Cx(&0)) /\ ~(Cx(&d) = Cx(&0))` MP_TAC THENL
   [ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ]; ALL_TAC] THEN
  CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* The q-expansion of a holomorphic function of period h, bounded at         *)
(* infinity, sums unconditionally on the upper half plane, also as a         *)
(* sum over the integers of the coefficients of its Laurent series.          *)
(* ------------------------------------------------------------------------- *)

let QCOEFF_USUMS = prove
 (`!h (f:complex->complex) z.
     &0 < h /\ f holomorphic_on upper_halfplane /\
     (!z. z IN upper_halfplane ==> f(z + Cx h) = f z) /\
     bounded_at_infinity f /\ z IN upper_halfplane
     ==> ((\n. qcoefficient h f n * nome h z pow n) family_sums (f z)) (:num)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC USUMS_OF_SUMS_NORM_SUMMABLE THEN
  CONJ_TAC THENL [ASM_MESON_TAC[QCOEFF]; BETA_TAC] THEN
  MATCH_MP_TAC POWER_SERIES_CONV_IMP_ABSCONV THEN
  EXISTS_TAC `nome h (ii * Cx(Im z / &2))` THEN CONJ_TAC THENL
   [REWRITE_TAC[summable] THEN
    EXISTS_TAC `(f:complex->complex)(ii * Cx(Im z / &2))` THEN
    MP_TAC(SPECL [`h:real`; `f:complex->complex`] QCOEFF) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    UNDISCH_TAC `(z:complex) IN upper_halfplane` THEN
    REWRITE_TAC[IN_UPPER_HALFPLANE; IM_MUL_II; RE_CX] THEN REAL_ARITH_TAC;
    REWRITE_TAC[NORM_NOME; REAL_EXP_MONO_LT; IM_MUL_II; RE_CX] THEN
    UNDISCH_TAC `(z:complex) IN upper_halfplane` THEN
    REWRITE_TAC[IN_UPPER_HALFPLANE] THEN
    DISCH_TAC THEN REWRITE_TAC[REAL_LT_NEG2] THEN
    SUBGOAL_THEN `&0 < pi * Im z / h` MP_TAC THENL
     [ASM_SIMP_TAC[REAL_LT_MUL; REAL_LT_DIV; PI_POS];
      REWRITE_TAC[real_div] THEN REAL_ARITH_TAC]]);;

let QCOEFF_LAURENT_USUMS = prove
 (`!h (f:complex->complex) z.
     &0 < h /\ f holomorphic_on upper_halfplane /\
     (!z. z IN upper_halfplane ==> f(z + Cx h) = f z) /\
     bounded_at_infinity f /\ z IN upper_halfplane
     ==> ((\m:int. laurent_coeff complex_ring m
                     (laurent_embed complex_ring
                        (\m:1->num. qcoefficient h f (m one))) *
                   nome h (Cx(real_of_int m) * z)) family_sums (f z)) (:int)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\m:1->num. qcoefficient h (f:complex->complex) (m one)) IN
    ring_carrier(powser_ring complex_ring (:1))`
  ASSUME_TAC THENL
   [REWRITE_TAC[POWSER_RING; IN_ELIM_THM; SUBSET_UNIV; ring_powerseries;
                COMPLEX_RING_CLAUSES; IN_UNIV; INFINITE;
                FINITE_MONOMIAL_VARS_1];
    ALL_TAC] THEN
  ASM_SIMP_TAC[LAURENT_COEFF_EMBED; FIELD_COMPLEX_RING; COEFF] THEN
  REWRITE_TAC[COMPLEX_RING_CLAUSES] THEN
  W(MP_TAC o PART_MATCH (lhand o rand)
     (ISPECL [`(:int)`; `IMAGE (\n:num. (&n:int)) (:num)`]
      FAMILY_SUMS_SUPERSET) o
     snd) THEN
  REWRITE_TAC[SUBSET_UNIV; IN_UNIV; IN_IMAGE] THEN ANTS_TAC THENL
   [X_GEN_TAC `m:int` THEN DISCH_TAC THEN
    SUBGOAL_THEN `~(&0:int <= m)` (fun th -> REWRITE_TAC[th]) THENL
     [ASM_MESON_TAC[INT_OF_NUM_OF_INT]; ALL_TAC] THEN
    REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_VEC_0];
    DISCH_THEN SUBST1_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) FAMILY_SUMS_REINDEX o snd) THEN
  ANTS_TAC THENL [SIMP_TAC[IN_UNIV; INT_OF_NUM_EQ]; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[o_DEF; INT_POS; NUM_OF_INT_OF_NUM; int_of_num_th] THEN
  SUBGOAL_THEN
   `!n. nome h (Cx(&n) * z) = nome h z pow n`
   (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN REWRITE_TAC[nome; GSYM CEXP_N] THEN AP_TERM_TAC THEN
    CONV_TAC COMPLEX_FIELD;
    MATCH_MP_TAC QCOEFF_USUMS THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* If g z = f((a z + b) / d) with a d = N for f holomorphic of period 1      *)
(* and bounded at infinity, then g has period N, is holomorphic and          *)
(* bounded at infinity, and its q-expansion at height N is the coset         *)
(* substitution of the q-expansion of f by exp(2 pi i / N), a and b.         *)
(* ------------------------------------------------------------------------- *)

the_interface := modcurve_cosetqparam_saved_interface;;
