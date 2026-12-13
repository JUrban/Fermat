(* ========================================================================= *)
(* Slot places of the base-changed X0(N) function field. Over a field K with *)
(* a root of unity z of exact order N, two embeddings iota, iota' of L =     *)
(* laurent_base_change (Q,K) h (X0(N)) into K((q)) that fix the constants,   *)
(* send j to j(q^N) and j(q^N) to                                            *)
(* j((z^(b a) q)^(a a)) resp. j((z^(b' a') q)^(a' a')), and that give        *)
(* the places w, w' of L (ord_w x * g = ord(iota x), g > 0), have w = w'     *)
(* exactly when a = a' and b == b' mod gcd(a,N/a). Forward: orders at j      *)
(* and j(q^N) give g = g' and a = a'; a leading-coefficient comparison at    *)
(* j(q^N)^n - c j^m (a = e m, N/a = e n) gives z^(b' a n) = z^(b a n).       *)
(* Converse: a q-twist by z^k carries iota to iota' on the generators.       *)
(* ========================================================================= *)
(* Pruned for this repository: 2 of the 6 theorems of this file are kept.    *)

let modcurve_slotplace_saved_interface = !the_interface;;
needs "Library/binomial.ml";;
needs "Library/iter.ml";;
needs "Library/prime.ml";;
needs "Library/pocklington.ml";;
needs "Library/wo.ml";;
needs "Library/card.ml";;
needs "Library/ringtheory.ml";;
needs "Library/permutations.ml";;
needs "Library/ring_det.ml";;
needs "Library/matroids.ml";;
needs "Library/fieldtheory.ml";;
needs "Library/products.ml";;
needs "ANT/algmisc.ml";;
needs "ANT/integral.ml";;
needs "ANT/ideal_arith.ml";;
needs "ANT/dedekind.ml";;
needs "ANT/dedekind_struct.ml";;
needs "ANT/dedekind_local.ml";;
needs "ANT/dedekind_valuation.ml";;
needs "ANT/ideal_norm.ml";;
needs "Library/isum.ml";;
needs "ANT/zlattice.ml";;
needs "ANT/numfield.ml";;
needs "ANT/ring_of_integers.ml";;
needs "ANT/norm_index.ml";;
needs "ANT/classgroup.ml";;
needs "ANT/prime_split.ml";;
needs "ANT/discriminant.ml";;
needs "ANT/trace_form.ml";;
needs "ANT/relative_split.ml";;
needs "Library/frag.ml";;
needs "Library/grouptheory.ml";;
needs "Library/ring_groups.ml";;
needs "Library/modules.ml";;
needs "Library/vectorspaces.ml";;
needs "ANT/valuation_ring.ml";;
needs "Library/pidmodules.ml";;
needs "Library/symmetric_group.ml";;
needs "Library/matrix_groups.ml";;
needs "Library/linear_algebra.ml";;
needs "Library/tensor.ml";;
needs "Algebra/localization.ml";;
needs "Algebra/algebras.ml";;
needs "Algebra/primes.ml";;
needs "Algebra/integral.ml";;
needs "Algebra/completion.ml";;
needs "Library/galois.ml";;
needs "Library/finite_fields.ml";;
needs "ANT/decomposition.ml";;
needs "ANT/relative_degree.ml";;
needs "ANT/nf_valuation.ml";;
needs "ANT/integrality.ml";;
needs "ANT/dedekind_kummer.ml";;
needs "Algebra/kahler.ml";;
needs "Library/floor.ml";;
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
needs "Algebra/nullstellensatz.ml";;
needs "Algebra/primary.ml";;
needs "Algebra/artinian.ml";;
needs "Algebra/dimension.ml";;
needs "Permutation/morelist.ml";;
needs "Permutation/permuted.ml";;
needs "Algebra/regular.ml";;
needs "Algebra/completelocal.ml";;
needs "Algebra/dvr.ml";;
needs "Algebra/flatness.ml";;
needs "ANT/integral_primes.ml";;
needs "Library/integer.ml";;
needs "Library/multiplicative.ml";;
needs "Library/primitive.ml";;
needs "EC/misc.ml";;
needs "EC/weierstrass.ml";;
needs "ANT/ufd.ml";;
needs "ANT/hensel.ml";;
needs "ANT/ideal_euler.ml";;
needs "ANT/dedekind_absolute.ml";;
needs "ANT/linear_forms.ml";;
needs "ANT/hermite_inequality.ml";;
needs "ANT/dedekind_extension.ml";;
needs "ANT/classgroup_group.ml";;
needs "ANT/fractional_ideals.ml";;
needs "ANT/dedekind_criteria.ml";;
needs "ANT/power_basis.ml";;
needs "ANT/finite_field_trace.ml";;
needs "ANT/ramification.ml";;
needs "ANT/different.ml";;
needs "ANT/power_basis_index.ml";;
needs "ANT/different_extension.ml";;
needs "ANT/different_exponent.ml";;
needs "ANT/eisenstein.ml";;
needs "ANT/quadratic.ml";;
needs "ANT/quadratic_split.ml";;
needs "ANT/splitting_types.ml";;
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
needs "Multivariate/gamma.ml";;
needs "Library/agm.ml";;
needs "Examples/mangoldt.ml";;
needs "100/dirichlet.ml";;
needs "100/perfect.ml";;
needs "100/sqrt.ml";;
needs "Multivariate/lpspaces.ml";;
needs "100/fourier.ml";;
needs "FLT/modcurve_heckefinite.ml";;
needs "FLT/modcurve_degreebc.ml";;
needs "FLT/modcurve_fieldgen.ml";;
needs "FLT/modcurve_unitseries.ml";;
needs "FLT/modcurve_eqfull.ml";;
needs "FLT/modcurve_jqprimeadjoin.ml";;
needs "FLT/curveplace.ml";;
needs "FLT/modcurve_phigen.ml";;
needs "FLT/modcurve_sharpmonic.ml";;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* General lemma: the coefficient of q^(n i) in z(q^n) is the                *)
(* coefficient of q^i in z.                                                  *)
(* ------------------------------------------------------------------------- *)

let LAURENT_COEFF_QEXPAND_MUL = prove
 (`!(k:A ring) n z (i:int).
     field k /\ ~(n = 0) /\ z IN ring_carrier(laurent_field k)
     ==> laurent_coeff k (&n * i) (laurent_qexpand k n z) =
         laurent_coeff k i z`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `n:num`; `z:((1->num)->A)#((1->num)->A)->bool`]
    LAURENT_QEXPAND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `&n * i:int` o CONJUNCT2) THEN
  SIMP_TAC[INT_DIVIDES_RMUL; INT_DIVIDES_REFL] THEN DISCH_THEN SUBST1_TAC THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  ASM_SIMP_TAC[INT_DIV_MUL; INT_OF_NUM_EQ]);;

(* ------------------------------------------------------------------------- *)
(* General lemma: a q-twist fixes the constant Laurent series.               *)
(* ------------------------------------------------------------------------- *)

let LAURENT_QTWIST_CONST = prove
 (`!(k:A ring) v c.
     field k /\ v IN ring_carrier k /\ ~(v = ring_0 k) /\ c IN ring_carrier k
     ==> laurent_qtwist k v (laurent_const k c) = laurent_const k c`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!i. group_zpow (unit_group k) v i IN ring_carrier (k:A ring)`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`unit_group(k:A ring)`; `v:A`; `i:int`] GROUP_ZPOW) THEN
    ASM_SIMP_TAC[UNIT_GROUP; IN_ELIM_THM; FIELD_UNIT] THEN MESON_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC LAURENT_COEFF_EQ THEN EXISTS_TAC `k:A ring` THEN
  ASM_SIMP_TAC[LAURENT_COEFF_QTWIST; LAURENT_CONST] THEN
  GEN_TAC THEN COND_CASES_TAC THEN
  ASM_SIMP_TAC[RING_MUL_RZERO; GROUP_ZPOW_0; UNIT_GROUP; RING_MUL_LID]);;

(* ------------------------------------------------------------------------- *)
(* Local copies (inner lets): lqe0_sp is LAURENT_QEXPAND_EQ_0 of             *)
(* FLT/jonediamondaut.ml; rheq_sp is RING_HOMOMORPHISMS_EQ_ON_SUBFIELD_      *)
(* GENERATED of FLT/jonediamondaut.ml; fhnz_sp has the content of            *)
(* RING_HOMOMORPHISM_FIELD_INJECTIVE_STRICT of FLT/datumstrict.ml.           *)
(* ------------------------------------------------------------------------- *)

prioritize_real();;

the_interface := modcurve_slotplace_saved_interface;;
