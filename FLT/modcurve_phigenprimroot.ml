(* ========================================================================= *)
(* Phi_p splits over any field with a primitive p-th root of unity.          *)
(* Two corollaries of MODULAR_PHIGEN_SPLITS_PRIME_AT_SLOT (z of order N      *)
(* with p | N) for N = p: the slot form and the plain form.                  *)
(* No new definitions, overloads or infix. Numeral priority:                 *)
(* num, pinned after the needs; prioritize_real at the end, then the         *)
(* interface is restored.                                                    *)
(* ========================================================================= *)

type_invention_error := false;;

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
needs "100/perfect.ml";;
needs "100/sqrt.ml";;
needs "Multivariate/lpspaces.ml";;
needs "100/fourier.ml";;
needs "FLT/modcurve_phigenslot.ml";;

type_invention_error := true;;

let modcurve_phigenprimroot_saved_interface = !the_interface;;

prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* MODULAR_PHIGEN_SPLITS_PRIME_AT_SLOT_OF_PRIMITIVE_ROOT: for a field k, z   *)
(* of order p prime, e <> 0 and u <> 0, Phi_p(X, j_e(u^p q^p))               *)
(* = (X - j(u^(p^2) q^(p^2 e))) prod_b<p (X - j(u z^b q^e)): the case N = p  *)
(* of MODULAR_PHIGEN_SPLITS_PRIME_AT_SLOT of FLT/modcurve_phigenslot.ml.     *)
(* ------------------------------------------------------------------------- *)

let MODULAR_PHIGEN_SPLITS_PRIME_AT_SLOT_OF_PRIMITIVE_ROOT = prove
 (`!(k:A ring) (z:A) p (c:num->num->int) m e (u:A).
        field k /\ z IN ring_carrier k /\ ring_order k z = p /\ prime p /\
        (!a b. m < a \/ m < b ==> c a b = &0) /\
        (!b. c (dedekind_psi p) b = if b = 0 then &1 else &0) /\
        (!a b. dedekind_psi p < a ==> c a b = &0) /\
        laurent_zpoly2 rational_field c m (modular_jq rational_field)
         (laurent_qexpand rational_field p (modular_jq rational_field)) =
        ring_0 (laurent_field rational_field) /\
        ~(e = 0) /\ u IN ring_carrier k /\ ~(u = ring_0 k)
        ==> (\a. poly_extend (integer_ring,laurent_field k)
                   (ring_of_int (laurent_field k))
                   (\v:1. laurent_qexpand k (p * e)
                            (laurent_qtwist k (ring_pow k u p) (modular_jq k)))
                   a) o
            (\a:1->num b:1->num. c (a one) (b one)) =
            ring_mul (poly_ring (laurent_field k) (:1))
             (poly_sub (laurent_field k) (poly_var (laurent_field k) one)
               (poly_const (laurent_field k)
                 (laurent_qexpand k (p * (p * e))
                   (laurent_qtwist k (ring_pow k u (p * p)) (modular_jq k)))))
             (ring_product (poly_ring (laurent_field k) (:1)) {b | b < p}
               (\b. poly_sub (laurent_field k) (poly_var (laurent_field k) one)
                      (poly_const (laurent_field k)
                        (laurent_qexpand k e
                          (laurent_qtwist k (ring_mul k u (ring_pow k z b))
                            (modular_jq k))))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `p:num`; `z:A`; `p:num`; `c:num->num->int`;
                `m:num`; `e:num`; `u:A`]
    MODULAR_PHIGEN_SPLITS_PRIME_AT_SLOT) THEN
  ASM_SIMP_TAC[DIVIDES_REFL; DIV_REFL; PRIME_IMP_NZ; MULT_CLAUSES]);;

(* ------------------------------------------------------------------------- *)
(* MODULAR_PHIGEN_SPLITS_PRIME_OF_PRIMITIVE_ROOT: for a field k and z of     *)
(* order p prime, Phi_p(X, j(q^p)) = (X - j(q^(p^2))) prod_b<p               *)
(* (X - j(z^b q)): the case e = 1, u = 1 of the slot form above              *)
(* (LAURENT_QEXPAND_1, LAURENT_QTWIST_1).                                    *)
(* ------------------------------------------------------------------------- *)

let MODULAR_PHIGEN_SPLITS_PRIME_OF_PRIMITIVE_ROOT = prove
 (`!(k:A ring) (z:A) p (c:num->num->int) m.
        field k /\ z IN ring_carrier k /\ ring_order k z = p /\ prime p /\
        (!a b. m < a \/ m < b ==> c a b = &0) /\
        (!b. c (dedekind_psi p) b = if b = 0 then &1 else &0) /\
        (!a b. dedekind_psi p < a ==> c a b = &0) /\
        laurent_zpoly2 rational_field c m (modular_jq rational_field)
         (laurent_qexpand rational_field p (modular_jq rational_field)) =
        ring_0 (laurent_field rational_field)
        ==> (\a. poly_extend (integer_ring,laurent_field k)
                   (ring_of_int (laurent_field k))
                   (\v:1. laurent_qexpand k p (modular_jq k)) a) o
            (\a:1->num b:1->num. c (a one) (b one)) =
            ring_mul (poly_ring (laurent_field k) (:1))
             (poly_sub (laurent_field k) (poly_var (laurent_field k) one)
               (poly_const (laurent_field k)
                 (laurent_qexpand k (p * p) (modular_jq k))))
             (ring_product (poly_ring (laurent_field k) (:1)) {b | b < p}
               (\b. poly_sub (laurent_field k) (poly_var (laurent_field k) one)
                      (poly_const (laurent_field k)
                        (laurent_qtwist k (ring_pow k z b) (modular_jq k)))))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(z:A = ring_0 k)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `ring_order k (ring_0 k:A) = p` THEN
    ASM_SIMP_TAC[RING_ORDER_0; TRIVIAL_RING_10; FIELD_NONTRIVIAL] THEN
    ASM_MESON_TAC[PRIME_IMP_NZ];
    ALL_TAC] THEN
  MP_TAC(SPECL [`k:A ring`; `z:A`; `p:num`; `c:num->num->int`; `m:num`;
                `1:num`; `ring_1 k:A`]
    MODULAR_PHIGEN_SPLITS_PRIME_AT_SLOT_OF_PRIMITIVE_ROOT) THEN
  ASM_SIMP_TAC[RING_1; RING_POW_ONE; RING_MUL_LID; RING_POW; MULT_CLAUSES;
               ARITH_EQ; FIELD_NONTRIVIAL; MODULAR_JQ; LAURENT_QTWIST_1;
               LAURENT_COEFF_QTWIST; FIELD_POW_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
               LAURENT_QEXPAND_1]);;

prioritize_real();;

the_interface := modcurve_phigenprimroot_saved_interface;;
