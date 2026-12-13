(* ========================================================================= *)
(* Localization of the modular ring at a point: for a field l, a subset S of *)
(* l, a reduction red from S to a field k and a point (a,b) of k, the        *)
(* Laurent series f = r(j,j_N) / s(j,j_N) with r, s polynomials in 2         *)
(* variables over S and s(a,b) nonzero after red form a subring of the       *)
(* Laurent field of l; every element of the field generated over a subfield  *)
(* K by the constants, j(q) and j(q^N) is a fraction of two such series over *)
(* the coefficient subring v INTER K of a valuation subring v. The           *)
(* polynomials in 2 variables over S are poly_ring (subring_generated l S)   *)
(* {0,1} and their evaluation is poly_extend; the constants are              *)
(* laurent_const, j(q) is modular_jq and j(q^N) is laurent_qexpand N of      *)
(* modular_jq. The reduction on v INTER K is red itself                      *)
(* (RED_RESTRICT_HOMOMORPHISM). The file needs FLT/nodecoeffdvr.ml           *)
(* (coeff_subring).                                                          *)
(*                                                                           *)
(* Definitions and theorems: node_modular_eval, node_point_eval,             *)
(* node_localized_at_point, node_field_over, RED_RESTRICT_HOMOMORPHISM and   *)
(* NODE_EXISTS_MUL_EQ_OF_MEM_FIELD_OVER.                                     *)
(* ========================================================================= *)
(* Pruned for this repository: 1 of the 9 theorems of this file is kept.     *)

type_invention_error := false;;
needs "Library/binomial.ml";;
type_invention_error := false;;
needs "Library/pocklington.ml";;
type_invention_error := false;;
needs "Library/wo.ml";;
type_invention_error := false;;
needs "Library/card.ml";;
type_invention_error := false;;
needs "Library/prime.ml";;
type_invention_error := false;;
needs "Library/iter.ml";;
type_invention_error := false;;
needs "Library/ringtheory.ml";;
type_invention_error := false;;
needs "Library/matroids.ml";;
type_invention_error := false;;
needs "Library/permutations.ml";;
type_invention_error := false;;
needs "Library/ring_det.ml";;
type_invention_error := false;;
needs "Library/fieldtheory.ml";;
type_invention_error := false;;
needs "Library/integer.ml";;
type_invention_error := false;;
needs "Library/isum.ml";;
type_invention_error := false;;
needs "Library/products.ml";;
type_invention_error := false;;
needs "Library/multiplicative.ml";;
type_invention_error := false;;
needs "Library/primitive.ml";;
type_invention_error := false;;
needs "Library/frag.ml";;
type_invention_error := false;;
needs "Library/grouptheory.ml";;
type_invention_error := false;;
needs "EC/misc.ml";;
type_invention_error := false;;
needs "EC/weierstrass.ml";;
type_invention_error := false;;
needs "Library/floor.ml";;
type_invention_error := false;;
needs "ANT/algmisc.ml";;
type_invention_error := false;;
needs "ANT/ufd.ml";;
type_invention_error := false;;
needs "ANT/integral.ml";;
type_invention_error := false;;
needs "ANT/integral_primes.ml";;
type_invention_error := false;;
needs "ANT/ideal_arith.ml";;
type_invention_error := false;;
needs "ANT/hensel.ml";;
type_invention_error := false;;
needs "ANT/dedekind.ml";;
type_invention_error := false;;
needs "ANT/dedekind_struct.ml";;
type_invention_error := false;;
needs "ANT/dedekind_local.ml";;
type_invention_error := false;;
needs "ANT/dedekind_valuation.ml";;
type_invention_error := false;;
needs "ANT/valuation_ring.ml";;
type_invention_error := false;;
needs "ANT/ideal_norm.ml";;
type_invention_error := false;;
needs "Library/ring_groups.ml";;
type_invention_error := false;;
needs "Library/symmetric_group.ml";;
type_invention_error := false;;
needs "Library/galois.ml";;
type_invention_error := false;;
needs "Library/finite_fields.ml";;
type_invention_error := false;;
needs "ANT/ideal_euler.ml";;
type_invention_error := false;;
needs "ANT/dedekind_absolute.ml";;
type_invention_error := false;;
needs "ANT/zlattice.ml";;
type_invention_error := false;;
needs "ANT/linear_forms.ml";;
type_invention_error := false;;
needs "ANT/hermite_inequality.ml";;
type_invention_error := false;;
needs "ANT/numfield.ml";;
type_invention_error := false;;
needs "ANT/dedekind_extension.ml";;
type_invention_error := false;;
needs "ANT/ring_of_integers.ml";;
type_invention_error := false;;
needs "ANT/norm_index.ml";;
type_invention_error := false;;
needs "ANT/classgroup.ml";;
type_invention_error := false;;
needs "ANT/nf_valuation.ml";;
type_invention_error := false;;
needs "ANT/classgroup_group.ml";;
type_invention_error := false;;
needs "ANT/fractional_ideals.ml";;
type_invention_error := false;;
needs "ANT/dedekind_criteria.ml";;
type_invention_error := false;;
needs "ANT/prime_split.ml";;
type_invention_error := false;;
needs "ANT/discriminant.ml";;
type_invention_error := false;;
needs "ANT/power_basis.ml";;
type_invention_error := false;;
needs "ANT/trace_form.ml";;
type_invention_error := false;;
needs "ANT/finite_field_trace.ml";;
type_invention_error := false;;
needs "ANT/ramification.ml";;
type_invention_error := false;;
needs "ANT/relative_split.ml";;
type_invention_error := false;;
needs "ANT/relative_degree.ml";;
type_invention_error := false;;
needs "ANT/integrality.ml";;
type_invention_error := false;;
needs "ANT/different.ml";;
type_invention_error := false;;
needs "ANT/dedekind_kummer.ml";;
type_invention_error := false;;
needs "ANT/power_basis_index.ml";;
type_invention_error := false;;
needs "ANT/different_extension.ml";;
type_invention_error := false;;
needs "ANT/different_exponent.ml";;
type_invention_error := false;;
needs "ANT/eisenstein.ml";;
type_invention_error := false;;
needs "ANT/quadratic.ml";;
type_invention_error := false;;
needs "ANT/quadratic_split.ml";;
type_invention_error := false;;
needs "ANT/splitting_types.ml";;
type_invention_error := false;;
needs "ANT/decomposition.ml";;
type_invention_error := false;;
needs "ANT/nf_decomposition.ml";;
type_invention_error := false;;
needs "ANT/decomposition_field.ml";;
type_invention_error := false;;
needs "ANT/conjugate_ideals.ml";;
type_invention_error := false;;
needs "ANT/quadratic_ideals.ml";;
type_invention_error := false;;
needs "ANT/split_primes.ml";;
type_invention_error := false;;
needs "ANT/ideal_norm_extension.ml";;
type_invention_error := false;;
needs "ANT/discriminant_extension.ml";;
type_invention_error := false;;
needs "ANT/class_group_maps.ml";;
type_invention_error := false;;
needs "ANT/s_integers.ml";;
type_invention_error := false;;
needs "ANT/unramified_outside.ml";;
type_invention_error := false;;
needs "ANT/valuation_residue.ml";;
type_invention_error := false;;
needs "ANT/fingen_group.ml";;
type_invention_error := false;;
needs "ANT/cyclotomic_poly.ml";;
type_invention_error := false;;
needs "ANT/cyclotomic_field.ml";;
type_invention_error := false;;
needs "ANT/cyclotomic_integers.ml";;
type_invention_error := false;;
needs "ANT/cyclotomic_split.ml";;
type_invention_error := false;;
needs "Library/modmul_group.ml";;
type_invention_error := false;;
needs "Library/cyclotomic.ml";;
type_invention_error := false;;
needs "ANT/cyclotomic_galois.ml";;
type_invention_error := false;;
needs "ANT/cyclotomic_frobenius.ml";;
type_invention_error := false;;
needs "ANT/cyclotomic_subfields.ml";;
type_invention_error := false;;
needs "ANT/cyclotomic_subfield_split.ml";;
type_invention_error := false;;
needs "Library/jacobi.ml";;
type_invention_error := false;;
needs "ANT/gauss_sum.ml";;
type_invention_error := false;;
needs "ANT/cyclotomic_quadratic_split.ml";;
type_invention_error := false;;
needs "Multivariate/misc.ml";;
type_invention_error := false;;
needs "Multivariate/metric.ml";;
type_invention_error := false;;
needs "Multivariate/homology.ml";;
type_invention_error := false;;
needs "Multivariate/vectors.ml";;
type_invention_error := false;;
needs "Multivariate/determinants.ml";;
type_invention_error := false;;
needs "Multivariate/topology.ml";;
type_invention_error := false;;
needs "Multivariate/convex.ml";;
type_invention_error := false;;
needs "Multivariate/paths.ml";;
type_invention_error := false;;
needs "Multivariate/polytope.ml";;
type_invention_error := false;;
needs "Multivariate/degree.ml";;
type_invention_error := false;;
needs "Multivariate/derivatives.ml";;
type_invention_error := false;;
needs "Multivariate/integration.ml";;
type_invention_error := false;;
needs "Multivariate/measure.ml";;
type_invention_error := false;;
needs "Multivariate/complex_algebra.ml";;
type_invention_error := false;;
needs "Multivariate/complexes.ml";;
type_invention_error := false;;
needs "Multivariate/canal.ml";;
type_invention_error := false;;
needs "Multivariate/transcendentals.ml";;
type_invention_error := false;;
needs "Multivariate/realanalysis.ml";;
type_invention_error := false;;
needs "Multivariate/moretop.ml";;
type_invention_error := false;;
needs "Multivariate/cauchy.ml";;
type_invention_error := false;;
needs "Multivariate/complex_ring.ml";;
type_invention_error := false;;
needs "Multivariate/complex_field.ml";;
type_invention_error := false;;
needs "ANT/complex_embeddings.ml";;
type_invention_error := false;;
needs "ANT/complex_conjugation.ml";;
type_invention_error := false;;
needs "ANT/cyclotomic_character.ml";;
type_invention_error := false;;
needs "ANT/sunits.ml";;
type_invention_error := false;;
needs "ANT/infinite_places.ml";;
type_invention_error := false;;
needs "ANT/minkowski_theory.ml";;
type_invention_error := false;;
needs "ANT/inertia_generators.ml";;
type_invention_error := false;;
needs "ANT/discriminant_compositum.ml";;
type_invention_error := false;;
needs "ANT/hermite.ml";;
type_invention_error := false;;
needs "ANT/unit_theorem.ml";;
type_invention_error := false;;
needs "ANT/regulator.ml";;
type_invention_error := false;;
needs "ANT/roots_of_unity.ml";;
type_invention_error := false;;
needs "ANT/quadratic_units.ml";;
type_invention_error := false;;
needs "ANT/stickelberger.ml";;
type_invention_error := false;;
needs "ANT/product_formula.ml";;
type_invention_error := false;;
needs "ANT/sunit_rank.ml";;
type_invention_error := false;;
needs "ANT/valuation_rank_one.ml";;
type_invention_error := false;;
needs "ANT/absolute_values.ml";;
type_invention_error := false;;
needs "ANT/places.ml";;
type_invention_error := false;;
needs "ANT/ramification_groups.ml";;
type_invention_error := false;;
needs "ANT/power_basis_extension.ml";;
type_invention_error := false;;
needs "ANT/hilbert_formula.ml";;
type_invention_error := false;;
needs "ANT/dedekind_zeta.ml";;
type_invention_error := false;;
needs "ANT/frobenius_density.ml";;
type_invention_error := false;;
needs "ANT/make.ml";;
type_invention_error := false;;
needs "Multivariate/profinite_groups.ml";;
type_invention_error := false;;
needs "Multivariate/infinite_galois.ml";;
type_invention_error := false;;
needs "Library/modules.ml";;
type_invention_error := false;;
needs "Library/matrix_groups.ml";;
type_invention_error := false;;
needs "Library/tensor.ml";;
type_invention_error := false;;
needs "Algebra/localization.ml";;
type_invention_error := false;;
needs "Algebra/algebras.ml";;
type_invention_error := false;;
needs "Algebra/primes.ml";;
type_invention_error := false;;
needs "Algebra/completion.ml";;
type_invention_error := false;;
needs "Library/vectorspaces.ml";;
type_invention_error := false;;
needs "Algebra/primary.ml";;
type_invention_error := false;;
needs "Algebra/artinian.ml";;
type_invention_error := false;;
needs "Algebra/kahler.ml";;
type_invention_error := false;;
needs "Library/group_cohomology.ml";;
type_invention_error := false;;
needs "Library/pidmodules.ml";;
type_invention_error := false;;
needs "Library/linear_algebra.ml";;
type_invention_error := false;;
needs "Library/representations.ml";;
type_invention_error := false;;
needs "Library/rational_field.ml";;
type_invention_error := false;;
needs "Elliptic/elliptic_base.ml";;
type_invention_error := false;;
needs "Elliptic/algebra.ml";;
type_invention_error := false;;
needs "Elliptic/ecgroup.ml";;
type_invention_error := false;;
needs "Elliptic/polytop.ml";;
type_invention_error := false;;
needs "Elliptic/ratheight.ml";;
type_invention_error := false;;
needs "Elliptic/echeight.ml";;
type_invention_error := false;;
needs "Elliptic/ecmorph.ml";;
type_invention_error := false;;
needs "Elliptic/hasse.ml";;
type_invention_error := false;;
needs "Elliptic/eccomp.ml";;
type_invention_error := false;;
needs "Elliptic/ecend.ml";;
type_invention_error := false;;
needs "Elliptic/qheight.ml";;
type_invention_error := false;;
needs "Elliptic/ecqheight.ml";;
type_invention_error := false;;
needs "Elliptic/canheight.ml";;
type_invention_error := false;;
needs "Elliptic/ectors.ml";;
type_invention_error := false;;
needs "Elliptic/ecweil.ml";;
type_invention_error := false;;
needs "Elliptic/ecdivisor.ml";;
type_invention_error := false;;
needs "FLT/modcurve_jq.ml";;
type_invention_error := false;;
needs "FLT/nodecoeffdvr.ml";;
type_invention_error := true;;

let nodelocalized_saved_interface = !the_interface;;

prioritize_num();;

let node_field_over = new_definition
 `node_field_over (l:B ring) (N:num) (K:B->bool) =
    ring_carrier(subfield_generated (laurent_field l)
      (IMAGE (laurent_const l) K UNION
       {modular_jq l, laurent_qexpand l N (modular_jq l)}))`;;

(* SUBFIELD_OF_SUBRING_FRACTIONS (general lemma): the fractions of a         *)
(* subring s of a field r form a subfield of r.                              *)
let SUBFIELD_OF_SUBRING_FRACTIONS = prove
 (`!(r:A ring) s.
        field r /\ s subring_of r
        ==> {x | x IN ring_carrier r /\
                 ?y z. y IN s /\ z IN s /\ ~(z = ring_0 r) /\
                       ring_mul r x z = y} subfield_of r`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBRING_OF_IMP_SUBSET) THEN
  SUBGOAL_THEN
   `{x | x IN ring_carrier r /\
         ?y z. y IN s /\ z IN s /\ ~(z = ring_0 r) /\
               ring_mul r x z = y} =
    {ring_div r x y | x,y | x IN s /\ y IN s /\ ~(y = ring_0 (r:A ring))}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `w:A` THEN
    EQ_TAC THENL
     [STRIP_TAC THEN MAP_EVERY EXISTS_TAC [`y:A`; `z:A`] THEN
      ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
      SUBGOAL_THEN `(z:A) IN ring_carrier r` ASSUME_TAC THENL
       [ASM SET_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[ring_div; GSYM RING_MUL_ASSOC; RING_INV; FIELD_MUL_RINV;
                   RING_MUL_RID];
      REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
      MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `(x:A) IN ring_carrier r /\ (y:A) IN ring_carrier r`
      STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[RING_DIV] THEN
      MAP_EVERY EXISTS_TAC [`x:A`; `y:A`] THEN
      ASM_SIMP_TAC[ring_div; GSYM RING_MUL_ASSOC; RING_INV; FIELD_MUL_LINV;
                   RING_MUL_RID]];
    MATCH_MP_TAC SUBFIELD_OF_SUBRING_QUOTIENTS THEN
    ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING; FIELD_UNIT] THEN ASM SET_TAC[]]);;

the_interface := nodelocalized_saved_interface;;
