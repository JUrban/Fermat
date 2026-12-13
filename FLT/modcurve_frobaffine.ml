(* ========================================================================= *)
(* The Frobenius on places of X_0(N) in characteristic q keeps affine        *)
(* places. For a field k of prime characteristic q and N <> 0, the map       *)
(* frob_on_places_geom_level k q N of FLT/modcurve_frobplaces.ml (the        *)
(* preimage of a place under the q-expansion x |-> x(q^q)) sends a place     *)
(* holding j(q) and j(q^N) (is_affine_geom_place of FLT/mf_fldefs.ml) to a   *)
(* place holding both: j(q^q) = j(q)^q (MODULAR_JQ_QEXPAND_CHAR) and         *)
(* j(q^(qN)) = j(q^N)^q, and a place holds x^q iff it holds x.               *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Library/wo.ml";;
needs "Library/card.ml";;
needs "Library/permutations.ml";;
needs "Library/products.ml";;
needs "Library/floor.ml";;
needs "Library/frag.ml";;
needs "Library/prime.ml";;
needs "Library/grouptheory.ml";;
needs "Multivariate/misc.ml";;
needs "Library/iter.ml";;
needs "Multivariate/metric.ml";;
needs "Multivariate/homology.ml";;
needs "Library/matroids.ml";;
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
needs "Library/binomial.ml";;
needs "Library/pocklington.ml";;
needs "Library/ringtheory.ml";;
needs "Library/ring_det.ml";;
needs "Library/fieldtheory.ml";;
needs "ANT/integral.ml";;
needs "ANT/ideal_arith.ml";;
needs "ANT/algmisc.ml";;
needs "ANT/dedekind.ml";;
needs "ANT/dedekind_struct.ml";;
needs "ANT/dedekind_local.ml";;
needs "ANT/dedekind_valuation.ml";;
needs "ANT/valuation_ring.ml";;
needs "ANT/ideal_norm.ml";;
needs "Library/isum.ml";;
needs "ANT/zlattice.ml";;
needs "ANT/numfield.ml";;
needs "ANT/ring_of_integers.ml";;
needs "ANT/prime_split.ml";;
needs "Library/integer.ml";;
needs "Library/multiplicative.ml";;
needs "Library/primitive.ml";;
needs "EC/misc.ml";;
needs "EC/weierstrass.ml";;
needs "ANT/ufd.ml";;
needs "ANT/integral_primes.ml";;
needs "ANT/hensel.ml";;
needs "Library/ring_groups.ml";;
needs "Library/symmetric_group.ml";;
needs "Library/galois.ml";;
needs "Library/finite_fields.ml";;
needs "ANT/ideal_euler.ml";;
needs "ANT/dedekind_absolute.ml";;
needs "ANT/linear_forms.ml";;
needs "ANT/hermite_inequality.ml";;
needs "ANT/dedekind_extension.ml";;
needs "ANT/norm_index.ml";;
needs "ANT/classgroup.ml";;
needs "ANT/nf_valuation.ml";;
needs "ANT/classgroup_group.ml";;
needs "ANT/fractional_ideals.ml";;
needs "ANT/dedekind_criteria.ml";;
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
needs "Elliptic/ecmorph.ml";;
needs "Elliptic/ecisog.ml";;
needs "Elliptic/qheight.ml";;
needs "Elliptic/polytop.ml";;
needs "Elliptic/ratheight.ml";;
needs "Elliptic/echeight.ml";;
needs "Elliptic/ecqheight.ml";;
needs "Elliptic/mordell.ml";;
needs "Elliptic/nagell.ml";;
needs "Elliptic/flt4.ml";;
needs "Elliptic/hasse.ml";;
needs "Elliptic/ecreduce.ml";;
needs "Elliptic/congruent.ml";;
needs "Elliptic/canheight.ml";;
needs "Elliptic/eisenstein.ml";;
needs "Elliptic/flt3.ml";;
needs "Elliptic/euler.ml";;
needs "Elliptic/eds.ml";;
needs "Elliptic/mwheight.ml";;
needs "Elliptic/posdef.ml";;
needs "Elliptic/descent3.ml";;
needs "Elliptic/ecrank.ml";;
needs "Elliptic/ectorsion.ml";;
needs "Elliptic/edsval.ml";;
needs "Elliptic/frey.ml";;
needs "Elliptic/minimal.ml";;
needs "Elliptic/eccomp.ml";;
needs "Elliptic/ecend.ml";;
needs "Elliptic/ectors.ml";;
needs "Elliptic/ecweil.ml";;
needs "Elliptic/ecjinv.ml";;
needs "Algebra/integral.ml";;
needs "Algebra/nullstellensatz.ml";;
needs "Algebra/dimension.ml";;
needs "Permutation/morelist.ml";;
needs "Permutation/permuted.ml";;
needs "Algebra/regular.ml";;
needs "Algebra/completelocal.ml";;
needs "Algebra/dvr.ml";;
needs "Algebra/flatness.ml";;
needs "Elliptic/ecdivisor.ml";;
needs "Multivariate/gamma.ml";;
needs "Library/agm.ml";;
needs "Examples/mangoldt.ml";;
needs "100/dirichlet.ml";;
needs "Library/sl2z.ml";;
needs "Algebra/hopf.ml";;
needs "FLT/mf_fldefs.ml";;
needs "FLT/modcurve_frobplaces.ml";;
needs "FLT/modcurve_jq.ml";;
needs "FLT/modcurve_jqcoeff.ml";;
needs "FLT/modcurve_phi.ml";;
type_invention_error := true;;

let modcurve_frobaffine_saved_interface = !the_interface;;

prioritize_num();;

(* For a field k with ring_char k = q prime, N <> 0 and a place w of         *)
(* x0_function_field k N over k that is affine (holds modular_jq k and its   *)
(* q-expansion laurent_qexpand k N (modular_jq k)), its Frobenius transform  *)
(* frob_on_places_geom_level k q N w is affine.                              *)
let IS_AFFINE_GEOM_PLACE_FROB_ON_PLACES_GEOM_LEVEL = prove
 (`!(k:A ring) q N (w:(((1->num)->A)#((1->num)->A)->bool)->bool).
     field k /\ prime q /\ ring_char k = q /\ ~(N = 0) /\
     curve_place (k,x0_function_field k N) (laurent_const k) w /\
     is_affine_geom_place k N w
     ==> is_affine_geom_place k N (frob_on_places_geom_level k q N w)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[IS_AFFINE_GEOM_PLACE; frob_on_places_geom_level; IN_ELIM_THM] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `~(q = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN
   `modular_jq (k:A ring) IN ring_carrier(x0_function_field k N) /\
    laurent_qexpand k N (modular_jq k) IN ring_carrier(x0_function_field k N)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[MODULAR_JQ_IN_X0_FUNCTION_FIELD;
                 MODULAR_JQN_IN_X0_FUNCTION_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN `modular_jq (k:A ring) IN ring_carrier(laurent_field k)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[MODULAR_JQ]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[MODULAR_JQ_QEXPAND_CHAR; LAURENT_QEXPAND_QEXPAND] THEN
  ONCE_REWRITE_TAC[MULT_SYM] THEN
  ASM_SIMP_TAC[GSYM LAURENT_QEXPAND_QEXPAND; MODULAR_JQ_QEXPAND_CHAR] THEN
  MP_TAC(ISPECL [`k:A ring`; `N:num`] RING_HOMOMORPHISM_LAURENT_QEXPAND) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP RING_HOMOMORPHISM_POW) THEN
  DISCH_THEN(fun th -> ASM_SIMP_TAC[th]) THEN
  SUBGOAL_THEN
   `!y. y IN ring_carrier(x0_function_field (k:A ring) N) /\ y IN w
        ==> ring_pow (laurent_field k) y q IN w`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `x0_function_field (k:A ring) N`;
                   `laurent_const (k:A ring)`;
                   `w:(((1->num)->A)#((1->num)->A)->bool)->bool`;
                   `y:((1->num)->A)#((1->num)->A)->bool`; `q:num`]
                  CURVE_PLACE_POW_MEM) THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[x0_function_field; RING_POW_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

the_interface := modcurve_frobaffine_saved_interface;;
