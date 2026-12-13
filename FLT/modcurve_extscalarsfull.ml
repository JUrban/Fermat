(* ========================================================================= *)
(* Base change to a field l over Q of the full function fields of X_0(N):    *)
(* finiteness over the smaller level and separability over l(j). No new      *)
(* constants. The file needs FLT/modcurve_x0degree.ml.                       *)
(* ========================================================================= *)
(* Pruned for this repository: 2 of the 3 theorems of this file are kept.    *)

let modcurve_extscalarsfull_saved_interface = !the_interface;;

needs "Library/frag.ml";;
needs "Library/wo.ml";;
needs "Library/card.ml";;
needs "Library/prime.ml";;
needs "Library/grouptheory.ml";;
needs "Library/products.ml";;
needs "Library/floor.ml";;
needs "Multivariate/misc.ml";;
needs "Library/iter.ml";;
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
needs "Library/binomial.ml";;
needs "Multivariate/complex_algebra.ml";;
needs "Multivariate/complexes.ml";;
needs "Multivariate/canal.ml";;
needs "Multivariate/transcendentals.ml";;
needs "Multivariate/realanalysis.ml";;
needs "Multivariate/moretop.ml";;
needs "Multivariate/cauchy.ml";;
needs "Library/pocklington.ml";;
needs "100/perfect.ml";;
needs "Library/ringtheory.ml";;
needs "Library/ring_det.ml";;
needs "Library/fieldtheory.ml";;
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
needs "FLT/modcurve_x0degree.ml";;

prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* FINITE_EXTENSION_SUBFIELD_GENERATED_SUPERSET: general: if l is finite     *)
(* over the subfield generated by s, it is finite over the subfield          *)
(* generated by any superset t of s (FINITE_EXTENSION_SUBFIELD_GENERATED).   *)
(* ------------------------------------------------------------------------- *)
let FINITE_EXTENSION_SUBFIELD_GENERATED_SUPERSET = prove
 (`!(l:A ring) s t.
        finite_extension(subfield_generated l s,l) I /\ s SUBSET t
        ==> finite_extension(subfield_generated l t,l) I`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated l (s:A->bool)`; `l:A ring`;
                 `ring_carrier(subfield_generated l (t:A->bool))`]
    FINITE_EXTENSION_SUBFIELD_GENERATED) THEN
  ASM_REWRITE_TAC[IMAGE_I; SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED] THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[SUBFIELD_GENERATED_MONO]; SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* For a field l over Q and N, p <> 0, the base change to l of the full      *)
(* function field of X_0(N p) is finite over that of X_0(N). Proof: both     *)
(* are x0_function_field_full l _ (X0_FUNCTION_FIELD_FULL_BASE_CHANGE),      *)
(* the larger is finite over l(j) (X0_FULL_BASE_CHANGE_FINITE_OVER_JQ) and   *)
(* l(j) lies in the smaller.                                                 *)
(* ------------------------------------------------------------------------- *)
let FINITE_DIMENSIONAL_EXTEND_SCALARS_FULL_PRIME = prove
 (`!(l:B ring) (h:real->B) N p.
        field l /\ ring_homomorphism(rational_field,l) h /\
        ~(N = 0) /\ ~(p = 0) /\
        ring_carrier(laurent_base_change (rational_field,l) h
                      (x0_function_field_full rational_field N)) SUBSET
        ring_carrier(laurent_base_change (rational_field,l) h
                      (x0_function_field_full rational_field (N * p)))
        ==> finite_extension
             (laurent_base_change (rational_field,l) h
                (x0_function_field_full rational_field N),
              laurent_base_change (rational_field,l) h
                (x0_function_field_full rational_field (N * p))) I`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `h:real->B`; `(N:num) * p`]
    X0_FULL_BASE_CHANGE_FINITE_OVER_JQ) THEN
  ASM_REWRITE_TAC[MULT_EQ_0] THEN
  UNDISCH_TAC
   `ring_carrier(laurent_base_change (rational_field,l) (h:real->B)
                  (x0_function_field_full rational_field N)) SUBSET
    ring_carrier(laurent_base_change (rational_field,l) h
                  (x0_function_field_full rational_field ((N:num) * p)))` THEN
  ASM_SIMP_TAC[X0_FUNCTION_FIELD_FULL_BASE_CHANGE; FIELD_RATIONAL_FIELD;
               MODULAR_JQ_COEFFEMB] THEN
  REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL [`laurent_field (l:B ring)`;
                 `ring_carrier(x0_function_field_full (l:B ring) N)`;
                 `IMAGE (laurent_const l) (ring_carrier l) UNION
                  {x | ?d. ~(d = 0) /\ d divides (N:num) * p /\
                           x = laurent_qexpand l d (modular_jq (l:B ring))}`]
    SUBFIELD_GENERATED_IDEMPOT_GEN) THEN
  REWRITE_TAC[GSYM x0_function_field_full] THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`x0_function_field_full (l:B ring) ((N:num) * p)`;
                 `modular_jq (l:B ring) INSERT
                  IMAGE (laurent_const l) (ring_carrier l)`;
                 `ring_carrier(x0_function_field_full (l:B ring) N)`]
    FINITE_EXTENSION_SUBFIELD_GENERATED_SUPERSET) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REWRITE_TAC[INSERT_SUBSET] THEN ASM_SIMP_TAC[X0_FULL_MODULAR_JQ] THEN
    MP_TAC(ISPECL [`l:B ring`; `N:num`] X0_FULL_FIELD_EXTENSION) THEN
    ASM_SIMP_TAC[field_extension; ring_monomorphism; ring_homomorphism];
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[x0_function_field_full;
    SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED]);;

(* ------------------------------------------------------------------------- *)
(* For a field l over Q and M <> 0, the base change to l of the full         *)
(* function field of X_0(M) is separable over l(j): it is finite over l(j)   *)
(* and l has characteristic 0 (CURVE_TOWER_SEPARABLE_CHAR_0). The            *)
(* characteristic step is a local copy of                                    *)
(* RATIONAL_FIELD_HOMOMORPHISM_RING_CHAR (FLT/mfbarcoeff.ml).                *)
(* ------------------------------------------------------------------------- *)

the_interface := modcurve_extscalarsfull_saved_interface;;
