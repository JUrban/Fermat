(* ========================================================================== *)
(* The first reduction map of a place specialization is surjective.         *)
(* No new definitions.                                                       *)
(* ========================================================================== *)

let modcurve_placespecreduce_saved_interface = !the_interface;;

type_invention_error := false;;
needs "Library/frag.ml";;
needs "Library/wo.ml";;
needs "Library/card.ml";;
needs "Library/prime.ml";;
needs "Library/grouptheory.ml";;
needs "Library/matroids.ml";;
needs "Library/binomial.ml";;
needs "Library/iter.ml";;
needs "Library/pocklington.ml";;
needs "Library/ringtheory.ml";;
needs "Library/permutations.ml";;
needs "Library/ring_det.ml";;
needs "Library/fieldtheory.ml";;
needs "Library/symmetric_group.ml";;
needs "Library/galois.ml";;
needs "Library/ring_groups.ml";;
needs "Library/finite_fields.ml";;
needs "ANT/ideal_arith.ml";;
needs "ANT/decomposition.ml";;
needs "Library/integer.ml";;
needs "Library/isum.ml";;
needs "Library/products.ml";;
needs "Library/multiplicative.ml";;
needs "Library/primitive.ml";;
needs "EC/misc.ml";;
needs "EC/weierstrass.ml";;
needs "Library/floor.ml";;
needs "ANT/algmisc.ml";;
needs "ANT/ufd.ml";;
needs "ANT/integral.ml";;
needs "ANT/integral_primes.ml";;
needs "ANT/hensel.ml";;
needs "ANT/dedekind.ml";;
needs "ANT/dedekind_struct.ml";;
needs "ANT/dedekind_local.ml";;
needs "ANT/dedekind_valuation.ml";;
needs "ANT/valuation_ring.ml";;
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
needs "100/sqrt.ml";;
needs "Multivariate/lpspaces.ml";;
needs "100/fourier.ml";;
needs "100/perfect.ml";;
needs "FLT/modcurve_placespecdef.ml";;
needs "FLT/modcurve_gluedata.ml";;
needs "FLT/curverestrict.ml";;
needs "FLT/modcurve_heckeprime.ml";;
needs "FLT/jzerocusp.ml";;
type_invention_error := true;;

prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* Every curve place of the reduction X0(N) over k is the first reduction    *)
(* (sp of the restriction along hecke_alpha_bar) of a curve place of the     *)
(* modular function field of level N * q: places restrict surjectively       *)
(* along the finite extension of the first degeneracy map, and sp is         *)
(* surjective on places (field d4 of the place specialization).              *)
(* ------------------------------------------------------------------------- *)
let PLACE_SPECIALIZATION_REDUCE_FST_SURJECTIVE = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A)
    (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool))
    (sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
           (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool))
    (w':(((1->num)->A)#((1->num)->A)->bool)->bool).
     field k0 /\ ring_homomorphism(rational_field,k0) hq /\ prime q /\
     ~(N = 0) /\ place_specialization k k0 hq N q v m red sp sppic /\
     curve_place (k,x0_function_field k N) (laurent_const k) w'
     ==> ?w. curve_place (k0,modular_function_field_bar k0 hq (N * q))
                         (laurent_const k0) w /\
             place_spec_reduce_fst k0 hq N q sp w = w'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[place_specialization; place_spec_d4] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o
    SPEC `w':(((1->num)->A)#((1->num)->A)->bool)->bool`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `v0:(((1->num)->B)#((1->num)->B)->bool)->bool`
    STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k0:B ring`; `modular_function_field_bar (k0:B ring) hq N`;
    `modular_function_field_bar (k0:B ring) hq ((N:num) * (q:num))`;
    `laurent_const (k0:B ring)`; `hecke_alpha_bar (k0:B ring) N q`;
    `v0:(((1->num)->B)#((1->num)->B)->bool)->bool`]
    CURVE_PLACE_RESTRICT_EXISTS) THEN
  ASM_SIMP_TAC[MODULAR_FUNCTION_FIELD_BAR_FIELD_EXTENSION;
               FINITE_ALONG_HECKE_ALPHA_BAR_OF_PRIME] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:(((1->num)->B)#((1->num)->B)->bool)->bool`
    STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `w:(((1->num)->B)#((1->num)->B)->bool)->bool` THEN
  CONJ_TAC THENL
   [UNDISCH_TAC
     `curve_place (k0,modular_function_field_bar k0 hq ((N:num) * (q:num)))
        (hecke_alpha_bar k0 N q o laurent_const (k0:B ring))
        (w:(((1->num)->B)#((1->num)->B)->bool)->bool)` THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM; o_THM; hecke_alpha_bar];
    ASM_REWRITE_TAC[place_spec_reduce_fst]]);;

prioritize_real();;

the_interface := modcurve_placespecreduce_saved_interface;;
