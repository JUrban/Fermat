(* ========================================================================= *)
(* The Atkin-Lehner automorphism of the level N * q bar field swaps the      *)
(* infinity side and the zero side of a place. Route: atkin_lehner_bar swaps *)
(* j and j(q^q) (the legs of                                                 *)
(* the geometric automorphism, GEOM_AUT_ATKIN_LEHNER_COMP_LEGS, with the     *)
(* automorphism of EXISTS_IS_ATKIN_LEHNER_AUT_FULL_OF_PRIME_OF_NOT_DVD),     *)
(* hence the two parameters t; orders and values move with the place.        *)
(* Definitions: prolong_t_infty, prolong_t_zero, prolong_is_cuspidal_snd,    *)
(* prolong_is_infty_side, prolong_is_zero_side (the j functions and the      *)
(* first cuspidality are modular_jbar, modular_jnbar and                     *)
(* place_spec_is_cuspidal). No overloads or infixes. Numeral priority: num,  *)
(* pinned after the needs; real at the end; the interface is restored as     *)
(* the last line.                                                            *)
(* ========================================================================= *)
(* Pruned for this repository: 1 of the 5 theorems of this file is kept.     *)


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
needs "Elliptic/diophantine.ml";;
needs "Elliptic/nfdioph.ml";;
needs "Elliptic/nfheight.ml";;
needs "Elliptic/ecisog.ml";;
needs "Elliptic/mordell.ml";;
needs "Elliptic/nagell.ml";;
needs "Elliptic/flt4.ml";;
needs "Elliptic/ecreduce.ml";;
needs "Elliptic/congruent.ml";;
needs "Elliptic/eisenstein.ml";;
needs "Elliptic/flt3.ml";;
needs "Elliptic/euler.ml";;
needs "Elliptic/eds.ml";;
needs "Elliptic/mwheight.ml";;
needs "Elliptic/descent2.ml";;
needs "Elliptic/posdef.ml";;
needs "Elliptic/descent3.ml";;
needs "Elliptic/ecrank.ml";;
needs "Elliptic/ectorsion.ml";;
needs "Elliptic/mordellweil.ml";;
needs "Elliptic/nfmw.ml";;
needs "Elliptic/nfcanheight.ml";;
needs "Elliptic/edsval.ml";;
needs "Elliptic/frey.ml";;
needs "Elliptic/minimal.ml";;
needs "Elliptic/mordell3.ml";;
needs "Elliptic/sylvester.ml";;
needs "Elliptic/kodaira.ml";;
needs "Elliptic/nfreduce.ml";;
needs "Algebra/powseries.ml";;
needs "Elliptic/formalgroup.ml";;
needs "Elliptic/ectatepar.ml";;
needs "Elliptic/ecaddlaws.ml";;
needs "Elliptic/ectateseries.ml";;
needs "Elliptic/ecjinv.ml";;
needs "Library/sl2z.ml";;
needs "Algebra/hopf.ml";;
needs "100/green.ml";;
needs "FLT/curvegalois.ml";;
needs "FLT/curvelinsys.ml";;
needs "FLT/modcurve_fibremodel.ml";;
needs "FLT/modcurve_prolongtuple.ml";;
needs "FLT/modcurve_basechangegal.ml";;
needs "FLT/modcurve_heckebar.ml";;
needs "FLT/modcurve_heckeswapgeom.ml";;
needs "FLT/atkinlehnerunitseries.ml";;
needs "FLT/placespecpointiff.ml";;
needs "FLT/modcurve_chartfst.ml";;
needs "FLT/modcurve_atkinlehnerexists.ml";;
let prolongalside_saved_interface = !the_interface;;
prioritize_complex();;

prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* ATKIN_LEHNER_BAR_JBAR_JNBAR: helper: atkin_lehner_bar is in the           *)
(* Galois group and swaps j and j(q^q).                                      *)
(* ------------------------------------------------------------------------- *)
let ATKIN_LEHNER_BAR_JBAR_JNBAR = prove
 (`!(k0:B ring) (hq:real->B) N q.
     field k0 /\ ring_homomorphism(rational_field,k0) hq /\
     ~(N = 0) /\ prime q /\ ~(q divides N)
     ==> atkin_lehner_bar k0 hq N q IN
         group_carrier (galois_group
           (k0,modular_function_field_bar k0 hq (N * q)) (laurent_const k0)) /\
         atkin_lehner_bar k0 hq N q (modular_jbar k0 hq) =
         modular_jnbar k0 hq q /\
         atkin_lehner_bar k0 hq N q (modular_jnbar k0 hq q) =
         modular_jbar k0 hq`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`;
                   `x0_function_field_full rational_field (N * q)`;
                   `atkin_lehner_involution_full N q`]
           BASE_CHANGE_AUT_IN_GALOIS_GROUP) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`N:num`; `q:num`] ATKIN_LEHNER_INVOLUTION_FULL_GALOIS) THEN
      REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM; x0_function_field_full;
                  SUBRING_GENERATED_BY_SUBFIELD_GENERATED] THEN
      STRIP_TAC THEN
      ASM_SIMP_TAC[SUBFIELD_SUBFIELD_GENERATED; LAURENT_FIELD;
                   FIELD_RATIONAL_FIELD];
      SIMP_TAC[ATKIN_LEHNER_BAR; modular_function_field_bar]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`;
                 `atkin_lehner_involution_full N q`]
         GEOM_AUT_ATKIN_LEHNER_COMP_LEGS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ATKIN_LEHNER_INVOLUTION_FULL_GALOIS] THEN
    CONJ_TAC THENL [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
    MATCH_MP_TAC IS_ATKIN_LEHNER_AUT_FULL_ATKIN_LEHNER_INVOLUTION_FULL THEN
    ASM_MESON_TAC[EXISTS_IS_ATKIN_LEHNER_AUT_FULL_OF_PRIME_OF_NOT_DVD];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN (MP_TAC o SPEC `modular_jbar (k0:B ring) hq`)) THEN
  ASM_SIMP_TAC[MODULAR_JBAR_IN_BASE_CHANGE; hecke_alpha_bar; hecke_beta_bar;
               LAURENT_QEXPAND_MODULAR_JBAR; PRIME_IMP_NZ; ATKIN_LEHNER_BAR]);;

(* ------------------------------------------------------------------------- *)
(* IS_ZERO_SIDE_ATKIN_LEHNER_BAR_IMAGE_IFF: a projection of the helper.      *)
(* ------------------------------------------------------------------------- *)

prioritize_real();;

the_interface := prolongalside_saved_interface;;
