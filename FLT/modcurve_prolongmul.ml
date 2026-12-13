(* ========================================================================= *)
(* Regular prolongation of the Gauss valuation of the level N * q modular    *)
(* function field over Qbar to the level N field in characteristic q, q      *)
(* prime not dividing N. As FLT/modcurve_prolongself.ml (the case N prime =  *)
(* q, theorem ..._BAR_SELF): the Atkin-Lehner involution at q                *)
(* (ATKIN_LEHNER_BAR_JBAR_JNBAR, FLT/prolongalside.ml) replaces the Fricke   *)
(* involution, and the degree count uses psi(N * q) = (q + 1) psi(N). One    *)
(* general lemma (with a local degree lemma), one helper and the main        *)
(* theorem. No new definitions.                                              *)
(* Numeral priority: num, pinned after the needs;                            *)
(* prioritize_real and the saved interface at the end.                       *)
(* ========================================================================= *)


type_invention_error := false;;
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
needs "Multivariate/gamma.ml";;
needs "Library/agm.ml";;
needs "Examples/mangoldt.ml";;
needs "100/dirichlet.ml";;
needs "Algebra/nullstellensatz.ml";;
needs "Algebra/dimension.ml";;
needs "Permutation/morelist.ml";;
needs "Permutation/permuted.ml";;
needs "Algebra/regular.ml";;
needs "Algebra/completelocal.ml";;
needs "Algebra/dvr.ml";;
needs "Algebra/flatness.ml";;
needs "100/perfect.ml";;
needs "100/sqrt.ml";;
needs "Multivariate/lpspaces.ml";;
needs "100/fourier.ml";;
needs "100/green.ml";;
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
needs "Algebra/hopf.ml";;
needs "Elliptic/ecjinv.ml";;
needs "Library/sl2z.ml";;
needs "FLT/laurentfield.ml";;
type_invention_error := false;;
needs "FLT/modcurve_laurent.ml";;
type_invention_error := false;;
needs "FLT/modcurve_jq.ml";;
type_invention_error := false;;
needs "FLT/valuationext.ml";;
type_invention_error := false;;
needs "FLT/valuation_finite.ml";;
type_invention_error := false;;
needs "FLT/curveplace.ml";;
type_invention_error := false;;
needs "FLT/curveresidue.ml";;
type_invention_error := false;;
needs "FLT/curvedivisor.ml";;
type_invention_error := false;;
needs "FLT/curvegalois.ml";;
type_invention_error := false;;
needs "FLT/curverestrict.ml";;
type_invention_error := false;;
needs "FLT/dvrextension.ml";;
type_invention_error := false;;
needs "FLT/curvefundid.ml";;
type_invention_error := false;;
needs "FLT/curvepushpull.ml";;
type_invention_error := false;;
needs "FLT/curvenorm.ml";;
type_invention_error := false;;
needs "FLT/ratfuncplaces.ml";;
type_invention_error := false;;
needs "FLT/curveprincipal.ml";;
type_invention_error := false;;
needs "FLT/curvelspace.ml";;
type_invention_error := false;;
needs "FLT/curveseparating.ml";;
type_invention_error := false;;
needs "FLT/curvecurve.ml";;
type_invention_error := false;;
needs "FLT/curvegenus.ml";;
type_invention_error := false;;
needs "FLT/curvepoles.ml";;
type_invention_error := false;;
needs "FLT/curveunramified.ml";;
type_invention_error := false;;
needs "FLT/curveadeles.ml";;
type_invention_error := false;;
needs "FLT/curvezeros.ml";;
type_invention_error := false;;
needs "FLT/mf_group.ml";;
type_invention_error := false;;
needs "FLT/mf_forms.ml";;
type_invention_error := false;;
needs "FLT/mf_analysis.ml";;
type_invention_error := false;;
needs "FLT/mf_level1.ml";;
type_invention_error := false;;
needs "FLT/mf_structure.ml";;
type_invention_error := false;;
needs "FLT/mf_gamma0.ml";;
type_invention_error := false;;
needs "FLT/mf_hecke.ml";;
type_invention_error := false;;
needs "FLT/mf_ramanujan.ml";;
type_invention_error := false;;
needs "FLT/mf_lseries.ml";;
type_invention_error := false;;
needs "FLT/mf_level.ml";;
type_invention_error := false;;
needs "FLT/mf_heckealg.ml";;
type_invention_error := false;;
needs "FLT/mf_newform_transport.ml";;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/mf_character.ml";;
type_invention_error := false;;
needs "FLT/mf_heckechar.ml";;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/mf_eulerlevel.ml";;
type_invention_error := false;;
needs "FLT/mf_lfunction.ml";;
type_invention_error := false;;
needs "FLT/mf_lfunlevel.ml";;
type_invention_error := false;;
needs "FLT/mf_lfunchar.ml";;
type_invention_error := false;;
needs "FLT/mf_newform_late.ml";;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/mf_weil.ml";;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/mf_eulerconv.ml";;
type_invention_error := false;;
needs "FLT/mf_heckesmall.ml";;
type_invention_error := false;;
needs "FLT/mf_eischar.ml";;
type_invention_error := false;;
needs "FLT/mf_eisspace.ml";;
type_invention_error := false;;
needs "FLT/mf_eisconst.ml";;
type_invention_error := false;;
needs "FLT/mf_eisbasis.ml";;
type_invention_error := false;;
needs "FLT/mf_eisdim.ml";;
type_invention_error := false;;
needs "FLT/mf_weierstrass.ml";;
type_invention_error := false;;
needs "FLT/mf_eis2.ml";;
type_invention_error := false;;
needs "FLT/mf_eis2char.ml";;
type_invention_error := false;;
needs "FLT/mf_eis2basis.ml";;
type_invention_error := false;;
needs "FLT/mf_eishecke.ml";;
type_invention_error := false;;
needs "FLT/zsigmondy.ml";;
type_invention_error := false;;
needs "FLT/mf_gamma0idx.ml";;
type_invention_error := false;;
needs "FLT/mf_gamma02.ml";;
type_invention_error := false;;
needs "FLT/mf_newform_level.ml";;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/mf_poincare.ml";;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/mf_serre.ml";;
type_invention_error := false;;
needs "FLT/mf_ramanujanode.ml";;
type_invention_error := false;;
needs "FLT/mf_taurec.ml";;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/mf_sturmcong.ml";;
type_invention_error := false;;
needs "FLT/mf_jexpansion.ml";;
type_invention_error := false;;
needs "FLT/mf_jpoly.ml";;
type_invention_error := false;;
needs "FLT/mf_modpoly.ml";;
type_invention_error := false;;
needs "FLT/mf_dedpsi.ml";;
type_invention_error := false;;
needs "FLT/curvekahler.ml";;
type_invention_error := false;;
needs "FLT/complexorders.ml";;
type_invention_error := false;;
needs "FLT/riemannsurface.ml";;
type_invention_error := false;;
needs "FLT/complexresidues.ml";;
type_invention_error := false;;
needs "FLT/curvelinsys.ml";;
type_invention_error := false;;
needs "FLT/curveresdata.ml";;
type_invention_error := false;;
needs "FLT/curvetrace.ml";;
type_invention_error := false;;
needs "FLT/curvetracediff.ml";;
type_invention_error := false;;
needs "FLT/curveresthm.ml";;
type_invention_error := false;;
needs "FLT/curvetransport.ml";;
type_invention_error := false;;
needs "FLT/curveweil.ml";;
type_invention_error := false;;
needs "FLT/curvebasechange.ml";;
type_invention_error := false;;
needs "FLT/curvebcfibre.ml";;
type_invention_error := false;;
needs "FLT/curvekahlerrr.ml";;
type_invention_error := false;;
needs "FLT/curvehurwitz.ml";;
type_invention_error := false;;
needs "FLT/curvebcalgclosed.ml";;
type_invention_error := false;;
needs "FLT/curvebcplaces.ml";;
type_invention_error := false;;
needs "FLT/curvebcnewplaces.ml";;
type_invention_error := false;;
needs "FLT/curvebcgenus.ml";;
type_invention_error := false;;
needs "FLT/curvedegree.ml";;
type_invention_error := false;;
needs "FLT/curvemaps.ml";;
type_invention_error := false;;
needs "FLT/curveplacevalues.ml";;
type_invention_error := false;;
needs "FLT/localrings.ml";;
type_invention_error := false;;
needs "FLT/curvetaylor.ml";;
type_invention_error := false;;
needs "FLT/curvecomplex.ml";;
type_invention_error := false;;
needs "FLT/modcurve_x0.ml";;
type_invention_error := false;;
needs "FLT/mf_modpolymin.ml";;
type_invention_error := false;;
needs "FLT/mf_etaunit.ml";;
type_invention_error := false;;
needs "FLT/modcurve_curve.ml";;
type_invention_error := false;;
needs "FLT/modcurve_x1.ml";;
type_invention_error := false;;
needs "FLT/mf_leancore.ml";;
type_invention_error := false;;
needs "FLT/modcurve_qparam.ml";;
type_invention_error := false;;
needs "FLT/modcurve_jqsum.ml";;
type_invention_error := false;;
needs "FLT/mf_rootunityint.ml";;
type_invention_error := false;;
needs "FLT/mf_zetaqseries.ml";;
type_invention_error := false;;
needs "FLT/mf_modpolyint.ml";;
type_invention_error := false;;
needs "FLT/mf_cpolyfun.ml";;
type_invention_error := false;;
needs "FLT/mf_modpolysym.ml";;
type_invention_error := false;;
needs "FLT/modcurve_phi.ml";;
type_invention_error := false;;
needs "FLT/integralfinite.ml";;
type_invention_error := false;;
needs "FLT/curveintmodel.ml";;
type_invention_error := false;;
needs "FLT/curveprolong.ml";;
type_invention_error := false;;
needs "FLT/modcurve_cusps.ml";;
type_invention_error := false;;
needs "FLT/modcurve_phigen.ml";;
type_invention_error := false;;
needs "FLT/mf_gamma0funfield.ml";;
type_invention_error := false;;
needs "FLT/mf_parhoms.ml";;
type_invention_error := false;;
needs "FLT/mf_gamma0genus.ml";;
type_invention_error := false;;
needs "FLT/modcurve_jfibres.ml";;
type_invention_error := false;;
needs "FLT/modcurve_laurentindep.ml";;
type_invention_error := false;;
needs "FLT/modcurve_x0degree.ml";;
type_invention_error := false;;
needs "FLT/modcurve_jqcoeff.ml";;
type_invention_error := false;;
needs "FLT/modcurve_heckebar.ml";;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/modcurve_heckediv.ml";;
type_invention_error := false;;
needs "FLT/jonehecke.ml";;
type_invention_error := false;;
needs "FLT/modcurve_galdescent.ml";;
type_invention_error := false;;
needs "FLT/modcurve_coeffaut.ml";;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/mf_theta.ml";;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/mf_thetaeta.ml";;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/mf_sixsq.ml";;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/mf_periods.ml";;
type_invention_error := false;;
needs "FLT/mf_perinj.ml";;
type_invention_error := false;;
needs "FLT/mf_g0gens.ml";;
type_invention_error := false;;
needs "FLT/mf_heckering.ml";;
type_invention_error := false;;
needs "FLT/mf_heckecomm.ml";;
type_invention_error := false;;
needs "FLT/mf_heckealgebra.ml";;
type_invention_error := false;;
needs "FLT/mf_heckeproj.ml";;
type_invention_error := false;;
needs "FLT/modcurve_eisannihil.ml";;
type_invention_error := false;;
needs "FLT/modcurve_eigenideal.ml";;
type_invention_error := false;;
needs "FLT/heckedata.ml";;
type_invention_error := false;;
needs "FLT/jzerohecke.ml";;
type_invention_error := false;;
needs "FLT/modcurve_basechangediv.ml";;
type_invention_error := false;;
needs "FLT/modcurve_laurentfamily.ml";;
type_invention_error := false;;
needs "FLT/modcurve_basechangeauto.ml";;
type_invention_error := false;;
needs "FLT/mf_arith.ml";;
type_invention_error := false;;
needs "FLT/jonediamondcomm.ml";;
type_invention_error := false;;
needs "FLT/curveconstext.ml";;
type_invention_error := false;;
needs "FLT/curveconstaut.ml";;
type_invention_error := false;;
needs "FLT/modcurve_basechangegal.ml";;
type_invention_error := false;;
needs "FLT/modcurve_mazurff.ml";;
type_invention_error := false;;
needs "FLT/ratfuncreduction.ml";;
type_invention_error := false;;
needs "FLT/ratfuncordinfty.ml";;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/curvebcreduction.ml";;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/curvepathintegral.ml";;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/curveperiods.ml";;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/fieldcomplexembed.ml";;
type_invention_error := false;;
needs "FLT/tensorfield.ml";;
type_invention_error := false;;
needs "FLT/curvecfext.ml";;
type_invention_error := false;;
needs "FLT/curvecfdescent.ml";;
type_invention_error := false;;
needs "FLT/curvebcprincipal.ml";;
type_invention_error := false;;
needs "FLT/curvefrobdivisor.ml";;
type_invention_error := false;;
needs "FLT/curvebctorsion.ml";;
type_invention_error := false;;
needs "FLT/curvegaloiscover.ml";;
type_invention_error := false;;
needs "FLT/curvekummer.ml";;
type_invention_error := false;;
needs "FLT/curvebcembed.ml";;
type_invention_error := false;;
needs "FLT/curvebcderiv.ml";;
type_invention_error := false;;
needs "FLT/curvebctorsiongen.ml";;
type_invention_error := false;;
needs "FLT/curveprolongord.ml";;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/curvereduction.ml";;
type_invention_error := false;;
needs "FLT/curvebcdivisible.ml";;
type_invention_error := false;;
needs "FLT/curveabelthm.ml";;
type_invention_error := false;;
needs "FLT/curvefinitefield.ml";;
type_invention_error := false;;
needs "FLT/curveconstlspace.ml";;
type_invention_error := false;;
needs "FLT/curveconstfibre.ml";;
type_invention_error := false;;
needs "FLT/curveconstgenus.ml";;
type_invention_error := false;;
needs "FLT/curveconstdescent.ml";;
type_invention_error := false;;
needs "FLT/curvefrobfixed.ml";;
type_invention_error := false;;
needs "FLT/curvefrobendo.ml";;
type_invention_error := false;;
needs "FLT/curvepic0finite.ml";;
type_invention_error := false;;
needs "FLT/modcurve_ffbar.ml";;
type_invention_error := false;;
needs "FLT/modcurve_fibremodel.ml";;
type_invention_error := false;;
needs "FLT/modcurve_phigenconj.ml";;
type_invention_error := false;;
needs "FLT/mf_gamma0counts.ml";;
type_invention_error := false;;
needs "FLT/modcurve_phigensum.ml";;
type_invention_error := false;;
needs "FLT/modcurve_phigendesc.ml";;
type_invention_error := false;;
needs "FLT/mf_qcoeffwidth.ml";;
type_invention_error := false;;
needs "FLT/mf_sigmatransport.ml";;
type_invention_error := false;;
needs "FLT/mf_zcyclo.ml";;
type_invention_error := false;;
needs "FLT/mf_ellcurve.ml";;
type_invention_error := false;;
needs "FLT/mf_ecgroup.ml";;
type_invention_error := false;;
needs "FLT/mf_ecclass.ml";;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/mf_fricke.ml";;
type_invention_error := false;;
needs "FLT/mf_wpqexp.ml";;
type_invention_error := false;;
needs "FLT/mf_levelnstruct.ml";;
type_invention_error := false;;
needs "FLT/mf_wptorsqn.ml";;
type_invention_error := false;;
needs "FLT/mf_heckemodp.ml";;
type_invention_error := false;;
needs "FLT/mf_heckealgred.ml";;
type_invention_error := false;;
needs "FLT/mf_heckealgeigen.ml";;
type_invention_error := false;;
needs "FLT/mf_heckeintegral.ml";;
type_invention_error := false;;
needs "FLT/mf_wptorspkg.ml";;
type_invention_error := false;;
needs "FLT/mf_frickeint.ml";;
type_invention_error := false;;
needs "FLT/mf_cyclorational.ml";;
type_invention_error := false;;
needs "FLT/mf_esinj.ml";;
type_invention_error := false;;
needs "FLT/modcurve_jqintegral.ml";;
type_invention_error := false;;
needs "FLT/modcurve_jqfield.ml";;
type_invention_error := false;;
needs "FLT/modcurve_unitseries.ml";;
type_invention_error := false;;
needs "FLT/mf_deltadiag.ml";;
type_invention_error := false;;
needs "FLT/modcurve_basechangefix.ml";;
type_invention_error := false;;
needs "FLT/modcurve_sharpmonic.ml";;
type_invention_error := false;;
needs "FLT/modcurve_unitseriesfield.ml";;
type_invention_error := false;;
needs "FLT/modcurve_unitseriesfull.ml";;
type_invention_error := false;;
needs "FLT/modcurve_charpred.ml";;
type_invention_error := false;;
needs "FLT/curveweilrec.ml";;
type_invention_error := false;;
needs "FLT/curvepic0.ml";;
type_invention_error := false;;
needs "FLT/curvekummergcd.ml";;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/curveweilpair.ml";;
type_invention_error := false;;
needs "FLT/curvetatepair.ml";;
type_invention_error := false;;
needs "FLT/curvetaterank.ml";;
type_invention_error := false;;
needs "FLT/modcurve_jzerotate.ml";;
type_invention_error := false;;
needs "FLT/modcurve_ffbarrr_state.ml";;
type_invention_error := false;;
needs "FLT/modcurve_cuspinftybar.ml";;
type_invention_error := false;;
needs "FLT/qbarclosure.ml";;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/polyrange.ml";;
type_invention_error := false;;
needs "FLT/modcurve_heckefinite.ml";;
type_invention_error := false;;
needs "FLT/modcurve_heckeprime.ml";;
type_invention_error := false;;
needs "FLT/modcurve_jqnsep.ml";;
type_invention_error := false;;
needs "FLT/modcurve_phigenslot.ml";;
type_invention_error := false;;
needs "FLT/modcurve_jqprimeadjoin.ml";;
type_invention_error := false;;
needs "FLT/modcurve_phigenprimroot.ml";;
type_invention_error := false;;
needs "FLT/modcurve_relrank.ml";;
type_invention_error := false;;
needs "FLT/modcurve_degreebc.ml";;
type_invention_error := false;;
needs "FLT/modcurve_fieldgen.ml";;
type_invention_error := false;;
needs "FLT/modcurve_eqfull.ml";;
type_invention_error := false;;
needs "FLT/modcurve_eqfulldeg.ml";;
type_invention_error := false;;
needs "FLT/modcurve_relfinqexp.ml";;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/modcurve_lambdasplit.ml";;
type_invention_error := false;;
needs "FLT/modcurve_fullcdeg.ml";;
type_invention_error := false;;
needs "FLT/modcurve_primcoset.ml";;
type_invention_error := false;;
needs "FLT/modcurve_cosetsep.ml";;
type_invention_error := false;;
needs "FLT/modcurve_cosetqparam.ml";;
type_invention_error := false;;
needs "FLT/modcurve_tateformal.ml";;
type_invention_error := false;;
needs "FLT/modcurve_eisen4.ml";;
type_invention_error := false;;
needs "FLT/modcurve_tatej.ml";;
type_invention_error := false;;
needs "FLT/modcurve_jqexp.ml";;
type_invention_error := false;;
needs "FLT/modcurve_jqgamma0.ml";;
type_invention_error := false;;
needs "FLT/laurentpowserresidue.ml";;
type_invention_error := false;;
needs "FLT/modcurve_cosetconjtransfer.ml";;
type_invention_error := false;;
needs "FLT/modcurve_cosetconjc.ml";;
type_invention_error := false;;
needs "FLT/modcurve_frickeexists.ml";;
type_invention_error := false;;
needs "FLT/modcurve_phigenirred.ml";;
type_invention_error := false;;
needs "FLT/modcurve_phiroot.ml";;
type_invention_error := false;;
needs "FLT/modcurve_frickefullnz.ml";;
type_invention_error := false;;
needs "FLT/modcurve_prodslots.ml";;
type_invention_error := false;;
needs "FLT/modcurve_jqnmulprime.ml";;
type_invention_error := false;;
needs "FLT/modcurve_fullcnotmem.ml";;
type_invention_error := false;;
needs "FLT/modcurve_fullone.ml";;
type_invention_error := false;;
needs "FLT/modcurve_package.ml";;
type_invention_error := false;;
needs "FLT/finflat.ml";;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/hopfpointcount.ml";;
type_invention_error := false;;
needs "FLT/modcurve_jqncharzero.ml";;
type_invention_error := false;;
needs "FLT/modcurve_adjoindescent.ml";;
type_invention_error := false;;
needs "FLT/curvealgcompositum.ml";;
type_invention_error := false;;
needs "FLT/modcurve_socketdeg.ml";;
type_invention_error := false;;
needs "FLT/modcurve_bcfulldeg.ml";;
type_invention_error := false;;
needs "FLT/modcurve_sumordjbar.ml";;
type_invention_error := false;;
needs "FLT/finabelian.ml";;
type_invention_error := false;;
needs "FLT/qexpresfield_int.ml";;
type_invention_error := false;;
needs "FLT/laurentprimitive.ml";;
type_invention_error := false;;
needs "FLT/modcurve_frickefull.ml";;
type_invention_error := true;;
needs "FLT/modcurve_prolongself.ml";;
type_invention_error := false;;
needs "FLT/modcurve_starbank.ml";;
type_invention_error := false;;
needs "FLT/mf_zetaeven.ml";;
type_invention_error := false;;
needs "FLT/mf_eisint.ml";;
type_invention_error := false;;
needs "FLT/modcurve_diffqexp.ml";;
type_invention_error := false;;
needs "FLT/modcurve_thetaj.ml";;
type_invention_error := false;;
needs "FLT/modcurve_stark.ml";;
type_invention_error := false;;
needs "FLT/modcurve_sbpress.ml";;
type_invention_error := false;;
needs "FLT/modcurve_onepoint.ml";;
type_invention_error := false;;
needs "FLT/modcurve_sbnorm.ml";;
type_invention_error := false;;
needs "FLT/modcurve_sbclosure.ml";;
type_invention_error := false;;
needs "FLT/modcurve_hauptmodul.ml";;
type_invention_error := false;;
needs "FLT/modcurve_sbhasse.ml";;
type_invention_error := false;;
needs "FLT/modcurve_jqnadjoin.ml";;
type_invention_error := false;;
needs "FLT/modcurve_sbmain.ml";;
type_invention_error := false;;
needs "FLT/modcurve_fullcpsi.ml";;
type_invention_error := false;;
needs "FLT/modcurve_prolongtuple.ml";;
type_invention_error := false;;
needs "FLT/modcurve_heckeswap.ml";;
type_invention_error := false;;
needs "FLT/modcurve_heckeswapgeom.ml";;
type_invention_error := false;;
needs "FLT/modcurve_charlplace.ml";;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/modcurve_frickejline.ml";;
type_invention_error := false;;
needs "FLT/modcurve_frickefullprime.ml";;
type_invention_error := false;;
needs "FLT/modcurve_frickefullqexp.ml";;
type_invention_error := false;;
needs "FLT/mf_gammah.ml";;
type_invention_error := false;;
needs "FLT/mf_levelaut.ml";;
type_invention_error := false;;
needs "FLT/cohlevel.ml";;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/fibreproducts.ml";;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/exterior.ml";;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/twochart.ml";;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/mf_levelhgauss.ml";;
type_invention_error := false;;
needs "FLT/ecdivpoly.ml";;
type_invention_error := false;;
needs "FLT/ecedsnet.ml";;
type_invention_error := false;;
needs "FLT/ecdivmul.ml";;
type_invention_error := false;;
needs "FLT/ecdivtors.ml";;
type_invention_error := false;;
needs "FLT/ecdivdeg.ml";;
type_invention_error := false;;
needs "FLT/ecsupersingj.ml";;
type_invention_error := false;;
needs "FLT/mf_fldefs.ml";;
type_invention_error := false;;
needs "FLT/mf_constredgauss.ml";;
type_invention_error := false;;
needs "FLT/mf_nebentypus.ml";;
type_invention_error := false;;
needs "FLT/mf_gammahhecke.ml";;
type_invention_error := false;;
needs "FLT/modcurve_levelfraction.ml";;
type_invention_error := false;;
needs "FLT/mf_frickeorbit.ml";;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/holomorphic_monicrel.ml";;
type_invention_error := false;;
needs "FLT/uhp_monicrel.ml";;
type_invention_error := false;;
needs "FLT/mf_levelfracstable.ml";;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/mf_hextheta.ml";;
type_invention_error := false;;
needs "FLT/mf_hextheta2.ml";;
type_invention_error := false;;
needs "FLT/mf_levelonesmall.ml";;
type_invention_error := false;;
needs "FLT/mf_ratslash.ml";;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/algclosedautomorphism.ml";;
type_invention_error := false;;
needs "FLT/mf_twistflat.ml";;
type_invention_error := false;;
needs "Library/agm.ml";;
type_invention_error := false;;
needs "Library/agm.ml";;
type_invention_error := false;;
needs "FLT/mf_xhqexpratio.ml";;
type_invention_error := false;;
needs "FLT/jonehecke_comm.ml";;
type_invention_error := false;;
needs "FLT/modcurve_bcconstants.ml";;
type_invention_error := false;;
needs "FLT/frickeunitseriesnz.ml";;
type_invention_error := false;;
needs "FLT/modcurve_x0gen.ml";;
type_invention_error := false;;
needs "FLT/atkinlehnerunitseries.ml";;
type_invention_error := false;;
needs "FLT/modcurve_frobplaces.ml";;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/modcurve_placespecdef.ml";;
type_invention_error := true;;
needs "Library/agm.ml";;
type_invention_error := false;;
needs "Library/agm.ml";;
type_invention_error := false;;
needs "Library/agm.ml";;
type_invention_error := false;;
needs "FLT/modcurve_gluedata.ml";;
type_invention_error := false;;
needs "Library/agm.ml";;
type_invention_error := false;;
needs "Library/agm.ml";;
type_invention_error := false;;
needs "Library/agm.ml";;
type_invention_error := false;;
needs "FLT/placespecpointiff.ml";;
type_invention_error := false;;
needs "FLT/modcurve_chartfst.ml";;
type_invention_error := false;;
needs "FLT/jqnprimenotmemfull.ml";;
type_invention_error := true;;
needs "FLT/modcurve_fulladjoinprimes.ml";;
type_invention_error := true;;
needs "FLT/modcurve_fulldivprime.ml";;
type_invention_error := true;;
needs "FLT/modcurve_fullsq.ml";;
type_invention_error := true;;
needs "FLT/modcurve_jqsqdeg.ml";;
type_invention_error := false;;
type_invention_error := false;;
needs "Library/agm.ml";;
type_invention_error := false;;
needs "Library/agm.ml";;
type_invention_error := false;;
needs "Library/agm.ml";;
type_invention_error := false;;
needs "FLT/modcurve_laurentintfrob.ml";;
type_invention_error := false;;
needs "Library/agm.ml";;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
needs "Library/agm.ml";;
type_invention_error := false;;
needs "FLT/modcurve_bcfullfin_state.ml";;
type_invention_error := false;;
needs "FLT/modcurve_lambdafullfour_state.ml";;
type_invention_error := false;;
needs "FLT/modcurve_atkinlehnerexists.ml";;
type_invention_error := true;;
needs "FLT/prolongalside.ml";;
let modcurve_prolongmul_saved_interface = !the_interface;;
prioritize_real();;
prioritize_complex();;
prioritize_real();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
prioritize_real();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
prioritize_real();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
prioritize_real();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
prioritize_real();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
prioritize_real();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
prioritize_real();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
prioritize_real();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
prioritize_real();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
prioritize_real();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
prioritize_real();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
prioritize_real();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
prioritize_real();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
prioritize_real();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
prioritize_real();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
prioritize_real();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
prioritize_real();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
prioritize_real();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
prioritize_real();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
prioritize_real();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
prioritize_real();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
prioritize_real();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
prioritize_real();;
prioritize_num();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;
prioritize_num();;
prioritize_real();;
prioritize_num();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;
prioritize_num();;
prioritize_real();;
prioritize_num();;
prioritize_real();;
prioritize_num();;
prioritize_real();;
prioritize_num();;
prioritize_real();;
prioritize_num();;
prioritize_real();;
prioritize_num();;
prioritize_real();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
prioritize_real();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
prioritize_real();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
prioritize_real();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
prioritize_real();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
prioritize_real();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
prioritize_real();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
prioritize_real();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
prioritize_real();;
prioritize_num();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
prioritize_real();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
prioritize_real();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
prioritize_real();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
prioritize_real();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
prioritize_real();;
prioritize_num();;
prioritize_real();;
prioritize_num();;
prioritize_real();;
prioritize_num();;
prioritize_real();;
prioritize_num();;
prioritize_real();;
prioritize_num();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;
prioritize_num();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;
prioritize_num();;
prioritize_real();;
prioritize_num();;
prioritize_real();;
prioritize_num();;
prioritize_real();;
prioritize_num();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;
prioritize_num();;
prioritize_real();;
prioritize_num();;
prioritize_real();;
prioritize_num();;
prioritize_real();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
prioritize_real();;
prioritize_num();;
prioritize_real();;
prioritize_num();;
prioritize_real();;
prioritize_num();;
prioritize_real();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
prioritize_real();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
prioritize_real();;
prioritize_num();;
prioritize_real();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
prioritize_real();;
prioritize_num();;
prioritize_real();;
prioritize_num();;
prioritize_real();;
prioritize_num();;
prioritize_real();;
prioritize_num();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;
prioritize_num();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;
prioritize_num();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
prioritize_real();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
prioritize_real();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
prioritize_real();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
prioritize_real();;
prioritize_num();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;
prioritize_num();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
prioritize_real();;
prioritize_num();;
prioritize_real();;
prioritize_num();;
prioritize_real();;
prioritize_num();;
prioritize_real();;
prioritize_num();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;
prioritize_num();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;
prioritize_num();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;
prioritize_num();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
prioritize_real();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
prioritize_real();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
prioritize_real();;
prioritize_num();;
prioritize_real();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
prioritize_real();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
prioritize_real();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
prioritize_real();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
prioritize_real();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
prioritize_real();;
prioritize_num();;
prioritize_real();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
prioritize_real();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
prioritize_real();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
prioritize_real();;
prioritize_num();;
prioritize_real();;
prioritize_num();;
prioritize_real();;
prioritize_num();;
prioritize_real();;
prioritize_num();;
prioritize_real();;
prioritize_num();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;
prioritize_num();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;
prioritize_num();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
prioritize_real();;
prioritize_num();;
prioritize_real();;
prioritize_num();;
prioritize_real();;
prioritize_num();;
prioritize_real();;
prioritize_num();;
prioritize_real();;
prioritize_num();;
prioritize_real();;
prioritize_num();;
prioritize_real();;
prioritize_num();;
prioritize_real();;
prioritize_num();;
prioritize_real();;
prioritize_num();;
prioritize_real();;
prioritize_num();;
prioritize_real();;
prioritize_num();;
prioritize_real();;
prioritize_num();;
prioritize_real();;
prioritize_num();;
prioritize_real();;
prioritize_num();;
prioritize_real();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
prioritize_real();;
prioritize_num();;
prioritize_real();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
prioritize_real();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
prioritize_real();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
prioritize_real();;
prioritize_num();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;
prioritize_num();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;
prioritize_num();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
prioritize_real();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
prioritize_real();;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* General lemma: a field X of Laurent series over a field k of              *)
(* characteristic q prime, q not dividing N <> 0, that contains              *)
(* x0_function_field_full k N and whose degrees over k(j) and over           *)
(* k(j(q^q)) sum to at most (q + 1) psi(N) is contained in                   *)
(* x0_function_field_full k N (degree psi(N) over k(j) by                    *)
(* FINRANK_ADJOIN_JQMODC_MODULAR_FUNCTION_FIELD_FULLC_DEDEKIND_PSI). The     *)
(* local lemma jq_qexpand_le_degree (n <= [X : k(j(q^n))]) is the top-       *)
(* level form of a local subgoal of                                          *)
(* LAURENT_JQ_JQN_DEGREE_SUM_SUBSET_ADJOIN_JQ                                *)
(* (FLT/modcurve_prolongself.ml), kept local.                                *)
(* ------------------------------------------------------------------------- *)

let LAURENT_DEGREE_SUM_SUBSET_X0_FUNCTION_FIELD_FULL =
  let jq_qexpand_le_degree = prove
   (`!(k:A ring) N X.
       field k /\ ~(N = 0) /\
       X SUBSET ring_carrier(laurent_field k) /\
       field(subring_generated (laurent_field k) X) /\
       IMAGE (laurent_const k) (ring_carrier k) SUBSET X /\
       modular_jq k IN X /\ laurent_qexpand k N (modular_jq k) IN X /\
       finite_extension
        (subfield_generated (subring_generated (laurent_field k) X)
          (laurent_qexpand k N (modular_jq k) INSERT
           IMAGE (laurent_const k) (ring_carrier k)),
         subring_generated (laurent_field k) X) I
       ==> N <= extension_degree
                 (subfield_generated (subring_generated (laurent_field k) X)
                   (laurent_qexpand k N (modular_jq k) INSERT
                    IMAGE (laurent_const k) (ring_carrier k)),
                  subring_generated (laurent_field k) X) I`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ABBREV_TAC `Fr = subring_generated (laurent_field (k:A ring)) X` THEN
    ABBREV_TAC `Cs = IMAGE (laurent_const (k:A ring)) (ring_carrier k)` THEN
    ABBREV_TAC `j = modular_jq (k:A ring)` THEN
    ABBREV_TAC `jn = laurent_qexpand (k:A ring) N j` THEN
    MP_TAC(ISPEC `k:A ring` LAURENT_FIELD) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPEC `k:A ring` LAURENT_CONST) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `X SUBSET ring_carrier(Fr:(((1->num)->A)#((1->num)->A)->bool)
        ring)`
    ASSUME_TAC THENL
     [EXPAND_TAC "Fr" THEN ASM_MESON_TAC[SUBRING_GENERATED_INC; SUBSET];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!s. s SUBSET X
          ==> subfield_generated (Fr:(((1->num)->A)#((1->num)->A)->bool) ring)
              s =
              subfield_generated (laurent_field k) s`
    ASSUME_TAC THENL
     [X_GEN_TAC `s:(((1->num)->A)#((1->num)->A)->bool)->bool` THEN DISCH_TAC
         THEN
      MP_TAC(ISPECL [`laurent_field (k:A ring)`;
                     `ring_carrier(Fr:(((1->num)->A)#((1->num)->A)->bool)
                         ring)`;
                     `s:(((1->num)->A)#((1->num)->A)->bool)->bool`]
        SUBFIELD_GENERATED_IN_SUBFIELD) THEN
      EXPAND_TAC "Fr" THEN
      REWRITE_TAC[SUBRING_GENERATED_BY_SUBRING_GENERATED] THEN
      DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[subfield_of; SUBRING_SUBRING_GENERATED;
                      SUBRING_GENERATED_BY_SUBRING_GENERATED] THEN
      ASM_MESON_TAC[SUBSET_TRANS];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(j:((1->num)->A)#((1->num)->A)->bool) INSERT Cs SUBSET X /\ jn INSERT Cs
         SUBSET X`
    STRIP_ASSUME_TAC THENL [ASM_REWRITE_TAC[INSERT_SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN
     `field_extension (subfield_generated Fr
         ((j:((1->num)->A)#((1->num)->A)->bool) INSERT Cs),
                       Fr) I /\
      field_extension (subfield_generated Fr (jn INSERT Cs),Fr) I`
    STRIP_ASSUME_TAC THENL
     [ASM_REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED] THEN
      EXPAND_TAC "Fr" THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_carrier(subfield_generated (laurent_field k) (jn INSERT Cs)) SUBSET
      IMAGE (laurent_qexpand (k:A ring) N) (ring_carrier(laurent_field k))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC SUBFIELD_GENERATED_MINIMAL THEN CONJ_TAC THENL
       [REWRITE_TAC[INSERT_SUBSET] THEN CONJ_TAC THENL
         [EXPAND_TAC "jn" THEN MATCH_MP_TAC FUN_IN_IMAGE THEN
          EXPAND_TAC "j" THEN ASM_SIMP_TAC[MODULAR_JQ];
          EXPAND_TAC "Cs" THEN REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
          X_GEN_TAC `c:A` THEN DISCH_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
          EXISTS_TAC `laurent_const (k:A ring) c` THEN
          ASM_SIMP_TAC[LAURENT_QEXPAND_CONST]];
        ASM_SMT_TAC[RING_ISOMORPHISM_ONTO_SUBFIELD_IMAGE;
                      RING_HOMOMORPHISM_LAURENT_QEXPAND]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `N <= extension_degree (subfield_generated Fr (jn INSERT Cs),
            (Fr:(((1->num)->A)#((1->num)->A)->bool) ring)) I`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL
       [`I:(((1->num)->A)#((1->num)->A)->bool)->(((1->num)->A)#((1->num)->A)
           ->bool)`;
        `subfield_generated Fr ((jn:((1->num)->A)#((1->num)->A)->bool) INSERT
            Cs)`;
        `Fr:(((1->num)->A)#((1->num)->A)->bool) ring`; `{i:num | i < N}`;
        `\i. ring_pow (laurent_field (k:A ring)) j i`]
       INDEPENDENT_FAMILY_LE_EXTENSION_DEGREE_GEN) THEN
      ASM_REWRITE_TAC[FINITE_NUMSEG_LT; CARD_NUMSEG_LT; IN_ELIM_THM; I_THM] THEN
      DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
       [X_GEN_TAC `i:num` THEN DISCH_TAC THEN EXPAND_TAC "Fr" THEN
        REWRITE_TAC[GSYM(ISPECL [`laurent_field (k:A ring)`;
            `X:(((1->num)->A)#((1->num)->A)->bool)->bool`]
                          RING_POW_SUBRING_GENERATED)] THEN
        MATCH_MP_TAC RING_POW THEN ASM SET_TAC[];
        ALL_TAC] THEN
      X_GEN_TAC `c:num->(((1->num)->A)#((1->num)->A)->bool)` THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `!i. i < N
            ==> (c:num->(((1->num)->A)#((1->num)->A)->bool)) i IN ring_carrier
                Fr
                /\
                c i IN ring_carrier(subfield_generated (laurent_field k)
                                     (jn INSERT Cs))`
      ASSUME_TAC THENL
       [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[] THEN
        MP_TAC(ISPECL [`Fr:(((1->num)->A)#((1->num)->A)->bool) ring`;
            `(jn:((1->num)->A)#((1->num)->A)->bool) INSERT Cs`]
          RING_CARRIER_SUBFIELD_GENERATED_SUBSET) THEN
        SUBGOAL_THEN
         `subfield_generated Fr ((jn:((1->num)->A)#((1->num)->A)->bool) INSERT
             Cs)
             =
          subfield_generated (laurent_field k) (jn INSERT Cs)`
         (fun th -> REWRITE_TAC[th]) THENL [ASM_SIMP_TAC[]; SET_TAC[]];
        ALL_TAC] THEN
      REWRITE_TAC[CONJUNCT2 SUBFIELD_GENERATED] THEN
      EXPAND_TAC "Fr" THEN REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED] THEN
      MP_TAC(ISPECL [`k:A ring`; `N:num`;
          `c:num->(((1->num)->A)#((1->num)->A)->bool)`]
        LAURENT_QEXPAND_MODULAR_JQ_POW_SUM_EQ_0) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
       [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
        SUBGOAL_THEN
         `(c:num->(((1->num)->A)#((1->num)->A)->bool)) i IN
          ring_carrier(subfield_generated (laurent_field k) (jn INSERT Cs))`
        MP_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
        UNDISCH_TAC
         `ring_carrier(subfield_generated (laurent_field k) (jn INSERT Cs))
             SUBSET
          IMAGE (laurent_qexpand (k:A ring) N) (ring_carrier(laurent_field k))`
              THEN
        REWRITE_TAC[SUBSET; IN_IMAGE] THEN MESON_TAC[];
        ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
      EXPAND_TAC "Fr" THEN
      REWRITE_TAC[RING_SUM_SUBRING_GENERATED_GEN; CONJUNCT2 SUBRING_GENERATED]
          THEN
      MATCH_MP_TAC(MESON[] `(a:B) = b ==> a = z ==> b = z`) THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN
      REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `i:num` THEN
      EQ_TAC THEN SIMP_TAC[] THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`subring_generated (laurent_field (k:A ring)) X`;
                     `(c:num->(((1->num)->A)#((1->num)->A)->bool)) i`;
                     `ring_pow (laurent_field (k:A ring)) j i`] RING_MUL) THEN
      REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_SIMP_TAC[] THEN
      REWRITE_TAC[GSYM(ISPECL [`laurent_field (k:A ring)`;
          `X:(((1->num)->A)#((1->num)->A)->bool)->bool`]
                        RING_POW_SUBRING_GENERATED)] THEN
      EXPAND_TAC "Fr" THEN MATCH_MP_TAC RING_POW THEN ASM SET_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[]) in
  prove
 (`!(k:A ring) q N X.
     field k /\ prime q /\ ring_char k = q /\ ~(q divides N) /\ ~(N = 0) /\
     X SUBSET ring_carrier(laurent_field k) /\
     field(subring_generated (laurent_field k) X) /\
     ring_carrier(x0_function_field_full k N) SUBSET X /\
     finite_extension
      (subfield_generated (subring_generated (laurent_field k) X)
        (modular_jq k INSERT IMAGE (laurent_const k) (ring_carrier k)),
       subring_generated (laurent_field k) X) I /\
     finite_extension
      (subfield_generated (subring_generated (laurent_field k) X)
        (laurent_qexpand k q (modular_jq k) INSERT
         IMAGE (laurent_const k) (ring_carrier k)),
       subring_generated (laurent_field k) X) I /\
     extension_degree
      (subfield_generated (subring_generated (laurent_field k) X)
        (modular_jq k INSERT IMAGE (laurent_const k) (ring_carrier k)),
       subring_generated (laurent_field k) X) I +
     extension_degree
      (subfield_generated (subring_generated (laurent_field k) X)
        (laurent_qexpand k q (modular_jq k) INSERT
         IMAGE (laurent_const k) (ring_carrier k)),
       subring_generated (laurent_field k) X) I <= (q + 1) * dedekind_psi N
     ==> X SUBSET ring_carrier(x0_function_field_full k N)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` LAURENT_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` LAURENT_CONST) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` LAURENT_ORD_MODULAR_JQ) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(q = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN
   `laurent_qexpand k q (modular_jq k) =
    ring_pow (laurent_field k) (modular_jq (k:A ring)) q`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULAR_JQ_QEXPAND_CHAR THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `modular_jq k IN ring_carrier(x0_function_field_full (k:A ring) N) /\
    IMAGE (laurent_const k) (ring_carrier k) SUBSET
    ring_carrier(x0_function_field_full k N)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[X0_FULL_MODULAR_JQ] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `c:A` THEN
    DISCH_TAC THEN REWRITE_TAC[x0_function_field_full] THEN
    MATCH_MP_TAC(REWRITE_RULE[SUBSET; IN_INTER]
      SUBFIELD_GENERATED_SUBSET_CARRIER) THEN
    ASM_SIMP_TAC[IN_UNION; FUN_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier(x0_function_field_full (k:A ring) N) subfield_of
    laurent_field k /\
    subring_generated (laurent_field k)
      (ring_carrier(x0_function_field_full k N)) =
    x0_function_field_full k N`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[X0_FULL_SUBRING_GENERATED] THEN
    REWRITE_TAC[x0_function_field_full] THEN
    MATCH_MP_TAC SUBFIELD_SUBFIELD_GENERATED THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `N:num`]
    FINRANK_ADJOIN_JQMODC_MODULAR_FUNCTION_FIELD_FULLC_DEDEKIND_PSI) THEN
  ASM_REWRITE_TAC[RING_OF_NUM_EQ_0] THEN DISCH_TAC THEN
  ABBREV_TAC `Fr = subring_generated (laurent_field (k:A ring)) X` THEN
  ABBREV_TAC `F0 = x0_function_field_full (k:A ring) N` THEN
  ABBREV_TAC `Cs = IMAGE (laurent_const (k:A ring)) (ring_carrier k)` THEN
  ABBREV_TAC `j = modular_jq (k:A ring)` THEN
  ABBREV_TAC `jn = laurent_qexpand (k:A ring) q j` THEN
  SUBGOAL_THEN `X SUBSET ring_carrier(Fr:(((1->num)->A)#((1->num)->A)->bool)
      ring)`
  ASSUME_TAC THENL
   [EXPAND_TAC "Fr" THEN ASM_SMT_TAC[SUBRING_GENERATED_INC; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier(Fr:(((1->num)->A)#((1->num)->A)->bool) ring) subfield_of
    laurent_field k /\
    subring_generated (laurent_field k) (ring_carrier Fr) = Fr`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "Fr" THEN
    REWRITE_TAC[SUBRING_GENERATED_BY_SUBRING_GENERATED] THEN
    ASM_REWRITE_TAC[subfield_of; SUBRING_SUBRING_GENERATED;
                    SUBRING_GENERATED_BY_SUBRING_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!s. s SUBSET ring_carrier(Fr:(((1->num)->A)#((1->num)->A)->bool) ring)
         ==> subfield_generated Fr s = subfield_generated (laurent_field k) s)
             /\
    (!s. s SUBSET ring_carrier(F0:(((1->num)->A)#((1->num)->A)->bool) ring)
         ==> subfield_generated F0 s = subfield_generated (laurent_field k) s)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN X_GEN_TAC `s:(((1->num)->A)#((1->num)->A)->bool)->bool` THEN
    DISCH_TAC THENL
     [MP_TAC(ISPECL [`laurent_field (k:A ring)`;
        `ring_carrier(Fr:(((1->num)->A)#((1->num)->A)->bool) ring)`;
        `s:(((1->num)->A)#((1->num)->A)->bool)->bool`]
        SUBFIELD_GENERATED_IN_SUBFIELD);
      MP_TAC(ISPECL [`laurent_field (k:A ring)`;
        `ring_carrier(F0:(((1->num)->A)#((1->num)->A)->bool) ring)`;
        `s:(((1->num)->A)#((1->num)->A)->bool)->bool`]
        SUBFIELD_GENERATED_IN_SUBFIELD)] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(j:((1->num)->A)#((1->num)->A)->bool) INSERT Cs SUBSET ring_carrier F0 /\
    ring_carrier(F0:(((1->num)->A)#((1->num)->A)->bool) ring) SUBSET
    ring_carrier Fr /\
    ring_carrier F0 SUBSET ring_carrier(laurent_field k)`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[INSERT_SUBSET] THEN ASM_SMT_TAC[SUBSET_TRANS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `subfield_generated (Fr:(((1->num)->A)#((1->num)->A)->bool) ring)
      (j INSERT Cs) =
    subfield_generated (laurent_field k) (j INSERT Cs)`
  SUBST_ALL_TAC THENL
   [ASM_MESON_TAC[SUBSET_TRANS];
    ALL_TAC] THEN
  ABBREV_TAC `K1 = subfield_generated (laurent_field (k:A ring))
                     ((j:((1->num)->A)#((1->num)->A)->bool) INSERT Cs)` THEN
  SUBGOAL_THEN
   `ring_carrier(K1:(((1->num)->A)#((1->num)->A)->bool) ring) subfield_of
    laurent_field k /\
    subring_generated (laurent_field k) (ring_carrier K1) = K1 /\
    ring_carrier K1 SUBSET ring_carrier F0 /\
    j IN ring_carrier K1 /\ Cs SUBSET ring_carrier K1`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "K1" THEN
    ASM_SIMP_TAC[SUBFIELD_SUBFIELD_GENERATED;
                 SUBRING_GENERATED_BY_SUBFIELD_GENERATED] THEN
    CONJ_TAC THENL
   [EXPAND_TAC "K1" THEN MATCH_MP_TAC SUBFIELD_GENERATED_MINIMAL THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EXPAND_TAC "K1" THEN
  MP_TAC(ISPECL [`laurent_field (k:A ring)`;
                 `(j:((1->num)->A)#((1->num)->A)->bool) INSERT Cs`]
    SUBFIELD_GENERATED_SUBSET_CARRIER) THEN
  UNDISCH_TAC
   `(j:((1->num)->A)#((1->num)->A)->bool) INSERT Cs SUBSET ring_carrier F0`
     THEN
  UNDISCH_TAC
   `ring_carrier(F0:(((1->num)->A)#((1->num)->A)->bool) ring) SUBSET
    ring_carrier(laurent_field k)` THEN
  SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_pow (K1:(((1->num)->A)#((1->num)->A)->bool) ring) j q =
    ring_pow (laurent_field k) j q /\
    ring_pow K1 j q IN ring_carrier K1`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ALL_TAC; MATCH_MP_TAC RING_POW THEN ASM_REWRITE_TAC[]] THEN
    UNDISCH_TAC
     `subring_generated (laurent_field k) (ring_carrier K1) =
      (K1:(((1->num)->A)#((1->num)->A)->bool) ring)` THEN
    DISCH_THEN(fun th ->
      GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [SYM th]) THEN
    REWRITE_TAC[RING_POW_SUBRING_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(jn:((1->num)->A)#((1->num)->A)->bool) IN ring_carrier K1 /\
    jn INSERT Cs SUBSET ring_carrier K1`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[INSERT_SUBSET] THEN ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `subfield_generated (Fr:(((1->num)->A)#((1->num)->A)->bool) ring)
      (jn INSERT Cs) =
    subfield_generated (laurent_field k) (jn INSERT Cs)`
  SUBST_ALL_TAC THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN MATCH_MP_TAC SUBSET_TRANS THEN
    EXISTS_TAC `ring_carrier(K1:(((1->num)->A)#((1->num)->A)->bool) ring)` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SUBSET_TRANS THEN
    EXISTS_TAC `ring_carrier(F0:(((1->num)->A)#((1->num)->A)->bool) ring)` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `K2 = subfield_generated (laurent_field (k:A ring))
                     ((jn:((1->num)->A)#((1->num)->A)->bool) INSERT Cs)` THEN
  SUBGOAL_THEN
   `field(K1:(((1->num)->A)#((1->num)->A)->bool) ring) /\
    field(F0:(((1->num)->A)#((1->num)->A)->bool) ring)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `ring_carrier(K1:(((1->num)->A)#((1->num)->A)->bool) ring) subfield_of
      laurent_field k` THEN
    UNDISCH_TAC
     `ring_carrier(F0:(((1->num)->A)#((1->num)->A)->bool) ring) subfield_of
      laurent_field k` THEN
    REWRITE_TAC[subfield_of] THEN ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `subfield_generated (K1:(((1->num)->A)#((1->num)->A)->bool) ring)
      (jn INSERT Cs) = K2`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`laurent_field (k:A ring)`;
      `ring_carrier(K1:(((1->num)->A)#((1->num)->A)->bool) ring)`;
      `(jn:((1->num)->A)#((1->num)->A)->bool) INSERT Cs`]
      SUBFIELD_GENERATED_IN_SUBFIELD) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `subfield_generated (F0:(((1->num)->A)#((1->num)->A)->bool) ring)
      (j INSERT Cs) = K1`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`laurent_field (k:A ring)`;
      `ring_carrier(F0:(((1->num)->A)#((1->num)->A)->bool) ring)`;
      `(j:((1->num)->A)#((1->num)->A)->bool) INSERT Cs`]
      SUBFIELD_GENERATED_IN_SUBFIELD) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `subfield_generated (Fr:(((1->num)->A)#((1->num)->A)->bool) ring)
      (ring_carrier F0) = F0`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`laurent_field (k:A ring)`;
      `ring_carrier(Fr:(((1->num)->A)#((1->num)->A)->bool) ring)`;
      `ring_carrier(F0:(((1->num)->A)#((1->num)->A)->bool) ring)`]
      SUBFIELD_GENERATED_IN_SUBFIELD) THEN
    MP_TAC(ISPECL [`laurent_field (k:A ring)`;
      `ring_carrier(F0:(((1->num)->A)#((1->num)->A)->bool) ring)`;
      `ring_carrier(F0:(((1->num)->A)#((1->num)->A)->bool) ring)`]
      SUBFIELD_GENERATED_IN_SUBFIELD) THEN
    ASM_REWRITE_TAC[SUBSET_REFL; SUBFIELD_GENERATED_RING_CARRIER] THEN
    DISCH_THEN(ASSUME_TAC o SYM) THEN DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `subfield_generated (Fr:(((1->num)->A)#((1->num)->A)->bool) ring)
      (j INSERT Cs) = K1`
  ASSUME_TAC THENL
   [EXPAND_TAC "K1" THEN
    TRANS_TAC EQ_TRANS
   `subfield_generated (laurent_field (k:A ring))
      ((j:((1->num)->A)#((1->num)->A)->bool) INSERT Cs)` THEN
  CONJ_TAC THENL [ALL_TAC; CONV_TAC SYM_CONV] THEN
  FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SUBSET_TRANS THEN
  EXISTS_TAC `ring_carrier(F0:(((1->num)->A)#((1->num)->A)->bool) ring)` THEN
  ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `subfield_generated (Fr:(((1->num)->A)#((1->num)->A)->bool) ring)
      (jn INSERT Cs) = K2`
  ASSUME_TAC THENL
   [TRANS_TAC EQ_TRANS
     `subfield_generated (laurent_field (k:A ring))
        ((jn:((1->num)->A)#((1->num)->A)->bool) INSERT Cs)` THEN
    CONJ_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
    FIRST_ASSUM MATCH_MP_TAC THEN
    MATCH_MP_TAC SUBSET_TRANS THEN
    EXISTS_TAC `ring_carrier(F0:(((1->num)->A)#((1->num)->A)->bool) ring)` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SUBSET_TRANS THEN
    EXISTS_TAC `ring_carrier(K1:(((1->num)->A)#((1->num)->A)->bool) ring)` THEN
    ASM_REWRITE_TAC[] THEN UNDISCH_TAC
   `(jn:((1->num)->A)#((1->num)->A)->bool) INSERT Cs SUBSET
    ring_carrier(K1:(((1->num)->A)#((1->num)->A)->bool) ring)` THEN
  ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `field_extension(K2,K1) I /\ field_extension(K1,Fr) I /\
    field_extension(K2,Fr) I /\ field_extension(K1,F0) I /\
    field_extension(F0,(Fr:(((1->num)->A)#((1->num)->A)->bool) ring)) I`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [SUBST1_TAC(SYM(ASSUME
        `subfield_generated (K1:(((1->num)->A)#((1->num)->A)->bool) ring)
           (jn INSERT Cs) = K2`));
      SUBST1_TAC(SYM(ASSUME
        `subfield_generated (Fr:(((1->num)->A)#((1->num)->A)->bool) ring)
           (j INSERT Cs) = K1`));
      SUBST1_TAC(SYM(ASSUME
        `subfield_generated (Fr:(((1->num)->A)#((1->num)->A)->bool) ring)
           (jn INSERT Cs) = K2`));
      SUBST1_TAC(SYM(ASSUME
        `subfield_generated (F0:(((1->num)->A)#((1->num)->A)->bool) ring)
           (j INSERT Cs) = K1`));
      SUBST1_TAC(SYM(ASSUME
        `subfield_generated (Fr:(((1->num)->A)#((1->num)->A)->bool) ring)
           (ring_carrier F0) = F0`))] THEN
    REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`I:(((1->num)->A)#((1->num)->A)->bool)->
       (((1->num)->A)#((1->num)->A)->bool)`;
    `I:(((1->num)->A)#((1->num)->A)->bool)->
       (((1->num)->A)#((1->num)->A)->bool)`;
    `K2:(((1->num)->A)#((1->num)->A)->bool) ring`;
    `K1:(((1->num)->A)#((1->num)->A)->bool) ring`;
    `Fr:(((1->num)->A)#((1->num)->A)->bool) ring`]
   EXTENSION_DEGREE_TOWER_LAW) THEN
  MP_TAC(ISPECL
   [`I:(((1->num)->A)#((1->num)->A)->bool)->
       (((1->num)->A)#((1->num)->A)->bool)`;
    `I:(((1->num)->A)#((1->num)->A)->bool)->
       (((1->num)->A)#((1->num)->A)->bool)`;
    `K1:(((1->num)->A)#((1->num)->A)->bool) ring`;
    `F0:(((1->num)->A)#((1->num)->A)->bool) ring`;
    `Fr:(((1->num)->A)#((1->num)->A)->bool) ring`]
   EXTENSION_DEGREE_TOWER_LAW) THEN
  ASM_REWRITE_TAC[I_O_ID] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `extension_degree(K1,(F0:(((1->num)->A)#((1->num)->A)->bool) ring)) I =
    dedekind_psi N`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `extension_degree
       (subfield_generated (F0:(((1->num)->A)#((1->num)->A)->bool) ring)
         (j INSERT Cs),F0) I = dedekind_psi N` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `finite_extension(K2,(K1:(((1->num)->A)#((1->num)->A)->bool)
      ring)) I`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`I:(((1->num)->A)#((1->num)->A)->bool)->
       (((1->num)->A)#((1->num)->A)->bool)`;
      `K2:(((1->num)->A)#((1->num)->A)->bool) ring`;
      `K1:(((1->num)->A)#((1->num)->A)->bool) ring`] EXTENSION_DEGREE_EQ_0) THEN
    MP_TAC(ISPECL
     [`I:(((1->num)->A)#((1->num)->A)->bool)->
       (((1->num)->A)#((1->num)->A)->bool)`;
      `K2:(((1->num)->A)#((1->num)->A)->bool) ring`;
      `Fr:(((1->num)->A)#((1->num)->A)->bool) ring`] EXTENSION_DEGREE_EQ_0) THEN
    ASM_REWRITE_TAC[MULT_EQ_0] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier(K1:(((1->num)->A)#((1->num)->A)->bool) ring) SUBSET
    ring_carrier(laurent_field k)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBSET_TRANS THEN
    EXISTS_TAC `ring_carrier(F0:(((1->num)->A)#((1->num)->A)->bool) ring)` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`;
                 `ring_carrier(K1:(((1->num)->A)#((1->num)->A)->bool) ring)`]
    jq_qexpand_le_degree) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `jn:((1->num)->A)#((1->num)->A)->bool` &&
    is_comb(rhs(concl th)))) THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> concl th =
    `extension_degree(K1,(F0:(((1->num)->A)#((1->num)->A)->bool) ring)) I =
     dedekind_psi N`)) THEN
  MP_TAC(SPEC `N:num` DEDEKIND_PSI_POS) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC
      THEN
  MP_TAC(ISPECL
   [`I:(((1->num)->A)#((1->num)->A)->bool)->
       (((1->num)->A)#((1->num)->A)->bool)`;
    `K1:(((1->num)->A)#((1->num)->A)->bool) ring`;
    `Fr:(((1->num)->A)#((1->num)->A)->bool) ring`] EXTENSION_DEGREE_EQ_0) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`I:(((1->num)->A)#((1->num)->A)->bool)->
       (((1->num)->A)#((1->num)->A)->bool)`;
    `F0:(((1->num)->A)#((1->num)->A)->bool) ring`;
    `Fr:(((1->num)->A)#((1->num)->A)->bool) ring`] EXTENSION_DEGREE_EQ_1) THEN
  ASM_REWRITE_TAC[IMAGE_I] THEN
  ABBREV_TAC `d1 = extension_degree(K1,(Fr:(((1->num)->A)#((1->num)->A)->bool)
      ring)) I` THEN
  ABBREV_TAC `d2 = extension_degree(K2,(Fr:(((1->num)->A)#((1->num)->A)->bool)
      ring)) I` THEN
  ABBREV_TAC `e = extension_degree(K2,(K1:(((1->num)->A)#((1->num)->A)->bool)
      ring)) I` THEN
  ABBREV_TAC `f = extension_degree(F0,(Fr:(((1->num)->A)#((1->num)->A)->bool)
      ring)) I` THEN
  ABBREV_TAC `ps = dedekind_psi N` THEN
  SUBGOAL_THEN `(f:num) = 1` (fun th -> REWRITE_TAC[th]) THENL
   [SUBGOAL_THEN `(q:num) * d1 <= e * d1` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[LE_MULT_RCANCEL]; ALL_TAC] THEN
    SUBGOAL_THEN `(d1:num) <= ps` ASSUME_TAC THENL
     [SUBGOAL_THEN `((q:num) + 1) * d1 <= (q + 1) * ps` MP_TAC THENL
       [UNDISCH_TAC `(d1:num) + d2 <= (q + 1) * ps` THEN
        UNDISCH_TAC `(d2:num) = e * d1` THEN UNDISCH_TAC `(q:num) * d1 <= e *
            d1` THEN
        ARITH_TAC;
        REWRITE_TAC[LE_MULT_LCANCEL; ADD_EQ_0; ARITH_EQ]];
      ALL_TAC] THEN
    UNDISCH_TAC `(d1:num) = ps * f` THEN UNDISCH_TAC `(d1:num) <= ps` THEN
    UNDISCH_TAC `~((ps:num) * f = 0)` THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN
    REWRITE_TAC[MULT_EQ_0; DE_MORGAN_THM] THEN REPEAT STRIP_TAC THEN
    UNDISCH_TAC `(d1:num) <= ps` THEN ASM_REWRITE_TAC[] THEN
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [ARITH_RULE `(ps:num) = ps * 1`]
        THEN
    ASM_REWRITE_TAC[LE_MULT_LCANCEL] THEN UNDISCH_TAC `~((f:num) = 0)` THEN
    ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]);;

(* Helper: for q prime not dividing N, the residues
   of the Gauss valuation ring of modular_function_field_bar kb h (N * q)
   lie in x0_function_field_full k N when k has characteristic q (degree
   count over the reduction of j; the Atkin-Lehner involution at q swaps
   j and j(q^q)). *)
let MODULAR_FUNCTION_FIELD_BAR_MUL_GAUSS_RESIDUES_SUBSET_X0_FULL = prove
 (`!(kb:B ring) (h:real->B) N q v (k:C ring) red W r.
     field kb /\ ring_homomorphism(rational_field,kb) h /\
     ~(N = 0) /\ prime q /\ ~(q divides N) /\
     valuation_subring kb v /\ field k /\
     ring_homomorphism(subring_generated kb v,k) red /\
     IMAGE red v = ring_carrier k /\
     (!a. a IN v
          ==> (red a = ring_0 k <=> a = ring_0 kb \/ ~(ring_inv kb a IN v))) /\
     ring_char k = q /\
     regular_prolongation (kb,modular_function_field_bar kb h (N * q))
       (laurent_const kb) v
       (subring_generated (laurent_field k) (IMAGE r W),laurent_const k o red)
       (W,r) /\
     (!y. y IN ring_carrier(modular_function_field_bar kb h (N * q)) /\
          (!i. laurent_coeff kb i y IN v)
          ==> y IN W /\ r y = laurent_coeffmap (kb,k) red y) /\
     ring_carrier(x0_function_field_full k N) SUBSET IMAGE r W
     ==> IMAGE r W SUBSET ring_carrier(x0_function_field_full k N)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(q = 0) /\ ~(N * q = 0)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[PRIME_IMP_NZ; MULT_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN `(v:B->bool) subring_of kb` ASSUME_TAC THENL
   [ASM_SMT_TAC[valuation_subring]; ALL_TAC] THEN
  MP_TAC(ISPECL [`kb:B ring`; `h:real->B`; `(N:num) * q`]
    MODULAR_FUNCTION_FIELD_BAR_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  SUBGOAL_THEN
   `field(subring_generated (laurent_field (k:C ring))
          (IMAGE (r:(((1->num)->B)#((1->num)->B)->bool)->
                    (((1->num)->C)#((1->num)->C)->bool)) W))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(ISPECL
     [`kb:B ring`; `modular_function_field_bar (kb:B ring) h (N * q)`;
      `laurent_const (kb:B ring)`; `v:B->bool`;
      `subring_generated (laurent_field (k:C ring))
        (IMAGE (r:(((1->num)->B)#((1->num)->B)->bool)->
                  (((1->num)->C)#((1->num)->C)->bool)) W)`;
      `laurent_const (k:C ring) o (red:B->C)`;
      `W:(((1->num)->B)#((1->num)->B)->bool)->bool`;
      `r:(((1->num)->B)#((1->num)->B)->bool)->
         (((1->num)->C)#((1->num)->C)->bool)`]
     REGULAR_PROLONGATION_FIELD_RESIDUE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(subring_generated rational_field
                       (ring_carrier rational_field),kb) (h:real->B)`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[SUBRING_GENERATED_RING_CARRIER]; ALL_TAC]
      THEN
  MP_TAC(ISPECL [`rational_field`; `kb:B ring`; `ring_carrier rational_field`;
                 `h:real->B`] MODULAR_JQ_COEFFMAP_INTEGRAL) THEN
  MP_TAC(ISPECL [`rational_field`; `kb:B ring`; `ring_carrier rational_field`;
                 `h:real->B`; `q:num`] MODULAR_JQ_QEXPAND_COEFFMAP_INTEGRAL)
                     THEN
  ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD; CARRIER_SUBRING_OF] THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `modular_jq kb IN ring_carrier(modular_function_field_bar kb (h:real->B) (N
       * q))
       /\
    laurent_qexpand kb q (modular_jq kb) IN
    ring_carrier(modular_function_field_bar kb h (N * q))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[modular_function_field_bar; laurent_base_change] THEN
    CONJ_TAC THEN
    MATCH_MP_TAC(REWRITE_RULE[SUBSET; IN_INTER]
      SUBFIELD_GENERATED_SUBSET_CARRIER) THEN
    ASM_SIMP_TAC[MODULAR_JQ; LAURENT_QEXPAND; IN_UNION] THEN
    DISJ2_TAC THEN REWRITE_TAC[IN_IMAGE] THENL
     [EXISTS_TAC `modular_jq rational_field`;
      EXISTS_TAC `laurent_qexpand rational_field q (modular_jq rational_field)`]
          THEN
    ASM_SIMP_TAC[X0_FULL_MODULAR_JQ; FIELD_RATIONAL_FIELD] THEN
    REWRITE_TAC[x0_function_field_full] THEN
    MATCH_MP_TAC(REWRITE_RULE[SUBSET; IN_INTER]
      SUBFIELD_GENERATED_SUBSET_CARRIER) THEN
    ASM_SIMP_TAC[MODULAR_JQ; LAURENT_QEXPAND; FIELD_RATIONAL_FIELD] THEN
    REWRITE_TAC[IN_UNION; IN_ELIM_THM] THEN DISJ2_TAC THEN
    EXISTS_TAC `q:num` THEN ASM_REWRITE_TAC[] THEN CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN `!n. ring_of_int kb n IN (v:B->bool)` ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`subring_generated kb (v:B->bool)`; `n:int`] RING_OF_INT)
        THEN
    ASM_SIMP_TAC[RING_OF_INT_SUBRING_GENERATED;
                 CARRIER_SUBRING_GENERATED_SUBRING];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_0 kb IN (v:B->bool)` ASSUME_TAC THENL
   [ASM_SMT_TAC[subring_of]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!i. laurent_coeff kb i (modular_jq kb) IN (v:B->bool)) /\
    (!i. laurent_coeff kb i (laurent_qexpand kb q (modular_jq kb)) IN v)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN GEN_TAC THEN ASM_SIMP_TAC[MODULAR_JQ; LAURENT_QEXPAND] THEN
    REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`kb:B ring`; `k:C ring`; `v:B->bool`; `red:B->C`]
    MODULAR_JQ_COEFFMAP_INTEGRAL) THEN
  MP_TAC(ISPECL [`kb:B ring`; `k:C ring`; `v:B->bool`; `red:B->C`; `q:num`]
    MODULAR_JQ_QEXPAND_COEFFMAP_INTEGRAL) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `modular_jq kb IN W /\
    (r:(((1->num)->B)#((1->num)->B)->bool)->(((1->num)->C)#((1->num)->C)->bool))
      (modular_jq kb) = modular_jq k /\
    laurent_qexpand kb q (modular_jq kb) IN W /\
    r(laurent_qexpand kb q (modular_jq kb)) =
    laurent_qexpand k q (modular_jq k)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`kb:B ring`; `h:real->B`; `N:num`; `q:num`]
    ATKIN_LEHNER_BAR_JBAR_JNBAR) THEN
  ASM_REWRITE_TAC[MODULAR_JBAR; MODULAR_JNBAR; GALOIS_GROUP; IN_ELIM_THM] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `valuation_subring (modular_function_field_bar kb h (N * q))
       (W:(((1->num)->B)#((1->num)->B)->bool)->bool) /\
    ring_homomorphism(subring_generated (modular_function_field_bar kb h (N *
        q)) W,
      subring_generated (laurent_field (k:C ring)) (IMAGE
          (r:(((1->num)->B)#((1->num)->B)->bool)->(((1->num)->C)#((1->num)->C)
          ->bool)) W)) r`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [regular_prolongation]) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(W:(((1->num)->B)#((1->num)->B)->bool)->bool) subring_of
      modular_function_field_bar kb h (N * q)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `valuation_subring (modular_function_field_bar kb h (N * q))
         (W:(((1->num)->B)#((1->num)->B)->bool)->bool)` THEN
    SIMP_TAC[valuation_subring];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier(subring_generated (modular_function_field_bar kb h (N * q))
                   (W:(((1->num)->B)#((1->num)->B)->bool)->bool)) = W`
  ASSUME_TAC THENL [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]; ALL_TAC]
      THEN
  MP_TAC(ISPECL
   [`kb:B ring`; `modular_function_field_bar (kb:B ring) h (N * q)`;
    `laurent_const (kb:B ring)`; `v:B->bool`;
    `subring_generated (laurent_field (k:C ring)) (IMAGE
        (r:(((1->num)->B)#((1->num)->B)->bool)->(((1->num)->C)#((1->num)->C)
        ->bool)) W)`;
    `laurent_const (k:C ring) o (red:B->C)`;
        `W:(((1->num)->B)#((1->num)->B)->bool)->bool`;
        `r:(((1->num)->B)#((1->num)->B)->bool)->(((1->num)->C)#((1->num)->C)
        ->bool)`;
    `atkin_lehner_bar (kb:B ring) h N q`]
   REGULAR_PROLONGATION_COMAP_AUTOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w2:(((1->num)->B)#((1->num)->B)->bool)->bool`
      (X_CHOOSE_THEN
      `r2:(((1->num)->B)#((1->num)->B)->bool)->(((1->num)->C)#((1->num)->C)
      ->bool)`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `ring_homomorphism(modular_function_field_bar kb h (N * q),
                      modular_function_field_bar kb h (N * q))
                     (atkin_lehner_bar (kb:B ring) h N q)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `ring_automorphism (modular_function_field_bar kb h (N * q))
                    (atkin_lehner_bar (kb:B ring) h N q)` THEN
    SIMP_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(w2:(((1->num)->B)#((1->num)->B)->bool)->bool = W)` ASSUME_TAC
      THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    ABBREV_TAC `jb = modular_jq (kb:B ring)` THEN
    ABBREV_TAC `jn = laurent_qexpand (kb:B ring) q jb` THEN
    ABBREV_TAC `g = ring_sub (modular_function_field_bar (kb:B ring) (h:real->B)
        (N * q)) jn
                      (ring_pow (modular_function_field_bar kb h (N * q)) jb
                          q)` THEN
    ABBREV_TAC `g2 = ring_sub (modular_function_field_bar (kb:B ring)
        (h:real->B) (N * q)) jb
                      (ring_pow (modular_function_field_bar kb h (N * q)) jn
                          q)` THEN
    SUBGOAL_THEN `(g:(((1->num)->B)#((1->num)->B)->bool)) IN W /\ g IN
        ring_carrier(modular_function_field_bar kb h (N * q))`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "g" THEN
      MP_TAC(ISPECL [`subring_generated (modular_function_field_bar kb h (N *
          q))
                        (W:(((1->num)->B)#((1->num)->B)->bool)->bool)`]
                            RING_SUB) THEN
      MP_TAC(ISPECL [`subring_generated (modular_function_field_bar kb h (N *
          q))
                        (W:(((1->num)->B)#((1->num)->B)->bool)->bool)`]
                            RING_POW) THEN
      ASM_REWRITE_TAC[RING_SUB_SUBRING_GENERATED; RING_POW_SUBRING_GENERATED]
          THEN
      ASM_SMT_TAC[RING_SUB; RING_POW];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `atkin_lehner_bar (kb:B ring) h N q g = g2`
    ASSUME_TAC THENL
     [MAP_EVERY EXPAND_TAC ["g"; "g2"] THEN
      UNDISCH_TAC
       `ring_homomorphism(modular_function_field_bar kb h (N * q),
                          modular_function_field_bar kb h (N * q))
                         (atkin_lehner_bar (kb:B ring) h N q)` THEN
      DISCH_THEN(fun th -> ASM_SIMP_TAC[RING_POW;
        MATCH_MP RING_HOMOMORPHISM_SUB th; MATCH_MP RING_HOMOMORPHISM_POW th]);
      ALL_TAC] THEN
    SUBGOAL_THEN `(g2:(((1->num)->B)#((1->num)->B)->bool)) IN W` ASSUME_TAC
        THENL
     [UNDISCH_TAC
       `!f. f IN ring_carrier(modular_function_field_bar kb h (N * q))
            ==> (f IN W <=> atkin_lehner_bar (kb:B ring) h N q f IN W)` THEN
      DISCH_THEN(MP_TAC o SPEC `g:(((1->num)->B)#((1->num)->B)->bool)`) THEN
          ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(r:(((1->num)->B)#((1->num)->B)->bool)->(((1->num)->C)#((1->num)->C)
         ->bool)) g = ring_0(laurent_field k) /\
      ~((r:(((1->num)->B)#((1->num)->B)->bool)->(((1->num)->C)#((1->num)->C)
          ->bool)) g2 = ring_0(laurent_field k))`
    STRIP_ASSUME_TAC THENL
     [MAP_EVERY (fun v -> FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o
        check (fun th -> rhs(concl th) = v &&
                         can (fun t -> fst(dest_const(fst(strip_comb t))) =
                                       "ring_sub" || failwith "")
                             (lhs(concl th)))))
                                 [`g:(((1->num)->B)#((1->num)->B)->bool)`;
                                 `g2:(((1->num)->B)#((1->num)->B)->bool)`] THEN
      UNDISCH_TAC
       `ring_homomorphism(subring_generated (modular_function_field_bar kb h
           (N * q))
           W,
          subring_generated (laurent_field (k:C ring)) (IMAGE
              (r:(((1->num)->B)#((1->num)->B)->bool)->(((1->num)->C)#((1->num)
              ->C)->bool)) W)) r` THEN
      DISCH_THEN(fun th -> MP_TAC(MATCH_MP RING_HOMOMORPHISM_SUB th) THEN
                           MP_TAC(MATCH_MP RING_HOMOMORPHISM_POW th)) THEN
      ASM_REWRITE_TAC[RING_SUB_SUBRING_GENERATED; RING_POW_SUBRING_GENERATED]
          THEN
      REPEAT DISCH_TAC THEN
      SUBGOAL_THEN
       `ring_pow (modular_function_field_bar kb h (N * q)) jb q IN
           (W:(((1->num)->B)#((1->num)->B)->bool)->bool) /\
        ring_pow (modular_function_field_bar kb h (N * q)) jn q IN W`
      STRIP_ASSUME_TAC THENL
       [MP_TAC(ISPECL [`subring_generated (modular_function_field_bar kb h (N
           * q))
                          (W:(((1->num)->B)#((1->num)->B)->bool)->bool)`]
                              RING_POW) THEN
        ASM_REWRITE_TAC[RING_POW_SUBRING_GENERATED] THEN ASM_SMT_TAC[];
        ALL_TAC] THEN
      ASM_SIMP_TAC[] THEN
      ASM_SIMP_TAC[MODULAR_JQ_QEXPAND_CHAR; RING_SUB_REFL; MODULAR_JQ;
                   RING_POW; RING_POW_POW] THEN
      ASM_SIMP_TAC[RING_SUB_EQ_0; MODULAR_JQ; RING_POW] THEN
      MP_TAC(ISPECL [`k:C ring`; `laurent_field (k:C ring)`;
                     `laurent_const (k:C ring)`; `modular_jq (k:C ring)`; `1`]
        TRANSCENDENTAL_POWERS_INDEPENDENT) THEN
      ASM_SIMP_TAC[MODULAR_JQ_TRANSCENDENTAL] THEN ANTS_TAC THENL
       [ASM_SIMP_TAC[field_extension; LAURENT_FIELD] THEN
        MP_TAC(ISPECL [`k:C ring`; `laurent_field (k:C ring)`;
                       `laurent_const (k:C ring)`]
          FIELD_HOMOMORPHISM_IMP_MONOMORPHISM) THEN
        ASM_SIMP_TAC[LAURENT_CONST] THEN
        ASM_SMT_TAC[LAURENT_CONST_1; RING_1; LAURENT_FIELD; field];
        DISCH_THEN(MP_TAC o SPECL [`1:num`; `(q:num) * q`] o CONJUNCT1) THEN
        ASM_SIMP_TAC[RING_POW_1; MODULAR_JQ] THEN
        DISCH_THEN SUBST1_TAC THEN
        MP_TAC(ISPEC `q:num` PRIME_GE_2) THEN ASM_REWRITE_TAC[] THEN
        ONCE_REWRITE_TAC[EQ_SYM_EQ] THEN REWRITE_TAC[MULT_EQ_1] THEN ARITH_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN
        `(r2:(((1->num)->B)#((1->num)->B)->bool)->(((1->num)->C)#((1->num)->C)
        ->bool)) g = r (g2:(((1->num)->B)#((1->num)->B)->bool))` ASSUME_TAC
        THENL
     [UNDISCH_TAC
       `!f. f IN W ==>
           (r2:(((1->num)->B)#((1->num)->B)->bool)->(((1->num)->C)#((1->num)
           ->C)->bool)) f = r(atkin_lehner_bar (kb:B ring) h N q f)` THEN
      DISCH_THEN(MP_TAC o SPEC `g:(((1->num)->B)#((1->num)->B)->bool)`) THEN
          ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `g:(((1->num)->B)#((1->num)->B)->bool)` o el 4 o
        CONJUNCTS o
      GEN_REWRITE_RULE I [regular_prolongation]) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `g:(((1->num)->B)#((1->num)->B)->bool)` o el 4 o
        CONJUNCTS o
      GEN_REWRITE_RULE I [regular_prolongation]) THEN
    ASM_REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED] THEN CONV_TAC TAUT;
    ALL_TAC] THEN
  SUBGOAL_THEN `field_extension (k,laurent_field k) (laurent_const (k:C ring))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[field_extension; LAURENT_FIELD] THEN
    MP_TAC(ISPECL [`k:C ring`; `laurent_field (k:C ring)`;
                   `laurent_const (k:C ring)`]
      FIELD_HOMOMORPHISM_IMP_MONOMORPHISM) THEN
    ASM_SIMP_TAC[LAURENT_CONST] THEN
    ASM_SMT_TAC[LAURENT_CONST_1; RING_1; LAURENT_FIELD; field];
    ALL_TAC] THEN
  UNDISCH_TAC
   `regular_prolongation (kb,modular_function_field_bar kb h (N * q))
      (laurent_const kb) v
      (subring_generated (laurent_field k) (IMAGE
          (r:(((1->num)->B)#((1->num)->B)->bool)->(((1->num)->C)#((1->num)->C)
          ->bool)) W),
       laurent_const k o (red:B->C)) (W,r)` THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN
    STRIP_ASSUME_TAC(GEN_REWRITE_RULE I [regular_prolongation] th)) THEN
  SUBGOAL_THEN
   `IMAGE (laurent_const (k:C ring)) (ring_carrier k) SUBSET IMAGE
       (r:(((1->num)->B)#((1->num)->B)->bool)->(((1->num)->C)#((1->num)->C)
       ->bool)) W /\
    IMAGE (r:(((1->num)->B)#((1->num)->B)->bool)->(((1->num)->C)#((1->num)->C)
        ->bool)) W SUBSET ring_carrier(laurent_field k)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC `IMAGE (red:B->C) v = ring_carrier k` THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `a:B` THEN
      DISCH_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
      EXISTS_TAC `laurent_const (kb:B ring) a` THEN
      ASM_SMT_TAC[o_THM; subring_of; SUBSET];
      ASM_SMT_TAC[RING_CARRIER_SUBRING_GENERATED_SUBSET;
          SUBRING_GENERATED_SUBSET_CARRIER]];
    ALL_TAC] THEN
  SUBGOAL_THEN `modular_jq kb IN (w2:(((1->num)->B)#((1->num)->B)->bool)->bool)`
      ASSUME_TAC THENL
   [UNDISCH_TAC
     `!f. f IN ring_carrier(modular_function_field_bar kb h (N * q))
          ==> (f IN w2 <=> atkin_lehner_bar (kb:B ring) h N q f IN W)` THEN
    DISCH_THEN(MP_TAC o SPEC `modular_jq (kb:B ring)`) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(r2:(((1->num)->B)#((1->num)->B)->bool)->(((1->num)->C)#((1->num)->C)
       ->bool)) (modular_jq kb) = laurent_qexpand k q (modular_jq k)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `!f. f IN w2 ==>
         (r2:(((1->num)->B)#((1->num)->B)->bool)->(((1->num)->C)#((1->num)->C)
         ->bool)) f = r(atkin_lehner_bar (kb:B ring) h N q f)` THEN
    DISCH_THEN(MP_TAC o SPEC `modular_jq (kb:B ring)`) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (laurent_const k o (red:B->C)) v =
    IMAGE (laurent_const k) (ring_carrier k)`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[IMAGE_o]; ALL_TAC] THEN
  SUBGOAL_THEN
   `transcendental_over
     (subfield_generated
       (subring_generated (laurent_field k) (IMAGE
           (r:(((1->num)->B)#((1->num)->B)->bool)->(((1->num)->C)#((1->num)->C)
           ->bool)) W))
       (IMAGE (laurent_const k) (ring_carrier k)),
      subring_generated (laurent_field k) (IMAGE
          (r:(((1->num)->B)#((1->num)->B)->bool)->(((1->num)->C)#((1->num)->C)
          ->bool)) W)) I
     (modular_jq (k:C ring)) /\
    transcendental_over
     (subfield_generated
       (subring_generated (laurent_field k) (IMAGE
           (r:(((1->num)->B)#((1->num)->B)->bool)->(((1->num)->C)#((1->num)->C)
           ->bool)) W))
       (IMAGE (laurent_const k) (ring_carrier k)),
      subring_generated (laurent_field k) (IMAGE
          (r:(((1->num)->B)#((1->num)->B)->bool)->(((1->num)->C)#((1->num)->C)
          ->bool)) W)) I
     (laurent_qexpand k q (modular_jq (k:C ring)))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN
    MATCH_MP_TAC TRANSCENDENTAL_OVER_SUBFIELD_RANGE_SUBRING_GENERATED THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[IN_IMAGE] THEN ASM_SMT_TAC[];
      ASM_SIMP_TAC[MODULAR_JQ_TRANSCENDENTAL];
      REWRITE_TAC[IN_IMAGE] THEN ASM_SMT_TAC[];
      ASM_SIMP_TAC[MODULAR_JQ_QEXPAND_CHAR] THEN
      REWRITE_TAC[transcendental_over] THEN
      ASM_SIMP_TAC[ALGEBRAIC_OVER_POW_EQ; RING_POW; MODULAR_JQ] THEN
      MP_TAC(ISPEC `k:C ring` MODULAR_JQ_TRANSCENDENTAL) THEN
      ASM_SIMP_TAC[transcendental_over]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((W:(((1->num)->B)#((1->num)->B)->bool)->bool) = w2)`
      ASSUME_TAC THENL
   [UNDISCH_TAC `~((w2:(((1->num)->B)#((1->num)->B)->bool)->bool) = W)` THEN
       MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!c. c IN ring_carrier k
        ==> (laurent_const (k:C ring) c = ring_0(laurent_field k) <=>
             c = ring_0 k)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `field_extension (k,laurent_field k) (laurent_const (k:C ring))`
       THEN
    REWRITE_TAC[field_extension; ring_monomorphism] THEN STRIP_TAC THEN
    X_GEN_TAC `c:C` THEN DISCH_TAC THEN
    FIRST_ASSUM(SUBST1_TAC o SYM o MATCH_MP RING_HOMOMORPHISM_0) THEN
    ASM_SMT_TAC[RING_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(subring_generated kb v,
      subring_generated (laurent_field k) (IMAGE
          (r:(((1->num)->B)#((1->num)->B)->bool)->(((1->num)->C)#((1->num)->C)
          ->bool)) W))
      (laurent_const k o (red:B->C)) /\
    (!a. a IN v
         ==> ((laurent_const k o red) a =
              ring_0(subring_generated (laurent_field k) (IMAGE r W)) <=>
              a = ring_0 kb \/ ~(ring_inv kb a IN v)))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_INTO_SUBRING THEN CONJ_TAC THENL
       [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `k:C ring` THEN
        ASM_SIMP_TAC[LAURENT_CONST];
        ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]];
      REWRITE_TAC[o_THM; CONJUNCT2 SUBRING_GENERATED] THEN
      X_GEN_TAC `a:B` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(red:B->C) a IN ring_carrier k` ASSUME_TAC THENL
       [ASM SET_TAC[]; ASM_SIMP_TAC[]]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`kb:B ring`; `h:real->B`; `(N:num) * q`]
    MODULAR_FUNCTION_FIELD_BAR_DEGREE_OVER_JBAR) THEN
  ASM_SIMP_TAC[DEDEKIND_PSI_MUL_PRIME] THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(dedekind_psi N = 0)` ASSUME_TAC THENL
   [ASM_SMT_TAC[DEDEKIND_PSI_POS; LT_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN
   `finite_extension
     (subfield_generated (modular_function_field_bar kb h (N * q))
       (modular_jq kb INSERT IMAGE (laurent_const kb) (ring_carrier kb)),
      modular_function_field_bar kb (h:real->B) (N * q)) I`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
       [`I:(((1->num)->B)#((1->num)->B)->bool)->(((1->num)->B)#((1->num)->B)
       ->bool)`;
      `subfield_generated (modular_function_field_bar kb (h:real->B) (N * q))
         (modular_jq kb INSERT IMAGE (laurent_const kb) (ring_carrier kb))`;
      `modular_function_field_bar kb (h:real->B) (N * q)`]
          EXTENSION_DEGREE_EQ_0) THEN
    ASM_REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED; MULT_EQ_0; ADD_EQ_0;
                    ARITH_EQ];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`kb:B ring`; `modular_function_field_bar (kb:B ring) h (N * q)`;
    `laurent_const (kb:B ring)`; `v:B->bool`;
    `(\b:bool. subring_generated (laurent_field (k:C ring)) (IMAGE
        (r:(((1->num)->B)#((1->num)->B)->bool)->(((1->num)->C)#((1->num)->C)
        ->bool)) W))`;
    `(\b:bool. laurent_const (k:C ring) o (red:B->C))`;
    `(\b:bool. if b then (W:(((1->num)->B)#((1->num)->B)->bool)->bool) else
        w2)`;
    `(\b:bool. if b then
        (r:(((1->num)->B)#((1->num)->B)->bool)->(((1->num)->C)#((1->num)->C)
        ->bool)) else r2)`;
    `modular_jq (kb:B ring)`; `{T,F}`]
   REGULAR_PROLONGATIONS_RESIDUE_DEGREE_SUM_LE) THEN
  REWRITE_TAC[FORALL_BOOL_THM; IN_INSERT; NOT_IN_EMPTY; FINITE_INSERT;
              FINITE_EMPTY] THEN
  ASM_REWRITE_TAC[] THEN
  SIMP_TAC[NSUM_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_INSERT;
           NOT_IN_EMPTY; ADD_CLAUSES] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:C ring`; `q:num`; `N:num`; `IMAGE
      (r:(((1->num)->B)#((1->num)->B)->bool)->(((1->num)->C)#((1->num)->C)
      ->bool)) W`]
    LAURENT_DEGREE_SUM_SUBSET_X0_FUNCTION_FIELD_FULL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* For q prime not dividing N, a valuation subring v of kb lying over q
   with residue map red onto the field k extends to a regular prolongation
   (w,r) of modular_function_field_bar kb h (N * q) with residue field
   x0_function_field_full k N; w is the Gauss localization (f IN w iff f
   is a quotient x / y of v-integral Laurent series with y of nonzero
   reduction) and r reduces v-integral series coefficientwise. *)
let EXISTS_REGULAR_PROLONGATION_MODULAR_FUNCTION_FIELD_BAR_MUL = prove
 (`!(kb:B ring) (h:real->B) N q v m (k:C ring) red.
     field kb /\ ring_homomorphism(rational_field,kb) h /\
     ~(N = 0) /\ prime q /\ ~(q divides N) /\
     valuation_lies_over kb (v,m) q /\ field k /\
     ring_homomorphism(subring_generated kb v,k) red /\
     IMAGE red v = ring_carrier k /\
     (!a. a IN v ==> (red a = ring_0 k <=> a IN m))
     ==> ?w r.
           regular_prolongation (kb,modular_function_field_bar kb h (N * q))
             (laurent_const kb) v
             (x0_function_field_full k N,laurent_const k o red) (w,r) /\
           (!f. f IN ring_carrier(modular_function_field_bar kb h (N * q))
                ==> (f IN w <=>
                     ?x y. x IN laurent_integral_coeffs kb v /\
                           y IN laurent_integral_coeffs kb v /\
                           ~(laurent_coeffmap (kb,k) red y =
                             ring_0(laurent_field k)) /\
                           ring_mul (laurent_field kb) f y = x)) /\
           (!y. y IN laurent_integral_coeffs kb v /\
                y IN ring_carrier(modular_function_field_bar kb h (N * q))
                ==> y IN w /\ r y = laurent_coeffmap (kb,k) red y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_lies_over]) THEN
  SUBGOAL_THEN `(v:B->bool) subring_of kb` ASSUME_TAC THENL
   [ASM_SMT_TAC[valuation_subring]; ALL_TAC] THEN
  SUBGOAL_THEN `~(q = 0) /\ ~(N * q = 0)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_IMP_NZ; MULT_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!a:B. a IN v
          ==> ((red:B->C) a = ring_0 k <=>
               a = ring_0 kb \/ ~(ring_inv kb a IN v))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`kb:B ring`; `v:B->bool`; `m:B->bool`]
      VALUATION_SUBRING_MAXIMAL_IDEAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST_ALL_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[IN_ELIM_THM]) THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_char (k:C ring) = q` ASSUME_TAC THENL
   [MATCH_MP_TAC VALUATION_LIES_OVER_RESIDUE_FIELD_CHAR THEN
    MAP_EVERY EXISTS_TAC [`kb:B ring`; `v:B->bool`; `m:B->bool`; `red:B->C`]
        THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `residue_map (subring_generated kb v,k) (red:B->C)` ASSUME_TAC
      THENL
   [REWRITE_TAC[residue_map; ring_epimorphism; ring_kernel] THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `a:B` THEN
    ASM_CASES_TAC `(a:B) IN v` THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[RING_UNIT_SUBRING_GENERATED; FIELD_UNIT] THEN
    ASM_SMT_TAC[subring_of; SUBSET];
    ALL_TAC] THEN
  ABBREV_TAC
   `W = ring_carrier(modular_function_field_bar kb h (N * q)) INTER
        laurent_localized_at_ker (kb,k) (red:B->C) (laurent_integral_coeffs kb
            v)` THEN
  ABBREV_TAC
   `r = laurent_red_loc (kb,k) (red:B->C) (laurent_integral_coeffs kb v)` THEN
  MP_TAC(ISPECL [`kb:B ring`; `h:real->B`; `(N:num) * q`; `k:C ring`;
      `v:B->bool`;
                 `red:B->C`; `W:(((1->num)->B)#((1->num)->B)->bool)->bool`;
                 `r:(((1->num)->B)#((1->num)->B)->bool)->(((1->num)
                     ->C)#((1->num)->C)->bool)`]
    MODULAR_FUNCTION_FIELD_BAR_GAUSS_REGULAR_PROLONGATION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`kb:B ring`; `h:real->B`; `(N:num) * q`; `k:C ring`;
      `v:B->bool`;
                 `red:B->C`; `W:(((1->num)->B)#((1->num)->B)->bool)->bool`;
                 `r:(((1->num)->B)#((1->num)->B)->bool)->(((1->num)
                     ->C)#((1->num)->C)->bool)`]
    X0_FUNCTION_FIELD_FULL_SUBSET_GAUSS_RESIDUES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_carrier(x0_function_field_full (k:C ring) N) SUBSET
    IMAGE (r:(((1->num)->B)#((1->num)->B)->bool)->
             (((1->num)->C)#((1->num)->C)->bool)) W`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBSET_TRANS THEN
    EXISTS_TAC `ring_carrier(x0_function_field_full (k:C ring) (N * q))` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC X0_FUNCTION_FIELD_FULL_MONO THEN
    CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`kb:B ring`; `h:real->B`; `N:num`; `q:num`; `v:B->bool`;
                 `k:C ring`; `red:B->C`;
                 `W:(((1->num)->B)#((1->num)->B)->bool)->bool`;
                 `r:(((1->num)->B)#((1->num)->B)->bool)->
                    (((1->num)->C)#((1->num)->C)->bool)`]
    MODULAR_FUNCTION_FIELD_BAR_MUL_GAUSS_RESIDUES_SUBSET_X0_FULL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `subring_generated (laurent_field k) (IMAGE
       (r:(((1->num)->B)#((1->num)->B)->bool)->(((1->num)->C)#((1->num)->C)
       ->bool)) W) =
    x0_function_field_full (k:C ring) N`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `IMAGE (r:(((1->num)->B)#((1->num)->B)->bool)->(((1->num)->C)#((1->num)
         ->C)->bool)) W = ring_carrier(x0_function_field_full (k:C ring) N)`
    SUBST1_TAC THENL [ASM SET_TAC[]; ASM_SIMP_TAC[X0_FULL_SUBRING_GENERATED]];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`W:(((1->num)->B)#((1->num)->B)->bool)->bool`;
    `r:(((1->num)->B)#((1->num)->B)->bool)->(((1->num)->C)#((1->num)->C)
        ->bool)`] THEN
  CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `f:((1->num)->B)#((1->num)->B)->bool` THEN DISCH_TAC THEN
    EXPAND_TAC "W" THEN
    ASM_REWRITE_TAC[IN_INTER; LAURENT_LOCALIZED_AT_KER; IN_ELIM_THM] THEN
    SUBGOAL_THEN `f IN ring_carrier(laurent_field (kb:B ring))`
     (fun th -> REWRITE_TAC[th]) THEN
    UNDISCH_TAC `f IN ring_carrier(modular_function_field_bar (kb:B ring) h (N
        * q))`
        THEN
    REWRITE_TAC[modular_function_field_bar; laurent_base_change] THEN
    MESON_TAC[RING_CARRIER_SUBFIELD_GENERATED_SUBSET; SUBSET];
    ALL_TAC] THEN
  REWRITE_TAC[LAURENT_INTEGRAL_COEFFS; IN_ELIM_THM] THEN ASM_SMT_TAC[]);;

prioritize_real();;

the_interface := modcurve_prolongmul_saved_interface;;
