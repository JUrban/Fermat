(* ========================================================================= *)
(* Over an algebraically closed field kb of characteristic 0 with a          *)
(* valuation subring A whose maximal ideal contains a prime ell not dividing *)
(* the level M: if w is a place of the base-changed function field of X0(M)  *)
(* where the inverse of j minus a0 (a0 in A) has positive order, b is        *)
(* integral over the affine base at infinity with every q-coefficient in the *)
(* maximal ideal of A, and b - a lies in the maximal ideal of w for some a   *)
(* in A, then a lies in the maximal ideal of A.                              *)
(*                                                                           *)
(* Route: b = m f' with m in the maximal ideal of A                          *)
(* (EXISTS_EQ_CONST_MUL_OF_MODULAR_RED_LOC_HOM_EQ_ZERO_INV), f' - c0 in the  *)
(* maximal ideal of w with c0 in A                                           *)
(* (EXISTS_SUB_MEM_NONUNITS_OF_INTEGRAL_AFFINE_BASE_INF), so the constant a  *)
(* - m c0 lies in the maximal ideal of w and a = m c0. The general lemmas    *)
(* bound pole orders of Laurent series (products of linear factors, coset    *)
(* conjugates, leading coefficients of sums of powers) and give the          *)
(* vanishing of the modular polynomial coefficients above the line N * (psi  *)
(* N - i) < j.                                                               *)
(*                                                                           *)
(* Numeral priority: num, pinned after the needs; prioritize_real at         *)
(* the end and the interface is restored as the last line.                   *)
(* ========================================================================= *)
(* Pruned for this repository: 4 of the 5 theorems of this file are kept.    *)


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
needs "Algebra/integral.ml";;
type_invention_error := false;;
needs "Algebra/nullstellensatz.ml";;
type_invention_error := false;;
needs "Algebra/dimension.ml";;
type_invention_error := false;;
needs "Permutation/morelist.ml";;
type_invention_error := false;;
needs "Permutation/permuted.ml";;
type_invention_error := false;;
needs "Algebra/regular.ml";;
type_invention_error := false;;
needs "Algebra/completelocal.ml";;
type_invention_error := false;;
needs "Algebra/dvr.ml";;
type_invention_error := false;;
needs "Algebra/flatness.ml";;
type_invention_error := false;;
needs "Multivariate/gamma.ml";;
type_invention_error := false;;
needs "Library/agm.ml";;
type_invention_error := false;;
needs "Examples/mangoldt.ml";;
type_invention_error := false;;
needs "100/dirichlet.ml";;
type_invention_error := false;;
needs "100/sqrt.ml";;
type_invention_error := false;;
needs "Multivariate/lpspaces.ml";;
type_invention_error := false;;
needs "100/fourier.ml";;
type_invention_error := false;;
needs "100/green.ml";;
type_invention_error := false;;
needs "100/perfect.ml";;
type_invention_error := false;;
needs "Elliptic/diophantine.ml";;
type_invention_error := false;;
needs "Elliptic/nfdioph.ml";;
type_invention_error := false;;
needs "Elliptic/nfheight.ml";;
type_invention_error := false;;
needs "Elliptic/ecisog.ml";;
type_invention_error := false;;
needs "Elliptic/mordell.ml";;
type_invention_error := false;;
needs "Elliptic/nagell.ml";;
type_invention_error := false;;
needs "Elliptic/flt4.ml";;
type_invention_error := false;;
needs "Elliptic/ecreduce.ml";;
type_invention_error := false;;
needs "Elliptic/congruent.ml";;
type_invention_error := false;;
needs "Elliptic/eisenstein.ml";;
type_invention_error := false;;
needs "Elliptic/flt3.ml";;
type_invention_error := false;;
needs "Elliptic/euler.ml";;
type_invention_error := false;;
needs "Elliptic/eds.ml";;
type_invention_error := false;;
needs "Elliptic/mwheight.ml";;
type_invention_error := false;;
needs "Elliptic/descent2.ml";;
type_invention_error := false;;
needs "Elliptic/posdef.ml";;
type_invention_error := false;;
needs "Elliptic/descent3.ml";;
type_invention_error := false;;
needs "Elliptic/ecrank.ml";;
type_invention_error := false;;
needs "Elliptic/ectorsion.ml";;
type_invention_error := false;;
needs "Elliptic/mordellweil.ml";;
type_invention_error := false;;
needs "Elliptic/nfmw.ml";;
type_invention_error := false;;
needs "Elliptic/nfcanheight.ml";;
type_invention_error := false;;
needs "Elliptic/edsval.ml";;
type_invention_error := false;;
needs "Elliptic/frey.ml";;
type_invention_error := false;;
needs "Elliptic/minimal.ml";;
type_invention_error := false;;
needs "Elliptic/mordell3.ml";;
type_invention_error := false;;
needs "Elliptic/sylvester.ml";;
type_invention_error := false;;
needs "Elliptic/kodaira.ml";;
type_invention_error := false;;
needs "Elliptic/nfreduce.ml";;
type_invention_error := false;;
needs "Algebra/powseries.ml";;
type_invention_error := false;;
needs "Elliptic/formalgroup.ml";;
type_invention_error := false;;
needs "Elliptic/ectatepar.ml";;
type_invention_error := false;;
needs "Elliptic/ecaddlaws.ml";;
type_invention_error := false;;
needs "Elliptic/ectateseries.ml";;
type_invention_error := false;;
needs "Library/sl2z.ml";;
type_invention_error := false;;
needs "Algebra/hopf.ml";;
type_invention_error := false;;
needs "Elliptic/ecjinv.ml";;
type_invention_error := false;;
needs "FLT/profinite.ml";;
needs "FLT/krull.ml";;
needs "FLT/infgalois.ml";;
needs "FLT/qbar.ml";;
needs "FLT/adicmatrixgroups.ml";;
needs "FLT/artinlocal.ml";;
needs "FLT/deformation.ml";;
needs "FLT/contcohomology.ml";;
needs "FLT/pfiniteness.ml";;
needs "FLT/contdeformation.ml";;
needs "FLT/matrixdeformations.ml";;
needs "FLT/localfield.ml";;
needs "FLT/cyclochar.ml";;
needs "FLT/ladicchar.ml";;
needs "FLT/conjugation.ml";;
needs "FLT/galrep.ml";;
needs "FLT/laurentfield.ml";;
needs "FLT/modcurve_laurent.ml";;
needs "FLT/modcurve_jq.ml";;
needs "FLT/modcurve_x0.ml";;
needs "FLT/valuationext.ml";;
needs "FLT/valuation_finite.ml";;
needs "FLT/curveplace.ml";;
needs "FLT/curveresidue.ml";;
needs "FLT/curvedivisor.ml";;
needs "FLT/curvegalois.ml";;
needs "FLT/curverestrict.ml";;
needs "FLT/dvrextension.ml";;
needs "FLT/curvefundid.ml";;
needs "FLT/curvepushpull.ml";;
needs "FLT/curvenorm.ml";;
needs "FLT/ratfuncplaces.ml";;
needs "FLT/curveprincipal.ml";;
needs "FLT/curvelspace.ml";;
needs "FLT/curveseparating.ml";;
needs "FLT/curvecurve.ml";;
needs "FLT/curvegenus.ml";;
needs "FLT/curveadeles.ml";;
needs "FLT/curvekahler.ml";;
needs "FLT/complexorders.ml";;
needs "FLT/riemannsurface.ml";;
needs "FLT/complexresidues.ml";;
needs "FLT/curvepoles.ml";;
needs "FLT/curvelinsys.ml";;
needs "FLT/curveresdata.ml";;
needs "FLT/curvetrace.ml";;
needs "FLT/curvetracediff.ml";;
needs "FLT/curveresthm.ml";;
needs "FLT/curveunramified.ml";;
needs "FLT/curvezeros.ml";;
needs "FLT/curvetransport.ml";;
needs "FLT/curveweil.ml";;
needs "FLT/curvebasechange.ml";;
needs "FLT/curvebcfibre.ml";;
needs "FLT/curvekahlerrr.ml";;
needs "FLT/curvehurwitz.ml";;
needs "FLT/curvebcalgclosed.ml";;
needs "FLT/curvebcplaces.ml";;
needs "FLT/curvebcnewplaces.ml";;
needs "FLT/curvebcgenus.ml";;
needs "FLT/curvedegree.ml";;
needs "FLT/curvemaps.ml";;
needs "FLT/curveplacevalues.ml";;
needs "FLT/localrings.ml";;
needs "FLT/curvetaylor.ml";;
needs "FLT/curvecomplex.ml";;
needs "FLT/mf_group.ml";;
needs "FLT/mf_forms.ml";;
needs "FLT/mf_analysis.ml";;
needs "FLT/mf_level1.ml";;
needs "FLT/mf_structure.ml";;
needs "FLT/mf_gamma0.ml";;
needs "FLT/mf_hecke.ml";;
needs "FLT/mf_ramanujan.ml";;
needs "FLT/mf_lseries.ml";;
needs "FLT/mf_level.ml";;
needs "FLT/mf_heckealg.ml";;
needs "FLT/mf_newform_transport.ml";;
needs "FLT/mf_character.ml";;
needs "FLT/mf_heckechar.ml";;
needs "FLT/mf_eulerlevel.ml";;
needs "FLT/mf_lfunction.ml";;
needs "FLT/mf_lfunlevel.ml";;
needs "FLT/mf_lfunchar.ml";;
needs "FLT/mf_newform_late.ml";;
needs "FLT/mf_weil.ml";;
needs "FLT/mf_eulerconv.ml";;
needs "FLT/mf_heckesmall.ml";;
needs "FLT/mf_eischar.ml";;
needs "FLT/mf_eisspace.ml";;
needs "FLT/mf_eisconst.ml";;
needs "FLT/mf_eisbasis.ml";;
needs "FLT/mf_eisdim.ml";;
needs "FLT/mf_weierstrass.ml";;
needs "FLT/mf_eis2.ml";;
needs "FLT/mf_eis2char.ml";;
needs "FLT/mf_eis2basis.ml";;
needs "FLT/mf_eishecke.ml";;
needs "FLT/zsigmondy.ml";;
needs "FLT/mf_gamma0idx.ml";;
needs "FLT/mf_gamma02.ml";;
needs "FLT/mf_newform_level.ml";;
needs "FLT/mf_poincare.ml";;
needs "FLT/mf_serre.ml";;
needs "FLT/mf_ramanujanode.ml";;
needs "FLT/mf_taurec.ml";;
needs "FLT/mf_sturmcong.ml";;
needs "FLT/mf_jexpansion.ml";;
needs "FLT/mf_jpoly.ml";;
needs "FLT/mf_modpoly.ml";;
needs "FLT/mf_dedpsi.ml";;
needs "FLT/mf_modpolymin.ml";;
needs "FLT/mf_etaunit.ml";;
needs "FLT/modcurve_curve.ml";;
needs "FLT/modcurve_x1.ml";;
needs "FLT/mf_leancore.ml";;
needs "FLT/modcurve_qparam.ml";;
needs "FLT/modcurve_jqsum.ml";;
needs "FLT/mf_rootunityint.ml";;
needs "FLT/mf_zetaqseries.ml";;
needs "FLT/mf_modpolyint.ml";;
needs "FLT/mf_cpolyfun.ml";;
needs "FLT/mf_modpolysym.ml";;
needs "FLT/modcurve_phi.ml";;
needs "FLT/modcurve_heckebar.ml";;
needs "FLT/modcurve_heckediv.ml";;
needs "FLT/modcurve_galdescent.ml";;
needs "FLT/modcurve_coeffaut.ml";;
needs "FLT/mf_theta.ml";;
needs "FLT/mf_thetaeta.ml";;
needs "FLT/mf_sixsq.ml";;
needs "FLT/mf_periods.ml";;
needs "FLT/mf_perinj.ml";;
needs "FLT/mf_g0gens.ml";;
needs "FLT/mf_heckering.ml";;
needs "FLT/mf_heckecomm.ml";;
needs "FLT/mf_heckealgebra.ml";;
needs "FLT/mf_heckeproj.ml";;
needs "FLT/modcurve_eisannihil.ml";;
needs "FLT/modcurve_eigenideal.ml";;
needs "FLT/heckedata.ml";;
needs "FLT/jzerohecke.ml";;
needs "FLT/modcurve_jqcoeff.ml";;
needs "FLT/ratfuncreduction.ml";;
needs "FLT/ratfuncordinfty.ml";;
needs "FLT/curvebcreduction.ml";;
needs "FLT/curvepathintegral.ml";;
needs "FLT/curveperiods.ml";;
needs "FLT/fieldcomplexembed.ml";;
needs "FLT/tensorfield.ml";;
needs "FLT/curvecfext.ml";;
needs "FLT/curvecfdescent.ml";;
needs "FLT/curvebcprincipal.ml";;
needs "FLT/curveconstext.ml";;
needs "FLT/curveconstaut.ml";;
needs "FLT/curvefrobdivisor.ml";;
needs "FLT/curvebctorsion.ml";;
needs "FLT/curvegaloiscover.ml";;
needs "FLT/curvekummer.ml";;
needs "FLT/curvebcembed.ml";;
needs "FLT/curvebcderiv.ml";;
needs "FLT/curvebctorsiongen.ml";;
needs "FLT/integralfinite.ml";;
needs "FLT/curveintmodel.ml";;
needs "FLT/curveprolong.ml";;
needs "FLT/curveprolongord.ml";;
needs "FLT/curvereduction.ml";;
needs "FLT/curvebcdivisible.ml";;
needs "FLT/curveabelthm.ml";;
needs "FLT/curvefinitefield.ml";;
needs "FLT/curveconstlspace.ml";;
needs "FLT/curveconstfibre.ml";;
needs "FLT/curveconstgenus.ml";;
needs "FLT/curveconstdescent.ml";;
needs "FLT/curvefrobfixed.ml";;
needs "FLT/curvefrobendo.ml";;
needs "FLT/curvepic0finite.ml";;
needs "FLT/modcurve_cusps.ml";;
needs "FLT/modcurve_phigen.ml";;
needs "FLT/mf_gamma0funfield.ml";;
needs "FLT/mf_parhoms.ml";;
needs "FLT/mf_gamma0genus.ml";;
needs "FLT/modcurve_jfibres.ml";;
needs "FLT/modcurve_laurentindep.ml";;
needs "FLT/modcurve_x0degree.ml";;
needs "FLT/jonehecke.ml";;
needs "FLT/modcurve_basechangediv.ml";;
needs "FLT/modcurve_laurentfamily.ml";;
needs "FLT/modcurve_basechangeauto.ml";;
needs "FLT/mf_arith.ml";;
needs "FLT/jonediamondcomm.ml";;
needs "FLT/modcurve_basechangegal.ml";;
needs "FLT/modcurve_mazurff.ml";;
needs "FLT/modcurve_ffbar.ml";;
needs "FLT/modcurve_heckefinite.ml";;
type_invention_error := false;;
needs "FLT/modcurve_relrank.ml";;
needs "FLT/modcurve_degreebc.ml";;
needs "FLT/modcurve_fieldgen.ml";;
needs "FLT/modcurve_unitseries.ml";;
needs "FLT/modcurve_eqfull.ml";;
needs "FLT/modcurve_eqfulldeg.ml";;
needs "FLT/modcurve_heckeprime.ml";;
type_invention_error := false;;
needs "FLT/modcurve_frickeexists.ml";;
needs "FLT/modcurve_phigenirred.ml";;
needs "FLT/modcurve_primcoset.ml";;
needs "FLT/modcurve_cosetsep.ml";;
needs "FLT/mf_qcoeffwidth.ml";;
needs "FLT/mf_sigmatransport.ml";;
needs "FLT/mf_zcyclo.ml";;
needs "FLT/mf_ellcurve.ml";;
needs "FLT/mf_ecgroup.ml";;
needs "FLT/mf_ecclass.ml";;
needs "FLT/mf_fricke.ml";;
needs "FLT/mf_wpqexp.ml";;
needs "FLT/mf_levelnstruct.ml";;
needs "FLT/mf_wptorsqn.ml";;
needs "FLT/mf_heckemodp.ml";;
needs "FLT/mf_heckealgred.ml";;
needs "FLT/mf_heckealgeigen.ml";;
needs "FLT/mf_heckeintegral.ml";;
needs "FLT/mf_wptorspkg.ml";;
needs "FLT/mf_frickeint.ml";;
needs "FLT/mf_cyclorational.ml";;
needs "FLT/modcurve_phigensum.ml";;
needs "FLT/modcurve_phigenconj.ml";;
needs "FLT/mf_gamma0counts.ml";;
needs "FLT/modcurve_phigendesc.ml";;
needs "FLT/mf_esinj.ml";;
needs "FLT/modcurve_jqintegral.ml";;
needs "FLT/modcurve_cosetqparam.ml";;
needs "FLT/modcurve_tateformal.ml";;
needs "FLT/modcurve_eisen4.ml";;
needs "FLT/modcurve_tatej.ml";;
needs "FLT/modcurve_jqexp.ml";;
needs "FLT/modcurve_jqgamma0.ml";;
needs "FLT/laurentpowserresidue.ml";;
needs "FLT/modcurve_cosetconjtransfer.ml";;
needs "FLT/modcurve_cosetconjc.ml";;
type_invention_error := false;;
needs "FLT/modcurve_fibremodel.ml";;
needs "FLT/modcurve_jqnsep.ml";;
needs "FLT/modcurve_phiroot.ml";;
needs "FLT/modcurve_frickefullnz.ml";;
needs "FLT/modcurve_jqfield.ml";;
needs "FLT/mf_deltadiag.ml";;
needs "FLT/modcurve_basechangefix.ml";;
needs "FLT/modcurve_sharpmonic.ml";;
needs "FLT/modcurve_unitseriesfield.ml";;
needs "FLT/modcurve_unitseriesfull.ml";;
type_invention_error := false;;
needs "FLT/polyrange.ml";;
needs "FLT/modcurve_phigenslot.ml";;
needs "FLT/modcurve_jqprimeadjoin.ml";;
needs "FLT/modcurve_relfinqexp.ml";;
needs "FLT/mf_gammah.ml";;
needs "FLT/mf_levelaut.ml";;
needs "FLT/cohlevel.ml";;
needs "FLT/fibreproducts.ml";;
needs "FLT/exterior.ml";;
needs "FLT/twochart.ml";;
needs "FLT/mf_levelhgauss.ml";;
type_invention_error := false;;
needs "FLT/ecdivpoly.ml";;
needs "FLT/ecedsnet.ml";;
needs "FLT/ecdivmul.ml";;
needs "FLT/ecdivtors.ml";;
needs "FLT/ecdivdeg.ml";;
needs "FLT/ecsupersingj.ml";;
needs "FLT/mf_fldefs.ml";;
type_invention_error := false;;
needs "FLT/modcurve_x0.ml";;
needs "FLT/modcurve_fmbasics.ml";;
type_invention_error := false;;
needs "FLT/modcurve_affinebaseint.ml";;
type_invention_error := false;;
needs "FLT/curvealgcompositum.ml";;
needs "FLT/modcurve_charpred.ml";;
needs "FLT/modredlockernelinv.ml";;
needs "FLT/modcurve_relfinrankpsi.ml";;
needs "FLT/modcurve_phi.ml";;
needs "FLT/modcurve_cosetconjc.ml";;
needs "FLT/modcurve_cosetsep.ml";;
needs "FLT/modcurve_cosetslice.ml";;
needs "FLT/modcurve_frickefullnz.ml";;
needs "FLT/modcurve_fullcnotmem.ml";;
needs "FLT/modcurve_phigencoeff.ml";;
needs "FLT/modcurve_phigenlead.ml";;
needs "FLT/modcurve_slotplace.ml";;
let modcurve_valltoneinf_saved_interface = !the_interface;;
prioritize_complex();;
prioritize_complex();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
prioritize_complex();;
prioritize_num();;
prioritize_complex();;
prioritize_real();;
prioritize_num();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;
prioritize_num();;
prioritize_complex();;
prioritize_real();;
prioritize_num();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;
prioritize_num();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* General lemma: every coefficient of the product of the linear polynomials *)
(* X - f t (t in s) over the Laurent field lies in the field and has pole    *)
(* order at most (CARD s - i) * n when every f t has pole order at most n.   *)
(* ------------------------------------------------------------------------- *)

let LAURENT_POLY_PRODUCT_LINEAR_COEFF_POLEORDER_LE = prove
 (`!(k:A ring) (f:X->((1->num)->A)#((1->num)->A)->bool) n s.
        field k /\ FINITE s /\
        (!t. t IN s ==> f t IN ring_carrier(laurent_field k) /\
                        laurent_poleorder_le k (f t) n)
        ==> !i. coeff i (ring_product (poly_ring (laurent_field k) (:1)) s
                  (\t. poly_sub (laurent_field k)
                        (poly_var (laurent_field k) one)
                        (poly_const (laurent_field k) (f t)))) IN
                ring_carrier(laurent_field k) /\
                laurent_poleorder_le k
                 (coeff i (ring_product (poly_ring (laurent_field k) (:1)) s
                  (\t. poly_sub (laurent_field k)
                        (poly_var (laurent_field k) one)
                        (poly_const (laurent_field k) (f t)))))
                 ((CARD s - i) * n) /\
                (CARD s < i
                 ==> coeff i (ring_product (poly_ring (laurent_field k) (:1)) s
                      (\t. poly_sub (laurent_field k)
                            (poly_var (laurent_field k) one)
                            (poly_const (laurent_field k) (f t)))) =
                     ring_0(laurent_field k))`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN DISCH_TAC THEN
  SUBGOAL_THEN `field(laurent_field(k:A ring))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[LAURENT_FIELD]; ALL_TAC] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  REWRITE_TAC[RING_PRODUCT_CLAUSES; POLY_RING_CLAUSES; COEFF_POLY_1;
              NOT_IN_EMPTY; CARD_CLAUSES] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `i:num` THEN ASM_CASES_TAC `i = 0` THEN
    ASM_REWRITE_TAC[SUB_0; SUB_REFL; MULT_CLAUSES; LT_REFL] THEN
    ASM_SIMP_TAC[LAURENT_POLEORDER_LE_0; RING_0; RING_1] THEN
    ASM_SIMP_TAC[GSYM LAURENT_CONST_1; LAURENT_POLEORDER_LE_CONST; RING_1];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`b:X`; `t:X->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN
  DISCH_THEN(fun ith -> STRIP_TAC THEN MP_TAC ith) THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[RING_PRODUCT_CLAUSES; POLY_X_MINUS_A_IN_CARRIER;
               CARD_CLAUSES] THEN
  REWRITE_TAC[POLY_RING_CLAUSES] THEN
  MP_TAC(ISPECL [`poly_ring (laurent_field(k:A ring)) (:1)`; `t:X->bool`;
    `\x:X. poly_sub (laurent_field k) (poly_var (laurent_field k) one)
       (poly_const (laurent_field k)
         ((f:X->((1->num)->A)#((1->num)->A)->bool) x))`] RING_PRODUCT) THEN
  SPEC_TAC(`ring_product (poly_ring (laurent_field(k:A ring)) (:1)) t
    (\x:X. poly_sub (laurent_field k) (poly_var (laurent_field k) one)
       (poly_const (laurent_field k)
         ((f:X->((1->num)->A)#((1->num)->A)->bool) x)))`,
    `q:(1->num)->((1->num)->A)#((1->num)->A)->bool`) THEN
  GEN_TAC THEN DISCH_TAC THEN DISCH_THEN(LABEL_TAC "ih") THEN
  X_GEN_TAC `i:num` THEN
  MP_TAC(ISPECL [`laurent_field(k:A ring)`;
    `(f:X->((1->num)->A)#((1->num)->A)->bool) b`;
    `q:(1->num)->((1->num)->A)#((1->num)->A)->bool`; `i:num`]
    COEFF_POLY_MUL_X_MINUS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `q IN ring_carrier(poly_ring (laurent_field(k:A ring)) (:1))` THEN
    SIMP_TAC[POLY_RING_CLAUSES; IN_ELIM_THM];
    DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "ih" (STRIP_ASSUME_TAC o SPEC `i:num`) THEN
  USE_THEN "ih" (STRIP_ASSUME_TAC o SPEC `i - 1`) THEN
  REPEAT CONJ_TAC THENL
   [COND_CASES_TAC THEN ASM_SIMP_TAC[RING_SUB; RING_MUL; RING_0];
    MATCH_MP_TAC LAURENT_POLEORDER_LE_SUB THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL
     [COND_CASES_TAC THEN ASM_SIMP_TAC[RING_0];
      ASM_SIMP_TAC[RING_MUL];
      COND_CASES_TAC THEN ASM_SIMP_TAC[LAURENT_POLEORDER_LE_0] THEN
      MATCH_MP_TAC LAURENT_POLEORDER_LE_MONO THEN
      EXISTS_TAC `(CARD(t:X->bool) - (i - 1)) * n` THEN
      ASM_REWRITE_TAC[LE_MULT_RCANCEL] THEN ASM_ARITH_TAC;
      ASM_CASES_TAC `CARD(t:X->bool) < i` THENL
       [ASM_SIMP_TAC[RING_MUL_RZERO; LAURENT_POLEORDER_LE_0]; ALL_TAC] THEN
      MATCH_MP_TAC LAURENT_POLEORDER_LE_MONO THEN
      EXISTS_TAC `n + (CARD(t:X->bool) - i) * n` THEN
      ASM_SIMP_TAC[LAURENT_POLEORDER_LE_MUL] THEN
      REWRITE_TAC[ARITH_RULE `n + a * n = (a + 1) * n`; LE_MULT_RCANCEL] THEN
      ASM_ARITH_TAC];
    DISCH_TAC THEN
    SUBGOAL_THEN `~(i = 0) /\ CARD(t:X->bool) < i - 1 /\ CARD t < i`
    STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MUL_RZERO; RING_SUB_REFL; RING_0]]);;

(* ------------------------------------------------------------------------- *)
(* General lemma: the coset conjugates of a Laurent series of pole order at  *)
(* most 1 have pole order at most N * N.                                     *)
(* ------------------------------------------------------------------------- *)

let LAURENT_COSETCONJ_POLEORDER_LE = prove
 (`!(k:A ring) c f (N:num) t.
        field k /\ c IN ring_carrier k /\ ~(c = ring_0 k) /\
        f IN ring_carrier(laurent_field k) /\ laurent_poleorder_le k f 1 /\
        t IN modular_primcosetreps N
        ==> laurent_poleorder_le k (laurent_cosetconj k c f t) (N * N)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[MODULAR_PRIMCOSETREPS; IN_ELIM_THM] THEN
  REWRITE_TAC[LAURENT_POLEORDER_LE] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REPEAT(DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(X_CHOOSE_THEN `a:num` (X_CHOOSE_THEN `b:num`
    (X_CHOOSE_THEN `d:num` STRIP_ASSUME_TAC))) THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  SUBGOAL_THEN `~(a = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[MULT_CLAUSES]) THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[LAURENT_COSETCONJ_TRIPLE] THEN
  X_GEN_TAC `m:int` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `c:A`; `f:((1->num)->A)#((1->num)->A)->bool`;
                 `a:num`; `b:num`] LAURENT_COSETSUBST_COEFF_LOW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN
  MATCH_MP_TAC(INT_ARITH `!x y:int. m < --y /\ x <= y ==> m < --x`) THEN
  EXISTS_TAC `&(N * N):int` THEN ASM_REWRITE_TAC[INT_OF_NUM_LE] THEN
  ASM_SIMP_TAC[LE_MULT2]);;

(* ------------------------------------------------------------------------- *)
(* General lemma: if x has pole order at most n > 0 with leading coefficient *)
(* 1 at -n, then the -(d * n) coefficient of the sum of const(e b) * x^b     *)
(* over b = 0..m is e d when e vanishes above d <= m.                        *)
(* ------------------------------------------------------------------------- *)

let LAURENT_COEFF_SUM_CONST_MUL_POW_LEAD = prove
 (`!(k:A ring) x n (e:num->A) m d.
        field k /\ x IN ring_carrier(laurent_field k) /\
        laurent_poleorder_le k x n /\ ~(n = 0) /\
        laurent_coeff k (--(&n:int)) x = ring_1 k /\ d <= m /\
        (!b. e b IN ring_carrier k) /\ (!b. d < b ==> e b = ring_0 k)
        ==> laurent_coeff k (--(&(d * n):int))
             (ring_sum (laurent_field k) (0..m)
               (\b. ring_mul (laurent_field k) (laurent_const k (e b))
                      (ring_pow (laurent_field k) x b))) = e d`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!b. laurent_poleorder_le k (ring_pow (laurent_field k) x b) (b * n) /\
        laurent_coeff k (--(&(b * n):int)) (ring_pow (laurent_field k) x b) =
        ring_1 (k:A ring)`
  ASSUME_TAC THENL
   [INDUCT_TAC THENL
     [REWRITE_TAC[ring_pow; MULT_CLAUSES; INT_NEG_0] THEN
      ASM_SIMP_TAC[GSYM LAURENT_CONST_1; LAURENT_POLEORDER_LE;
                   LAURENT_CONST; RING_1] THEN
      INT_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[ring_pow] THEN
    SUBGOAL_THEN `SUC b * n = n + b * n` SUBST1_TAC THENL
     [ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[LAURENT_POLEORDER_LE_MUL; RING_POW] THEN
    ASM_SIMP_TAC[LAURENT_COEFF_MUL_POLEORDER_LEAD; RING_POW] THEN
    ASM_SIMP_TAC[RING_MUL_LID; RING_1];
    ALL_TAC] THEN
  ASM_SIMP_TAC[LAURENT_COEFF_SUM; RING_MUL; RING_POW; LAURENT_CONST] THEN
  ASM_SIMP_TAC[LAURENT_COEFF_CONST_MUL_FIELD; RING_POW] THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC
   `ring_sum (k:A ring) (0..m) (\j. if j = d then e d else ring_0 k)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `b:num` THEN
    REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN
    ASM_CASES_TAC `b:num = d` THEN ASM_SIMP_TAC[RING_MUL_RID] THEN
    ASM_CASES_TAC `(d:num) < b` THEN ASM_SIMP_TAC[RING_MUL_LZERO; RING_POW;
      LAURENT_CONST; LAURENT_COEFF_IN_CARRIER] THEN
    SUBGOAL_THEN
     `laurent_coeff k (--(&(d * n):int)) (ring_pow (laurent_field k) x b) =
      ring_0 (k:A ring)`
     (fun th -> ASM_SIMP_TAC[th; RING_MUL_RZERO]) THEN
    FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o SPEC `b:num`) THEN
    REWRITE_TAC[LAURENT_POLEORDER_LE] THEN DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[INT_LT_NEG2; INT_OF_NUM_LT] THEN
    REWRITE_TAC[LT_MULT_RCANCEL] THEN ASM_ARITH_TAC;
    ASM_SIMP_TAC[RING_SUM_DELTA; IN_NUMSEG; LE_0]]);;

(* ------------------------------------------------------------------------- *)
(* General lemma: the integer coefficients c i j of the modular polynomial   *)
(* data of level N vanish when N * (psi N - i) < j.                          *)
(* ------------------------------------------------------------------------- *)

let MODULAR_POLYNOMIAL_DATA_COEFF_ZERO_ABOVE_MUL_PSI_SUB = prove
 (`!N (c:num->num->int) m.
        ~(N = 0) /\
        (!a b. m < a \/ m < b ==> c a b = &0) /\
        (!b. c (dedekind_psi N) b = if b = 0 then &1 else &0) /\
        (!a b. dedekind_psi N < a ==> c a b = &0) /\
        laurent_zpoly2 rational_field c m (modular_jq rational_field)
         (laurent_qexpand rational_field N (modular_jq rational_field)) =
        ring_0 (laurent_field rational_field)
        ==> !i j. N * (dedekind_psi N - i) < j ==> c i j = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`N:num`; `c:num->num->int`; `m:num`]
    MODULAR_POLYNOMIAL_DATA_EXISTS_PRIM_ROOT_ISROOT_COSETCONJ_COMPLEX) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `zc:complex` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `~(zc = ring_0 complex_ring)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `ring_order complex_ring (ring_0 complex_ring) = N` THEN
    SIMP_TAC[RING_ORDER_0; FIELD_IMP_NONTRIVIAL_RING; FIELD_COMPLEX_RING] THEN
    ASM_MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`complex_ring`; `N:num`; `c:num->num->int`; `m:num`;
                 `zc:complex`]
    MODULAR_POLYNOMIAL_DATA_MAP_ADJOIN_JQNMODC_EQ_COSETPOLY) THEN
  ASM_REWRITE_TAC[FIELD_COMPLEX_RING] THEN
  DISCH_THEN(LABEL_TAC "cp" o CONJUNCT1) THEN
  MP_TAC(ISPECL [`complex_ring`;
    `\t. laurent_cosetconj complex_ring zc (modular_jq complex_ring) t`;
    `(N:num) * N`; `modular_primcosetreps N`]
    LAURENT_POLY_PRODUCT_LINEAR_COEFF_POLEORDER_LE) THEN
  REWRITE_TAC[FIELD_COMPLEX_RING; FINITE_MODULAR_PRIMCOSETREPS] THEN
  ANTS_TAC THENL
   [X_GEN_TAC `t:num#num#num` THEN DISCH_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC LAURENT_COSETCONJ_IN_CARRIER THEN
      ASM_SIMP_TAC[FIELD_COMPLEX_RING; MODULAR_JQ];
      MATCH_MP_TAC LAURENT_COSETCONJ_POLEORDER_LE THEN
      ASM_SIMP_TAC[FIELD_COMPLEX_RING; MODULAR_JQ; LAURENT_POLEORDER_LE] THEN
      X_GEN_TAC `q:int` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`complex_ring`; `1`; `q:int`] MODULAR_JQ_POW_COEFF_LT) THEN
      ASM_SIMP_TAC[FIELD_COMPLEX_RING; RING_POW_1; MODULAR_JQ]];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM LAURENT_COSETPOLY] THEN
  REMOVE_THEN "cp" (fun th -> REWRITE_TAC[GSYM th]) THEN
  ASM_SIMP_TAC[CARD_MODULAR_PRIMCOSETREPS] THEN
  DISCH_TAC THEN X_GEN_TAC `i:num` THEN
  FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o SPEC `i:num`) THEN
  REWRITE_TAC[coeff] THEN BETA_TAC THEN DISCH_THEN(LABEL_TAC "po") THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  MP_TAC(fst(EQ_IMP_RULE(BETA_RULE
    (ISPEC `\b. ~((c:num->num->int) i b = &0)` num_MAX)))) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [EXISTS_TAC `j:num` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    EXISTS_TAC `m:num` THEN X_GEN_TAC `b:num` THEN
    ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN
    REWRITE_TAC[NOT_LE] THEN ASM_MESON_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `d:num` STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN `(j:num) <= d /\ d <= m` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[GSYM NOT_LT] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `X0 = laurent_qexpand complex_ring N (modular_jq complex_ring)` THEN
  SUBGOAL_THEN
   `X0 IN ring_carrier(laurent_field complex_ring) /\
    laurent_poleorder_le complex_ring X0 N /\
    laurent_coeff complex_ring (--(&N:int)) X0 = ring_1 complex_ring`
  STRIP_ASSUME_TAC THENL
   [ASSUME_TAC(CONJUNCT1(MATCH_MP MODULAR_JQ FIELD_COMPLEX_RING)) THEN
    EXPAND_TAC "X0" THEN REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[LAURENT_QEXPAND; FIELD_COMPLEX_RING];
      MP_TAC(ISPECL [`complex_ring`; `N:num`; `modular_jq complex_ring`; `1`]
        LAURENT_POLEORDER_LE_QEXPAND) THEN
      ASM_SIMP_TAC[MULT_CLAUSES; FIELD_COMPLEX_RING] THEN
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[LAURENT_POLEORDER_LE] THEN
      REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`complex_ring`; `1`; `m':int`]
        MODULAR_JQ_POW_COEFF_LT) THEN
      ASM_SIMP_TAC[FIELD_COMPLEX_RING; RING_POW_1];
      MP_TAC(ISPECL [`complex_ring`; `N:num`; `modular_jq complex_ring`;
                     `--(&1):int`] LAURENT_COEFF_QEXPAND_MUL) THEN
      ASM_SIMP_TAC[FIELD_COMPLEX_RING; MODULAR_JQ_COEFF_NEG1] THEN
      REWRITE_TAC[INT_ARITH `&N * --(&1):int = --(&N)`]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`complex_ring`; `X0:((1->num)->complex)#((1->num)->complex)
      ->bool`; `N:num`; `\b. ring_of_int complex_ring ((c:num->num->int) i b)`;
    `m:num`; `d:num`] LAURENT_COEFF_SUM_CONST_MUL_POW_LEAD) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FIELD_COMPLEX_RING; RING_OF_INT] THEN
    X_GEN_TAC `b:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(c:num->num->int) i b = &0` SUBST1_TAC THENL
     [ASM_MESON_TAC[NOT_LE]; REWRITE_TAC[RING_OF_INT_0]];
    ALL_TAC] THEN
  REMOVE_THEN "po" MP_TAC THEN
  REWRITE_TAC[LAURENT_POLEORDER_LE] THEN
  DISCH_THEN(MP_TAC o SPEC `--(&(d * N)):int`) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[INT_LT_NEG2; INT_OF_NUM_LT] THEN
    SUBGOAL_THEN `(dedekind_psi N - i) * N * N = (N * (dedekind_psi N - i)) * N`
    SUBST1_TAC THENL [ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[LT_MULT_RCANCEL] THEN ASM_ARITH_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  ONCE_REWRITE_TAC[EQ_SYM_EQ] THEN
  REWRITE_TAC[RING_OF_INT_EQ_0; RING_CHAR_COMPLEX_RING; INT_DIVIDES_ZERO] THEN
  ASM_REWRITE_TAC[]);;

prioritize_real();;

the_interface := modcurve_valltoneinf_saved_interface;;
