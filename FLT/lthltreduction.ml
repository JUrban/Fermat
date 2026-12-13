(* ========================================================================= *)
(* Langlands-Tunnell at 3: what the statement of Langlands-Tunnell at 3 is   *)
(* reduced to.                                                               *)
(*                                                                           *)
(* Three statements, each written as a predicate:                            *)
(*                                                                           *)
(* lt_e3_rep_hyp k w                                                         *)
(*     the mod 3 representation of the curve: onto GL2(F3), cyclotomic       *)
(*     determinant, traces of Frobenius = a_l (the first antecedent of the   *)
(*     wiring theorems of FLT/no2bridgewiring.ml and FLT/ltwiringfam.ml,     *)
(*     for one k and w); it holds for all k and w                            *)
(*     (LT_E3_REP, FLT/lte3rep.ml);                                          *)
(* lt_residual_ds_hyp qb kf                                                  *)
(*     residual representations of weight one eigenforms                     *)
(*     (FLT/ltresidual.ml);                                                  *)
(* lt_descent_pair L e                                                       *)
(*     the output of the two cyclic descents for a number field L with       *)
(*     Galois group GL2(F3) through e: a complex Hecke eigensystem over the  *)
(*     prime subfield of L whose base change to K6, the fixed field of       *)
(*     lt_quat_h L e, is the lifted seed, with central character chi_-3,     *)
(*     such that it and its twist by chi_-3 are realized over the rationals  *)
(*     by holomorphic cusp forms of weight one (the conclusion of the second *)
(*     antecedent of LT_WT1_OF_DESCENT_PAIR).                                *)
(*                                                                           *)
(* The body of the first predicate is the text of the wiring theorem, letter *)
(* for letter.                                                               *)
(*                                                                           *)
(* A fourth predicate is defined here and is no longer used:                 *)
(*                                                                           *)
(* lt_ds_tame_hyp k r N f                                                    *)
(*     the tame conductor of a weight one eigenform attached to an odd       *)
(*     irreducible r into GL2(C) (the fifth antecedent of the wiring theorem *)
(*     of FLT/no2bridgewiring.ml, for one k, r, N, f, in its text, letter    *)
(*     for letter).                                                          *)
(*                                                                           *)
(* DS_TAME_FAM of FLT/dstamefam.ml proves the implication of the predicate   *)
(* for the lifts r = iota o psi o rho of the residual representations rho    *)
(* onto GL2(F3) with cyclotomic determinant (the conditions on r replaced by *)
(* those on rho, psi and iota), and these are the only instances that the    *)
(* wiring uses (FLT/ltwiringfam.ml). No theorem of the tree concludes        *)
(* lt_ds_tame_hyp k r N f for all r.                                         *)
(*                                                                           *)
(* The file sets its own numeral priorities after the needs lines and        *)
(* restores the interface at the end.                                        *)
(* ========================================================================= *)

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
needs "Multivariate/gamma.ml";;
needs "Multivariate/lpspaces.ml";;
needs "100/fourier.ml";;
needs "Library/primitive.ml";;
needs "Library/ringtheory.ml";;
needs "100/dirichlet.ml";;
needs "Library/ring_det.ml";;
needs "Library/fieldtheory.ml";;
needs "Library/symmetric_group.ml";;
needs "Library/galois.ml";;
needs "ANT/integral.ml";;
needs "ANT/ideal_arith.ml";;
needs "ANT/algmisc.ml";;
needs "ANT/dedekind.ml";;
needs "ANT/dedekind_struct.ml";;
needs "ANT/dedekind_local.ml";;
needs "ANT/dedekind_valuation.ml";;
needs "ANT/valuation_ring.ml";;
needs "ANT/zlattice.ml";;
needs "ANT/numfield.ml";;
needs "ANT/ideal_norm.ml";;
needs "ANT/ring_of_integers.ml";;
needs "ANT/norm_index.ml";;
needs "ANT/classgroup.ml";;
needs "ANT/nf_valuation.ml";;
needs "ANT/prime_split.ml";;
needs "ANT/discriminant.ml";;
needs "ANT/trace_form.ml";;
needs "ANT/relative_split.ml";;
needs "Library/ring_groups.ml";;
needs "Library/finite_fields.ml";;
needs "ANT/decomposition.ml";;
needs "ANT/relative_degree.ml";;
needs "ANT/finite_field_trace.ml";;
needs "ANT/ramification.ml";;
needs "ANT/splitting_types.ml";;
needs "ANT/nf_decomposition.ml";;
needs "ANT/valuation_residue.ml";;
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
needs "Library/modmul_group.ml";;
needs "Library/cyclotomic.ml";;
needs "ANT/integrality.ml";;
needs "ANT/dedekind_kummer.ml";;
needs "ANT/cyclotomic_poly.ml";;
needs "ANT/power_basis.ml";;
needs "ANT/cyclotomic_field.ml";;
needs "ANT/cyclotomic_galois.ml";;
needs "ANT/cyclotomic_frobenius.ml";;
needs "ANT/cyclotomic_character.ml";;
needs "Library/pidmodules.ml";;
needs "Library/linear_algebra.ml";;
needs "Library/representations.ml";;
needs "ANT/unramified_outside.ml";;
needs "ANT/cyclotomic_integers.ml";;
needs "ANT/cyclotomic_split.ml";;
needs "ANT/linear_forms.ml";;
needs "ANT/classgroup_group.ml";;
needs "ANT/quadratic.ml";;
needs "ANT/fingen_group.ml";;
needs "Multivariate/complex_ring.ml";;
needs "Multivariate/complex_field.ml";;
needs "ANT/complex_embeddings.ml";;
needs "ANT/infinite_places.ml";;
needs "ANT/minkowski_theory.ml";;
needs "Library/dickson.ml";;
needs "100/sqrt.ml";;
needs "EC/misc.ml";;
needs "EC/weierstrass.ml";;
needs "ANT/ufd.ml";;
needs "ANT/integral_primes.ml";;
needs "ANT/hensel.ml";;
needs "ANT/ideal_euler.ml";;
needs "ANT/dedekind_absolute.ml";;
needs "ANT/hermite_inequality.ml";;
needs "ANT/dedekind_extension.ml";;
needs "ANT/fractional_ideals.ml";;
needs "ANT/dedekind_criteria.ml";;
needs "ANT/different.ml";;
needs "ANT/power_basis_index.ml";;
needs "ANT/different_extension.ml";;
needs "ANT/different_exponent.ml";;
needs "ANT/eisenstein.ml";;
needs "ANT/quadratic_split.ml";;
needs "ANT/decomposition_field.ml";;
needs "ANT/conjugate_ideals.ml";;
needs "ANT/quadratic_ideals.ml";;
needs "ANT/split_primes.ml";;
needs "ANT/ideal_norm_extension.ml";;
needs "ANT/discriminant_extension.ml";;
needs "ANT/class_group_maps.ml";;
needs "ANT/s_integers.ml";;
needs "ANT/cyclotomic_subfields.ml";;
needs "ANT/cyclotomic_subfield_split.ml";;
needs "Library/jacobi.ml";;
needs "ANT/gauss_sum.ml";;
needs "ANT/cyclotomic_quadratic_split.ml";;
needs "ANT/complex_conjugation.ml";;
needs "ANT/sunits.ml";;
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
needs "Elliptic/ecfrob.ml";;
needs "Elliptic/qheight.ml";;
needs "Elliptic/ecqheight.ml";;
needs "Elliptic/ecisog.ml";;
needs "Elliptic/mordell.ml";;
needs "Elliptic/nagell.ml";;
needs "Elliptic/flt4.ml";;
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
needs "Elliptic/ectors.ml";;
needs "Elliptic/ecweil.ml";;
needs "Elliptic/ecjinv.ml";;
needs "Elliptic/supersing.ml";;
needs "Elliptic/ecdivisor.ml";;
needs "Elliptic/velu.ml";;
needs "Elliptic/veluiso.ml";;
needs "Elliptic/kohel.ml";;
needs "Elliptic/ecdual.ml";;
needs "Elliptic/tatemod.ml";;
needs "Elliptic/frobtate.ml";;
needs "Elliptic/ecgalrep.ml";;
needs "Elliptic/diophantine.ml";;
needs "Elliptic/nfdioph.ml";;
needs "Elliptic/nfheight.ml";;
needs "Elliptic/descent2.ml";;
needs "Elliptic/mordellweil.ml";;
needs "Elliptic/nfmw.ml";;
needs "Elliptic/nfcanheight.ml";;
needs "Elliptic/mordell3.ml";;
needs "Elliptic/sylvester.ml";;
needs "Elliptic/kodaira.ml";;
needs "Elliptic/nfreduce.ml";;
needs "Elliptic/nfredgen.ml";;
needs "Elliptic/ecgalfrob.ml";;
needs "Elliptic/ectaterep.ml";;
needs "Elliptic/nftate.ml";;
needs "Elliptic/nftamagawa.ml";;
needs "Elliptic/nfminimal.ml";;
needs "Elliptic/tate.ml";;
needs "Elliptic/ecgalq.ml";;
needs "FLT/ltgalois.ml";;
needs "FLT/ltcond.ml";;
needs "FLT/mf_structure.ml";;
needs "FLT/mf_ramanujan.ml";;
needs "FLT/mf_gamma02.ml";;
needs "FLT/mf_nebentypus.ml";;
needs "FLT/mf_heckeintegral.ml";;
needs "FLT/mf_nebeneigen.ml";;
needs "FLT/mf_heckemaxthree.ml";;
needs "FLT/mf_e1chi3.ml";;
needs "FLT/dsgalimage.ml";;
needs "FLT/ecnotions.ml";;
needs "FLT/mf_parlattice.ml";;
needs "FLT/mf_intstructtwo.ml";;
needs "FLT/mf_e1lattice.ml";;
needs "FLT/mf_heckeeigenint.ml";;
needs "FLT/mfnotions.ml";;
needs "Elliptic/ecdensity.ml";;
needs "FLT/mf_genuslb.ml";;
(* Priorities and flag as the file ltwiringfam.ml set them at this place. *)
let lthltreduction_saved_tie_1 = !type_invention_error;;
type_invention_error := false;;
needs "FLT/dstamefam.ml";;
(* Priorities and flag as the file ltwiringfam.ml set them at this place. *)
type_invention_error := lthltreduction_saved_tie_1;;
needs "FLT/ltwt1assembly.ml";;

let lthltreduction_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* The statements: lt_e3_rep_hyp and lt_descent_pair (lt_residual_ds_hyp is  *)
(* defined in FLT/ltresidual.ml), and lt_ds_tame_hyp, which is no longer     *)
(* used.                                                                     *)
(* ------------------------------------------------------------------------- *)

let lt_e3_rep_hyp = new_definition
 `lt_e3_rep_hyp (k:A ring) w <=>
        qbar_setting k /\ ~(ec_disc(integer_ring,w) = &0) /\
        ec_semistable_model w /\ ec_mod_rep_irreducible k w 3
        ==> ?rho:(A->A)->int^2^2.
              residual_galois_rep (subfield_generated k {},k) I
                (integer_mod_ring 3) rho /\
              IMAGE rho (group_carrier
                          (galois_group(subfield_generated k {},k) I)) =
              group_carrier(general_linear_group(integer_mod_ring 3)) /\
              (!g. g IN group_carrier
                          (galois_group(subfield_generated k {},k) I)
                   ==> ring_matrix_det (integer_mod_ring 3) (rho g) =
                       cyclotomic_character k 3 g) /\
              !l v m g.
                prime l /\ ec_good_prime_for w l /\ ~(l = 3) /\
                valuation_lies_over k (v,m) l /\
                is_frobenius_at (subfield_generated k {},k) I
                  (v,m) l g
                ==> ring_matrix_trace (integer_mod_ring 3) (rho g) =
                    ring_of_int (integer_mod_ring 3) (ec_ap w l)`;;

the_interface := lthltreduction_saved_interface;;
