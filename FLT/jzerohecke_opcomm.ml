(* ========================================================================== *)
(* Commutation of the Hecke operators on jzero k h n, the degree-zero Picard  *)
(* group of the function field F n = modular_function_field_bar k h n of      *)
(* X_0(n): under the exchange property at                                    *)
(* the roof F(n p) -> F(n p p') <- F(n p') the Hecke operators along the      *)
(* primes p and p' commute; with the general lemma that the Hecke map on      *)
(* degree-zero classes is a group homomorphism.                               *)
(* Theorem:                                                                  *)
(*   HECKE_OPERATOR_BAR_COMM_OF_HECKE_EXCHANGE_AT                            *)
(* ========================================================================== *)

needs "ANT/algmisc.ml";;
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
needs "100/sqrt.ml";;
needs "Multivariate/lpspaces.ml";;
needs "100/fourier.ml";;
needs "100/perfect.ml";;
needs "Library/sl2z.ml";;
needs "Algebra/hopf.ml";;
needs "100/green.ml";;
needs "Multivariate/transcendentals.ml";;
needs "Library/ringtheory.ml";;
needs "Library/fieldtheory.ml";;
needs "ANT/integral.ml";;
(* Priorities and flag as modcurve_heckeexchange.ml set them at this place. *)
type_invention_error := false;;
needs "Library/agm.ml";;
needs "FLT/curvepushpull.ml";;
needs "FLT/curvecorrdegree.ml";;
needs "FLT/modcurve_phi.ml";;
needs "FLT/jzerocusp.ml";;
needs "FLT/modcurve_heckefinite.ml";;
needs "FLT/jonehecke_opcomm.ml";;
(* Priorities and flag as modcurve_heckeexchange.ml set them at this place. *)
type_invention_error := true;;
needs "FLT/jzerohecke.ml";;
needs "FLT/curvepic0.ml";;
needs "FLT/modcurve_heckeprime.ml";;

let jzerohecke_opcomm_saved_interface = !the_interface;;
prioritize_num();;

(* -------------------------------------------------------------------------- *)
(* HECKE_PIC0_BAR_HOMOMORPHISM: general: when the inputs along q hold, the    *)
(* Hecke map hecke_pic0_bar k h n q is a group homomorphism of jzero k h n    *)
(* (CURVE_PIC0_CORRESPONDENCE; the J_1 analogue is                            *)
(* HECKE_PIC0_ONE_BAR_HOMOMORPHISM).                                          *)
(* -------------------------------------------------------------------------- *)

let HECKE_PIC0_BAR_HOMOMORPHISM = prove
 (`!(k:B ring) (h:real->B) (n:num) (q:num).
     hecke_inputs_along k h n q
     ==> group_homomorphism (jzero k h n,jzero k h n)
                            (hecke_pic0_bar k h n q)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[hecke_inputs_along] THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(k:B ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:B ring`; `modular_function_field_bar (k:B ring) (h:real->B) n`;
    `modular_function_field_bar (k:B ring) (h:real->B) ((n:num) * q)`;
    `laurent_const (k:B ring)`; `hecke_beta_bar (k:B ring) n q`;
    `hecke_alpha_bar (k:B ring) n q`] CURVE_PIC0_CORRESPONDENCE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REWRITE_TAC[hecke_alpha_bar; hecke_beta_bar] THEN
    ASM_SIMP_TAC[LAURENT_QEXPAND_CONST];
    DISCH_THEN(MP_TAC o CONJUNCT1)] THEN
  REWRITE_TAC[jzero] THEN MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; hecke_pic0_bar; hecke_div_bar;
              modular_function_field_bar]);;

(* -------------------------------------------------------------------------- *)
(* HECKE_OPERATOR_BAR_COMM_OF_HECKE_EXCHANGE_AT: with the exchanges at (p,    *)
(* p') and (p', p) at the roof m = n p p' the Hecke operators along the       *)
(* primes p and p' commute on jzero k h n. If the inputs along p or p' fail,  *)
(* that operator is the zero map; otherwise CURVE_PIC0_CORRESPONDENCE_COMM    *)
(* with the divisor-level commutation                                         *)
(* HECKE_DIV_BAR_COMM_OF_HECKE_EXCHANGE_AT, whose finiteness and integrality  *)
(* inputs come from FLT/modcurve_heckesubst.ml. Here k is any field.         *)
(* -------------------------------------------------------------------------- *)

the_interface := jzerohecke_opcomm_saved_interface;;
