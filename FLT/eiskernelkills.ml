(* ========================================================================== *)
(* The Eisenstein kernel kills the cuspidal class: for the Hecke module      *)
(* structure hecke_module_bar k h p on jzero k h p, an element c with the    *)
(* Eisenstein eigenvalues 1 + l (l prime, l other than p) and 1 (at p) is    *)
(* killed by every t in the eisenstein kernel of eisenstein_ideal p. General *)
(* lemma: hecke_alg acts on a common eigenvector of its generators through   *)
(* the evaluation at the eigenvalues.                                        *)
(* ========================================================================== *)
(* Pruned for this repository: 1 of the 3 theorems of this file is kept.     *)

needs "Library/binomial.ml";;
needs "Library/iter.ml";;
needs "Library/frag.ml";;
needs "Library/wo.ml";;
needs "Library/card.ml";;
needs "Library/prime.ml";;
needs "Library/grouptheory.ml";;
needs "Library/products.ml";;
needs "Library/floor.ml";;
needs "Multivariate/misc.ml";;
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
needs "Multivariate/complex_algebra.ml";;
needs "Multivariate/complexes.ml";;
needs "Multivariate/canal.ml";;
needs "Multivariate/transcendentals.ml";;
needs "Multivariate/realanalysis.ml";;
needs "Multivariate/moretop.ml";;
needs "Multivariate/cauchy.ml";;
needs "Multivariate/gamma.ml";;
needs "Library/agm.ml";;
needs "Library/pocklington.ml";;
needs "Library/multiplicative.ml";;
needs "Examples/mangoldt.ml";;
needs "100/dirichlet.ml";;
needs "Library/ringtheory.ml";;
needs "Library/ring_groups.ml";;
needs "Library/integer.ml";;
needs "Library/ring_det.ml";;
needs "Library/fieldtheory.ml";;
needs "Library/isum.ml";;
needs "Library/primitive.ml";;
needs "EC/misc.ml";;
needs "EC/weierstrass.ml";;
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
needs "100/sqrt.ml";;
needs "Multivariate/lpspaces.ml";;
needs "100/fourier.ml";;
needs "Algebra/integral.ml";;
needs "Algebra/nullstellensatz.ml";;
needs "Algebra/dimension.ml";;
needs "Permutation/morelist.ml";;
needs "Permutation/permuted.ml";;
needs "Algebra/regular.ml";;
needs "Algebra/completelocal.ml";;
needs "Algebra/dvr.ml";;
needs "Algebra/flatness.ml";;
needs "FLT/jzerocuspdiv.ml";;

let eiskernelkills_saved_interface = !the_interface;;
prioritize_num();;

(* -------------------------------------------------------------------------- *)
(* HECKE_MODULE_BAR_HECKE_GEN: if the Hecke operators commute, the generator  *)
(* hecke_gen q of hecke_alg acts on jzero k h n as the Hecke operator along q *)
(* (top-level copy of the local let hmb_gen of                                *)
(* SMUL_COMM_CLASS_JZERO_OF_HECKE_OPERATORS_COMMUTE_BAR, FLT/jzerohecke.ml).  *)
(* -------------------------------------------------------------------------- *)

let HECKE_MODULE_BAR_HECKE_GEN = prove
 (`!(k:B ring) (h:real->B) n q x.
      field k /\ hecke_operators_commute_bar k h n /\ prime q /\
      x IN group_carrier(jzero k h n)
      ==> hecke_module_bar k h n (hecke_gen q) x =
          hecke_operator_along k h n q x`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `field(modular_function_field_bar (k:B ring) (h:real->B) n)`
  ASSUME_TAC THENL
   [REWRITE_TAC[modular_function_field_bar; laurent_base_change] THEN
    MATCH_MP_TAC FIELD_SUBFIELD_GENERATED THEN ASM_SIMP_TAC[LAURENT_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module integer_ring
     (jzero (k:B ring) (h:real->B) n,
      \a c. group_zpow (jzero k h n) c a)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_INTEGER_RING_ZPOW THEN
    ASM_SIMP_TAC[jzero; ABELIAN_CURVE_PIC0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!l. module_homomorphism integer_ring
         ((jzero (k:B ring) (h:real->B) n,
           \a c. group_zpow (jzero k h n) c a),
          (jzero k h n,\a c. group_zpow (jzero k h n) c a))
         (hecke_operator_along k h n l)`
  ASSUME_TAC THENL
   [X_GEN_TAC `l:num` THEN MATCH_MP_TAC MODULE_HOMOMORPHISM_INTEGER_RING THEN
    ASM_REWRITE_TAC[hecke_operator_along] THEN
    COND_CASES_TAC THEN REWRITE_TAC[GROUP_HOMOMORPHISM_TRIVIAL] THEN
    FIRST_X_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[hecke_inputs_along]) THEN
    MP_TAC(ISPECL
     [`k:B ring`; `modular_function_field_bar (k:B ring) (h:real->B) n`;
      `modular_function_field_bar (k:B ring) (h:real->B) ((n:num) * (l:num))`;
      `laurent_const (k:B ring)`; `hecke_beta_bar (k:B ring) n l`;
      `hecke_alpha_bar (k:B ring) n l`] CURVE_PIC0_CORRESPONDENCE) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [REWRITE_TAC[hecke_alpha_bar; hecke_beta_bar] THEN
      ASM_SIMP_TAC[LAURENT_QEXPAND_CONST];
      DISCH_THEN(MP_TAC o CONJUNCT1)] THEN
    REWRITE_TAC[jzero] THEN MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM; hecke_pic0_bar; hecke_div_bar;
                modular_function_field_bar];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`integer_ring`; `jzero (k:B ring) (h:real->B) n`;
    `\a c. group_zpow (jzero (k:B ring) (h:real->B) n) c a`;
    `{l:num | prime l}`; `hecke_operator_along (k:B ring) (h:real->B) n`]
   COHCARRIER_HECKEDATA_OP_ALG_HOM) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[hecke_operators_commute_bar]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `q:num` o CONJUNCT1 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[hecke_module_bar; hecke_gen; RESTRICTION]);;

(* -------------------------------------------------------------------------- *)
(* If the Hecke operators commute and c is an eigenvector with T_l c = (1 +  *)
(* l) c for primes l other than p and U_p c = c, then the eisenstein kernel  *)
(* kills c for hecke_module_bar k h p. Any such c, not only the cuspidal     *)
(* class.                                                                    *)
(* -------------------------------------------------------------------------- *)

the_interface := eiskernelkills_saved_interface;;
