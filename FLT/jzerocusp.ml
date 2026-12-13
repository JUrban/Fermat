(* ========================================================================= *)
(* Cusps, q-integers, the Hecke eigen class and Galois invariants of J0      *)
(*                                                                           *)
(* Four theorems, with no new definitions. F n = modular_function_field_bar  *)
(* k h n (FLT/jzerohecke.ml) is the base change to the field k of the full   *)
(* modular function field of level n; it is a field extension of k by        *)
(* laurent_const k (MODULAR_FUNCTION_FIELD_BAR_FIELD_EXTENSION, a promoted   *)
(* copy of the local let mfb_field of FLT/jzerohecke.ml).                    *)
(*                                                                           *)
(* CUSP_ZERO_BAR_DEGREE: the image of the cusp at infinity (the q-adic place *)
(* of FLT/modcurve_cusps.ml) under ANY ring automorphism s of F n fixing     *)
(* the constants has degree 1; the cusp 0 is the image under the Fricke      *)
(* involution, so no Fricke constant is needed.                              *)
(* ARITHMETIC_GALOIS_QINTEGERS_BAR_IFF: the arithmetic Galois action         *)
(* laurent_coeffmap (k,k) sg of a ring automorphism sg of k keeps and        *)
(* reflects the q-integers {y | y = 0 or laurent_ord k y >= 0} of F n, by    *)
(* the general LAURENT_COEFFMAP_ORD_NONNEG_IFF. HECKE_PIC0_BAR_EIGEN_CLASS:  *)
(* for EVERY degree-zero divisor d with hecke_div_bar d = (1 + l) d, the     *)
(* Hecke correspondence on Pic0 maps the class of d to (1 + l) times it      *)
(* (CURVE_PIC0_CORRESPONDENCE and CURVE_PIC0_ZPOW); the cuspidal class is    *)
(* one such class. JZERO_INVARIANTS_MONO: for s SUBSET t, the elements of    *)
(* jzero k h n fixed by every Galois element fixing s pointwise are fixed by *)
(* every one fixing t pointwise (for any sets s, t, not only intermediate    *)
(* fields).                                                                  *)
(*                                                                           *)
(* No new constants. The file needs FLT/jzerohecke.ml,                       *)
(* FLT/modcurve_cusps.ml and FLT/curvepic0.ml.                               *)
(* ========================================================================= *)
(* Pruned for this repository: 2 of the 6 theorems of this file are kept.    *)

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
needs "Multivariate/gamma.ml";;
needs "Library/agm.ml";;
needs "Examples/mangoldt.ml";;
needs "100/dirichlet.ml";;
needs "100/sqrt.ml";;
needs "Multivariate/lpspaces.ml";;
needs "100/fourier.ml";;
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
needs "FLT/jzerohecke.ml";;
needs "FLT/modcurve_cusps.ml";;
needs "FLT/curvepic0.ml";;

let jzerocusp_saved_interface = !the_interface;;
prioritize_num();;

(* MODULAR_FUNCTION_FIELD_BAR_FIELD_EXTENSION (HOL helper): for a field k,   *)
(* modular_function_field_bar k h n is a field extension of k by             *)
(* laurent_const k (promoted copy of the local let mfb_field of              *)
(* SMUL_COMM_CLASS_JZERO_OF_HECKE_OPERATORS_COMMUTE_BAR,                     *)
(* FLT/jzerohecke.ml).                                                       *)
let MODULAR_FUNCTION_FIELD_BAR_FIELD_EXTENSION = prove
 (`!(k:B ring) (h:real->B) n.
        field k
        ==> field_extension (k,modular_function_field_bar k h n)
                            (laurent_const k)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LAURENT_CONST) THEN
  REWRITE_TAC[field_extension; modular_function_field_bar;
              laurent_base_change] THEN
  ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED; LAURENT_FIELD] THEN
  REWRITE_TAC[ring_monomorphism] THEN CONJ_TAC THENL
   [UNDISCH_TAC
     `ring_homomorphism (k,laurent_field k) (laurent_const (k:B ring))` THEN
    REWRITE_TAC[ring_homomorphism; CONJUNCT2 SUBFIELD_GENERATED] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
    ASM_SIMP_TAC[IN_UNION; FUN_IN_IMAGE];
    MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!c:B. c IN ring_carrier k
            ==> laurent_coeff k (&0:int) (laurent_const k c) = c`
     (fun th -> ASM_MESON_TAC[th]) THEN
    ASM_SIMP_TAC[]]);;

(* If the Hecke inputs hold along l (hecke_inputs_along k h n l) and d is a  *)
(* degree-zero divisor of F n with hecke_div_bar k h n l d = z d for an      *)
(* integer z, then hecke_pic0_bar k h n l maps the class of d to z times it  *)
(* in jzero k h n. Here d and z are arbitrary (the cuspidal divisor has z =  *)
(* 1 + l). Proof: CURVE_PIC0_CORRESPONDENCE (the class map of the            *)
(* correspondence) and CURVE_PIC0_ZPOW.                                      *)
let HECKE_PIC0_BAR_EIGEN_CLASS = prove
 (`!(k:B ring) (h:real->B) n l d (z:int).
        hecke_inputs_along k h n l /\
        d IN group_carrier
              (free_abelian_group
                {v | curve_place (k,modular_function_field_bar k h n)
                                 (laurent_const k) v}) /\
        curve_divisor_degree (k,modular_function_field_bar k h n)
                             (laurent_const k) d = &0 /\
        hecke_div_bar k h n l d = frag_cmul z d
        ==> hecke_pic0_bar k h n l
             (right_coset
               (free_abelian_group
                 {v | curve_place (k,modular_function_field_bar k h n)
                                  (laurent_const k) v})
               (curve_principal_divisors
                 (k,modular_function_field_bar k h n) (laurent_const k) INTER
                {e | curve_divisor_degree
                      (k,modular_function_field_bar k h n)
                      (laurent_const k) e = &0})
               d) =
            group_zpow (jzero k h n)
             (right_coset
               (free_abelian_group
                 {v | curve_place (k,modular_function_field_bar k h n)
                                  (laurent_const k) v})
               (curve_principal_divisors
                 (k,modular_function_field_bar k h n) (laurent_const k) INTER
                {e | curve_divisor_degree
                      (k,modular_function_field_bar k h n)
                      (laurent_const k) e = &0})
               d)
             z`,
  REPEAT GEN_TAC THEN REWRITE_TAC[hecke_inputs_along] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:B ring`; `modular_function_field_bar (k:B ring) (h:real->B) n`;
    `modular_function_field_bar (k:B ring) (h:real->B) (n * l)`;
    `laurent_const (k:B ring)`; `hecke_beta_bar (k:B ring) n l`;
    `hecke_alpha_bar (k:B ring) n l`] CURVE_PIC0_CORRESPONDENCE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REWRITE_TAC[hecke_alpha_bar; hecke_beta_bar] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[field_extension]) THEN
    ASM_SIMP_TAC[LAURENT_QEXPAND_CONST];
    DISCH_THEN(MP_TAC o SPEC `d:((((1->num)->B)#((1->num)->B)->bool)->bool)frag`
      o
      CONJUNCT2)] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[hecke_pic0_bar; GSYM modular_function_field_bar] THEN
  REWRITE_TAC[GSYM(REWRITE_RULE[GSYM modular_function_field_bar] hecke_div_bar)]
    THEN
  DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[jzero] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC CURVE_PIC0_ZPOW THEN
  RULE_ASSUM_TAC(REWRITE_RULE[field_extension]) THEN ASM_REWRITE_TAC[]);;

the_interface := jzerocusp_saved_interface;;
