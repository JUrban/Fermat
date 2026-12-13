(* ========================================================================== *)
(* j(q^p) for a prime p not dividing M is not in the full modular function    *)
(* field of level M over the rationals: by the base change along Cx it would  *)
(* lie in the full field of level M over the complex numbers, against         *)
(* JQNMODC_PRIME_NOT_MEM_FULLC with a primitive (M p)-th root of unity. One  *)
(* theorem; no general lemmas; no new definitions; no copies.                *)
(* ========================================================================== *)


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
needs "Multivariate/lpspaces.ml";;
needs "100/fourier.ml";;
needs "100/sqrt.ml";;
needs "100/perfect.ml";;
needs "Algebra/hopf.ml";;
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
needs "FLT/modcurve_x0.ml";;
needs "FLT/modcurve_jq.ml";;
needs "FLT/modcurve_unitseries.ml";;
needs "FLT/mf_cyclorational.ml";;
needs "FLT/modcurve_eqfull.ml";;
needs "FLT/modcurve_jqncharzero.ml";;
needs "FLT/modcurve_package.ml";;
type_invention_error := false;;
needs "FLT/modcurve_adjoindescent.ml";;
needs "FLT/modcurve_fullcpsi.ml";;
needs "FLT/modcurve_fullcnotmem.ml";;
let jqnprimenotmemfull_saved_interface = !the_interface;;
prioritize_complex();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* j(q^d) is laurent_qexpand rational_field d (modular_jq rational_field),   *)
(* the degree over Q(jq) is extension_degree (Q(jq), L) I, and the modular   *)
(* function fields are x0_function_field(_full) rational_field. The          *)
(* hypothesis on all d dividing M is kept as stated; the proof uses its      *)
(* complex form, which holds outright.                                       *)
(* ------------------------------------------------------------------------- *)

let JQN_PRIME_NOT_MEM_X0_FUNCTION_FIELD_FULL = prove
 (`!M p.
     ~(M = 0) /\ prime p /\ ~(p divides M) /\
     (!d. d divides M /\ ~(d = 0)
          ==> extension_degree
               (subfield_generated (laurent_field rational_field)
                 {modular_jq rational_field},
                subfield_generated (laurent_field rational_field)
                 (laurent_qexpand rational_field d (modular_jq rational_field)
                  INSERT
                  ring_carrier
                   (subfield_generated (laurent_field rational_field)
                     {modular_jq rational_field}))) I =
              dedekind_psi d /\
              x0_function_field rational_field d =
              x0_function_field_full rational_field d)
     ==> ~(laurent_qexpand rational_field p (modular_jq rational_field) IN
           ring_carrier(x0_function_field_full rational_field M))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  SUBGOAL_THEN
   `laurent_qexpand complex_ring p (modular_jq complex_ring) IN
    ring_carrier(x0_function_field_full complex_ring M)`
  MP_TAC THENL
   [MP_TAC(ISPECL [`rational_field`; `complex_ring`; `Cx`; `M:num`]
      X0_FUNCTION_FIELD_FULL_BASE_CHANGE) THEN
    REWRITE_TAC[FIELD_RATIONAL_FIELD; FIELD_COMPLEX_RING;
                RING_HOMOMORPHISM_RATIONAL_COMPLEX_CX] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[laurent_base_change] THEN
    MATCH_MP_TAC(REWRITE_RULE[SUBSET; IN_INTER]
      SUBFIELD_GENERATED_SUBSET_CARRIER) THEN
    ASM_SIMP_TAC[LAURENT_QEXPAND; MODULAR_JQ; FIELD_COMPLEX_RING] THEN
    REWRITE_TAC[IN_UNION] THEN DISJ2_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC
     `laurent_qexpand rational_field p (modular_jq rational_field)` THEN
    ASM_SIMP_TAC[MODULAR_JQ_COEFFMAP_QEXPAND; FIELD_RATIONAL_FIELD;
                 FIELD_COMPLEX_RING; RING_HOMOMORPHISM_RATIONAL_COMPLEX_CX];
    ALL_TAC] THEN
  REWRITE_TAC[IMP_CLAUSES] THEN
  SUBGOAL_THEN
   `!d. d divides M /\ ~(d = 0)
        ==> extension_degree
             (subfield_generated (laurent_field complex_ring)
               (modular_jq complex_ring INSERT
                IMAGE (laurent_const complex_ring) (ring_carrier complex_ring)),
              subfield_generated (laurent_field complex_ring)
               (laurent_qexpand complex_ring d (modular_jq complex_ring) INSERT
                ring_carrier
                 (subfield_generated (laurent_field complex_ring)
                   (modular_jq complex_ring INSERT
                    IMAGE (laurent_const complex_ring)
                     (ring_carrier complex_ring))))) I =
            dedekind_psi d /\
            x0_function_field complex_ring d =
            x0_function_field_full complex_ring d`
  ASSUME_TAC THENL
   [X_GEN_TAC `d:num` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[X0_FUNCTION_FIELD_EQ_FULL_COMPLEX] THEN
    MATCH_MP_TAC FINRANK_ADJOIN_JQNMODC_EQ_DEDEKIND_PSI_OF_RING_OF_NUM THEN
    EXISTS_TAC `M:num` THEN
    ASM_SIMP_TAC[FIELD_COMPLEX_RING; COMPLEX_RING_OF_NUM;
                 COMPLEX_RING_CLAUSES; CX_INJ; REAL_OF_NUM_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(laurent_qexpand complex_ring p (modular_jq complex_ring) IN
      ring_carrier
       (subfield_generated (laurent_field complex_ring)
         (modular_jq complex_ring INSERT
          IMAGE (laurent_const complex_ring) (ring_carrier complex_ring))))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`complex_ring`; `p:num`]
      MODULAR_JQN_PRIME_NOT_IN_ADJOIN_CHAR_0) THEN
    ASM_REWRITE_TAC[FIELD_COMPLEX_RING; RING_CHAR_COMPLEX_RING] THEN
    MATCH_MP_TAC(TAUT `(a <=> b) ==> ~a ==> ~b`) THEN
    REPEAT AP_TERM_TAC THEN SET_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC JQNMODC_PRIME_NOT_MEM_FULLC THEN
  EXISTS_TAC `cexp(Cx(&2) * Cx pi * ii / Cx(&((M:num) * p)))` THEN
  ASM_REWRITE_TAC[FIELD_COMPLEX_RING] THEN
  REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV] THEN
  MATCH_MP_TAC G0R_ZETA_ORDER THEN ASM_REWRITE_TAC[MULT_EQ_0]);;

the_interface := jqnprimenotmemfull_saved_interface;;
