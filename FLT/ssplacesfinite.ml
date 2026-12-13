(* ========================================================================= *)
(* Supersingular places of X_0(n) in characteristic q: finitely many         *)
(* (SS_PLACES_FINITE).                                                       *)
(*                                                                           *)
(* Form: ss_places q n k (FLT/mf_fldefs.ml) over an algebraically closed     *)
(* field k of characteristic q, q prime, n nonzero; no hypothesis that q     *)
(* does not divide n (the route lemma needs none).                           *)
(*                                                                           *)
(* Proof: ss_places lies in the union over the finite set ec_ssjset q k      *)
(* (FINITE_EC_SSJSET) of the places where j - a has positive order           *)
(* (X0_FUNCTION_FIELD_JQ_SUB_ORD_POS_FINITE): at a rational affine place     *)
(* w with j(w) = a, j - a lies in w with value 0 (CURVE_EVAL_SUB_CONST_      *)
(* DEGREE_ONE), so its order is positive (CURVE_EVAL_EQ_0); j - a is         *)
(* nonzero since j is transcendental (MODULAR_JQ_TRANSCENDENTAL).            *)
(*                                                                           *)
(* No new definitions, overloads or infix. Numeral priority: num,            *)
(* pinned after the needs; prioritize_real at the end and the                *)
(* interface is restored as the last line.                                   *)
(* ========================================================================= *)

let ssplacesfinite_saved_interface = !the_interface;;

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
needs "Elliptic/posdef.ml";;
needs "Elliptic/descent3.ml";;
needs "Elliptic/ecrank.ml";;
needs "Elliptic/ectorsion.ml";;
needs "Elliptic/edsval.ml";;
needs "Elliptic/frey.ml";;
needs "Elliptic/minimal.ml";;
needs "Elliptic/ecjinv.ml";;
needs "Library/sl2z.ml";;
needs "Algebra/hopf.ml";;
needs "FLT/modcurve_jq.ml";;
needs "FLT/modcurve_x0.ml";;
needs "FLT/modcurve_jqcoeff.ml";;
needs "FLT/curveresidue.ml";;
needs "FLT/modcurve_mazurff.ml";;
needs "FLT/ecsupersingj.ml";;
needs "FLT/mf_fldefs.ml";;
needs "FLT/curveannulusabv.ml";;
needs "FLT/modcurve_jqzeros.ml";;
prioritize_num();;

let SS_PLACES_FINITE = prove
 (`!q n (k:A ring).
        ~(n = 0) /\ prime q /\ algebraically_closed_field k /\
        ring_char k = q
        ==> FINITE(ss_places q n k)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC
   `UNIONS (IMAGE (\a. {w | curve_place (k,x0_function_field k n)
                                 (laurent_const k) w /\
                            &0 < curve_ord (x0_function_field k n) w
                                  (ring_sub (x0_function_field k n)
                                    (modular_jq k) (laurent_const k a))})
                  (ec_ssjset q (k:A ring)))` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[FINITE_UNIONS; FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[FINITE_IMAGE; FINITE_EC_SSJSET] THEN
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC X0_FUNCTION_FIELD_JQ_SUB_ORD_POS_FINITE THEN
    ASM_SMT_TAC[IN_EC_SSJSET];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; SS_PLACES; IS_SUPERSINGULAR_PLACE; IS_AFFINE_GEOM_PLACE;
              IN_ELIM_THM; UNIONS_IMAGE] THEN
  X_GEN_TAC `w:(((1->num)->A)#((1->num)->A)->bool)->bool` THEN STRIP_TAC THEN
  EXISTS_TAC `curve_eval (k,x0_function_field k n) (laurent_const k) w
                (modular_jq (k:A ring))` THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `a = curve_eval (k,x0_function_field k n) (laurent_const k) w
                    (modular_jq (k:A ring))` THEN
  SUBGOAL_THEN `(a:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_EC_SSJSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `field_extension (k,x0_function_field k n) (laurent_const (k:A ring))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[X0_FUNCTION_FIELD_EXTENSION]; ALL_TAC] THEN
  SUBGOAL_THEN
   `laurent_const k (a:A) IN ring_carrier(x0_function_field k n)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM;
                  RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `x0_function_field (k:A ring) n`;
                 `laurent_const (k:A ring)`;
                 `w:(((1->num)->A)#((1->num)->A)->bool)->bool`;
                 `modular_jq (k:A ring)`; `a:A`]
         CURVE_EVAL_SUB_CONST_DEGREE_ONE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `x0_function_field (k:A ring) n`;
                 `laurent_const (k:A ring)`;
                 `w:(((1->num)->A)#((1->num)->A)->bool)->bool`;
                 `ring_sub (x0_function_field k n) (modular_jq k)
                    (laurent_const k (a:A))`]
         CURVE_EVAL_EQ_0) THEN
  ASM_SIMP_TAC[RING_SUB_REFL] THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_SUB_EQ_0; MODULAR_JQ_IN_X0_FUNCTION_FIELD] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN
     `algebraic_over (k,laurent_field k) (laurent_const k)
                     (modular_jq (k:A ring))`
    MP_TAC THENL
     [MATCH_MP_TAC ALGEBRAIC_FROM_SUBRING_GENERATED THEN
      EXISTS_TAC `ring_carrier(x0_function_field (k:A ring) n)` THEN
      REWRITE_TAC[x0_function_field;
                  SUBRING_GENERATED_BY_SUBFIELD_GENERATED] THEN
      REWRITE_TAC[GSYM x0_function_field] THEN
      ASM_SIMP_TAC[X0_FUNCTION_FIELD_EXTENSION; ALGEBRAIC_OVER_IMAGE];
      ASM_MESON_TAC[MODULAR_JQ_TRANSCENDENTAL; transcendental_over]];
    INT_ARITH_TAC]);;

prioritize_real();;

the_interface := ssplacesfinite_saved_interface;;
