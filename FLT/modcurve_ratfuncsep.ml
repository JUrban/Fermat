(* ========================================================================= *)
(* A lemma for separability of the modular polynomial over the rational      *)
(* function field.                                                           *)
(* RATFUNC_SEPARABLE_OF_SLICE_SEPARABLE: for a field extension h: k -> l and *)
(* x in l transcendental over k, if the polynomial with coefficients         *)
(* sum_b h(c a b) x^b (c a b in k, zero outside a, b <= m) is separable over *)
(* l, then the polynomial whose coefficients are the polynomials c a b in X  *)
(* is separable over k(X) = fraction_ring(poly_ring k (:1)): k(X) embeds     *)
(* into l by X |-> x (RATFUNC_SUBFIELD_ISOMORPHISM) and separability         *)
(* descends along monomorphisms (POLY_SEPARABLE_FROM_MONOMORPHIC_IMAGE).     *)
(* The file needs FLT/modcurve_jqnsep.ml.                                    *)
(* No new constants.                                                         *)
(* ========================================================================= *)

type_invention_error := false;;

needs "Library/binomial.ml";;
needs "Library/iter.ml";;
needs "Library/prime.ml";;
needs "Library/pocklington.ml";;
needs "Library/wo.ml";;
needs "Library/card.ml";;
needs "Library/ringtheory.ml";;
needs "Library/permutations.ml";;
needs "Library/ring_det.ml";;
needs "Library/matroids.ml";;
needs "Library/fieldtheory.ml";;
needs "Library/products.ml";;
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
needs "Library/frag.ml";;
needs "Library/grouptheory.ml";;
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
needs "Library/floor.ml";;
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
needs "100/perfect.ml";;
needs "100/sqrt.ml";;
needs "Multivariate/lpspaces.ml";;
needs "100/fourier.ml";;
needs "FLT/modcurve_jqnsep.ml";;

type_invention_error := true;;

let modcurve_ratfuncsep_saved_interface = !the_interface;;

prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* Separability over k(X) from separability of a transcendental slice.       *)
(* ------------------------------------------------------------------------- *)

let RATFUNC_SEPARABLE_OF_SLICE_SEPARABLE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) x (c:num->num->A) m.
        field_extension (k,l) h /\ transcendental_over (k,l) h x /\
        (!a b. c a b IN ring_carrier k) /\
        (!a b. m < a \/ m < b ==> c a b = ring_0 k) /\
        poly_separable l
         (\v:1->num. ring_sum l (0..m)
             (\b. ring_mul l (h (c (v one) b)) (ring_pow l x b)))
        ==> poly_separable (fraction_ring(poly_ring k (:1)))
             (\v:1->num. ring_fractionate (poly_ring k (:1))
                          {y | ring_regular (poly_ring k (:1)) y}
                          (\w:1->num. c (v one) (w one)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`]
    RATFUNC_SUBFIELD_ISOMORPHISM) THEN
  ASM_REWRITE_TAC[o_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:(((1->num)->A)#((1->num)->A)->bool)->B`
    STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `field(k:A ring) /\ field(l:B ring) /\
                ring_homomorphism(k,l) (h:A->B)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN `field(fraction_ring(poly_ring (k:A ring) (:1)))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[FRACTION_FIELD; INTEGRAL_DOMAIN_POLY_RING;
                 FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(poly_ring (k:A ring) (:1),
                      fraction_ring(poly_ring k (:1)))
     (ring_fractionate (poly_ring k (:1))
       {y | ring_regular (poly_ring k (:1)) y})`
  ASSUME_TAC THENL
   [REWRITE_TAC[fraction_ring] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_FRACTIONATE THEN
    REWRITE_TAC[RING_MULTSYS_REGULAR];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(fraction_ring(poly_ring (k:A ring) (:1)),
      subfield_generated (l:B ring) (x INSERT IMAGE h (ring_carrier k)))
     (g:(((1->num)->A)#((1->num)->A)->bool)->B)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_ISOMORPHISM_IMP_HOMOMORPHISM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(poly_ring (k:A ring) (:1),l:B ring)
     ((g:(((1->num)->A)#((1->num)->A)->bool)->B) o
      ring_fractionate (poly_ring k (:1))
       {y | ring_regular (poly_ring k (:1)) y})`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_homomorphism
       (subfield_generated (l:B ring) (x INSERT IMAGE (h:A->B)
          (ring_carrier k)),l) I`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED; field_extension;
                    RING_MONOMORPHISM_IMP_HOMOMORPHISM];
      ALL_TAC] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `fraction_ring(poly_ring (k:A ring) (:1))` THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(g:(((1->num)->A)#((1->num)->A)->bool)->B) = I o g`
    SUBST1_TAC THENL [REWRITE_TAC[I_O_ID]; ALL_TAC] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `subfield_generated (l:B ring)
                  (x INSERT IMAGE (h:A->B) (ring_carrier k))` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. (\w:1->num. (c:num->num->A) a (w one)) IN
        ring_carrier(poly_ring k (:1))`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `(c:num->num->A) a`; `m:num`]
      POLY_RING_OF_COEFFS) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. (g:(((1->num)->A)#((1->num)->A)->bool)->B)
         (ring_fractionate (poly_ring k (:1))
           {y | ring_regular (poly_ring k (:1)) y}
           (\w:1->num. (c:num->num->A) a (w one))) =
        ring_sum l (0..m) (\b. ring_mul l (h (c a b)) (ring_pow l x b))`
  ASSUME_TAC THENL
   [X_GEN_TAC `a:num` THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `(:1)`; `h:A->B`; `\z:1. (x:B)`;
      `(g:(((1->num)->A)#((1->num)->A)->bool)->B) o
       ring_fractionate (poly_ring k (:1))
        {y | ring_regular (poly_ring k (:1)) y}`;
      `\w:1->num. (c:num->num->A) a (w one)`] POLY_EXTEND_UNIQUE) THEN
    ASM_REWRITE_TAC[o_THM; IN_UNIV] THEN ANTS_TAC THENL
     [X_GEN_TAC `i:1` THEN SUBST1_TAC(ISPEC `i:1` one) THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`;
      `(c:num->num->A) a`; `m + 1`] POLY_EXTEND_FROM_COEFFS) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_SMT_TAC[transcendental_over; field_extension;
                     RING_HOMOMORPHISM_IN_CARRIER];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(\u:1->num. if u one < m + 1 then (c:num->num->A) a (u one)
                  else ring_0 k) = (\w:1->num. c a (w one))`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `u:1->num` THEN
      COND_CASES_TAC THEN REWRITE_TAC[] THEN
      CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_ARITH_TAC;
      ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[EXTENSION; IN_NUMSEG; IN_ELIM_THM] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `poly_separable l
     ((g:(((1->num)->A)#((1->num)->A)->bool)->B) o
      (\v:1->num. ring_fractionate (poly_ring k (:1))
                   {y | ring_regular (poly_ring k (:1)) y}
                   (\w:1->num. (c:num->num->A) (v one) (w one))))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `(g:(((1->num)->A)#((1->num)->A)->bool)->B) o
      (\v:1->num. ring_fractionate (poly_ring k (:1))
                   {y | ring_regular (poly_ring k (:1)) y}
                   (\w:1->num. (c:num->num->A) (v one) (w one))) =
      (\v:1->num. ring_sum l (0..m)
         (\b. ring_mul l ((h:A->B) (c (v one) b)) (ring_pow l x b)))`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM] THEN X_GEN_TAC `v:1->num` THEN
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. m < a
        ==> ring_fractionate (poly_ring k (:1))
              {y | ring_regular (poly_ring k (:1)) y}
              (\w:1->num. (c:num->num->A) a (w one)) =
            ring_0 (fraction_ring(poly_ring k (:1)))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(\w:1->num. (c:num->num->A) a (w one)) =
                  ring_0 (poly_ring k (:1))` SUBST1_TAC THENL
     [ASM_SIMP_TAC[POLY_RING_CLAUSES; poly_0; poly_const; COND_ID; FUN_EQ_THM];
      ASM_SMT_TAC[RING_HOMOMORPHISM_0]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`fraction_ring(poly_ring (k:A ring) (:1))`;
    `\j. ring_fractionate (poly_ring k (:1))
          {y | ring_regular (poly_ring k (:1)) y}
          (\w:1->num. (c:num->num->A) j (w one))`; `m:num`]
    POLY_RING_OF_COEFFS) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM ACCEPT_TAC] THEN GEN_TAC THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `poly_ring (k:A ring) (:1)` THEN ASM_REWRITE_TAC[];
    STRIP_TAC] THEN
  SUBGOAL_THEN
   `ring_monomorphism(fraction_ring(poly_ring (k:A ring) (:1)),l:B ring)
     (g:(((1->num)->A)#((1->num)->A)->bool)->B)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `(g:(((1->num)->A)#((1->num)->A)->bool)->B) = I o g`
    SUBST1_TAC THENL [REWRITE_TAC[I_O_ID]; ALL_TAC] THEN
    MATCH_MP_TAC RING_MONOMORPHISM_COMPOSE THEN
    EXISTS_TAC `subfield_generated (l:B ring)
                  (x INSERT IMAGE (h:A->B) (ring_carrier k))` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[RING_ISOMORPHISM_IMP_MONOMORPHISM];
      ASM_SMT_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED; field_extension]];
    ALL_TAC] THEN
  MATCH_MP_TAC POLY_SEPARABLE_FROM_MONOMORPHIC_IMAGE THEN
  MAP_EVERY EXISTS_TAC
   [`l:B ring`; `g:(((1->num)->A)#((1->num)->A)->bool)->B`] THEN
  ASM_REWRITE_TAC[]);;

the_interface := modcurve_ratfuncsep_saved_interface;;
