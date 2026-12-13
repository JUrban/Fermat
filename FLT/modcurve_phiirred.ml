(* ========================================================================= *)
(* FLT/modcurve_phiirred.ml: irreducibility of the modular polynomial over   *)
(* the rational function field k(X) = fraction_ring(poly_ring k (:1)).       *)
(* Route: the slice of Phi at a transcendental x is the minimal polynomial   *)
(* of x over k(j) (monic of degree equal to the simple extension degree,     *)
(* MONIC_IRREDUCIBLE_OF_DEG_EQ_SIMPLE_EXTENSION_DEGREE), and irreducibility  *)
(* descends from the slice to k(X) along the isomorphism X |-> x of          *)
(* RATFUNC_SUBFIELD_ISOMORPHISM (RATFUNC_IRREDUCIBLE_OF_SLICE_IRREDUCIBLE,   *)
(* as the separability descent in FLT/modcurve_ratfuncsep.ml).               *)
(* The hypotheses on c, m, N are those of the separability sibling           *)
(* MODULAR_POLYNOMIAL_DATA_RATFUNC_SEPARABLE_OF_NATCAST_NONZERO              *)
(* (FLT/modcurve_cosetslice.ml). No new definitions. Numeral priority: num,  *)
(* pinned after the needs; prioritize_real at the end.                       *)
(* ========================================================================= *)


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
needs "Multivariate/lpspaces.ml";;
needs "100/green.ml";;
needs "100/perfect.ml";;
needs "Algebra/integral.ml";;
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
needs "100/sqrt.ml";;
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
needs "Algebra/hopf.ml";;
needs "FLT/modcurve_fullcpsi.ml";;
needs "FLT/modcurve_phi.ml";;
needs "FLT/modcurve_jq.ml";;
needs "FLT/curveprincipal.ml";;
let modcurve_phiirred_saved_interface = !the_interface;;

prioritize_num();;

(* If x in l is a root of a monic p over k (along a field extension h) and   *)
(* deg p equals the degree of the extension of k generated by x, then p is   *)
(* irreducible over k.                                                       *)
let MONIC_IRREDUCIBLE_OF_DEG_EQ_SIMPLE_EXTENSION_DEGREE = prove
 (`!(h:A->B) k l x p.
        field_extension (k,l) h /\ x IN ring_carrier l /\
        p IN ring_carrier(poly_ring k (:1)) /\ monic k p /\
        poly_extend (k,l) h (\v. x) p = ring_0 l /\
        poly_deg k p =
        extension_degree
         (k,subfield_generated l (x INSERT IMAGE h (ring_carrier k))) h
        ==> ring_irreducible (poly_ring k (:1)) p`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `algebraic_over (k:A ring,l:B ring) h (x:B)` ASSUME_TAC THENL
   [REWRITE_TAC[algebraic_over] THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `p:(1->num)->A` THEN ASM_REWRITE_TAC[POLY_RING_CLAUSES] THEN
    DISCH_THEN SUBST_ALL_TAC THEN
    ASM_MESON_TAC[MONIC_POLY_0; field_extension; FIELD_NONTRIVIAL;
                  TRIVIAL_RING_10];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `x:B`]
    EXTENSION_DEGREE_SIMPLE) THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `x:B`]
    SUBFIELD_GENERATED_SIMPLE_ALGEBRAIC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN DISCH_TAC THEN
  SUBGOAL_THEN `p = minimal_polynomial (k:A ring,l:B ring) h (x:B)`
  SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC(ISPEC `k:A ring` MONIC_DIVIDES_EQ) THEN
    ASM_SIMP_TAC[MINIMAL_POLYNOMIAL_MONIC; MINIMAL_POLYNOMIAL_DIVIDES;
                 LE_REFL];
    ASM_SIMP_TAC[MINIMAL_POLYNOMIAL_IRREDUCIBLE]]);;

(* For x in l transcendental over k (field extension h), if the slice        *)
(* polynomial with coefficients sum_b h(c a b) x^b (c a b in k, zero outside *)
(* a, b <= m) is irreducible over the subfield generated by x, then the      *)
(* polynomial whose coefficients are the polynomials c a b in X is           *)
(* irreducible over k(X) = fraction_ring(poly_ring k (:1)).                  *)
let RATFUNC_IRREDUCIBLE_OF_SLICE_IRREDUCIBLE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) x (c:num->num->A) m.
   field_extension (k,l) h /\ transcendental_over (k,l) h x /\
   (!a b. c a b IN ring_carrier k) /\
   (!a b. m < a \/ m < b ==> c a b = ring_0 k) /\
   ring_irreducible
    (poly_ring (subfield_generated l (x INSERT IMAGE h (ring_carrier k))) (:1))
    (\v:1->num. ring_sum l (0..m)
        (\b. ring_mul l (h (c (v one) b)) (ring_pow l x b)))
   ==> ring_irreducible (poly_ring (fraction_ring(poly_ring k (:1))) (:1))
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
  MP_TAC(ISPECL
   [`poly_ring (fraction_ring(poly_ring (k:A ring) (:1))) (:1)`;
    `poly_ring (subfield_generated (l:B ring)
                  (x INSERT IMAGE (h:A->B) (ring_carrier k))) (:1)`;
    `\p:(1->num)->(((1->num)->A)#((1->num)->A)->bool).
        (g:(((1->num)->A)#((1->num)->A)->bool)->B) o p`;
    `\v:1->num. ring_fractionate (poly_ring (k:A ring) (:1))
                 {y | ring_regular (poly_ring k (:1)) y}
                 (\w:1->num. (c:num->num->A) (v one) (w one))`]
   RING_IRREDUCIBLE_ISOMORPHIC_IMAGE_EQ) THEN
  ASM_SIMP_TAC[RING_ISOMORPHISM_POLY_RINGS] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN
   `(g:(((1->num)->A)#((1->num)->A)->bool)->B) o
    (\v:1->num. ring_fractionate (poly_ring k (:1))
                 {y | ring_regular (poly_ring k (:1)) y}
                 (\w:1->num. (c:num->num->A) (v one) (w one))) =
    (\v:1->num. ring_sum l (0..m)
       (\b. ring_mul l ((h:A->B) (c (v one) b)) (ring_pow l x b)))`
  (fun th -> ASM_REWRITE_TAC[th]) THEN
  REWRITE_TAC[FUN_EQ_THM; o_THM] THEN X_GEN_TAC `v:1->num` THEN
  ASM_REWRITE_TAC[]);;

(* For a field k with N <> 0 in k and modular polynomial data c, m of level
   N (c zero outside a, b <= m, row psi(N) = 1, zero rows above psi(N), and
   Phi(j(q), j(q^N)) = 0 in the Laurent field over Q), the polynomial Phi
   with coefficients the images of c a b in k[X] is irreducible over
   k(X) = fraction_ring(poly_ring k (:1)), as in the sibling
   MODULAR_POLYNOMIAL_DATA_RATFUNC_SEPARABLE_OF_NATCAST_NONZERO. *)
let MODULAR_POLYNOMIAL_DATA_RATFUNC_IRREDUCIBLE_OF_NATCAST_NONZERO = prove
 (`!(k:A ring) N (c:num->num->int) m.
   field k /\ ~(ring_of_num k N = ring_0 k) /\
   (!a b. m < a \/ m < b ==> c a b = &0) /\
   (!b. c (dedekind_psi N) b = if b = 0 then &1 else &0) /\
   (!a b. dedekind_psi N < a ==> c a b = &0) /\
   laurent_zpoly2 rational_field c m (modular_jq rational_field)
    (laurent_qexpand rational_field N (modular_jq rational_field)) =
   ring_0 (laurent_field rational_field)
   ==> ring_irreducible (poly_ring (fraction_ring(poly_ring k (:1))) (:1))
        (\v:1->num. ring_fractionate (poly_ring k (:1))
                     {y | ring_regular (poly_ring k (:1)) y}
                     (\w:1->num. ring_of_int k (c (v one) (w one))))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(N = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `~(ring_of_num (k:A ring) 0 = ring_0 k)` THEN
    REWRITE_TAC[RING_OF_NUM_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `dedekind_psi N <= m` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM NOT_LT] THEN DISCH_TAC THEN
    UNDISCH_TAC
     `!b. (c:num->num->int) (dedekind_psi N) b = if b = 0 then &1 else &0` THEN
    DISCH_THEN(MP_TAC o SPEC `0`) THEN ASM_SIMP_TAC[] THEN
    REWRITE_TAC[INT_OF_NUM_EQ; ARITH_EQ];
    ALL_TAC] THEN
  MP_TAC(ISPEC `k:A ring` LAURENT_FIELD) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPEC `k:A ring` MODULAR_JQ) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN `field_extension (k:A ring,laurent_field k) (laurent_const k)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[field_extension] THEN
    MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
    ASM_SIMP_TAC[LAURENT_CONST] THEN
    ASM_MESON_TAC[FIELD_NONTRIVIAL; TRIVIAL_RING_10];
    ALL_TAC] THEN
  MATCH_MP_TAC(REWRITE_RULE[]
   (ISPECL [`k:A ring`; `laurent_field (k:A ring)`; `laurent_const (k:A ring)`;
            `modular_jq (k:A ring)`;
            `\a b. ring_of_int (k:A ring) ((c:num->num->int) a b)`; `m:num`]
     RATFUNC_IRREDUCIBLE_OF_SLICE_IRREDUCIBLE)) THEN
  ASM_SIMP_TAC[MODULAR_JQ_TRANSCENDENTAL;
               RING_OF_INT; RING_OF_INT_0] THEN
  SUBGOAL_THEN
   `IMAGE (laurent_const k) (ring_carrier k) SUBSET
      ring_carrier(subfield_generated (laurent_field (k:A ring))
       (modular_jq k INSERT IMAGE (laurent_const k) (ring_carrier k))) /\
    modular_jq k IN ring_carrier(subfield_generated (laurent_field (k:A ring))
       (modular_jq k INSERT IMAGE (laurent_const k) (ring_carrier k)))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
    ASM_REWRITE_TAC[IN_INSERT] THEN
    ASM_SMT_TAC[LAURENT_CONST; FUN_IN_IMAGE; IN_INSERT];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `c:num->num->int`; `m:num`; `dedekind_psi N`;
                 `modular_jq (k:A ring)`] LAURENT_ZPOLY2_SLICE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `c:num->num->int`; `m:num`; `dedekind_psi N`;
                 `modular_jq (k:A ring)`] LAURENT_ZPOLY2_SLICE_MONIC_COEFF) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[POLY_RING_CLAUSES; IN_ELIM_THM]) THEN
  SUBGOAL_THEN
   `poly_deg (subfield_generated (laurent_field (k:A ring))
       (modular_jq k INSERT IMAGE (laurent_const k) (ring_carrier k)))
     (\v:1->num. ring_sum (laurent_field (k:A ring)) (0..m)
       (\b. ring_mul (laurent_field k)
             (laurent_const k (ring_of_int k ((c:num->num->int) (v one) b)))
             (ring_pow (laurent_field k) (modular_jq k) b))) = dedekind_psi N`
  ASSUME_TAC THENL
   [REWRITE_TAC[poly_deg; CONJUNCT1(CONJUNCT2 SUBFIELD_GENERATED)] THEN
    REWRITE_TAC[GSYM poly_deg] THEN
    REWRITE_TAC[GSYM LE_ANTISYM] THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC COEFF_NONZERO_LE_DEG THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPEC `laurent_field (k:A ring)` FIELD_NONTRIVIAL) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `laurent_zpoly2 k c m (modular_jq k)
     (laurent_qexpand (k:A ring) N (modular_jq k)) =
    ring_0 (laurent_field k)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `c:num->num->int`; `m:num`; `N:num`; `1`]
      MODULAR_JQ_PHI_QEXPAND) THEN
    ASM_SIMP_TAC[LAURENT_QEXPAND_1; MULT_CLAUSES; ARITH_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `(\v:1->num. ring_sum (laurent_field (k:A ring)) (0..m)
       (\b. ring_mul (laurent_field k)
             (laurent_const k (ring_of_int k ((c:num->num->int) (v one) b)))
             (ring_pow (laurent_field k) (modular_jq k) b))) IN
    ring_carrier(poly_ring
       (subfield_generated (laurent_field (k:A ring))
         (modular_jq k INSERT IMAGE (laurent_const k) (ring_carrier k)))
       (:1))` ASSUME_TAC THENL
   [MATCH_MP_TAC LAURENT_ZPOLY2_SLICE_IN_SUBFIELD THEN
    ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism
     (subfield_generated (laurent_field (k:A ring))
       (modular_jq k INSERT IMAGE (laurent_const k) (ring_carrier k)),
      laurent_field k) I` ASSUME_TAC THENL
   [ASM_SMT_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED; field_extension;
                  ring_monomorphism];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `N:num`; `modular_jq (k:A ring)`]
    LAURENT_QEXPAND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MATCH_MP_TAC(ISPECL
   [`I:(((1->num)->A)#((1->num)->A)->bool)->
       (((1->num)->A)#((1->num)->A)->bool)`;
    `subfield_generated (laurent_field (k:A ring))
       (modular_jq k INSERT IMAGE (laurent_const k) (ring_carrier k))`;
    `laurent_field (k:A ring)`;
    `laurent_qexpand (k:A ring) N (modular_jq k)`]
   MONIC_IRREDUCIBLE_OF_DEG_EQ_SIMPLE_EXTENSION_DEGREE) THEN
  ASM_REWRITE_TAC[IMAGE_I; FIELD_EXTENSION_SUBFIELD_GENERATED] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[monic; CONJUNCT1(CONJUNCT2(CONJUNCT2 SUBFIELD_GENERATED))];
    ASM_SIMP_TAC[POLY_EXTEND_EVALUATE; I_O_ID; GSYM poly_eval];
    MP_TAC(ISPECL [`k:A ring`; `N:num`; `N:num`]
      FINRANK_ADJOIN_JQNMODC_EQ_DEDEKIND_PSI_OF_RING_OF_NUM) THEN
    ASM_REWRITE_TAC[DIVIDES_REFL] THEN DISCH_THEN(fun th -> REWRITE_TAC[th])]);;

prioritize_real();;

the_interface := modcurve_phiirred_saved_interface;;
