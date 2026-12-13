(* ========================================================================== *)
(* Theta of jq times the discriminant: over the complex Laurent field,       *)
(* theta(jq) * Delta = -(E4^2 * E6) for the q-expansions of E4, E6 and the   *)
(* discriminant Delta.                                                       *)
(*                                                                            *)
(* theta(jq) is laurent_theta complex_ring (modular_jq complex_ring) (jq has *)
(* integer coefficients and modular_jq is defined over any ring); the        *)
(* q-expansion of f as a Laurent series is laurent_embed complex_ring (\m.   *)
(* qcoefficient (&1) f (m one)), as in MODULAR_JQ_EQ_QEXP_E4_CUBE_DIV_DELTA; *)
(* E4, E6 and the discriminant are eisenstein_e 4, eisenstein_e 6 and        *)
(* modular_discriminant. Proof: the identity over any field k in             *)
(* laurent_ofint form (a local copy of the local let g3 of                   *)
(* LAURENT_THETA_JQ_DELTA, FLT/modcurve_thetaj.ml) at k = complex_ring, and  *)
(* the q-coefficients of E4, E6 and Delta (QCOEFF_E4_SIGMA, QCOEFF_E6_SIGMA, *)
(* QCOEFF_DELTA_ETA).                                                        *)
(* ========================================================================== *)

let omegarowt2_saved_interface = !the_interface;;

type_invention_error := false;;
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
needs "Algebra/integral.ml";;
needs "Algebra/nullstellensatz.ml";;
needs "Algebra/dimension.ml";;
needs "Permutation/morelist.ml";;
needs "Permutation/permuted.ml";;
needs "Algebra/regular.ml";;
needs "Algebra/completelocal.ml";;
needs "Elliptic/ectatepar.ml";;
needs "Elliptic/ecaddlaws.ml";;
needs "Elliptic/ectateseries.ml";;
needs "Algebra/dvr.ml";;
needs "Algebra/flatness.ml";;
needs "Multivariate/lpspaces.ml";;
needs "100/fourier.ml";;
needs "FLT/modcurve_thetaj.ml";;
needs "FLT/mf_etaunit.ml";;
type_invention_error := true;;

prioritize_num();;

let OMEGA_ROW_T2 =
  let gen3 = INTEGRAL_DOMAIN_RULE
   `!(r:B ring) j d tj td e4 te4 e6.
      integral_domain r /\ j IN ring_carrier r /\ d IN ring_carrier r /\
      tj IN ring_carrier r /\ td IN ring_carrier r /\ e4 IN ring_carrier r /\
      te4 IN ring_carrier r /\ e6 IN ring_carrier r /\
      ~(e4 = ring_0 r) /\
      ring_mul r j d = ring_pow r e4 3 /\
      ring_add r (ring_mul r j td) (ring_mul r d tj) =
      ring_mul r (ring_of_num r 3) (ring_mul r (ring_pow r e4 2) te4) /\
      ring_sub r (ring_mul r e4 td)
        (ring_mul r (ring_mul r (ring_of_num r 3) te4) d) = ring_mul r e6 d
      ==> ring_mul r tj d = ring_neg r (ring_mul r (ring_pow r e4 2) e6)` in
  let th3 = prove
   (`!(k:A ring) x.
       field k /\ x IN ring_carrier(laurent_field k)
       ==> laurent_theta k (ring_pow (laurent_field k) x 3) =
           ring_mul (laurent_field k) (ring_of_num (laurent_field k) 3)
             (ring_mul (laurent_field k) (ring_pow (laurent_field k) x 2)
               (laurent_theta k x))`,
    REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[RING_RULE `!r x:B. x IN ring_carrier r
                   ==> ring_pow r x 3 = ring_mul r x (ring_mul r x x)`] THEN
    ASM_SIMP_TAC[LAURENT_THETA_MUL; RING_MUL] THEN
    MATCH_MP_TAC(RING_RULE
     `!r x t:B. x IN ring_carrier r /\ t IN ring_carrier r
        ==> ring_add r (ring_mul r x (ring_add r (ring_mul r x t)
                                                (ring_mul r x t)))
                       (ring_mul r (ring_mul r x x) t) =
            ring_mul r (ring_of_num r 3) (ring_mul r (ring_pow r x 2) t)`) THEN
    ASM_SIMP_TAC[LAURENT_THETA]) in
  let g3 = prove
   (`!k:A ring.
       field k
       ==> ring_mul (laurent_field k) (laurent_theta k (modular_jq k))
             (laurent_ofint k
               (ring_mul (powser_ring integer_ring {0:num})
                 (poly_var integer_ring 0) modular_etaunit)) =
           ring_neg (laurent_field k)
             (laurent_ofint k
               (ring_mul (powser_ring integer_ring {0:num})
                 (ring_pow (powser_ring integer_ring {0:num}) modular_eisen4 2)
                 modular_eisen6))`,
    GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPEC `k:A ring` RING_HOMOMORPHISM_LAURENT_OFINT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    FIRST_ASSUM(fun th -> SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th;
      MATCH_MP RING_HOMOMORPHISM_POW th; RING_POW;
          MODULAR_EISEN46_DELTA_CARRIER]) THEN
    SUBGOAL_THEN
     `~(laurent_ofint k modular_eisen4 = ring_0(laurent_field (k:A ring)))`
    ASSUME_TAC THENL
     [DISCH_THEN(MP_TAC o AP_TERM `laurent_coeff (k:A ring) (&0)`) THEN
      ASM_SIMP_TAC[LAURENT_OFINT_COEFF; LRF_COEFF_0; INT_LE_REFL;
          NUM_OF_INT_OF_NUM] THEN
      REWRITE_TAC[modular_eisen4; COND_ID] THEN
      ASM_SIMP_TAC[RING_OF_INT_OF_NUM; RING_OF_NUM_1; FIELD_NONTRIVIAL];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul (laurent_field k) (modular_jq k)
        (laurent_ofint k
          (ring_mul (powser_ring integer_ring {0:num})
            (poly_var integer_ring 0) modular_etaunit)) =
      ring_pow (laurent_field (k:A ring)) (laurent_ofint k modular_eisen4) 3`
    ASSUME_TAC THENL
     [MP_TAC(ISPEC `k:A ring` MODULAR_TATELAURENT_C4_POW_3) THEN
      ASM_SIMP_TAC[MODULAR_TATELAURENT_C4; MODULAR_TATELAURENT_DISC] THEN
      DISCH_THEN(ACCEPT_TAC o SYM);
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_add (laurent_field k)
        (ring_mul (laurent_field k) (modular_jq k)
          (laurent_theta k (laurent_ofint k
            (ring_mul (powser_ring integer_ring {0:num})
              (poly_var integer_ring 0) modular_etaunit))))
        (ring_mul (laurent_field k)
          (laurent_ofint k
            (ring_mul (powser_ring integer_ring {0:num})
              (poly_var integer_ring 0) modular_etaunit))
          (laurent_theta k (modular_jq k))) =
      ring_mul (laurent_field k) (ring_of_num (laurent_field k) 3)
        (ring_mul (laurent_field k)
          (ring_pow (laurent_field k) (laurent_ofint k modular_eisen4) 2)
          (laurent_theta (k:A ring) (laurent_ofint k modular_eisen4)))`
    ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o AP_TERM `laurent_theta (k:A ring)`) THEN
      SIMP_TAC[LAURENT_THETA_MUL; th3; MODULAR_JQ; LAURENT_OFINT_COEFF;
               ASSUME `field (k:A ring)`];
      ALL_TAC] THEN
    MATCH_MP_TAC gen3 THEN
    MAP_EVERY EXISTS_TAC
     [`modular_jq (k:A ring)`;
      `laurent_theta (k:A ring) (laurent_ofint k
         (ring_mul (powser_ring integer_ring {0:num})
           (poly_var integer_ring 0) modular_etaunit))`;
      `laurent_theta (k:A ring) (laurent_ofint k modular_eisen4)`] THEN
    ASM_SIMP_TAC[LAURENT_FIELD; FIELD_IMP_INTEGRAL_DOMAIN; MODULAR_JQ;
                 LAURENT_THETA; LAURENT_OFINT_COEFF;
                     LAURENT_E4_THETA_DELTA_SUB]) in
  prove
 (`ring_mul (laurent_field complex_ring)
     (laurent_theta complex_ring (modular_jq complex_ring))
     (laurent_embed complex_ring
      (\m:1->num. qcoefficient (&1) modular_discriminant (m one))) =
   ring_neg (laurent_field complex_ring)
     (ring_mul (laurent_field complex_ring)
       (ring_pow (laurent_field complex_ring)
         (laurent_embed complex_ring
           (\m:1->num. qcoefficient (&1) (eisenstein_e 4) (m one))) 2)
       (laurent_embed complex_ring
         (\m:1->num. qcoefficient (&1) (eisenstein_e 6) (m one))))`,
  SUBGOAL_THEN
   `laurent_embed complex_ring
       (\m:1->num. qcoefficient (&1) (eisenstein_e 4) (m one)) =
    laurent_ofint complex_ring modular_eisen4`
  SUBST1_TAC THENL
   [REWRITE_TAC[laurent_ofint; COMPLEX_RING_OF_INT] THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM; QCOEFF_E4_SIGMA] THEN X_GEN_TAC `m:1->num` THEN
    MP_TAC(BETA_RULE(AP_THM (CONJUNCT1 TATEJ_RC_EISEN46) `(m:1->num) one`)) THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `laurent_embed complex_ring
       (\m:1->num. qcoefficient (&1) (eisenstein_e 6) (m one)) =
    laurent_ofint complex_ring modular_eisen6`
  SUBST1_TAC THENL
   [REWRITE_TAC[laurent_ofint; COMPLEX_RING_OF_INT] THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM; QCOEFF_E6_SIGMA] THEN X_GEN_TAC `m:1->num` THEN
    MP_TAC(BETA_RULE(AP_THM (CONJUNCT2 TATEJ_RC_EISEN46) `(m:1->num) one`)) THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `laurent_embed complex_ring
       (\m:1->num. qcoefficient (&1) modular_discriminant (m one)) =
    laurent_ofint complex_ring
     (ring_mul (powser_ring integer_ring {0}) (poly_var integer_ring 0)
               modular_etaunit)`
  SUBST1_TAC THENL
   [REWRITE_TAC[laurent_ofint; COMPLEX_RING_OF_INT] THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM; QCOEFF_DELTA_ETA] THEN X_GEN_TAC `m:1->num` THEN
    MP_TAC(ISPECL [`poly_var integer_ring (0:num)`; `modular_etaunit`]
                  TATEJ_RC_MUL) THEN
    REWRITE_TAC[POWSER_VAR; IN_SING; TATEJ_ETAUNIT_CARRIER] THEN
    DISCH_THEN(MP_TAC o BETA_RULE o C AP_THM `(m:1->num) one`) THEN
    REWRITE_TAC[TATEJ_RC_CLAUSES; TATEJ_RC_ETAUNIT; TATEJ_RPOWSER_MUL_MONO] THEN
    DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[ARITH_RULE `1 <= n <=> ~(n = 0)`; REAL_MUL_LID] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPEC `complex_ring` RING_HOMOMORPHISM_LAURENT_OFINT) THEN
  REWRITE_TAC[FIELD_COMPLEX_RING] THEN DISCH_TAC THEN
  MP_TAC(MATCH_MP g3 FIELD_COMPLEX_RING) THEN
  FIRST_ASSUM(fun th -> SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th;
    MATCH_MP RING_HOMOMORPHISM_POW th; RING_POW;
    MODULAR_EISEN46_DELTA_CARRIER]));;

the_interface := omegarowt2_saved_interface;;
