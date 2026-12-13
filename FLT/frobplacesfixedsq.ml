(* ========================================================================== *)
(* Over an algebraically closed field k of characteristic q prime, only       *)
(* finitely many places w of x0_function_field k N are fixed by the square   *)
(* of the Frobenius map on places frob_on_places_geom_level k q N.           *)
(*                                                                            *)
(* As in IS_AFFINE_GEOM_PLACE_FROB_ON_PLACES_GEOM_LEVEL                      *)
(* (FLT/modcurve_frobaffine.ml), the places are the curve places of          *)
(* x0_function_field k N over laurent_const k.                               *)
(*                                                                            *)
(* No new definitions, overloads or infix; one local copy (the j-invariant   *)
(* is not a constant).                                                       *)
(* Numeral priority: num, pinned after the needs; prioritize_real at the     *)
(* end, then the interface is restored.                                      *)
(* ========================================================================== *)
let frobplacesfixedsq_saved_interface = !the_interface;;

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
needs "100/sqrt.ml";;
needs "Multivariate/lpspaces.ml";;
needs "100/fourier.ml";;
needs "100/perfect.ml";;
prioritize_complex();;
needs "FLT/modcurve_placespeccentre.ml";;
needs "FLT/modcurve_x0curveover.ml";;
needs "FLT/modcurve_mazurff.ml";;
type_invention_error := false;;
prioritize_real();;
prioritize_num();;
needs "FLT/curveweightfloor.ml";;
type_invention_error := true;;
prioritize_num();;

(* -------------------------------------------------------------------------- *)
(* FINITE_FROB_ON_PLACES_GEOM_LEVEL_FROB_ON_PLACES_GEOM_LEVEL_EQ_SELF: the   *)
(* fixed places lie in the finite supports of j, of j(q^N) and of j - a for  *)
(* the finitely many a with a^(q^2) = a (RING_POW_FIXPOINTS_BOUND,           *)
(* CURVE_ORD_SUPPORT_FINITE): at an affine place w (degree one, k being      *)
(* algebraically closed) the value of j at frob(frob w) is a^(q^2) for the   *)
(* value a of j at w (FROB_ON_PLACES_GEOM_LEVEL_AFFINE_EVAL twice), so       *)
(* a^(q^2) = a and j - a has positive order at w (CURVE_EVAL_EQ_CONST).      *)
(* -------------------------------------------------------------------------- *)

let FINITE_FROB_ON_PLACES_GEOM_LEVEL_FROB_ON_PLACES_GEOM_LEVEL_EQ_SELF = prove
 (`!(k:A ring) q N.
        algebraically_closed_field k /\ prime q /\ ring_char k = q /\
        ~(N = 0)
        ==> FINITE
             {w | curve_place (k,x0_function_field k N) (laurent_const k) w /\
                  frob_on_places_geom_level k q N
                    (frob_on_places_geom_level k q N w) = w}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `field (k:A ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[algebraically_closed_field]; ALL_TAC] THEN
  SUBGOAL_THEN
   `curve_over (k,x0_function_field k N) (laurent_const (k:A ring))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[X0_FUNCTION_FIELD_CURVE_OVER_PERFECT;
                 ALGEBRAICALLY_CLOSED_FIELD_IMP_PERFECT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `field_extension (k,x0_function_field k N) (laurent_const (k:A ring))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[X0_FUNCTION_FIELD_EXTENSION]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. a IN ring_carrier k
        ==> laurent_const (k:A ring) a IN ring_carrier(x0_function_field k N)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
    REWRITE_TAC[ring_monomorphism; ring_homomorphism; SUBSET;
                FORALL_IN_IMAGE] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. a IN ring_carrier k ==> ~(modular_jq k = laurent_const (k:A ring) a)`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN
    DISCH_THEN(MP_TAC o AP_TERM `laurent_coeff (k:A ring) (--(&1))`) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LAURENT_CONST) THEN
    ASM_SIMP_TAC[MODULAR_JQ_COEFF_NEG1; FIELD_NONTRIVIAL;
                 INT_ARITH `~(--(&1):int = &0)`];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `modular_jq (k:A ring) IN ring_carrier(x0_function_field k N) /\
    laurent_qexpand k N (modular_jq k) IN ring_carrier(x0_function_field k N)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[MODULAR_JQ_IN_X0_FUNCTION_FIELD;
                 MODULAR_JQN_IN_X0_FUNCTION_FIELD];
    ALL_TAC] THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC
   `{w | curve_place (k,x0_function_field k N) (laurent_const k) w /\
         ~(curve_ord (x0_function_field k N) w (modular_jq (k:A ring)) =
           &0)} UNION
    {w | curve_place (k,x0_function_field k N) (laurent_const k) w /\
         ~(curve_ord (x0_function_field k N) w
             (laurent_qexpand k N (modular_jq (k:A ring))) = &0)} UNION
    UNIONS
     (IMAGE
       (\a. {w | curve_place (k,x0_function_field k N) (laurent_const k) w /\
                 ~(curve_ord (x0_function_field k N) w
                     (ring_sub (x0_function_field k N) (modular_jq k)
                        (laurent_const k a)) = &0)})
       {a | a IN ring_carrier k /\ ring_pow k a (q EXP 2) = (a:A)})` THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN
     `FINITE {a | a IN ring_carrier k /\ ring_pow k a (q EXP 2) = (a:A)}`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `q EXP 2`] RING_POW_FIXPOINTS_BOUND) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN
        FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_GE_2) THEN
        REWRITE_TAC[EXP_2] THEN
        MATCH_MP_TAC(ARITH_RULE
         `2 <= (q:num) /\ q <= q * q ==> 2 <= q * q`) THEN
        ASM_REWRITE_TAC[LE_SQUARE_REFL];
        SIMP_TAC[]];
      ALL_TAC] THEN
    ASM_SIMP_TAC[FINITE_UNION; FINITE_FINITE_UNIONS; FINITE_IMAGE;
                 FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC CURVE_ORD_SUPPORT_FINITE THEN
    ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC RING_SUB THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_UNION; IN_UNIONS; EXISTS_IN_IMAGE] THEN
  BETA_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
  X_GEN_TAC `w:(((1->num)->A)#((1->num)->A)->bool)->bool` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `modular_jq (k:A ring) IN w` THENL
   [ALL_TAC;
    DISJ1_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `x0_function_field (k:A ring) N`;
                   `laurent_const (k:A ring)`;
                   `w:(((1->num)->A)#((1->num)->A)->bool)->bool`;
                   `modular_jq (k:A ring)`] CURVE_PLACE_IN_IFF_ORD_NONNEG) THEN
    ASM_REWRITE_TAC[] THEN INT_ARITH_TAC] THEN
  ASM_CASES_TAC `laurent_qexpand k N (modular_jq (k:A ring)) IN w` THENL
   [ALL_TAC;
    DISJ2_TAC THEN DISJ1_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `x0_function_field (k:A ring) N`;
                   `laurent_const (k:A ring)`;
                   `w:(((1->num)->A)#((1->num)->A)->bool)->bool`;
                   `laurent_qexpand k N (modular_jq (k:A ring))`]
      CURVE_PLACE_IN_IFF_ORD_NONNEG) THEN
    ASM_REWRITE_TAC[] THEN INT_ARITH_TAC] THEN
  DISJ2_TAC THEN DISJ2_TAC THEN
  SUBGOAL_THEN
   `curve_place_degree (k,x0_function_field k N) (laurent_const k)
      (w:(((1->num)->A)#((1->num)->A)->bool)->bool) = 1`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CURVE_PLACE_DEGREE_ALGCLOSED THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[curve_over];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`; `N:num`;
                 `w:(((1->num)->A)#((1->num)->A)->bool)->bool`]
    FROB_ON_PLACES_GEOM_LEVEL_AFFINE_EVAL) THEN
  ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_PERFECT] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`; `N:num`;
                 `frob_on_places_geom_level k q N
                    (w:(((1->num)->A)#((1->num)->A)->bool)->bool)`]
    FROB_ON_PLACES_GEOM_LEVEL_AFFINE_EVAL) THEN
  ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_PERFECT] THEN STRIP_TAC THEN
  EXISTS_TAC
   `curve_eval (k,x0_function_field k N) (laurent_const k)
      (w:(((1->num)->A)#((1->num)->A)->bool)->bool)
      (modular_jq (k:A ring))` THEN
  REWRITE_TAC[CURVE_EVAL_IN_CARRIER] THEN CONJ_TAC THENL
   [SIMP_TAC[EXP_2; GSYM RING_POW_POW; CURVE_EVAL_IN_CARRIER] THEN
    CONV_TAC SYM_CONV THEN FIRST_ASSUM ACCEPT_TAC;
    MP_TAC(ISPECL [`k:A ring`; `x0_function_field (k:A ring) N`;
                   `laurent_const (k:A ring)`;
                   `w:(((1->num)->A)#((1->num)->A)->bool)->bool`;
                   `modular_jq (k:A ring)`;
                   `curve_eval (k,x0_function_field k N) (laurent_const k)
                      (w:(((1->num)->A)#((1->num)->A)->bool)->bool)
                      (modular_jq (k:A ring))`] CURVE_EVAL_EQ_CONST) THEN
    ASM_SIMP_TAC[CURVE_EVAL_IN_CARRIER] THEN INT_ARITH_TAC]);;

prioritize_real();;

the_interface := frobplacesfixedsq_saved_interface;;
