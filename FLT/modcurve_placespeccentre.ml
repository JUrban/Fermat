(* ========================================================================= *)
(* The two reductions of a place of level N * q with a supersingular first   *)
(* reduction. If the first reduction of a place Q of                         *)
(* modular_function_field_bar k0 hq (N * q) is a place w of                  *)
(* x0_function_field k N of degree 1 with modular_jq k and its q-expansion   *)
(* in w (the parts of w IN ss_places q N k that the proof uses), w is fixed  *)
(* by the square of the arithmetic Frobenius and j has the value a at w,     *)
(* then some x in v with red x = a makes j - x vanish at Q and some y in v   *)
(* with red y = a^q makes j(q^q) - y vanish at Q. The Frobenius image of a   *)
(* degree-1 affine place is one, and j takes the q-th power value there      *)
(* (FROB_ON_PLACES_GEOM_LEVEL_AFFINE_EVAL).                                  *)
(* For the users of the theorem:                                             *)
(* (1) w IN ss_places q N k (FLT/mf_fldefs.ml, outside this closure) gives   *)
(* the degree-1 and affine hypotheses (SS_PLACES, IS_SUPERSINGULAR_PLACE and *)
(* IS_AFFINE_GEOM_PLACE); (2) the restrictions of Q along hecke_alpha_bar    *)
(* and hecke_beta_bar are places of modular_function_field_bar k0 hq N (from *)
(* the integrality hypotheses), as in FLT/modcurve_placespecord.ml.          *)
(* ========================================================================= *)
(* Pruned for this repository: 2 of the 3 theorems of this file are kept.    *)
type_invention_error := false;;
needs "Library/wo.ml";;
type_invention_error := false;;
needs "Library/card.ml";;
type_invention_error := false;;
needs "Library/matroids.ml";;
type_invention_error := false;;
needs "Library/binomial.ml";;
type_invention_error := false;;
needs "Library/iter.ml";;
type_invention_error := false;;
needs "Library/prime.ml";;
type_invention_error := false;;
needs "Library/pocklington.ml";;
type_invention_error := false;;
needs "Library/ringtheory.ml";;
type_invention_error := false;;
needs "Library/permutations.ml";;
type_invention_error := false;;
needs "Library/ring_det.ml";;
type_invention_error := false;;
needs "Library/fieldtheory.ml";;
type_invention_error := false;;
needs "Library/integer.ml";;
type_invention_error := false;;
needs "Library/isum.ml";;
type_invention_error := false;;
needs "Library/products.ml";;
type_invention_error := false;;
needs "Library/multiplicative.ml";;
type_invention_error := false;;
needs "Library/primitive.ml";;
type_invention_error := false;;
needs "Library/frag.ml";;
type_invention_error := false;;
needs "Library/grouptheory.ml";;
type_invention_error := false;;
needs "EC/misc.ml";;
type_invention_error := false;;
needs "EC/weierstrass.ml";;
type_invention_error := false;;
needs "Library/floor.ml";;
type_invention_error := false;;
needs "ANT/algmisc.ml";;
type_invention_error := false;;
needs "ANT/ufd.ml";;
type_invention_error := false;;
needs "ANT/integral.ml";;
type_invention_error := false;;
needs "ANT/integral_primes.ml";;
type_invention_error := false;;
needs "ANT/ideal_arith.ml";;
type_invention_error := false;;
needs "ANT/hensel.ml";;
type_invention_error := false;;
needs "ANT/dedekind.ml";;
type_invention_error := false;;
needs "ANT/dedekind_struct.ml";;
type_invention_error := false;;
needs "ANT/dedekind_local.ml";;
type_invention_error := false;;
needs "ANT/dedekind_valuation.ml";;
type_invention_error := false;;
needs "ANT/valuation_ring.ml";;
type_invention_error := false;;
needs "ANT/ideal_norm.ml";;
type_invention_error := false;;
needs "Library/ring_groups.ml";;
type_invention_error := false;;
needs "Library/symmetric_group.ml";;
type_invention_error := false;;
needs "Library/galois.ml";;
type_invention_error := false;;
needs "Library/finite_fields.ml";;
type_invention_error := false;;
needs "ANT/ideal_euler.ml";;
type_invention_error := false;;
needs "ANT/dedekind_absolute.ml";;
type_invention_error := false;;
needs "ANT/zlattice.ml";;
type_invention_error := false;;
needs "ANT/linear_forms.ml";;
type_invention_error := false;;
needs "ANT/hermite_inequality.ml";;
type_invention_error := false;;
needs "ANT/numfield.ml";;
type_invention_error := false;;
needs "ANT/dedekind_extension.ml";;
type_invention_error := false;;
needs "ANT/ring_of_integers.ml";;
type_invention_error := false;;
needs "ANT/norm_index.ml";;
type_invention_error := false;;
needs "ANT/classgroup.ml";;
type_invention_error := false;;
needs "ANT/nf_valuation.ml";;
type_invention_error := false;;
needs "ANT/classgroup_group.ml";;
type_invention_error := false;;
needs "ANT/fractional_ideals.ml";;
type_invention_error := false;;
needs "ANT/dedekind_criteria.ml";;
type_invention_error := false;;
needs "ANT/prime_split.ml";;
type_invention_error := false;;
needs "ANT/discriminant.ml";;
type_invention_error := false;;
needs "ANT/power_basis.ml";;
type_invention_error := false;;
needs "ANT/trace_form.ml";;
type_invention_error := false;;
needs "ANT/finite_field_trace.ml";;
type_invention_error := false;;
needs "ANT/ramification.ml";;
type_invention_error := false;;
needs "ANT/relative_split.ml";;
type_invention_error := false;;
needs "ANT/relative_degree.ml";;
type_invention_error := false;;
needs "ANT/integrality.ml";;
type_invention_error := false;;
needs "ANT/different.ml";;
type_invention_error := false;;
needs "ANT/dedekind_kummer.ml";;
type_invention_error := false;;
needs "ANT/power_basis_index.ml";;
type_invention_error := false;;
needs "ANT/different_extension.ml";;
type_invention_error := false;;
needs "ANT/different_exponent.ml";;
type_invention_error := false;;
needs "ANT/eisenstein.ml";;
type_invention_error := false;;
needs "ANT/quadratic.ml";;
type_invention_error := false;;
needs "ANT/quadratic_split.ml";;
type_invention_error := false;;
needs "ANT/splitting_types.ml";;
type_invention_error := false;;
needs "ANT/decomposition.ml";;
type_invention_error := false;;
needs "ANT/nf_decomposition.ml";;
type_invention_error := false;;
needs "ANT/decomposition_field.ml";;
type_invention_error := false;;
needs "ANT/conjugate_ideals.ml";;
type_invention_error := false;;
needs "ANT/quadratic_ideals.ml";;
type_invention_error := false;;
needs "ANT/split_primes.ml";;
type_invention_error := false;;
needs "ANT/ideal_norm_extension.ml";;
type_invention_error := false;;
needs "ANT/discriminant_extension.ml";;
type_invention_error := false;;
needs "ANT/class_group_maps.ml";;
type_invention_error := false;;
needs "ANT/s_integers.ml";;
type_invention_error := false;;
needs "ANT/unramified_outside.ml";;
type_invention_error := false;;
needs "ANT/valuation_residue.ml";;
type_invention_error := false;;
needs "ANT/fingen_group.ml";;
type_invention_error := false;;
needs "ANT/cyclotomic_poly.ml";;
type_invention_error := false;;
needs "ANT/cyclotomic_field.ml";;
type_invention_error := false;;
needs "ANT/cyclotomic_integers.ml";;
type_invention_error := false;;
needs "ANT/cyclotomic_split.ml";;
type_invention_error := false;;
needs "Library/modmul_group.ml";;
type_invention_error := false;;
needs "Library/cyclotomic.ml";;
type_invention_error := false;;
needs "ANT/cyclotomic_galois.ml";;
type_invention_error := false;;
needs "ANT/cyclotomic_frobenius.ml";;
type_invention_error := false;;
needs "ANT/cyclotomic_subfields.ml";;
type_invention_error := false;;
needs "ANT/cyclotomic_subfield_split.ml";;
type_invention_error := false;;
needs "Library/jacobi.ml";;
type_invention_error := false;;
needs "ANT/gauss_sum.ml";;
type_invention_error := false;;
needs "ANT/cyclotomic_quadratic_split.ml";;
type_invention_error := false;;
needs "Multivariate/misc.ml";;
type_invention_error := false;;
needs "Multivariate/metric.ml";;
type_invention_error := false;;
needs "Multivariate/homology.ml";;
type_invention_error := false;;
needs "Multivariate/vectors.ml";;
type_invention_error := false;;
needs "Multivariate/determinants.ml";;
type_invention_error := false;;
needs "Multivariate/topology.ml";;
type_invention_error := false;;
needs "Multivariate/convex.ml";;
type_invention_error := false;;
needs "Multivariate/paths.ml";;
type_invention_error := false;;
needs "Multivariate/polytope.ml";;
type_invention_error := false;;
needs "Multivariate/degree.ml";;
type_invention_error := false;;
needs "Multivariate/derivatives.ml";;
type_invention_error := false;;
needs "Multivariate/integration.ml";;
type_invention_error := false;;
needs "Multivariate/measure.ml";;
type_invention_error := false;;
needs "Multivariate/complex_algebra.ml";;
type_invention_error := false;;
needs "Multivariate/complexes.ml";;
type_invention_error := false;;
needs "Multivariate/canal.ml";;
type_invention_error := false;;
needs "Multivariate/transcendentals.ml";;
type_invention_error := false;;
needs "Multivariate/realanalysis.ml";;
type_invention_error := false;;
needs "Multivariate/moretop.ml";;
type_invention_error := false;;
needs "Multivariate/cauchy.ml";;
type_invention_error := false;;
needs "Multivariate/complex_ring.ml";;
type_invention_error := false;;
needs "Multivariate/complex_field.ml";;
type_invention_error := false;;
needs "ANT/complex_embeddings.ml";;
type_invention_error := false;;
needs "ANT/complex_conjugation.ml";;
type_invention_error := false;;
needs "ANT/cyclotomic_character.ml";;
type_invention_error := false;;
needs "ANT/sunits.ml";;
type_invention_error := false;;
needs "ANT/infinite_places.ml";;
type_invention_error := false;;
needs "ANT/minkowski_theory.ml";;
type_invention_error := false;;
needs "ANT/inertia_generators.ml";;
type_invention_error := false;;
needs "ANT/discriminant_compositum.ml";;
type_invention_error := false;;
needs "ANT/hermite.ml";;
type_invention_error := false;;
needs "ANT/unit_theorem.ml";;
type_invention_error := false;;
needs "ANT/regulator.ml";;
type_invention_error := false;;
needs "ANT/roots_of_unity.ml";;
type_invention_error := false;;
needs "ANT/quadratic_units.ml";;
type_invention_error := false;;
needs "ANT/stickelberger.ml";;
type_invention_error := false;;
needs "ANT/product_formula.ml";;
type_invention_error := false;;
needs "ANT/sunit_rank.ml";;
type_invention_error := false;;
needs "ANT/valuation_rank_one.ml";;
type_invention_error := false;;
needs "ANT/absolute_values.ml";;
type_invention_error := false;;
needs "ANT/places.ml";;
type_invention_error := false;;
needs "ANT/ramification_groups.ml";;
type_invention_error := false;;
needs "ANT/power_basis_extension.ml";;
type_invention_error := false;;
needs "ANT/hilbert_formula.ml";;
type_invention_error := false;;
needs "ANT/dedekind_zeta.ml";;
type_invention_error := false;;
needs "ANT/frobenius_density.ml";;
type_invention_error := false;;
needs "ANT/make.ml";;
type_invention_error := false;;
needs "Multivariate/profinite_groups.ml";;
type_invention_error := false;;
needs "Multivariate/infinite_galois.ml";;
type_invention_error := false;;
needs "Library/modules.ml";;
type_invention_error := false;;
needs "Library/matrix_groups.ml";;
type_invention_error := false;;
needs "Library/tensor.ml";;
type_invention_error := false;;
needs "Algebra/localization.ml";;
type_invention_error := false;;
needs "Algebra/algebras.ml";;
type_invention_error := false;;
needs "Algebra/primes.ml";;
type_invention_error := false;;
needs "Algebra/completion.ml";;
type_invention_error := false;;
needs "Library/vectorspaces.ml";;
type_invention_error := false;;
needs "Algebra/primary.ml";;
type_invention_error := false;;
needs "Algebra/artinian.ml";;
type_invention_error := false;;
needs "Algebra/kahler.ml";;
type_invention_error := false;;
needs "Library/group_cohomology.ml";;
type_invention_error := false;;
needs "Library/pidmodules.ml";;
type_invention_error := false;;
needs "Library/linear_algebra.ml";;
type_invention_error := false;;
needs "Library/representations.ml";;
type_invention_error := false;;
needs "Library/rational_field.ml";;
type_invention_error := false;;
needs "Elliptic/elliptic_base.ml";;
type_invention_error := false;;
needs "Elliptic/algebra.ml";;
type_invention_error := false;;
needs "Elliptic/ecgroup.ml";;
type_invention_error := false;;
needs "Elliptic/polytop.ml";;
type_invention_error := false;;
needs "Elliptic/ratheight.ml";;
type_invention_error := false;;
needs "Elliptic/echeight.ml";;
type_invention_error := false;;
needs "Elliptic/ecmorph.ml";;
type_invention_error := false;;
needs "Elliptic/hasse.ml";;
type_invention_error := false;;
needs "Elliptic/eccomp.ml";;
type_invention_error := false;;
needs "Elliptic/ecend.ml";;
type_invention_error := false;;
needs "Elliptic/qheight.ml";;
type_invention_error := false;;
needs "Elliptic/ecqheight.ml";;
type_invention_error := false;;
needs "Elliptic/canheight.ml";;
type_invention_error := false;;
needs "Elliptic/ectors.ml";;
type_invention_error := false;;
needs "Elliptic/ecweil.ml";;
type_invention_error := false;;
needs "Elliptic/ecdivisor.ml";;
type_invention_error := false;;
needs "Algebra/integral.ml";;
type_invention_error := false;;
needs "Algebra/nullstellensatz.ml";;
type_invention_error := false;;
needs "Algebra/dimension.ml";;
type_invention_error := false;;
needs "Permutation/morelist.ml";;
type_invention_error := false;;
needs "Permutation/permuted.ml";;
type_invention_error := false;;
needs "Algebra/regular.ml";;
type_invention_error := false;;
needs "Algebra/completelocal.ml";;
type_invention_error := false;;
needs "Algebra/dvr.ml";;
type_invention_error := false;;
needs "Algebra/flatness.ml";;
type_invention_error := false;;
needs "Multivariate/gamma.ml";;
type_invention_error := false;;
needs "Library/agm.ml";;
type_invention_error := false;;
needs "Examples/mangoldt.ml";;
type_invention_error := false;;
needs "100/dirichlet.ml";;
type_invention_error := false;;
needs "100/sqrt.ml";;
type_invention_error := false;;
needs "Multivariate/lpspaces.ml";;
type_invention_error := false;;
needs "100/fourier.ml";;
type_invention_error := false;;
needs "FLT/curveplace.ml";;
type_invention_error := false;;
needs "FLT/modcurve_phi.ml";;
type_invention_error := false;;
needs "FLT/modcurve_heckediv.ml";;
type_invention_error := false;;
needs "FLT/modcurve_frobplaces.ml";;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/modcurve_charpred.ml";;
type_invention_error := false;;
needs "FLT/modcurve_gluedata.ml";;
type_invention_error := false;;
needs "FLT/modcurve_fibremodel.ml";;
type_invention_error := false;;
needs "FLT/modcurve_placespecdef.ml";;
type_invention_error := false;;
needs "FLT/modcurve_placespecord.ml";;
type_invention_error := true;;

let modcurve_placespeccentre_saved_interface = !the_interface;;
prioritize_num();;

(* The constants of x0_function_field k N: a field extension of k (copy      *)
(* of X0_FUNCTION_FIELD_EXTENSION of FLT/modcurve_mazurff.ml, which is       *)
(* outside this closure; general).                                           *)
let X0_FUNCTION_FIELD_LAURENT_CONST_EXTENSION = prove
 (`!(k:A ring) n.
        field k /\ ~(n = 0)
        ==> field_extension (k,x0_function_field k n) (laurent_const k)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LAURENT_CONST) THEN
  ASM_SIMP_TAC[field_extension; x0_function_field; FIELD_SUBFIELD_GENERATED;
               LAURENT_FIELD] THEN
  SUBGOAL_THEN
   `IMAGE (laurent_const k) (ring_carrier k) UNION
    {modular_jq k, laurent_qexpand k n (modular_jq (k:A ring))} SUBSET
    ring_carrier(laurent_field k)`
  (ASSUME_TAC o MATCH_MP SUBFIELD_GENERATED_SUBSET_CARRIER_SUBSET) THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_UNION; FORALL_IN_INSERT; FORALL_IN_IMAGE;
                NOT_IN_EMPTY] THEN
    ASM_SIMP_TAC[LAURENT_CONST; LAURENT_QEXPAND; MODULAR_JQ];
    ALL_TAC] THEN
  REWRITE_TAC[ring_monomorphism] THEN CONJ_TAC THENL
   [UNDISCH_TAC
     `ring_homomorphism (k,laurent_field k) (laurent_const (k:A ring))` THEN
    REWRITE_TAC[ring_homomorphism; CONJUNCT2 SUBFIELD_GENERATED] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(ACCEPT_TAC o MATCH_MP
     (SET_RULE `(s:B->bool) UNION t SUBSET u ==> s SUBSET u`));
    MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!c:A. c IN ring_carrier k
            ==> laurent_coeff k (&0:int) (laurent_const k c) = c`
     (fun th -> ASM_MESON_TAC[th]) THEN
    ASM_SIMP_TAC[]]);;

(* The Frobenius image of a degree-1 place w of x0_function_field k N with   *)
(* modular_jq k and its q-expansion in w is a place of degree 1 with both    *)
(* in it, and the value of j there is the q-th power of its value at w       *)
(* (general).                                                                *)
let FROB_ON_PLACES_GEOM_LEVEL_AFFINE_EVAL = prove
 (`!(k:A ring) q N w.
        perfect_field k /\ prime q /\ ring_char k = q /\ ~(N = 0) /\
        curve_place (k,x0_function_field k N) (laurent_const k) w /\
        curve_place_degree (k,x0_function_field k N) (laurent_const k) w = 1 /\
        modular_jq k IN w /\ laurent_qexpand k N (modular_jq k) IN w
        ==> curve_place (k,x0_function_field k N) (laurent_const k)
              (frob_on_places_geom_level k q N w) /\
            curve_place_degree (k,x0_function_field k N) (laurent_const k)
              (frob_on_places_geom_level k q N w) = 1 /\
            modular_jq k IN frob_on_places_geom_level k q N w /\
            laurent_qexpand k N (modular_jq k) IN
            frob_on_places_geom_level k q N w /\
            curve_eval (k,x0_function_field k N) (laurent_const k)
              (frob_on_places_geom_level k q N w) (modular_jq k) =
            ring_pow k (curve_eval (k,x0_function_field k N)
                          (laurent_const k) w (modular_jq k)) q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[perfect_field]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`; `N:num`;
    `w:(((1->num)->A)#((1->num)->A)->bool)->bool`]
    ARITH_FROB_C_SMUL_EQ_FROB_ON_PLACES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`; `N:num`] ARITH_FROB_C_SEMILINEAR) THEN
  ASM_REWRITE_TAC[CURVE_SEMILINEAR_GROUP] THEN
  GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [GSYM PAIR] THEN
  REWRITE_TAC[IN_ELIM_PAIR_THM] THEN
  ABBREV_TAC `s = FST(arith_frob_c (k:A ring) q N)` THEN
  ABBREV_TAC `t = SND(arith_frob_c (k:A ring) q N)` THEN STRIP_TAC THEN
  SUBGOAL_THEN `modular_jq (k:A ring) IN ring_carrier(x0_function_field k N) /\
                laurent_qexpand k N (modular_jq k) IN
                ring_carrier(x0_function_field k N)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[CURVE_PLACE_IMP; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `(s:(((1->num)->A)#((1->num)->A)->bool) ->
    (((1->num)->A)#((1->num)->A)->bool)) (modular_jq k) = modular_jq k /\
                (s:(((1->num)->A)#((1->num)->A)->bool) ->
                  (((1->num)->A)#((1->num)->A)->bool)) (laurent_qexpand k N
                    (modular_jq k)) =
                laurent_qexpand k N (modular_jq k) /\
                (!c. c IN ring_carrier k ==> (t:A->A) c = ring_pow k c q)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["s"; "t"] THEN REWRITE_TAC[arith_frob_c] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `ring_homomorphism((k:A ring),k) (\c. ring_pow k c q)`
    ASSUME_TAC THENL
     [MP_TAC(ISPEC `k:A ring` RING_ENDOMORPHISM_FROBENIUS) THEN
      ASM_REWRITE_TAC[ring_endomorphism]; ALL_TAC] THEN
    ASM_SIMP_TAC[MODULAR_JQ_COEFFMAP; MODULAR_JQ_COEFFMAP_QEXPAND];
    ALL_TAC] THEN
  SUBGOAL_THEN `field_extension (k,x0_function_field k N) (laurent_const (k:A
    ring))`
  ASSUME_TAC THENL [ASM_MESON_TAC[X0_FUNCTION_FIELD_LAURENT_CONST_EXTENSION];
    ALL_TAC] THEN
  SUBGOAL_THEN `curve_place (k,x0_function_field k N) (laurent_const (k:A ring))
                 (IMAGE (s:(((1->num)->A)#((1->num)->A)->bool) ->
                   (((1->num)->A)#((1->num)->A)->bool)) w)`
  ASSUME_TAC THENL [MATCH_MP_TAC CURVE_PLACE_IMAGE THEN
                    EXISTS_TAC `t:A->A` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `x0_function_field (k:A ring) N`;
                   `laurent_const (k:A ring)`;
                     `s:(((1->num)->A)#((1->num)->A)->bool) ->
                       (((1->num)->A)#((1->num)->A)->bool)`; `t:A->A`;
                   `w:(((1->num)->A)#((1->num)->A)->bool)->bool`]
                     CURVE_PLACE_DEGREE_IMAGE) THEN
    ASM_REWRITE_TAC[];
    FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV)
      [SYM(ASSUME `(s:(((1->num)->A)#((1->num)->A)->bool) ->
        (((1->num)->A)#((1->num)->A)->bool)) (modular_jq k) = modular_jq k`)])
          THEN
    MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[];
    FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV)
      [SYM(ASSUME `(s:(((1->num)->A)#((1->num)->A)->bool) ->
        (((1->num)->A)#((1->num)->A)->bool)) (laurent_qexpand k N (modular_jq
          k)) =
                   laurent_qexpand k N (modular_jq k)`)]) THEN
    MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`k:A ring`; `x0_function_field (k:A ring) N`;
                   `laurent_const (k:A ring)`;
                     `s:(((1->num)->A)#((1->num)->A)->bool) ->
                       (((1->num)->A)#((1->num)->A)->bool)`; `t:A->A`;
                   `w:(((1->num)->A)#((1->num)->A)->bool)->bool`; `modular_jq
                     (k:A ring)`] CURVE_EVAL_IMAGE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[CURVE_EVAL_IN_CARRIER]]);;

the_interface := modcurve_placespeccentre_saved_interface;;
