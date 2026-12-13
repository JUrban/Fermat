(* ========================================================================= *)
(* The arithmetic Frobenius preserves the supersingular places of X_0(N).    *)
(* Over a perfect field k of characteristic q, the semilinear pair           *)
(* arith_frob_c k q N (FLT/modcurve_frobplaces.ml) fixes the j-function      *)
(* modular_jq k and its N-stretch (ARITH_FROB_C_JQ, ARITH_FROB_C_JQN), so    *)
(* the image of a supersingular place w (ss_places q N k, FLT/mf_fldefs.ml)  *)
(* under it is again a rational affine place, and the value of j there is    *)
(* the q-th power of its value at w, a supersingular j-invariant again       *)
(* (EC_SSJSET_POW_IFF_PERFECT_FIELD, FLT/ecssjperfect.ml). Main statement:   *)
(* ARITH_FROB_C_SMUL_MEM_SS_PLACES.                                          *)
(* The image g . w of a place is IMAGE (FST g) w as in                       *)
(* FLT/modcurve_frobplaces.ml.                                               *)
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
needs "Elliptic/ecweil.ml";;
needs "Elliptic/ecjinv.ml";;
needs "Algebra/integral.ml";;
needs "Algebra/nullstellensatz.ml";;
needs "Algebra/dimension.ml";;
needs "Permutation/morelist.ml";;
needs "Permutation/permuted.ml";;
needs "Algebra/regular.ml";;
needs "Algebra/completelocal.ml";;
needs "Algebra/dvr.ml";;
needs "Algebra/flatness.ml";;
needs "Elliptic/ecdivisor.ml";;
needs "Multivariate/gamma.ml";;
needs "Library/agm.ml";;
needs "Examples/mangoldt.ml";;
needs "100/dirichlet.ml";;
needs "Library/sl2z.ml";;
needs "Algebra/hopf.ml";;
needs "FLT/ecssjperfect.ml";;
needs "FLT/mf_fldefs.ml";;
needs "FLT/modcurve_jq.ml";;
needs "FLT/modcurve_jqcoeff.ml";;
needs "FLT/curvegalois.ml";;
needs "FLT/modcurve_frobplaces.ml";;

let modcurve_frobssplaces_saved_interface = !the_interface;;
prioritize_num();;

let ARITH_FROB_C_JQ = prove
 (`!(k:A ring) q N.
        field k /\ prime q /\ ring_char k = q
        ==> FST(arith_frob_c k q N) (modular_jq k) = modular_jq k`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[arith_frob_c; MODULAR_JQ_IN_X0_FUNCTION_FIELD] THEN
  MATCH_MP_TAC MODULAR_JQ_COEFFMAP THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPEC `k:A ring` RING_ENDOMORPHISM_FROBENIUS) THEN
  ASM_REWRITE_TAC[ring_endomorphism]);;

let ARITH_FROB_C_JQN = prove
 (`!(k:A ring) q N.
        field k /\ prime q /\ ring_char k = q /\ ~(N = 0)
        ==> FST(arith_frob_c k q N) (laurent_qexpand k N (modular_jq k)) =
            laurent_qexpand k N (modular_jq k)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[arith_frob_c; MODULAR_JQN_IN_X0_FUNCTION_FIELD] THEN
  MATCH_MP_TAC MODULAR_JQ_COEFFMAP_QEXPAND THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPEC `k:A ring` RING_ENDOMORPHISM_FROBENIUS) THEN
  ASM_REWRITE_TAC[ring_endomorphism]);;

let ARITH_FROB_C_SMUL_MEM_SS_PLACES =
  let X0_FUNCTION_FIELD_FIELD_EXTENSION = prove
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
      ASM_SIMP_TAC[]]) in
  prove
 (`!(k:A ring) q N w.
        perfect_field k /\ prime q /\ ring_char k = q /\ ~(N = 0) /\
        w IN ss_places q N k
        ==> IMAGE (FST(arith_frob_c k q N)) w IN ss_places q N k`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[SS_PLACES; IS_SUPERSINGULAR_PLACE; IS_AFFINE_GEOM_PLACE;
              IN_ELIM_THM] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[perfect_field]; ALL_TAC] THEN
  MP_TAC(SPECL [`k:A ring`; `N:num`] X0_FUNCTION_FIELD_FIELD_EXTENSION) THEN
  MP_TAC(SPECL [`k:A ring`; `q:num`; `N:num`] ARITH_FROB_C_SEMILINEAR) THEN
  MP_TAC(SPECL [`k:A ring`; `q:num`; `N:num`] ARITH_FROB_C_JQ) THEN
  MP_TAC(SPECL [`k:A ring`; `q:num`; `N:num`] ARITH_FROB_C_JQN) THEN
  ASM_REWRITE_TAC[IN_CURVE_SEMILINEAR_GROUP] THEN
  REPEAT DISCH_TAC THEN FIRST_X_ASSUM(STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `curve_eval (k,x0_function_field k N) (laurent_const k) w
               (modular_jq k) IN ring_carrier (k:A ring)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `curve_eval (k,x0_function_field k N) (laurent_const k) w
                 (modular_jq k) IN ec_ssjset q (k:A ring)` THEN
    SIMP_TAC[ec_ssjset; IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `x0_function_field (k:A ring) N`;
                 `laurent_const (k:A ring)`;
                 `FST(arith_frob_c (k:A ring) q N)`;
                 `SND(arith_frob_c (k:A ring) q N)`;
                 `(w:(((1->num)->A)#((1->num)->A)->bool)->bool)`]
                CURVE_PLACE_IMAGE) THEN
  MP_TAC(ISPECL [`k:A ring`; `x0_function_field (k:A ring) N`;
                 `laurent_const (k:A ring)`;
                 `FST(arith_frob_c (k:A ring) q N)`;
                 `SND(arith_frob_c (k:A ring) q N)`;
                 `(w:(((1->num)->A)#((1->num)->A)->bool)->bool)`]
                CURVE_PLACE_DEGREE_IMAGE) THEN
  MP_TAC(ISPECL [`k:A ring`; `x0_function_field (k:A ring) N`;
                 `laurent_const (k:A ring)`;
                 `FST(arith_frob_c (k:A ring) q N)`;
                 `SND(arith_frob_c (k:A ring) q N)`;
                 `(w:(((1->num)->A)#((1->num)->A)->bool)->bool)`;
                 `modular_jq (k:A ring)`]
                CURVE_EVAL_IMAGE) THEN
  ASM_SIMP_TAC[MODULAR_JQ_IN_X0_FUNCTION_FIELD] THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `modular_jq k IN IMAGE (FST(arith_frob_c (k:A ring) q N)) w`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_IMAGE] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `laurent_qexpand k N (modular_jq k) IN
    IMAGE (FST(arith_frob_c (k:A ring) q N)) w`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_IMAGE] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[arith_frob_c; EC_SSJSET_POW_IFF_PERFECT_FIELD]);;

the_interface := modcurve_frobssplaces_saved_interface;;
