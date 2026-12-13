(* ========================================================================== *)
(* Finiteness of the two degeneracy maps of the modular function fields over  *)
(* any field k (any characteristic): x0_function_field k N = k(j, j(q^N))     *)
(* into the roof k(j, j(q^N), j(q^q), j(q^(N q))) inside k((q)), along the    *)
(* inclusion and, for q prime, along the q-expansion by                      *)
(* q. Finiteness along a map is finite_extension, as in                      *)
(* FLT/modcurve_heckesubst.ml. No new constants.                             *)
(* ========================================================================== *)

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
needs "FLT/modcurve_heckeprime.ml";;

let modcurve_heckecfinite_saved_interface = !the_interface;;
prioritize_num();;

(* -------------------------------------------------------------------------- *)
(* FINITE_ALONG_HECKE_ALPHA_C: over any field k, for N, q nonzero, the roof  *)
(* field k(j, j(q^N), j(q^q), j(q^(N q))) inside k((q)) (spelled out as a    *)
(* subfield_generated) is a finite extension of x0_function_field k N = k(j, *)
(* j(q^N)) along the inclusion: j(q^q) and j(q^(N q)) are integral over it   *)
(* (MODULAR_POLYNOMIAL_DATA_INTEGRAL_JQN_MUL;                                *)
(* FINITE_EXTENSION_SUBFIELD_GENERATED_ALGEBRAIC_GENS).                       *)
(* -------------------------------------------------------------------------- *)
let FINITE_ALONG_HECKE_ALPHA_C = prove
 (`!(k:A ring) (N:num) (q:num).
     field k /\ ~(N = 0) /\ ~(q = 0)
     ==> finite_extension
          (x0_function_field k N,
           subfield_generated (laurent_field k)
            (IMAGE (laurent_const k) (ring_carrier k) UNION
             {modular_jq k, laurent_qexpand k N (modular_jq k),
              laurent_qexpand k q (modular_jq k),
              laurent_qexpand k (N * q) (modular_jq k)}))
          I`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[x0_function_field] THEN
  ABBREV_TAC
   `t = IMAGE (laurent_const k) (ring_carrier k) UNION
        {modular_jq (k:A ring), laurent_qexpand k N (modular_jq k)}` THEN
  SUBGOAL_THEN `t SUBSET ring_carrier(laurent_field (k:A ring))`
  ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN
    REWRITE_TAC[UNION_SUBSET; SUBSET; FORALL_IN_IMAGE; IN_INSERT;
                NOT_IN_EMPTY] THEN
    ASM_SIMP_TAC[LAURENT_CONST] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[LAURENT_QEXPAND; MODULAR_JQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!d. ~(d = 0) /\
        laurent_qexpand k d (modular_jq k) IN
        ring_carrier(subfield_generated (laurent_field (k:A ring)) t)
        ==> algebraic_over (subfield_generated (laurent_field k) t,
                            laurent_field k) I
              (laurent_qexpand k ((d:num) * q) (modular_jq k))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(SPEC `q:num` MODULAR_POLYNOMIAL_DATA_NONEMPTY) THEN
    ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`c:num->num->int`; `m:num`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`;
      `ring_carrier(subfield_generated (laurent_field (k:A ring)) t)`;
      `q:num`; `c:num->num->int`; `m:num`; `d:num`]
     MODULAR_POLYNOMIAL_DATA_INTEGRAL_JQN_MUL) THEN
    ASM_REWRITE_TAC[SUBRING_GENERATED_BY_SUBFIELD_GENERATED;
                    RING_CARRIER_SUBFIELD_GENERATED_SUBSET] THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL
     [`subfield_generated (laurent_field (k:A ring)) t`;
      `subfield_generated (laurent_field (k:A ring)) t`;
      `laurent_field (k:A ring)`;
      `I:(((1->num)->A)#((1->num)->A)->bool) ->
          (((1->num)->A)#((1->num)->A)->bool)`;
      `I:(((1->num)->A)#((1->num)->A)->bool) ->
          (((1->num)->A)#((1->num)->A)->bool)`;
      `laurent_qexpand (k:A ring) ((d:num) * q) (modular_jq k)`]
      INTEGRAL_ELEMENT_MINIMAL_POLYNOMIAL) THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_I; I_O_ID;
                 FIELD_EXTENSION_SUBFIELD_GENERATED; LAURENT_FIELD];
    ALL_TAC] THEN
  MATCH_MP_TAC FINITE_EXTENSION_SUBFIELD_GENERATED_ALGEBRAIC_GENS THEN
  EXISTS_TAC
   `{laurent_qexpand (k:A ring) q (modular_jq k),
     laurent_qexpand k ((N:num) * q) (modular_jq k)}` THEN
  ASM_SIMP_TAC[LAURENT_FIELD; FINITE_INSERT; FINITE_EMPTY] THEN
  SUBGOAL_THEN
   `IMAGE (laurent_const k) (ring_carrier k) UNION
    {modular_jq k, laurent_qexpand k N (modular_jq k),
     laurent_qexpand k q (modular_jq k),
     laurent_qexpand (k:A ring) ((N:num) * q) (modular_jq k)} =
    t UNION {laurent_qexpand k q (modular_jq k),
             laurent_qexpand k (N * q) (modular_jq k)}`
  SUBST1_TAC THENL [EXPAND_TAC "t" THEN SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `{laurent_qexpand k q (modular_jq k),
     laurent_qexpand (k:A ring) ((N:num) * q) (modular_jq k)} SUBSET
    ring_carrier(laurent_field k)`
  ASSUME_TAC THENL
   [REWRITE_TAC[INSERT_SUBSET; EMPTY_SUBSET] THEN
    ASM_SIMP_TAC[LAURENT_QEXPAND; MODULAR_JQ; MULT_EQ_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `t SUBSET ring_carrier(subfield_generated (laurent_field (k:A ring)) t)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBFIELD_GENERATED_SUBSET_CARRIER_SUBSET THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SUBFIELD_GENERATED_MONO THEN SET_TAC[];
    ASM SET_TAC[];
    MATCH_MP_TAC SUBSET_TRANS THEN
    EXISTS_TAC
     `t UNION {laurent_qexpand k q (modular_jq k),
               laurent_qexpand (k:A ring) ((N:num) * q) (modular_jq k)}` THEN
    CONJ_TAC THENL [SET_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_SUBSET_CARRIER_SUBSET THEN
    ASM_REWRITE_TAC[UNION_SUBSET];
    REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN REPEAT STRIP_TAC THEN
    ASM_REWRITE_TAC[] THENL
     [SUBGOAL_THEN `q = 1 * q` (fun th -> GEN_REWRITE_TAC (RAND_CONV o
        LAND_CONV) [th]) THENL [ARITH_TAC; ALL_TAC] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_SIMP_TAC[LAURENT_QEXPAND_1; MODULAR_JQ; ARITH_EQ] THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
      EXPAND_TAC "t" THEN SET_TAC[];
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
      EXPAND_TAC "t" THEN SET_TAC[]]]);;

(* -------------------------------------------------------------------------- *)
(* FINITE_ALONG_HECKE_BETA_C: for q prime the same roof is a finite          *)
(* extension of x0_function_field k N along the q-expansion by q, whose      *)
(* image is k(j(q^q), j(q^(N q))): j and j(q^N) are integral over it by the  *)
(* symmetric modular polynomial relation                                     *)
(* (EXISTS_MODULAR_POLYNOMIAL_DATA_EVAL_SYMM,                                *)
(* MODULAR_POLYNOMIAL_DATA_INTEGRAL_JQN_OF_MUL;                              *)
(* FINITE_EXTENSION_SUBFIELD_GENERATED_HOMOMORPHISM_ALGEBRAIC_GENS).          *)
(* -------------------------------------------------------------------------- *)
let FINITE_ALONG_HECKE_BETA_C = prove
 (`!(k:A ring) (N:num) (q:num).
     field k /\ ~(N = 0) /\ prime q
     ==> finite_extension
          (x0_function_field k N,
           subfield_generated (laurent_field k)
            (IMAGE (laurent_const k) (ring_carrier k) UNION
             {modular_jq k, laurent_qexpand k N (modular_jq k),
              laurent_qexpand k q (modular_jq k),
              laurent_qexpand k (N * q) (modular_jq k)}))
          (laurent_qexpand k q)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[x0_function_field] THEN
  SUBGOAL_THEN `~(q = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  ABBREV_TAC
   `t = IMAGE (laurent_const k) (ring_carrier k) UNION
        {modular_jq (k:A ring), laurent_qexpand k N (modular_jq k)}` THEN
  ABBREV_TAC
   `tq = IMAGE (laurent_const k) (ring_carrier k) UNION
         {laurent_qexpand (k:A ring) q (modular_jq k),
          laurent_qexpand k ((N:num) * q) (modular_jq k)}` THEN
  SUBGOAL_THEN
   `IMAGE (laurent_const k) (ring_carrier k) UNION
    {modular_jq k, laurent_qexpand k N (modular_jq k),
     laurent_qexpand k q (modular_jq k),
     laurent_qexpand (k:A ring) ((N:num) * q) (modular_jq k)} =
    tq UNION {modular_jq k, laurent_qexpand k N (modular_jq k)}`
  SUBST1_TAC THENL
   [EXPAND_TAC "tq" THEN
    REWRITE_TAC[SET_RULE `!(s:C->bool) a b c d.
      s UNION {a,b,c,d} = (s UNION {c,d}) UNION {a,b}`];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `laurent_qexpand k q (modular_jq k) IN tq /\
    laurent_qexpand (k:A ring) ((N:num) * q) (modular_jq k) IN tq`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "tq" THEN REWRITE_TAC[IN_UNION; IN_INSERT]; ALL_TAC] THEN
  SUBGOAL_THEN `t SUBSET ring_carrier(laurent_field (k:A ring)) /\
                tq SUBSET ring_carrier(laurent_field (k:A ring))`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["t"; "tq"] THEN
    REWRITE_TAC[UNION_SUBSET; SUBSET; FORALL_IN_IMAGE; IN_INSERT;
                NOT_IN_EMPTY] THEN
    ASM_SIMP_TAC[LAURENT_CONST] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[LAURENT_QEXPAND; MODULAR_JQ; MULT_EQ_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE (laurent_qexpand (k:A ring) q) t = tq` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["t"; "tq"] THEN
    REWRITE_TAC[IMAGE_UNION; IMAGE_CLAUSES; GSYM IMAGE_o] THEN
    BINOP_TAC THENL
     [MATCH_MP_TAC IMAGE_EQ THEN ASM_SIMP_TAC[o_THM; LAURENT_QEXPAND_CONST];
      ASM_SIMP_TAC[LAURENT_QEXPAND_QEXPAND; MODULAR_JQ] THEN
      REWRITE_TAC[MULT_SYM]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!d. ~(d = 0) /\
        laurent_qexpand k ((d:num) * q) (modular_jq k) IN
        ring_carrier(subfield_generated (laurent_field (k:A ring)) tq)
        ==> algebraic_over (subfield_generated (laurent_field k) tq,
                            laurent_field k) I
              (laurent_qexpand k d (modular_jq k))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(SPEC `q:num` EXISTS_MODULAR_POLYNOMIAL_DATA_EVAL_SYMM) THEN
    ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`c:num->num->int`; `m:num`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`;
      `ring_carrier(subfield_generated (laurent_field (k:A ring)) tq)`;
      `q:num`; `c:num->num->int`; `m:num`; `d:num`]
     MODULAR_POLYNOMIAL_DATA_INTEGRAL_JQN_OF_MUL) THEN
    ASM_REWRITE_TAC[SUBRING_GENERATED_BY_SUBFIELD_GENERATED;
                    RING_CARRIER_SUBFIELD_GENERATED_SUBSET] THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL
     [`subfield_generated (laurent_field (k:A ring)) tq`;
      `subfield_generated (laurent_field (k:A ring)) tq`;
      `laurent_field (k:A ring)`;
      `I:(((1->num)->A)#((1->num)->A)->bool) ->
          (((1->num)->A)#((1->num)->A)->bool)`;
      `I:(((1->num)->A)#((1->num)->A)->bool) ->
          (((1->num)->A)#((1->num)->A)->bool)`;
      `laurent_qexpand (k:A ring) d (modular_jq k)`]
      INTEGRAL_ELEMENT_MINIMAL_POLYNOMIAL) THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_I; I_O_ID;
                 FIELD_EXTENSION_SUBFIELD_GENERATED; LAURENT_FIELD];
    ALL_TAC] THEN
  MATCH_MP_TAC
   FINITE_EXTENSION_SUBFIELD_GENERATED_HOMOMORPHISM_ALGEBRAIC_GENS THEN
  EXISTS_TAC
   `{modular_jq (k:A ring), laurent_qexpand k N (modular_jq k)}` THEN
  ASM_SIMP_TAC[LAURENT_FIELD; FINITE_INSERT; FINITE_EMPTY;
               RING_HOMOMORPHISM_LAURENT_QEXPAND] THEN
  SUBGOAL_THEN
   `{modular_jq k, laurent_qexpand (k:A ring) N (modular_jq k)} SUBSET
    ring_carrier(laurent_field k)`
  ASSUME_TAC THENL
   [REWRITE_TAC[INSERT_SUBSET; EMPTY_SUBSET] THEN
    ASM_SIMP_TAC[LAURENT_QEXPAND; MODULAR_JQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `tq SUBSET ring_carrier(subfield_generated (laurent_field (k:A ring)) tq)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBFIELD_GENERATED_SUBSET_CARRIER_SUBSET THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SUBFIELD_GENERATED_MONO THEN SET_TAC[];
    ASM SET_TAC[];
    MATCH_MP_TAC SUBSET_TRANS THEN
    EXISTS_TAC
     `tq UNION {modular_jq k, laurent_qexpand (k:A ring) N (modular_jq k)}` THEN
    CONJ_TAC THENL [SET_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_SUBSET_CARRIER_SUBSET THEN
    ASM_REWRITE_TAC[UNION_SUBSET];
    REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN REPEAT STRIP_TAC THEN
    ASM_REWRITE_TAC[] THENL
     [SUBGOAL_THEN
       `modular_jq (k:A ring) = laurent_qexpand k 1 (modular_jq k)`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[LAURENT_QEXPAND_1; MODULAR_JQ]; ALL_TAC] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      REWRITE_TAC[ARITH_EQ; MULT_CLAUSES] THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
      ASM_REWRITE_TAC[];
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
      ASM_REWRITE_TAC[]]]);;

the_interface := modcurve_heckecfinite_saved_interface;;
