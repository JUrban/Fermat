(* ========================================================================== *)
(* The modular unit series u(n) = Delta / Delta(q^n)                          *)
(* (FLT/modcurve_unitseries.ml) lies in the full modular function field      *)
(* x0_function_field_full rational_field n of level n, from the prime-level  *)
(* case FLT/modcurve_unitseriesfield.ml; with general lemmas on the full     *)
(* fields over any field k: monotonicity in the level, the inclusion of      *)
(* x0_function_field k n, and the q-expansion by p from level m into level m *)
(* p. No new constants.                                                      *)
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
needs "Multivariate/gamma.ml";;
needs "Library/agm.ml";;
needs "Examples/mangoldt.ml";;
needs "100/dirichlet.ml";;
needs "Algebra/integral.ml";;
needs "Algebra/nullstellensatz.ml";;
needs "Algebra/dimension.ml";;
needs "Permutation/morelist.ml";;
needs "Permutation/permuted.ml";;
needs "Algebra/regular.ml";;
needs "Algebra/completelocal.ml";;
needs "Algebra/dvr.ml";;
needs "Algebra/flatness.ml";;
needs "Multivariate/lpspaces.ml";;
needs "100/sqrt.ml";;
needs "100/fourier.ml";;
needs "FLT/modcurve_jqfield.ml";;
needs "FLT/modcurve_unitseries.ml";;
needs "FLT/mf_deltadiag.ml";;
needs "FLT/modcurve_basechangefix.ml";;
needs "FLT/modcurve_sharpmonic.ml";;
needs "FLT/modcurve_unitseriesfield.ml";;

let modcurve_unitseriesfull_saved_interface = !the_interface;;
prioritize_num();;

(* -------------------------------------------------------------------------- *)
(* X0_FUNCTION_FIELD_FULL_MONO: general: for d dividing n the field           *)
(* x0_function_field_full k d = k(j(q^e) : e | d) lies in                     *)
(* x0_function_field_full k n (SUBFIELD_GENERATED_MONO, DIVIDES_TRANS).       *)
(* -------------------------------------------------------------------------- *)
let X0_FUNCTION_FIELD_FULL_MONO = prove
 (`!(k:A ring) (d:num) (n:num).
     d divides n
     ==> ring_carrier(x0_function_field_full k d) SUBSET
         ring_carrier(x0_function_field_full k n)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[x0_function_field_full] THEN
  MATCH_MP_TAC SUBFIELD_GENERATED_MONO THEN
  MATCH_MP_TAC(SET_RULE
   `(t:B->bool) SUBSET t' ==> (s:B->bool) UNION t SUBSET s UNION t'`) THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
  ASM_MESON_TAC[DIVIDES_TRANS]);;

(* -------------------------------------------------------------------------- *)
(* X0_FUNCTION_FIELD_SUBSET_FULL: general: over any field k, for n nonzero,   *)
(* x0_function_field k n = k(j, j(q^n)) lies in x0_function_field_full k n (j *)
(* = j(q^1) by LAURENT_QEXPAND_1).                                            *)
(* -------------------------------------------------------------------------- *)
let X0_FUNCTION_FIELD_SUBSET_FULL = prove
 (`!(k:A ring) (n:num).
     field k /\ ~(n = 0)
     ==> ring_carrier(x0_function_field k n) SUBSET
         ring_carrier(x0_function_field_full k n)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[x0_function_field; x0_function_field_full] THEN
  MATCH_MP_TAC SUBFIELD_GENERATED_MONO THEN
  MATCH_MP_TAC(SET_RULE
   `(a:B) IN t /\ b IN t ==> s UNION {a,b} SUBSET s UNION t`) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
   [EXISTS_TAC `1:num` THEN REWRITE_TAC[DIVIDES_1; ARITH_EQ] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC LAURENT_QEXPAND_1 THEN
    ASM_SIMP_TAC[MODULAR_JQ];
    EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[DIVIDES_REFL]]);;

(* -------------------------------------------------------------------------- *)
(* X0_FUNCTION_FIELD_FULL_QEXPAND_SUBSET: general: over any field k, for p    *)
(* nonzero, the q-expansion by p maps x0_function_field_full k m into         *)
(* x0_function_field_full k (m p): it is a monomorphism of the Laurent field, *)
(* the image of a generated subfield is generated by the image                *)
(* (SUBFIELD_GENERATED_BY_MONOMORPHIC_IMAGE), constants stay fixed and j(q^e) *)
(* goes to j(q^(p e)) (LAURENT_QEXPAND_QEXPAND).                              *)
(* -------------------------------------------------------------------------- *)
let X0_FUNCTION_FIELD_FULL_QEXPAND_SUBSET = prove
 (`!(k:A ring) (m:num) (p:num).
     field k /\ ~(p = 0)
     ==> IMAGE (laurent_qexpand k p)
               (ring_carrier(x0_function_field_full k m))
         SUBSET ring_carrier(x0_function_field_full k (m * p))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_monomorphism(laurent_field k,laurent_field k)
      (laurent_qexpand (k:A ring) p)` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_homomorphism(laurent_field k,laurent_field k)
        (laurent_qexpand (k:A ring) p)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_HOMOMORPHISM_LAURENT_QEXPAND]; ALL_TAC] THEN
    MP_TAC(ISPECL [`laurent_field (k:A ring)`; `laurent_field (k:A ring)`;
                   `laurent_qexpand (k:A ring) p`]
      FIELD_HOMOMORPHISM_IMP_MONOMORPHISM) THEN
    ASM_SIMP_TAC[LAURENT_FIELD] THEN
    MATCH_MP_TAC(TAUT `~p ==> p \/ q ==> q`) THEN
    DISCH_THEN(MP_TAC o SPEC `ring_1(laurent_field (k:A ring))`) THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_1 th]) THEN
    ASM_SIMP_TAC[RING_1; FIELD_NONTRIVIAL; LAURENT_FIELD];
    ALL_TAC] THEN
  REWRITE_TAC[x0_function_field_full] THEN
  ONCE_REWRITE_TAC[SUBFIELD_GENERATED_RESTRICT] THEN
  MP_TAC(ISPECL
   [`laurent_field (k:A ring)`; `laurent_field (k:A ring)`;
    `laurent_qexpand (k:A ring) p`;
    `ring_carrier(laurent_field k) INTER
     (IMAGE (laurent_const k) (ring_carrier k) UNION
      {x | ?e. ~(e = 0) /\ e divides m /\
               x = laurent_qexpand k e (modular_jq (k:A ring))})`]
   SUBFIELD_GENERATED_BY_MONOMORPHIC_IMAGE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[INTER_SUBSET] THEN
    ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED; LAURENT_FIELD];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC SUBFIELD_GENERATED_MONO THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_INTER; IN_UNION; IN_ELIM_THM] THEN
  X_GEN_TAC `x:((1->num)->A)#((1->num)->A)->bool` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  SUBGOAL_THEN `laurent_qexpand k p x IN ring_carrier(laurent_field (k:A ring))`
   (fun th -> REWRITE_TAC[th]) THENL
   [FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o
      REWRITE_RULE[ring_monomorphism; ring_homomorphism]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[IN_IMAGE] THEN STRIP_TAC THENL
   [DISJ1_TAC THEN EXISTS_TAC `x':A` THEN
    ASM_SIMP_TAC[LAURENT_QEXPAND_CONST];
    DISJ2_TAC THEN ASM_SIMP_TAC[LAURENT_QEXPAND_QEXPAND; MODULAR_JQ] THEN
    EXISTS_TAC `(p:num) * e` THEN ASM_REWRITE_TAC[MULT_EQ_0] THEN
    UNDISCH_TAC `(e:num) divides m` THEN CONV_TAC NUMBER_RULE]);;

(* -------------------------------------------------------------------------- *)
(* DELTA_SERIES_NONZERO: the q-expansion delta_series of the discriminant is  *)
(* nonzero: its coefficient at q^1 is 1 (DEDEKIND_ETA_UNIT_0,                 *)
(* RPOWSER_POW_COEFF_0).                                                      *)
(* -------------------------------------------------------------------------- *)
let DELTA_SERIES_NONZERO = prove
 (`~(delta_series = ring_0(laurent_field rational_field))`,
  MP_TAC(ISPECL [`rational_field`;
                 `\i:int. if &1 <= i
                          then rpowser_pow dedekind_eta_unit 24
                                 (num_of_int(i - &1))
                          else &0`; `&1:int`] LAURENT_OF) THEN
  REWRITE_TAC[GSYM delta_series; FIELD_RATIONAL_FIELD;
              RATIONAL_FIELD_CLAUSES; IN_ELIM_THM] THEN
  BETA_TAC THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[RATIONAL_NUM] THEN
      MESON_TAC[RATIONAL_INTEGER; RPOWSER_POW_INTEGER;
                DEDEKIND_ETA_UNIT_INTEGER];
      SIMP_TAC[GSYM INT_NOT_LE]];
    DISCH_THEN(MP_TAC o SPEC `&1:int` o CONJUNCT2)] THEN
  REWRITE_TAC[INT_LE_REFL; INT_SUB_REFL; NUM_OF_INT_OF_NUM] THEN
  SIMP_TAC[RPOWSER_POW_COEFF_0; DEDEKIND_ETA_UNIT_0] THEN
  DISCH_TAC THEN
  DISCH_THEN(MP_TAC o AP_TERM `laurent_coeff rational_field (&1:int)`) THEN
  ASM_SIMP_TAC[LRF_COEFF_0; FIELD_RATIONAL_FIELD; RATIONAL_FIELD_CLAUSES] THEN
  REAL_ARITH_TAC);;

(* -------------------------------------------------------------------------- *)
(* MODULAR_UNIT_SERIES_ONE: the unit series of level 1 is 1, as Delta(q^1) =  *)
(* Delta is nonzero.                                                          *)
(* -------------------------------------------------------------------------- *)
let MODULAR_UNIT_SERIES_ONE = prove
 (`modular_unit_series 1 = ring_1(laurent_field rational_field)`,
  REWRITE_TAC[modular_unit_series; delta_series_n] THEN
  SIMP_TAC[LAURENT_QEXPAND_1; FIELD_RATIONAL_FIELD;
           DELTA_SERIES_IN_CARRIER] THEN
  MATCH_MP_TAC FIELD_MUL_RINV THEN
  REWRITE_TAC[DELTA_SERIES_IN_CARRIER; DELTA_SERIES_NONZERO] THEN
  SIMP_TAC[LAURENT_FIELD; FIELD_RATIONAL_FIELD]);;

(* -------------------------------------------------------------------------- *)
(* MODULAR_UNIT_SERIES_MUL: for p and m nonzero the unit series u(n) = Delta  *)
(* / Delta(q^n) satisfies u(p m) = u(p) u(m)(q^p): the q-expansion by p of    *)
(* u(m) is Delta(q^p) / Delta(q^(p m)) (RING_HOMOMORPHISM_MUL,                *)
(* FIELD_HOMOMORPHISM_INV, LAURENT_QEXPAND_QEXPAND).                          *)
(* -------------------------------------------------------------------------- *)
let MODULAR_UNIT_SERIES_MUL = prove
 (`!p m. ~(p = 0) /\ ~(m = 0)
         ==> modular_unit_series (p * m) =
             ring_mul (laurent_field rational_field) (modular_unit_series p)
              (laurent_qexpand rational_field p (modular_unit_series m))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `field(laurent_field rational_field)` ASSUME_TAC THENL
   [SIMP_TAC[LAURENT_FIELD; FIELD_RATIONAL_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. ~(n = 0)
        ==> laurent_qexpand rational_field n delta_series IN
            ring_carrier(laurent_field rational_field) /\
            ~(laurent_qexpand rational_field n delta_series =
              ring_0(laurent_field rational_field))`
  ASSUME_TAC THENL
   [X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`rational_field`; `n:num`; `delta_series`]
      LAURENT_QEXPAND) THEN
    ASM_SIMP_TAC[FIELD_RATIONAL_FIELD; DELTA_SERIES_IN_CARRIER] THEN
    DISCH_THEN(K ALL_TAC) THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`rational_field`; `n:num`; `delta_series`;
                   `ring_0(laurent_field rational_field)`]
      LAURENT_QEXPAND_INJECTIVE) THEN
    ASM_SIMP_TAC[FIELD_RATIONAL_FIELD; DELTA_SERIES_IN_CARRIER;
                 DELTA_SERIES_NONZERO; RING_0] THEN
    MP_TAC(ISPECL [`rational_field`; `n:num`]
      RING_HOMOMORPHISM_LAURENT_QEXPAND) THEN
    ASM_SIMP_TAC[FIELD_RATIONAL_FIELD] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0 th]);
    ALL_TAC] THEN
  MP_TAC(ISPECL [`laurent_field rational_field`;
                 `laurent_field rational_field`;
                 `laurent_qexpand rational_field p`]
    FIELD_HOMOMORPHISM_INV) THEN
  MP_TAC(ISPECL [`laurent_field rational_field`;
                 `laurent_field rational_field`;
                 `laurent_qexpand rational_field p`] RING_HOMOMORPHISM_MUL) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_LAURENT_QEXPAND; FIELD_RATIONAL_FIELD] THEN
  REPEAT DISCH_TAC THEN
  REWRITE_TAC[modular_unit_series; delta_series_n] THEN
  ASM_SIMP_TAC[RING_INV; DELTA_SERIES_IN_CARRIER; LAURENT_QEXPAND_QEXPAND;
               FIELD_RATIONAL_FIELD] THEN
  SUBGOAL_THEN
   `!x y z. x IN ring_carrier(laurent_field rational_field) /\
            y IN ring_carrier(laurent_field rational_field) /\
            z IN ring_carrier(laurent_field rational_field) /\
            ~(y = ring_0(laurent_field rational_field))
            ==> ring_mul (laurent_field rational_field) x
                  (ring_inv (laurent_field rational_field) z) =
                ring_mul (laurent_field rational_field)
                 (ring_mul (laurent_field rational_field) x
                   (ring_inv (laurent_field rational_field) y))
                 (ring_mul (laurent_field rational_field) y
                   (ring_inv (laurent_field rational_field) z))`
  MATCH_MP_TAC THENL
   [REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_MUL; RING_INV] THEN
    AP_TERM_TAC THEN
    ASM_SIMP_TAC[RING_MUL_ASSOC; RING_INV; FIELD_MUL_LINV; RING_MUL_LID];
    ASM_SIMP_TAC[DELTA_SERIES_IN_CARRIER; MULT_EQ_0]]);;

(* -------------------------------------------------------------------------- *)
(* MODULAR_UNIT_SERIES_MEM_MODULAR_FUNCTION_FIELD_FULL: for n nonzero the     *)
(* unit series Delta / Delta(q^n) lies in the full modular function field     *)
(* x0_function_field_full rational_field n = Q(j(q^d) : d | n), by strong     *)
(* induction on n: n = 1 by MODULAR_UNIT_SERIES_ONE; else n = p m with p      *)
(* prime, u(p) lies in x0_function_field rational_field p                     *)
(* (MODULAR_UNIT_SERIES_MEM_MODULAR_FUNCTION_FIELD), inside the full field of *)
(* level p and so of level n, and u(m)(q^p) lies in the full field of level m *)
(* p by the induction hypothesis and X0_FUNCTION_FIELD_FULL_QEXPAND_SUBSET    *)
(* (MODULAR_UNIT_SERIES_MUL).                                                 *)
(* -------------------------------------------------------------------------- *)
let MODULAR_UNIT_SERIES_MEM_MODULAR_FUNCTION_FIELD_FULL = prove
 (`!n. ~(n = 0)
       ==> modular_unit_series n IN
           ring_carrier(x0_function_field_full rational_field n)`,
  SUBGOAL_THEN
   `!n. ring_carrier(x0_function_field_full rational_field n) subring_of
        laurent_field rational_field`
  (LABEL_TAC "sr") THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`rational_field`; `n:num`] X0_FULL_SUBFIELD) THEN
    SIMP_TAC[FIELD_RATIONAL_FIELD; subfield_of];
    ALL_TAC] THEN
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `n:num` THEN
  DISCH_THEN(LABEL_TAC "ih") THEN DISCH_TAC THEN
  ASM_CASES_TAC `n = 1` THENL
   [ASM_REWRITE_TAC[MODULAR_UNIT_SERIES_ONE] THEN
    USE_THEN "sr" (MP_TAC o SPEC `1:num`) THEN SIMP_TAC[subring_of];
    ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `p:num` STRIP_ASSUME_TAC o
    MATCH_MP PRIME_FACTOR) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `m:num` SUBST_ALL_TAC o
    REWRITE_RULE[divides]) THEN
  SUBGOAL_THEN `~(p = 0) /\ ~(m = 0)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[MULT_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN `1 < p` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[MODULAR_UNIT_SERIES_MUL] THEN
  USE_THEN "sr" (MATCH_MP_TAC o last o CONJUNCTS o
    REWRITE_RULE[subring_of] o SPEC `(p:num) * m`) THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN
     `modular_unit_series p IN
      ring_carrier(x0_function_field rational_field p)`
    MP_TAC THENL
     [ASM_SIMP_TAC[MODULAR_UNIT_SERIES_MEM_MODULAR_FUNCTION_FIELD];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`rational_field`; `p:num`]
      X0_FUNCTION_FIELD_SUBSET_FULL) THEN
    MP_TAC(ISPECL [`rational_field`; `p:num`; `(p:num) * m`]
      X0_FUNCTION_FIELD_FULL_MONO) THEN
    ASM_SIMP_TAC[FIELD_RATIONAL_FIELD; DIVIDES_RMUL; DIVIDES_REFL] THEN
    SET_TAC[];
    MP_TAC(ISPECL [`rational_field`; `m:num`; `p:num`]
      X0_FUNCTION_FIELD_FULL_QEXPAND_SUBSET) THEN
    ASM_SIMP_TAC[FIELD_RATIONAL_FIELD] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o SPEC `modular_unit_series m`) THEN
    REWRITE_TAC[ARITH_RULE `(m:num) * p = p * m`] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    USE_THEN "ih" (MATCH_MP_TAC o REWRITE_RULE[IMP_IMP]) THEN
    ASM_REWRITE_TAC[ARITH_RULE `(m:num) < p * m <=> 1 * m < p * m`;
                    LT_MULT_RCANCEL]]);;

the_interface := modcurve_unitseriesfull_saved_interface;;
