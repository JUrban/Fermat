(* ========================================================================== *)
(* Separability of the two degeneracy maps of the modular function fields     *)
(* over any field k with q prime and nonzero in k: x0_function_field k N =    *)
(* k(j, j(q^N)) into the roof k(j, j(q^N), j(q^q), j(q^(N q))) inside k((q)), *)
(* along the inclusion and along the q-expansion by q, without any            *)
(* separability hypothesis on the modular polynomial; and the descent of the  *)
(* Hecke correspondence on divisors of x0_function_field k N to degree-0      *)
(* divisor classes (degree 0 and principal divisors are preserved), with the  *)
(* three facts in one statement. The finiteness inputs are                    *)
(* FLT/modcurve_heckecfinite.ml. No new constants.                            *)
(* ========================================================================== *)
(* Pruned for this repository: 6 of the 8 theorems of this file are kept.    *)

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
needs "FLT/modcurve_mazurff.ml";;
needs "FLT/curvefundid.ml";;
needs "FLT/curvenorm.ml";;
needs "FLT/curvepushpull.ml";;
needs "FLT/modcurve_jqnsep.ml";;
needs "FLT/modcurve_heckecfinite.ml";;

let modcurve_heckecfibre_saved_interface = !the_interface;;
prioritize_num();;

(* -------------------------------------------------------------------------- *)
(* SEPARABLE_EXTENSION_SUBFIELD_GENERATED_SEPARABLE_GENS: if the subfield     *)
(* generated by u lies between the subfields generated by t and by t together *)
(* with a finite set b of elements separable over the first, then it is a     *)
(* separable extension of it (SEPARABLE_EXTENSION_GENERATED_BY_SEPARABLE).    *)
(* -------------------------------------------------------------------------- *)
let SEPARABLE_EXTENSION_SUBFIELD_GENERATED_SEPARABLE_GENS = prove
 (`!(r:A ring) t u b.
     field r /\
     ring_carrier(subfield_generated r t) SUBSET
     ring_carrier(subfield_generated r u) /\
     u SUBSET ring_carrier(subfield_generated r t) UNION b /\
     b SUBSET ring_carrier(subfield_generated r u) /\ FINITE b /\
     (!x. x IN b ==> separable_element (subfield_generated r t,r) I x)
     ==> separable_extension
          (subfield_generated r t,subfield_generated r u) I`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!x:A. x IN b ==> algebraic_over (subfield_generated r t,r) I x`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[SEPARABLE_ELEMENT_IMP_ALGEBRAIC; FIELD_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated r (t:A->bool)`; `r:A ring`;
                 `b:A->bool`]
    FINITE_FINITELY_GENERATED_ALGEBRAIC_EXTENSION) THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated r (t:A->bool)`; `r:A ring`;
                 `b:A->bool`] SEPARABLE_EXTENSION_GENERATED_BY_SEPARABLE) THEN
  ASM_REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED; IMAGE_I] THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `subring_generated r (ring_carrier(subfield_generated r t) UNION b) =
    subfield_generated r (u:A->bool)`
   (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASM_REWRITE_TAC[]) THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [finite_extension]) THEN
  REWRITE_TAC[field_extension] THEN STRIP_TAC THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP SUBRING_EQ_SUBFIELD_GENERATED) THEN
  MATCH_MP_TAC SUBFIELD_GENERATED_SUBSET_EQ THEN
  ASM_REWRITE_TAC[UNION_SUBSET] THEN
  MATCH_MP_TAC SUBSET_TRANS THEN
  EXISTS_TAC `ring_carrier(subfield_generated r t) UNION (b:A->bool)` THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC
      SUBFIELD_GENERATED_SUBSET_CARRIER_SUBSET THEN
  REWRITE_TAC[UNION_SUBSET; RING_CARRIER_SUBFIELD_GENERATED_SUBSET] THEN
  ASM_MESON_TAC[SUBSET_TRANS; RING_CARRIER_SUBFIELD_GENERATED_SUBSET]);;

(* -------------------------------------------------------------------------- *)
(* SEPARABLE_EXTENSION_SUBFIELD_GENERATED_HOMOMORPHISM_SEPARABLE_GENS: the    *)
(* same along a ring endomorphism f of the field r, with the subfield         *)
(* generated by the image of s in place of the one generated by t: f is an    *)
(* isomorphism onto it (SUBFIELD_GENERATED_BY_MONOMORPHIC_IMAGE,              *)
(* SEPARABLE_EXTENSION_ISOMORPHISM, SEPARABLE_EXTENSION_TRANS).               *)
(* -------------------------------------------------------------------------- *)
let SEPARABLE_EXTENSION_SUBFIELD_GENERATED_HOMOMORPHISM_SEPARABLE_GENS = prove
 (`!(r:A ring) f s u b.
     field r /\ ring_homomorphism(r,r) f /\ s SUBSET ring_carrier r /\
     ring_carrier(subfield_generated r (IMAGE f s)) SUBSET
     ring_carrier(subfield_generated r u) /\
     u SUBSET ring_carrier(subfield_generated r (IMAGE f s)) UNION b /\
     b SUBSET ring_carrier(subfield_generated r u) /\ FINITE b /\
     (!x. x IN b
          ==> separable_element (subfield_generated r (IMAGE f s),r) I x)
     ==> separable_extension
          (subfield_generated r s,subfield_generated r u) f`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_monomorphism(r:A ring,r) f` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `r:A ring`; `f:A->A`]
      FIELD_HOMOMORPHISM_IMP_MONOMORPHISM) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC(TAUT `~p ==> p \/ q ==> q`) THEN
    DISCH_THEN(MP_TAC o SPEC `ring_1 (r:A ring)`) THEN REWRITE_TAC[RING_1] THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_1 th]) THEN
    ASM_MESON_TAC[FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier(subfield_generated r (IMAGE (f:A->A) s)) =
    IMAGE f (ring_carrier(subfield_generated r s))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBFIELD_GENERATED_BY_MONOMORPHIC_IMAGE THEN
    ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A->A`; `I:A->A`; `subfield_generated r (s:A->bool)`;
                 `subfield_generated r (IMAGE (f:A->A) s)`;
                 `subfield_generated r (u:A->bool)`]
    SEPARABLE_EXTENSION_TRANS) THEN
  REWRITE_TAC[I_O_ID] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC SEPARABLE_EXTENSION_ISOMORPHISM THEN
    ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED; RING_ISOMORPHISM_MONOMORPHISM] THEN
    SUBGOAL_THEN `ring_homomorphism(subfield_generated r s,r:A ring) f`
    MP_TAC THENL
     [ASM_SIMP_TAC[RING_HOMOMORPHISM_FROM_SUBFIELD_GENERATED]; ALL_TAC] THEN
    REWRITE_TAC[ring_monomorphism; ring_homomorphism;
                CONJUNCT2 SUBFIELD_GENERATED] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[SUBSET_REFL] THEN
    UNDISCH_TAC `ring_monomorphism(r:A ring,r) f` THEN
    REWRITE_TAC[ring_monomorphism] THEN
    MP_TAC(ISPECL [`r:A ring`; `s:A->bool`]
      RING_CARRIER_SUBFIELD_GENERATED_SUBSET) THEN
    SET_TAC[];
    MATCH_MP_TAC SEPARABLE_EXTENSION_SUBFIELD_GENERATED_SEPARABLE_GENS THEN
    EXISTS_TAC `b:A->bool` THEN ASM_REWRITE_TAC[]]);;

(* -------------------------------------------------------------------------- *)
(* SEPARABLE_ELEMENT_ROOT_OF_SEPARABLE_POLY: a root of a separable polynomial *)
(* is a separable element (its minimal polynomial divides the polynomial:     *)
(* MINIMAL_POLYNOMIAL_DIVIDES, POLY_SEPARABLE_DIVISOR).                       *)
(* -------------------------------------------------------------------------- *)
let SEPARABLE_ELEMENT_ROOT_OF_SEPARABLE_POLY = prove
 (`!(h:A->B) k l p x.
     field_extension (k,l) h /\ p IN ring_carrier(poly_ring k (:1)) /\
     poly_separable k p /\ x IN ring_carrier l /\
     poly_extend (k,l) h (\v:1. x) p = ring_0 l
     ==> separable_element (k,l) h x`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[field_extension]; ALL_TAC] THEN
  SUBGOAL_THEN `~(p = ring_0(poly_ring (k:A ring) (:1)))` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `poly_separable (k:A ring) (ring_0 (poly_ring k (:1)))` THEN
    REWRITE_TAC[poly_separable; RING_COPRIME_0] THEN
    SUBGOAL_THEN `poly_deriv (k:A ring) (ring_0 (poly_ring k (:1))) =
                  ring_0(poly_ring k (:1))` SUBST1_TAC THENL
     [REWRITE_TAC[POLY_RING_CLAUSES; POLY_DERIV_0]; ALL_TAC] THEN
    REWRITE_TAC[RING_UNIT_0; TRIVIAL_POLY_RING] THEN
    ASM_MESON_TAC[FIELD_IMP_NONTRIVIAL_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN `algebraic_over (k,l) (h:A->B) x` ASSUME_TAC THENL
   [REWRITE_TAC[algebraic_over] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[separable_element] THEN
  MATCH_MP_TAC POLY_SEPARABLE_DIVISOR THEN
  EXISTS_TAC `p:(1->num)->A` THEN
  ASM_SIMP_TAC[MINIMAL_POLYNOMIAL; MINIMAL_POLYNOMIAL_DIVIDES]);;

(* -------------------------------------------------------------------------- *)
(* SEPARABLE_ALONG_HECKE_ALPHA_C: over any field k, for N nonzero and q prime *)
(* and nonzero in k, the roof field k(j, j(q^N), j(q^q), j(q^(N q))) inside   *)
(* k((q)) is a separable extension of x0_function_field k N = k(j, j(q^N))    *)
(* along the inclusion: j(q^q) is separable over k(j)                         *)
(* (MODULAR_JQN_SEPARABLE_OF_MODULAR_POLYNOMIAL_DATA) and j(q^(N q)) over     *)
(* k(j(q^N)) by its image under the q-expansion by N.                         *)
(* -------------------------------------------------------------------------- *)
let SEPARABLE_ALONG_HECKE_ALPHA_C = prove
 (`!(k:A ring) (N:num) (q:num).
     field k /\ ~(N = 0) /\ prime q /\ ~(ring_of_num k q = ring_0 k)
     ==> separable_extension
          (x0_function_field k N,
           subfield_generated (laurent_field k)
            (IMAGE (laurent_const k) (ring_carrier k) UNION
             {modular_jq k, laurent_qexpand k N (modular_jq k),
              laurent_qexpand k q (modular_jq k),
              laurent_qexpand k (N * q) (modular_jq k)}))
          I`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[x0_function_field] THEN
  SUBGOAL_THEN `~(q = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  MP_TAC(ISPEC `k:A ring` LAURENT_FIELD) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPEC `k:A ring` MODULAR_JQ) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `IMAGE (laurent_const k) (ring_carrier k) SUBSET
    ring_carrier(laurent_field (k:A ring))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE; LAURENT_CONST]; ALL_TAC] THEN
  MP_TAC(SPEC `q:num` EXISTS_MODULAR_POLYNOMIAL_DATA_EVAL_SYMM) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`c:num->num->int`; `m:num`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`; `c:num->num->int`; `m:num`]
    MODULAR_JQN_SEPARABLE_OF_MODULAR_POLYNOMIAL_DATA) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`laurent_qexpand (k:A ring) N`; `laurent_field (k:A ring)`;
    `laurent_field (k:A ring)`;
    `modular_jq (k:A ring) INSERT IMAGE (laurent_const k) (ring_carrier k)`;
    `laurent_qexpand (k:A ring) q (modular_jq k)`]
   SEPARABLE_ELEMENT_SUBFIELD_GENERATED_MONOMORPHIC_IMAGE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[LAURENT_QEXPAND; INSERT_SUBSET] THEN
    MP_TAC(ISPECL [`laurent_field (k:A ring)`; `laurent_field (k:A ring)`;
                   `laurent_qexpand (k:A ring) N`]
      FIELD_HOMOMORPHISM_IMP_MONOMORPHISM) THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_LAURENT_QEXPAND] THEN
    DISCH_THEN(DISJ_CASES_THEN MP_TAC) THEN REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `ring_1 (laurent_field (k:A ring))`) THEN
    MP_TAC(ISPECL [`laurent_field (k:A ring)`; `laurent_field (k:A ring)`;
                   `laurent_qexpand (k:A ring) N`] RING_HOMOMORPHISM_1) THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_LAURENT_QEXPAND; RING_1] THEN
    DISCH_THEN SUBST1_TAC THEN
    ASM_SMT_TAC[FIELD_NONTRIVIAL; trivial_ring; RING_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (laurent_qexpand (k:A ring) N)
      (modular_jq k INSERT IMAGE (laurent_const k) (ring_carrier k)) =
    laurent_qexpand k N (modular_jq k) INSERT
    IMAGE (laurent_const k) (ring_carrier k) /\
    laurent_qexpand k N (laurent_qexpand k q (modular_jq k)) =
    laurent_qexpand k ((N:num) * q) (modular_jq k)`
  (fun th -> REWRITE_TAC[th]) THENL
   [ASM_SIMP_TAC[LAURENT_QEXPAND_QEXPAND] THEN
    REWRITE_TAC[IMAGE_CLAUSES; GSYM IMAGE_o] THEN AP_TERM_TAC THEN
    MATCH_MP_TAC IMAGE_EQ THEN ASM_SIMP_TAC[o_THM; LAURENT_QEXPAND_CONST];
    DISCH_TAC] THEN
  ABBREV_TAC
   `t = IMAGE (laurent_const k) (ring_carrier k) UNION
        {modular_jq (k:A ring), laurent_qexpand k N (modular_jq k)}` THEN
  SUBGOAL_THEN `t SUBSET ring_carrier(laurent_field (k:A ring))`
  ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN
    ASM_SIMP_TAC[UNION_SUBSET; INSERT_SUBSET; EMPTY_SUBSET; LAURENT_QEXPAND];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `separable_element (subfield_generated (laurent_field (k:A ring)) t,
                       laurent_field k) I
      (laurent_qexpand k q (modular_jq k)) /\
    separable_element (subfield_generated (laurent_field (k:A ring)) t,
                       laurent_field k) I
      (laurent_qexpand k ((N:num) * q) (modular_jq k))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC SEPARABLE_ELEMENT_SUBFIELD_GENERATED_MONO THENL
     [EXISTS_TAC
       `modular_jq (k:A ring) INSERT IMAGE (laurent_const k) (ring_carrier k)`;
      EXISTS_TAC
       `laurent_qexpand (k:A ring) N (modular_jq k) INSERT
        IMAGE (laurent_const k) (ring_carrier k)`] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SUBFIELD_GENERATED_MONO THEN
    EXPAND_TAC "t" THEN SET_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC SEPARABLE_EXTENSION_SUBFIELD_GENERATED_SEPARABLE_GENS THEN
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
    ASM_REWRITE_TAC[]]);;

(* -------------------------------------------------------------------------- *)
(* MODULAR_JQ_SEPARABLE_OVER_JQN_OF_PRIME: for q prime and nonzero in k, j is *)
(* separable over k(j(q^q)): it is a root of Phi(j(q^q), Y), the image under  *)
(* the q-expansion by q of the separable slice Phi(j, Y) over k(j)            *)
(* (MODULAR_JQN_SLICE_SEPARABLE, POLY_SEPARABLE_MONOMORPHIC_IMAGE through     *)
(* SEPARABLE_ELEMENT_ROOT_OF_SEPARABLE_POLY), by the symmetry of the modular  *)
(* polynomial (MODULAR_POLYNOMIAL_DATA_COEFF_SWAP).                           *)
(* -------------------------------------------------------------------------- *)
let MODULAR_JQ_SEPARABLE_OVER_JQN_OF_PRIME = prove
 (`!(k:A ring) q.
     field k /\ prime q /\ ~(ring_of_num k q = ring_0 k)
     ==> separable_element
          (subfield_generated (laurent_field k)
            (laurent_qexpand k q (modular_jq k) INSERT
             IMAGE (laurent_const k) (ring_carrier k)),
           laurent_field k) I (modular_jq k)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(q = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  MP_TAC(ISPEC `k:A ring` LAURENT_FIELD) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPEC `k:A ring` MODULAR_JQ) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `IMAGE (laurent_const k) (ring_carrier k) SUBSET
    ring_carrier(laurent_field (k:A ring))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE; LAURENT_CONST]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_monomorphism(laurent_field k,laurent_field k)
      (laurent_qexpand (k:A ring) q)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`laurent_field (k:A ring)`; `laurent_field (k:A ring)`;
                   `laurent_qexpand (k:A ring) q`]
      FIELD_HOMOMORPHISM_IMP_MONOMORPHISM) THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_LAURENT_QEXPAND] THEN
    DISCH_THEN(DISJ_CASES_THEN MP_TAC) THEN REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `ring_1 (laurent_field (k:A ring))`) THEN
    MP_TAC(ISPECL [`laurent_field (k:A ring)`; `laurent_field (k:A ring)`;
                   `laurent_qexpand (k:A ring) q`] RING_HOMOMORPHISM_1) THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_LAURENT_QEXPAND; RING_1] THEN
    DISCH_THEN SUBST1_TAC THEN
    ASM_MESON_TAC[FIELD_NONTRIVIAL; trivial_ring; RING_1];
    ALL_TAC] THEN
  MP_TAC(SPEC `q:num` EXISTS_MODULAR_POLYNOMIAL_DATA_EVAL_SYMM) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`c:num->num->int`; `m:num`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `dedekind_psi q <= m` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM NOT_LT] THEN DISCH_TAC THEN
    UNDISCH_TAC
     `!b. (c:num->num->int) (dedekind_psi q) b = if b = 0 then &1 else &0` THEN
    DISCH_THEN(MP_TAC o SPEC `0:num`) THEN REWRITE_TAC[] THEN
    ASM_SIMP_TAC[] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`; `c:num->num->int`; `m:num`]
    MODULAR_JQN_SLICE_SEPARABLE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC
   `s0 = modular_jq (k:A ring) INSERT
         IMAGE (laurent_const k) (ring_carrier k)` THEN
  SUBGOAL_THEN `s0 SUBSET ring_carrier(laurent_field (k:A ring))`
  ASSUME_TAC THENL
   [EXPAND_TAC "s0" THEN ASM_REWRITE_TAC[INSERT_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (laurent_qexpand (k:A ring) q) s0 =
    laurent_qexpand k q (modular_jq k) INSERT
    IMAGE (laurent_const k) (ring_carrier k)`
  (SUBST1_TAC o SYM) THENL
   [EXPAND_TAC "s0" THEN
    REWRITE_TAC[IMAGE_CLAUSES; GSYM IMAGE_o] THEN AP_TERM_TAC THEN
    MATCH_MP_TAC IMAGE_EQ THEN ASM_SIMP_TAC[o_THM; LAURENT_QEXPAND_CONST];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `field_extension (subfield_generated (laurent_field k) s0,laurent_field k)
      (laurent_qexpand (k:A ring) q)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FIELD_EXTENSION_FROM_SUBFIELD_GENERATED THEN
    ASM_REWRITE_TAC[field_extension];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `separable_element (subfield_generated (laurent_field k) s0,laurent_field k)
      (laurent_qexpand (k:A ring) q) (modular_jq k)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SEPARABLE_ELEMENT_ROOT_OF_SEPARABLE_POLY THEN
    EXISTS_TAC
     `\v:1->num. ring_sum (laurent_field k) (0..m)
        (\b. ring_mul (laurent_field k)
              (laurent_const k (ring_of_int k ((c:num->num->int) (v one) b)))
              (ring_pow (laurent_field k) (modular_jq (k:A ring)) b))` THEN
    ASM_REWRITE_TAC[] THEN
    W(fun (asl,w) -> MP_TAC(PART_MATCH (lhand o rand) POLY_EXTEND_EVALUATE
      (lhand w))) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[GSYM poly_eval] THEN
    MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `laurent_qexpand (k:A ring) q`;
                   `c:num->num->int`; `m:num`; `modular_jq (k:A ring)`]
      LAURENT_ZPOLY2_SLICE_HOMOMORPHISM) THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_LAURENT_QEXPAND] THEN
    DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `c:num->num->int`; `m:num`; `dedekind_psi q`;
                   `laurent_qexpand k q (modular_jq (k:A ring))`]
      LAURENT_ZPOLY2_SLICE) THEN
    ASM_SIMP_TAC[LAURENT_QEXPAND] THEN DISCH_THEN(K ALL_TAC) THEN
    MP_TAC(ISPECL [`k:A ring`; `c:num->num->int`; `m:num`;
                   `laurent_qexpand k q (modular_jq (k:A ring))`;
                   `modular_jq (k:A ring)`]
      LAURENT_ZPOLY2_SWAP_OF_COEFF_SWAP) THEN
    ASM_SIMP_TAC[LAURENT_QEXPAND] THEN ANTS_TAC THENL
     [MATCH_MP_TAC MODULAR_POLYNOMIAL_DATA_COEFF_SWAP THEN
      MAP_EVERY EXISTS_TAC [`q:num`; `m:num`] THEN ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN ARITH_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `c:num->num->int`; `m:num`; `q:num`; `1`]
      MODULAR_JQ_PHI_QEXPAND) THEN
    ASM_SIMP_TAC[LAURENT_QEXPAND_1; MULT_CLAUSES; ARITH_EQ];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`laurent_qexpand (k:A ring) q`; `I:(((1->num)->A)#((1->num)->A)->bool)->
      (((1->num)->A)#((1->num)->A)->bool)`;
    `subfield_generated (laurent_field (k:A ring)) s0`;
    `subfield_generated (laurent_field (k:A ring))
       (IMAGE (laurent_qexpand k q) s0)`;
    `laurent_field (k:A ring)`; `modular_jq (k:A ring)`]
   SEPARABLE_ELEMENT_INTERMEDIATE) THEN
  REWRITE_TAC[I_O_ID] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED] THEN
  MATCH_MP_TAC FIELD_EXTENSION_INTO_INTERMEDIATE THEN
  EXISTS_TAC `laurent_field (k:A ring)` THEN
  ASM_REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED] THEN
  MP_TAC(ISPECL [`laurent_field (k:A ring)`; `laurent_field (k:A ring)`;
                 `laurent_qexpand (k:A ring) q`;
                 `s0:(((1->num)->A)#((1->num)->A)->bool)->bool`]
    SUBFIELD_GENERATED_BY_MONOMORPHIC_IMAGE) THEN
  ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED; SUBSET_REFL]);;

(* -------------------------------------------------------------------------- *)
(* SEPARABLE_ALONG_HECKE_BETA_C: for q prime and nonzero in k the same roof   *)
(* is a separable extension of x0_function_field k N along the q-expansion by *)
(* q, whose image is k(j(q^q), j(q^(N q))): j and j(q^N) are separable over   *)
(* it (MODULAR_JQ_SEPARABLE_OVER_JQN_OF_PRIME and its image under the         *)
(* q-expansion by N).                                                         *)
(* -------------------------------------------------------------------------- *)
let SEPARABLE_ALONG_HECKE_BETA_C = prove
 (`!(k:A ring) (N:num) (q:num).
     field k /\ ~(N = 0) /\ prime q /\ ~(ring_of_num k q = ring_0 k)
     ==> separable_extension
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
  MP_TAC(ISPEC `k:A ring` LAURENT_FIELD) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPEC `k:A ring` MODULAR_JQ) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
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
  SUBGOAL_THEN `IMAGE (laurent_const k) (ring_carrier (k:A ring)) SUBSET tq`
  ASSUME_TAC THENL
   [EXPAND_TAC "tq" THEN REWRITE_TAC[SUBSET_UNION]; ALL_TAC] THEN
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
   `!d. ~(d = 0)
        ==> ring_monomorphism(laurent_field k,laurent_field k)
              (laurent_qexpand (k:A ring) d)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`laurent_field (k:A ring)`; `laurent_field (k:A ring)`;
                   `laurent_qexpand (k:A ring) d`]
      FIELD_HOMOMORPHISM_IMP_MONOMORPHISM) THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_LAURENT_QEXPAND] THEN
    DISCH_THEN(DISJ_CASES_THEN MP_TAC) THEN REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `ring_1 (laurent_field (k:A ring))`) THEN
    MP_TAC(ISPECL [`laurent_field (k:A ring)`; `laurent_field (k:A ring)`;
                   `laurent_qexpand (k:A ring) d`] RING_HOMOMORPHISM_1) THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_LAURENT_QEXPAND; RING_1] THEN
    DISCH_THEN SUBST1_TAC THEN
    ASM_SMT_TAC[FIELD_NONTRIVIAL; trivial_ring; RING_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier(subfield_generated (laurent_field (k:A ring))
      (laurent_qexpand k q (modular_jq k) INSERT
       IMAGE (laurent_const k) (ring_carrier k))) SUBSET
    ring_carrier(subfield_generated (laurent_field k) tq) /\
    ring_carrier(subfield_generated (laurent_field (k:A ring))
      (laurent_qexpand k ((N:num) * q) (modular_jq k) INSERT
       IMAGE (laurent_const k) (ring_carrier k))) SUBSET
    ring_carrier(subfield_generated (laurent_field k) tq)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC SUBFIELD_GENERATED_MONO THEN
    ASM_REWRITE_TAC[INSERT_SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`]
    MODULAR_JQ_SEPARABLE_OVER_JQN_OF_PRIME) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `IMAGE (laurent_qexpand (k:A ring) N)
      (laurent_qexpand k q (modular_jq k) INSERT
       IMAGE (laurent_const k) (ring_carrier k)) =
    laurent_qexpand k ((N:num) * q) (modular_jq k) INSERT
    IMAGE (laurent_const k) (ring_carrier k)`
  ASSUME_TAC THENL
   [REWRITE_TAC[IMAGE_CLAUSES] THEN
    ASM_SIMP_TAC[LAURENT_QEXPAND_QEXPAND; MODULAR_JQ] THEN
    AP_TERM_TAC THEN REWRITE_TAC[GSYM IMAGE_o] THEN
    MATCH_MP_TAC IMAGE_EQ THEN ASM_SIMP_TAC[o_THM; LAURENT_QEXPAND_CONST];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `separable_element (subfield_generated (laurent_field k) tq,
                       laurent_field k) I (modular_jq (k:A ring)) /\
    separable_element (subfield_generated (laurent_field k) tq,
                       laurent_field k) I
      (laurent_qexpand k N (modular_jq (k:A ring)))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC SEPARABLE_ELEMENT_SUBFIELD_GENERATED_MONO THENL
     [EXISTS_TAC
       `laurent_qexpand (k:A ring) q (modular_jq k) INSERT
        IMAGE (laurent_const k) (ring_carrier k)` THEN
      ASM_REWRITE_TAC[];
      EXISTS_TAC
       `laurent_qexpand (k:A ring) ((N:num) * q) (modular_jq k) INSERT
        IMAGE (laurent_const k) (ring_carrier k)` THEN
      ASM_REWRITE_TAC[]] THEN
    MP_TAC(ISPECL
     [`laurent_qexpand (k:A ring) N`; `laurent_field (k:A ring)`;
      `laurent_field (k:A ring)`;
      `laurent_qexpand (k:A ring) q (modular_jq k) INSERT
       IMAGE (laurent_const k) (ring_carrier k)`;
      `modular_jq (k:A ring)`]
     SEPARABLE_ELEMENT_SUBFIELD_GENERATED_MONOMORPHIC_IMAGE) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[LAURENT_QEXPAND; INSERT_SUBSET; MODULAR_JQ] THEN
      MATCH_MP_TAC SUBSET_TRANS THEN
      EXISTS_TAC `t:(((1->num)->A)#((1->num)->A)->bool)->bool` THEN
      ASM_REWRITE_TAC[] THEN EXPAND_TAC "t" THEN REWRITE_TAC[SUBSET_UNION];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC
   SEPARABLE_EXTENSION_SUBFIELD_GENERATED_HOMOMORPHISM_SEPARABLE_GENS THEN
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
    ASM_REWRITE_TAC[]]);;

(* -------------------------------------------------------------------------- *)
(* HECKE_INPUTS_FIBRE_OF_SEPARABLE_PHI_MAP: the Hecke inputs on the fibre     *)
(* over any field k with q prime and nonzero in k: the roof is a finite       *)
(* extension of x0_function_field k N along the q-expansion by q and along    *)
(* the inclusion (FINITE_ALONG_HECKE_BETA_C, FINITE_ALONG_HECKE_ALPHA_C), and *)
(* the Hecke correspondence on divisors preserves degree 0 and principal      *)
(* divisors (HECKE_DIV_FIBRE_DESCENDS_OF_SEPARABLE_PHI_MAP).                 *)
(* -------------------------------------------------------------------------- *)

the_interface := modcurve_heckecfibre_saved_interface;;
