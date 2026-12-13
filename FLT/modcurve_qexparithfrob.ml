(* ========================================================================= *)
(* The arithmetic Frobenius of the q-expansion function fields. For a        *)
(* perfect field k of prime characteristic p and a set G of matrices,        *)
(* qexp_arith_frob_c k p G is the coefficientwise p-th power on              *)
(* qexp_function_field_c k G (FLT/modcurve_x1.ml) paired with the p-th       *)
(* power on k, an element of the semilinear group curve_semilinear_group     *)
(* (k,qexp_function_field_c k G) (laurent_const k) of FLT/curvegalois.ml     *)
(* (QEXP_ARITH_FROB_C_SEMILINEAR, from                                       *)
(* RING_AUTOMORPHISM_QEXP_FUNCTION_FIELD_C_COEFFMAP_FROBENIUS of             *)
(* FLT/modcurve_qexpfrobplace.ml). The q-expansion endomorphism x(q) ->      *)
(* x(q^p) (laurent_qexpand k p) is the p-th power of the inverse of          *)
(* qexp_arith_frob_c k p G (LAURENT_QEXPAND_COEFFMAP_FROBENIUS: x(q^p) of    *)
(* the coefficientwise p-th power of y is y^p). Over equal fields            *)
(* qexp_arith_frob_c agrees with arith_frob_c of                             *)
(* FLT/modcurve_frobplaces.ml.                                               *)
(* ========================================================================= *)
(* Pruned for this repository: 2 of the 4 theorems of this file are kept.    *)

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
needs "FLT/modcurve_qexpfrobplace.ml";;
type_invention_error := true;;

let modcurve_qexparithfrob_saved_interface = !the_interface;;

prioritize_num();;

(* The arithmetic Frobenius of qexp_function_field_c k G: the                *)
(* coefficientwise p-th power on the field (the identity off it) paired      *)
(* with the p-th power on k (the identity off it).                           *)
let qexp_arith_frob_c = new_definition
 `qexp_arith_frob_c (k:A ring) (p:num) (G:mat2->bool) =
        ((\x. if x IN ring_carrier(qexp_function_field_c k G)
              then laurent_coeffmap (k,k) (\c. ring_pow k c p) x else x),
         (\c. if c IN ring_carrier k then ring_pow k c p else c))`;;

(* Over a perfect field k of characteristic p it is a semilinear             *)
(* automorphism of qexp_function_field_c k G over k (local copy:             *)
(* RING_AUTOMORPHISM_RESTRICT of FLT/localfield_galois.ml, outside the       *)
(* closure).                                                                 *)
let QEXP_ARITH_FROB_C_SEMILINEAR =
  let RING_AUTOMORPHISM_RESTRICT = prove
   (`!r (f:A->A).
          ring_automorphism r f
          ==> (\x. if x IN ring_carrier r then f x else x) permutes
              ring_carrier r /\
              ring_automorphism r (\x. if x IN ring_carrier r then f x else x)`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
     [ALL_TAC;
      MATCH_MP_TAC RING_AUTOMORPHISM_EQ THEN EXISTS_TAC `f:A->A` THEN
      ASM_SIMP_TAC[]] THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_automorphism]) THEN
    REWRITE_TAC[ring_isomorphism; ring_isomorphisms] THEN
    DISCH_THEN(X_CHOOSE_THEN `g:A->A` STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC PERMUTES_BIJECTIONS THEN
    EXISTS_TAC `\x. if x IN ring_carrier r then (g:A->A) x else x` THEN
    REWRITE_TAC[] THEN
    MAP_EVERY (fun t -> ASSUME_TAC(MATCH_MP
       (REWRITE_RULE[IMP_CONJ] RING_HOMOMORPHISM_IN_CARRIER) (ASSUME t)))
     [`ring_homomorphism(r,r) (f:A->A)`; `ring_homomorphism(r,r) (g:A->A)`] THEN
    REPEAT CONJ_TAC THEN GEN_TAC THEN
    REPEAT(COND_CASES_TAC THEN ASM_SIMP_TAC[]) THEN ASM_MESON_TAC[]) in
  prove
 (`!(k:A ring) (G:mat2->bool) p.
        perfect_field k /\ prime p /\ ring_char k = p
        ==> qexp_arith_frob_c k p G IN
            group_carrier(curve_semilinear_group
                           (k,qexp_function_field_c k G) (laurent_const k))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[perfect_field]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_automorphism k (\c:A. ring_pow k c p)` ASSUME_TAC THENL
   [MP_TAC(ISPEC `k:A ring` PERFECT_FIELD_EQ_FROBENIUS_AUTOMORPHISM) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(k,k) (\c:A. ring_pow k c p)`
  ASSUME_TAC THENL
   [MP_TAC(ISPEC `k:A ring` RING_ENDOMORPHISM_FROBENIUS) THEN
    ASM_REWRITE_TAC[ring_endomorphism];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `G:mat2->bool`]
    RING_AUTOMORPHISM_QEXP_FUNCTION_FIELD_C_COEFFMAP_FROBENIUS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(BETA_RULE(ISPECL [`k:A ring`; `\c:A. ring_pow k c p`]
    RING_AUTOMORPHISM_RESTRICT)) THEN
  MP_TAC(ISPECL [`qexp_function_field_c (k:A ring) G`;
                 `laurent_coeffmap (k,k) (\c:A. ring_pow k c p)`]
    RING_AUTOMORPHISM_RESTRICT) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[IN_CURVE_SEMILINEAR_GROUP; qexp_arith_frob_c; FST; SND] THEN
  X_GEN_TAC `c:A` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `laurent_const k (c:A) IN ring_carrier(qexp_function_field_c k G)`
  ASSUME_TAC THENL
   [REWRITE_TAC[QEXP_FUNCTION_FIELD_C] THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
    ASM_SIMP_TAC[LAURENT_CONST; IN_UNION; IN_IMAGE] THEN
    DISJ1_TAC THEN EXISTS_TAC `c:A` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[LAURENT_COEFFMAP_CONST]);;

(* In characteristic p, x(q^p) of the coefficientwise p-th power of y        *)
(* is y^p.                                                                   *)
let LAURENT_QEXPAND_COEFFMAP_FROBENIUS = prove
 (`!(k:A ring) p y.
        field k /\ prime p /\ ring_char k = p /\
        y IN ring_carrier(laurent_field k)
        ==> laurent_qexpand k p
              (laurent_coeffmap (k,k) (\c. ring_pow k c p) y) =
            ring_pow (laurent_field k) y p`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(k,k) (\c:A. ring_pow k c p)`
  ASSUME_TAC THENL
   [MP_TAC(ISPEC `k:A ring` RING_ENDOMORPHISM_FROBENIUS) THEN
    ASM_REWRITE_TAC[ring_endomorphism];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `\c:A. ring_pow k c p`]
    RING_HOMOMORPHISM_LAURENT_COEFFMAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`] LAURENT_POW_CHAR_QEXPAND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`] LAURENT_QEXPAND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC `frb = laurent_coeffmap (k,k) (\c:A. ring_pow k c p)` THEN
  SUBGOAL_THEN
   `frb(y:((1->num)->A)#((1->num)->A)->bool) IN
    ring_carrier(laurent_field (k:A ring))`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `\c:A. ring_pow k c p`]
    LAURENT_COEFFMAP_INJECTIVE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  MP_TAC(ISPECL
   [`laurent_field(k:A ring)`; `laurent_field(k:A ring)`;
    `frb:(((1->num)->A)#((1->num)->A)->bool)->
         (((1->num)->A)#((1->num)->A)->bool)`]
   RING_HOMOMORPHISM_POW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[th; RING_POW]));;

the_interface := modcurve_qexparithfrob_saved_interface;;
