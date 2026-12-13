(* ========================================================================= *)
(* Roots of the modular polynomial at homomorphic images: for                *)
(* a ring homomorphism u from the base change L(X_0(N)) of the full          *)
(* modular function field to a ring A, u(jbar_N) is a root of                *)
(* Phi(u(jbar), Y).                                                          *)
(* No new definitions, overloads or infix. Numeral priority: num, pinned     *)
(* after the needs; prioritize_real at the end, then the interface is        *)
(* restored.                                                                 *)
(* ========================================================================= *)
(* Pruned for this repository: 1 of the 2 theorems of this file is kept.     *)

let modcurve_phiroot_saved_interface = !the_interface;;

type_invention_error := false;;

needs "Library/binomial.ml";;
needs "Library/iter.ml";;
needs "Library/prime.ml";;
needs "Library/pocklington.ml";;
needs "Library/wo.ml";;
needs "Library/card.ml";;
needs "Library/ringtheory.ml";;
needs "Library/matroids.ml";;
needs "Library/permutations.ml";;
needs "Library/ring_det.ml";;
needs "Library/fieldtheory.ml";;
needs "ANT/integral.ml";;
needs "ANT/ideal_arith.ml";;
needs "Library/products.ml";;
needs "ANT/algmisc.ml";;
needs "ANT/dedekind.ml";;
needs "ANT/dedekind_struct.ml";;
needs "ANT/dedekind_local.ml";;
needs "ANT/dedekind_valuation.ml";;
needs "ANT/valuation_ring.ml";;
needs "Library/frag.ml";;
needs "Library/grouptheory.ml";;
needs "Library/ring_groups.ml";;
needs "Library/modules.ml";;
needs "Library/vectorspaces.ml";;
needs "Library/pidmodules.ml";;
needs "Library/symmetric_group.ml";;
needs "Library/matrix_groups.ml";;
needs "Library/linear_algebra.ml";;
needs "Library/tensor.ml";;
needs "Algebra/localization.ml";;
needs "Algebra/algebras.ml";;
needs "Algebra/primes.ml";;
needs "Algebra/integral.ml";;
needs "Library/galois.ml";;
needs "Library/finite_fields.ml";;
needs "Algebra/completion.ml";;
needs "Algebra/primary.ml";;
needs "Algebra/artinian.ml";;
needs "Algebra/nullstellensatz.ml";;
needs "Algebra/dimension.ml";;
needs "Permutation/morelist.ml";;
needs "Permutation/permuted.ml";;
needs "Algebra/regular.ml";;
needs "Algebra/completelocal.ml";;
needs "Algebra/dvr.ml";;
needs "Library/integer.ml";;
needs "Library/isum.ml";;
needs "Library/multiplicative.ml";;
needs "Library/primitive.ml";;
needs "EC/misc.ml";;
needs "EC/weierstrass.ml";;
needs "Library/floor.ml";;
needs "ANT/ufd.ml";;
needs "ANT/integral_primes.ml";;
needs "ANT/hensel.ml";;
needs "ANT/ideal_norm.ml";;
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
needs "Algebra/kahler.ml";;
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
needs "Algebra/flatness.ml";;
needs "Multivariate/gamma.ml";;
needs "Library/agm.ml";;
needs "Examples/mangoldt.ml";;
needs "100/dirichlet.ml";;
needs "100/perfect.ml";;
needs "100/sqrt.ml";;
needs "Multivariate/lpspaces.ml";;
needs "100/fourier.ml";;
needs "FLT/modcurve_fibremodel.ml";;
needs "FLT/modcurve_jqnsep.ml";;

type_invention_error := true;;

prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* LAURENT_ZPOLY2_SUBFIELD_HOMOMORPHIC_IMAGE: a ring homomorphism u from a   *)
(* generated subfield of l((q)) takes Phi(x, y) with integer coefficients    *)
(* to the same sum of products of powers of u(x) and u(y) in A.              *)
(* ------------------------------------------------------------------------- *)

let LAURENT_ZPOLY2_SUBFIELD_HOMOMORPHIC_IMAGE = prove
 (`!(l:B ring) s (A:C ring) u (c:num->num->int) m x y.
        field l /\
        ring_homomorphism(subfield_generated (laurent_field l) s,A) u /\
        x IN ring_carrier(subfield_generated (laurent_field l) s) /\
        y IN ring_carrier(subfield_generated (laurent_field l) s)
        ==> u(laurent_zpoly2 l c m x y) =
            ring_sum A (0..m)
             (\a. ring_mul A
                   (ring_sum A (0..m)
                     (\b. ring_mul A (ring_of_int A (c a b))
                                     (ring_pow A (u x) b)))
                   (ring_pow A (u y) a))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!n. laurent_const l (ring_of_int l n) =
                    ring_of_int (laurent_field(l:B ring)) n` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o MATCH_MP LAURENT_CONST) THEN
    DISCH_THEN(MP_TAC o MATCH_MP RING_HOMOMORPHISM_RING_OF_INT) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f:num->((1->num)->B)#((1->num)->B)->bool.
        (!i. i IN 0..m
             ==> f i IN ring_carrier(subfield_generated (laurent_field l) s))
        ==> ring_sum (laurent_field l) (0..m) f IN
            ring_carrier(subfield_generated (laurent_field l) s) /\
            u(ring_sum (laurent_field l) (0..m) f) =
            ring_sum (A:C ring) (0..m)
             (\i. (u:(((1->num)->B)#((1->num)->B)->bool)->C) (f i))`
  (LABEL_TAC "sum") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`laurent_field(l:B ring)`;
                   `s:(((1->num)->B)#((1->num)->B)->bool)->bool`; `0..m`;
                   `f:num->((1->num)->B)#((1->num)->B)->bool`]
      RING_SUM_SUBFIELD_GENERATED) THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[RING_SUM] THEN
    FIRST_ASSUM(MP_TAC o ISPECL
     [`f:num->((1->num)->B)#((1->num)->B)->bool`; `0..m`] o
     MATCH_MP RING_HOMOMORPHISM_SUM) THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG; o_DEF];
    ALL_TAC] THEN
  MP_TAC(ISPEC `subfield_generated (laurent_field l)
                 (s:(((1->num)->B)#((1->num)->B)->bool)->bool)` RING_MUL) THEN
  MP_TAC(ISPEC `subfield_generated (laurent_field l)
                 (s:(((1->num)->B)#((1->num)->B)->bool)->bool)` RING_POW) THEN
  MP_TAC(ISPEC `subfield_generated (laurent_field l)
                 (s:(((1->num)->B)#((1->num)->B)->bool)->bool)`
         RING_OF_INT) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_MUL) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_POW) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_RING_OF_INT) THEN
  REWRITE_TAC[CONJUNCT2 SUBFIELD_GENERATED; RING_POW_SUBFIELD_GENERATED;
              RING_OF_INT_SUBFIELD_GENERATED] THEN
  REPEAT DISCH_TAC THEN
  REWRITE_TAC[LAURENT_ZPOLY2] THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!a:num. ring_sum (laurent_field l) (0..m)
         (\b. ring_mul (laurent_field l)
                (ring_of_int (laurent_field l) ((c:num->num->int) a b))
                (ring_pow (laurent_field l) x b)) IN
        ring_carrier(subfield_generated (laurent_field l) s) /\
        u(ring_sum (laurent_field l) (0..m)
         (\b. ring_mul (laurent_field l)
                (ring_of_int (laurent_field l) (c a b))
                (ring_pow (laurent_field(l:B ring)) x b))) =
        ring_sum (A:C ring) (0..m)
         (\b. ring_mul A (ring_of_int A (c a b)) (ring_pow A (u x) b))`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    USE_THEN "sum" (MP_TAC o SPEC
     `\b. ring_mul (laurent_field l)
           (ring_of_int (laurent_field l) ((c:num->num->int) a b))
           (ring_pow (laurent_field(l:B ring)) x b)`) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  USE_THEN "sum" (MP_TAC o SPEC
   `\a. ring_mul (laurent_field l)
         (ring_sum (laurent_field l) (0..m)
           (\b. ring_mul (laurent_field l)
                  (ring_of_int (laurent_field l) ((c:num->num->int) a b))
                  (ring_pow (laurent_field l) x b)))
         (ring_pow (laurent_field(l:B ring)) y a)`) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* MODULAR_PHI_ROOT_HOMOMORPHIC_IMAGE_JBAR: for u from the base change       *)
(* of the full modular function field of level N to A, u(jbar_N) is a        *)
(* root of Phi(u(jbar), Y) for the data (c, m) of Phi.                       *)
(* ------------------------------------------------------------------------- *)

prioritize_real();;

the_interface := modcurve_phiroot_saved_interface;;
