(* ========================================================================= *)
(* Factoring a modular function whose reduction vanishes, at the cusp chart. *)
(* As in FLT/modredlockernel.ml, but f is integral over v[1/j] (a monic P    *)
(* in v[X][Y] with P(1/j,f) = 0) and the modular relation has X-degree at    *)
(* most N (psi(N) - i) in Y^i. If the reduction of f vanishes then           *)
(* f = m f' with m in v, red m = 0 and f' again in the localized ring and    *)
(* integral over v[1/j].                                                     *)
(* Proof: EXISTS_EQ_CONST_MUL_OF_KERNEL_INTEGRAL_POLY_EXTEND with X = 1/j,   *)
(* the pole ring v[1/j, jN (1/j)^N] (SUBRING_GENERATED_EXISTS_MUL_POW_INV),  *)
(* the relation of EXISTS_MONIC_BIVAR_POLY_INT_COEFFS_EXPLICIT inverted by   *)
(* EXISTS_MONIC_EVAL2_INV_MUL_INV_POW_EQ_ZERO and                            *)
(* EXISTS_EQ_CONST_MUL_OF_REDHOM_EQ_ZERO.                                    *)
(* ========================================================================= *)
(* Pruned for this repository: 1 of the 4 theorems of this file is kept.     *)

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
needs "FLT/modcurve_charpredval.ml";;
type_invention_error := false;;
needs "FLT/modcurve_fibremodel.ml";;
type_invention_error := false;;
type_invention_error := false;;
needs "Library/agm.ml";;
type_invention_error := true;;

let modredlockernelinv_saved_interface = !the_interface;;

prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* Integer bivariate relations with explicit coefficients.                   *)
(* ------------------------------------------------------------------------- *)

(* The local lets mrl_ucoeffs and mrl_univle are copies of                *)
(* EXISTS_UNIVARIATE_POLY_COEFFS (FLT/modcurve_phigenirred.ml) and       *)
(* POLY_EXTEND_UNIVARIATE_LE (FLT/valuationext.ml), outside this          *)
(* closure.                                                               *)
let EXISTS_MONIC_BIVAR_POLY_INT_COEFFS_EXPLICIT =
  let mrl_ucoeffs = prove
   (`!(r:A ring) (f:num->A) n.
          (!a. f a IN ring_carrier r) /\ (!a. n < a ==> f a = ring_0 r)
          ==> ?p. p IN ring_carrier(poly_ring r (:1)) /\
                  !a. coeff a p = f a`,
    REPEAT STRIP_TAC THEN EXISTS_TAC `\x:1->num. (f:num->A) (x one)` THEN
    REWRITE_TAC[COEFF] THEN
    REWRITE_TAC[GSYM RING_POLYNOMIAL; ring_polynomial; ring_powerseries] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [GEN_TAC THEN MATCH_MP_TAC(TAUT `~p ==> p ==> q`) THEN
      REWRITE_TAC[INFINITE] THEN MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `(:1)` THEN REWRITE_TAC[FINITE_1; SUBSET_UNIV];
      MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `IMAGE (\a:num. (\v:1. a)) (0..n)` THEN
      SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG] THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_IMAGE; IN_NUMSEG; LE_0] THEN
      X_GEN_TAC `m:1->num` THEN DISCH_TAC THEN
      EXISTS_TAC `(m:1->num) one` THEN CONJ_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM] THEN MESON_TAC[one];
        REWRITE_TAC[GSYM NOT_LT] THEN ASM_MESON_TAC[]]]) in
  let mrl_univle = prove
   (`!r r' (h:A->B) x p d.
        ring_homomorphism(r,r') h /\ x one IN ring_carrier r' /\
        p IN ring_carrier (poly_ring r (:1)) /\ poly_deg r p <= d
        ==> poly_extend (r,r') h x p =
            ring_sum r' (0..d)
              (\i. ring_mul r' (h(coeff i p)) (ring_pow r' (x one) i))`,
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[POLY_EXTEND_UNIVARIATE] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_SUM_SUPERSET THEN
    REWRITE_TAC[SUBSET; IN_NUMSEG; LE_0] THEN
    CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN BETA_TAC THEN
    SUBGOAL_THEN `coeff i (p:(1->num)->A) = ring_0 r` SUBST1_TAC THENL
     [MATCH_MP_TAC COEFF_ABOVE_DEG THEN
      ASM_REWRITE_TAC[RING_POLYNOMIAL] THEN ASM_ARITH_TAC;
      ASM_SIMP_TAC[RING_HOMOMORPHISM_0; RING_MUL_LZERO; RING_POW]]) in
  prove
 (`!(a:A ring) (c:num->num->int) d n.
        ~(ring_1 a = ring_0 a) /\
        (!i j. d < i \/ d < j ==> c i j = &0) /\
        (!j. c n j = if j = 0 then &1 else &0) /\
        (!i j. n < i ==> c i j = &0)
        ==> ?P. P IN ring_carrier(poly_ring (poly_ring a (:1)) (:1)) /\
                monic (poly_ring a (:1)) P /\
                poly_deg (poly_ring a (:1)) P = n /\
                (!i j. coeff j (coeff i P) = ring_of_int a (c i j)) /\
                !(e:B ring) g X Y.
                  ring_homomorphism(a,e) g /\
                  X IN ring_carrier e /\ Y IN ring_carrier e
                  ==> poly_extend (poly_ring a (:1),e)
                        (poly_extend (a,e) g (\u:1. X)) (\u:1. Y) P =
                      ring_sum e (0..d)
                       (\i. ring_mul e
                             (ring_sum e (0..d)
                               (\j. ring_mul e (ring_of_int e (c i j))
                                      (ring_pow e X j)))
                             (ring_pow e Y i))`,
  INTRO_TAC "!a c d n; hnt hd hn hz" THEN
  SUBGOAL_THEN `n <= (d:num)` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM NOT_LT] THEN DISCH_TAC THEN
    USE_THEN "hn" (MP_TAC o SPEC `0`) THEN
    USE_THEN "hd" (MP_TAC o SPECL [`n:num`; `0`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?Q:num->(1->num)->A. !i.
      Q i IN ring_carrier(poly_ring a (:1)) /\
      !j. coeff j (Q i) = ring_of_int a (c i j)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM] THEN X_GEN_TAC `i:num` THEN
    MATCH_MP_TAC mrl_ucoeffs THEN EXISTS_TAC `d:num` THEN
    REWRITE_TAC[RING_OF_INT] THEN GEN_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC(MESON[RING_OF_INT_0]
     `(x:int) = &0 ==> ring_of_int (a:A ring) x = ring_0 a`) THEN
    USE_THEN "hd" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!i. n < i ==> (Q:num->(1->num)->A) i =
                              ring_0(poly_ring a (:1))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[POLY_RING] THEN
    ONCE_REWRITE_TAC[GSYM FUN_EQ_COEFF] THEN
    ASM_SIMP_TAC[COEFF_POLY_0; RING_OF_INT_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `(Q:num->(1->num)->A) n = ring_1(poly_ring a (:1))`
  ASSUME_TAC THENL
   [REWRITE_TAC[POLY_RING] THEN ONCE_REWRITE_TAC[GSYM FUN_EQ_COEFF] THEN
    ASM_REWRITE_TAC[COEFF_POLY_1] THEN GEN_TAC THEN
    COND_CASES_TAC THEN REWRITE_TAC[RING_OF_INT_0; RING_OF_INT_1];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`poly_ring (a:A ring) (:1)`; `Q:num->(1->num)->A`; `n:num`]
    mrl_ucoeffs) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `P:(1->num)->(1->num)->A` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `poly_deg (poly_ring a (:1)) (P:(1->num)->(1->num)->A) = n`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM LE_ANTISYM] THEN CONJ_TAC THENL
     [MATCH_MP_TAC POLY_DEG_LE_COEFF THEN CONJ_TAC THENL
       [MATCH_MP_TAC RING_POLYNOMIAL_IMP_POWERSERIES THEN
        ASM_REWRITE_TAC[RING_POLYNOMIAL];
        X_GEN_TAC `j:num` THEN ASM_REWRITE_TAC[] THEN
        REWRITE_TAC[GSYM NOT_LT] THEN
        MATCH_MP_TAC(TAUT `(q ==> p) ==> ~p ==> ~q`) THEN ASM_SIMP_TAC[]];
      REWRITE_TAC[GSYM NOT_LT] THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`poly_ring (a:A ring) (:1)`;
                     `P:(1->num)->(1->num)->A`; `n:num`] COEFF_ABOVE_DEG) THEN
      ASM_REWRITE_TAC[RING_POLYNOMIAL] THEN
      REWRITE_TAC[POLY_RING] THEN ONCE_REWRITE_TAC[GSYM FUN_EQ_COEFF] THEN
      DISCH_THEN(MP_TAC o SPEC `0`) THEN
      ASM_REWRITE_TAC[COEFF_POLY_0; COEFF_POLY_1]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[monic] THEN
  MAP_EVERY X_GEN_TAC [`e:B ring`; `g:A->B`; `X:B`; `Y:B`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism(poly_ring a (:1),e)
      (poly_extend (a,e) (g:A->B) (\u:1. X))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EXTEND THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`poly_ring (a:A ring) (:1)`; `e:B ring`;
    `poly_extend (a,e) (g:A->B) (\u:1. X)`; `\u:1. (Y:B)`;
    `P:(1->num)->(1->num)->A`; `d:num`] mrl_univle) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  MP_TAC(ISPECL
   [`a:A ring`; `e:B ring`; `g:A->B`; `\u:1. (X:B)`;
    `(Q:num->(1->num)->A) i`; `d:num`] mrl_univle) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [MATCH_MP_TAC POLY_DEG_LE_COEFF THEN
    CONJ_TAC THENL
     [ASM_MESON_TAC[RING_POLYNOMIAL_IMP_POWERSERIES; RING_POLYNOMIAL];
      ASM_REWRITE_TAC[] THEN X_GEN_TAC `j:num` THEN
      REWRITE_TAC[GSYM NOT_LT] THEN
      MATCH_MP_TAC(TAUT `(q ==> p) ==> ~p ==> ~q`) THEN DISCH_TAC THEN
      MATCH_MP_TAC(MESON[RING_OF_INT_0]
       `(x:int) = &0 ==> ring_of_int (a:A ring) x = ring_0 a`) THEN
      USE_THEN "hd" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[] THEN
  REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_INT
    (ASSUME `ring_homomorphism(a,e) (g:A->B)`)]);;

(* ------------------------------------------------------------------------- *)
(* Clearing powers of 1/j in the pole ring; subfields.                       *)
(* ------------------------------------------------------------------------- *)

the_interface := modredlockernelinv_saved_interface;;
