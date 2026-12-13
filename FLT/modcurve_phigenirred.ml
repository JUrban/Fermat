(* ========================================================================== *)
(* Irreducibility of the modular polynomial over Q(j) and the Fricke          *)
(* automorphisms of X_0(l) and of its full function field for l prime.       *)
(* In this file K is the field Q(j) = subfield_generated (laurent_field       *)
(* rational_field) {modular_jq rational_field} and the modular polynomial    *)
(* data c, m of level N are given as in FLT/modcurve_phi.ml                  *)
(* (MODULAR_POLYNOMIAL_DATA_MINPOLY_JQN); P is the polynomial over K with    *)
(* coefficients sum_b c a b j^b, and its irreducibility is ring_irreducible  *)
(* (poly_ring K (:1)) P.                                                     *)
(* Route: the degree of Q(j)(j(q^N)) over Q(j) is dedekind_psi N for every    *)
(* nonzero N (FLT/modcurve_eqfulldeg.ml), so the polynomial of any modular    *)
(* polynomial data is the minimal polynomial of j(q^N) over Q(j), hence       *)
(* irreducible. No new definitions.                                          *)
(* ========================================================================== *)
(* Pruned for this repository: 7 of the 9 theorems of this file are kept.    *)

let modcurve_phigenirred_saved_interface = !the_interface;;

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
needs "FLT/modcurve_eqfulldeg.ml";;
needs "FLT/modcurve_heckeprime.ml";;
type_invention_error := false;;
needs "FLT/modcurve_frickeexists.ml";;

prioritize_real();;

(* -------------------------------------------------------------------------- *)
(* EXISTS_UNIVARIATE_POLY_COEFFS: a function f from num to the carrier of a   *)
(* ring r that vanishes beyond n is the coefficient function of a univariate  *)
(* polynomial over r (general lemma).                                         *)
(* -------------------------------------------------------------------------- *)
let EXISTS_UNIVARIATE_POLY_COEFFS = prove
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
    X_GEN_TAC `m:1->num` THEN DISCH_TAC THEN EXISTS_TAC `(m:1->num) one` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN MESON_TAC[one];
      REWRITE_TAC[GSYM NOT_LT] THEN ASM_MESON_TAC[]]]);;

(* -------------------------------------------------------------------------- *)
(* MODULAR_POLYNOMIAL_DATA_POLY_EXISTS: for integer coefficients c a b        *)
(* vanishing beyond m, the polynomial P over K with coefficients sum_b c a b  *)
(* j^b exists (EXISTS_UNIVARIATE_POLY_COEFFS; the coefficients lie in K).     *)
(* -------------------------------------------------------------------------- *)
let MODULAR_POLYNOMIAL_DATA_POLY_EXISTS = prove
 (`!(c:num->num->int) m.
        (!a b. m < a \/ m < b ==> c a b = &0)
        ==> ?P. P IN ring_carrier
                  (poly_ring (subfield_generated (laurent_field
                      rational_field)
                                                 {modular_jq rational_field})
                             (:1)) /\
                (!a. coeff a P =
                     ring_sum (laurent_field rational_field) (0..m)
                      (\b. ring_mul (laurent_field rational_field)
                            (laurent_const rational_field
                              (ring_of_int rational_field (c a b)))
                            (ring_pow (laurent_field rational_field)
                              (modular_jq rational_field) b)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `rational_field` LAURENT_FIELD) THEN
  MP_TAC(ISPEC `rational_field` LAURENT_CONST) THEN
  MP_TAC(ISPEC `rational_field` MODULAR_JQ) THEN
  REWRITE_TAC[FIELD_RATIONAL_FIELD] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`subfield_generated (laurent_field rational_field)
                        {modular_jq rational_field}`;
    `\a. ring_sum (laurent_field rational_field) (0..m)
          (\b. ring_mul (laurent_field rational_field)
                (laurent_const rational_field
                  (ring_of_int rational_field ((c:num->num->int) a b)))
                (ring_pow (laurent_field rational_field)
                  (modular_jq rational_field) b))`;
    `m:num`] EXISTS_UNIVARIATE_POLY_COEFFS) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC IN_SUBRING_SUM THEN
    REWRITE_TAC[SUBRING_SUBFIELD_GENERATED] THEN
    X_GEN_TAC `b:num` THEN DISCH_TAC THEN MATCH_MP_TAC IN_SUBRING_MUL THEN
    REWRITE_TAC[SUBRING_SUBFIELD_GENERATED] THEN CONJ_TAC THENL
     [FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_INT
        th]) THEN
      MATCH_MP_TAC IN_SUBRING_INT THEN
          REWRITE_TAC[SUBRING_SUBFIELD_GENERATED];
      MATCH_MP_TAC IN_SUBRING_POW THEN
      REWRITE_TAC[SUBRING_SUBFIELD_GENERATED] THEN
      MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
      ASM_REWRITE_TAC[IN_SING]];
    X_GEN_TAC `a:num` THEN DISCH_TAC THEN REWRITE_TAC[SUBFIELD_GENERATED] THEN
    MATCH_MP_TAC RING_SUM_EQ_0 THEN X_GEN_TAC `b:num` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN `(c:num->num->int) a b = &0` SUBST1_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[RING_OF_INT_OF_NUM; RING_OF_NUM_0] THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0 th]) THEN
    MATCH_MP_TAC RING_MUL_LZERO THEN ASM_SIMP_TAC[RING_POW]]);;

(* -------------------------------------------------------------------------- *)
(* MODULAR_POLYNOMIAL_DATA_PHI_IRREDUCIBLE: for N nonzero the polynomial P of *)
(* any modular polynomial data of level N is irreducible over K. Proof: P is  *)
(* monic of degree dedekind_psi N with root j(q^N) (the steps of              *)
(* MODULAR_POLYNOMIAL_DATA_MINPOLY_JQN), the degree of K(j(q^N)) over K is    *)
(* dedekind_psi N (FINRANK_ADJOIN_JQN_EQ_DEDEKIND_PSI,                        *)
(* SUBFIELD_GENERATED_SIMPLE_ALGEBRAIC), so P is the minimal polynomial of    *)
(* j(q^N) over K (local copy of MINIMAL_POLYNOMIAL_UNIQUE_DEG of              *)
(* FLT/curveprolong.ml) and is irreducible (MINIMAL_POLYNOMIAL_IRREDUCIBLE).  *)
(* -------------------------------------------------------------------------- *)
let MODULAR_POLYNOMIAL_DATA_PHI_IRREDUCIBLE =
  let MINIMAL_POLYNOMIAL_UNIQUE_DEG = prove
   (`!(h:A->B) k l x q.
          field_extension (k,l) h /\ algebraic_over (k,l) h x /\
          q IN ring_carrier(poly_ring k (:1)) /\ monic k q /\
          poly_deg k q <= poly_deg k (minimal_polynomial (k,l) h x) /\
          poly_extend (k,l) h (\v. x) q = ring_0 l
          ==> minimal_polynomial (k,l) h x = q`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `field (k:A ring) /\ ring_homomorphism(k,l) (h:A->B) /\
                  (x:B) IN ring_carrier l`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[field_extension; algebraic_over;
                    RING_MONOMORPHISM_IMP_HOMOMORPHISM];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(q:(1->num)->A = poly_0 k)` ASSUME_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `monic k (q:(1->num)->A)` THEN
      ASM_REWRITE_TAC[monic; COEFF_POLY_0] THEN
      ASM_MESON_TAC[FIELD_IMP_NONTRIVIAL_RING; TRIVIAL_RING_10];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `x:B`; `q:(1->num)->A`]
      MINIMAL_POLYNOMIAL_DEG_LE) THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `x:B`]
      MINIMAL_POLYNOMIAL) THEN
    ASM_REWRITE_TAC[] THEN
    ABBREV_TAC `r = minimal_polynomial (k,l) (h:A->B) x` THEN
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `poly_deg k (q:(1->num)->A) = poly_deg k (r:(1->num)->A)`
    ASSUME_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_polynomial k (q:(1->num)->A) /\ ring_polynomial k (r:(1->num)->A)`
    STRIP_ASSUME_TAC THENL [ASM_REWRITE_TAC[RING_POLYNOMIAL]; ALL_TAC] THEN
    SUBGOAL_THEN
     `poly_sub k q r IN ring_carrier(poly_ring k (:1)) /\
      poly_extend (k,l) (h:A->B) (\v. x) (poly_sub k q r) = ring_0 l`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [REWRITE_TAC[GSYM RING_POLYNOMIAL] THEN
           ASM_SIMP_TAC[RING_POLYNOMIAL_SUB];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `(:1)`; `h:A->B`; `\v:1. (x:B)`]
        RING_HOMOMORPHISM_POLY_EXTEND) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun th -> ASM_SIMP_TAC[REWRITE_RULE
        [el 5 (CONJUNCTS POLY_RING_CLAUSES)] (MATCH_MP RING_HOMOMORPHISM_SUB
            th)])
      THEN ASM_SIMP_TAC[RING_SUB_REFL; RING_0];
      ALL_TAC] THEN
    ASM_CASES_TAC `poly_sub k q (r:(1->num)->A) = poly_0 k` THENL
     [MP_TAC(ISPECL [`poly_ring (k:A ring) (:1)`; `q:(1->num)->A`;
                     `r:(1->num)->A`] RING_SUB_EQ_0) THEN
      ASM_REWRITE_TAC[el 1 (CONJUNCTS POLY_RING_CLAUSES);
                      el 5 (CONJUNCTS POLY_RING_CLAUSES)] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `x:B`;
                   `poly_sub k q (r:(1->num)->A)`] MINIMAL_POLYNOMIAL_DEG_LE)
                       THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(TAUT `~p ==> p ==> q`) THEN REWRITE_TAC[NOT_LE] THEN
    MATCH_MP_TAC POLY_DEG_LT_FROM_LE THEN
    ASM_SIMP_TAC[RING_POLYNOMIAL_SUB; COEFF_POLY_SUB] THEN
    SUBGOAL_THEN `poly_deg k (poly_sub k q (r:(1->num)->A)) <= poly_deg k r`
     (fun th -> REWRITE_TAC[th]) THENL
     [MP_TAC(ISPECL [`k:A ring`; `q:(1->num)->A`; `r:(1->num)->A`]
        POLY_DEG_SUB_LE) THEN ASM_REWRITE_TAC[MAX; LE_REFL];
      ALL_TAC] THEN
    UNDISCH_TAC `monic k (q:(1->num)->A)` THEN
    UNDISCH_TAC `monic k (r:(1->num)->A)` THEN
    ASM_REWRITE_TAC[monic] THEN REPEAT DISCH_TAC THEN
    ASM_SIMP_TAC[RING_SUB_REFL; RING_1])
  in
  prove
  (`!N (c:num->num->int) m P.
          ~(N = 0) /\
          (!a b. m < a \/ m < b ==> c a b = &0) /\
          (!b. c (dedekind_psi N) b = if b = 0 then &1 else &0) /\
          (!a b. dedekind_psi N < a ==> c a b = &0) /\
          laurent_zpoly2 rational_field c m (modular_jq rational_field)
           (laurent_qexpand rational_field N (modular_jq rational_field)) =
          ring_0 (laurent_field rational_field) /\
          P IN ring_carrier
                (poly_ring (subfield_generated (laurent_field rational_field)
                                               {modular_jq rational_field})
                           (:1)) /\
          (!a. coeff a P =
               ring_sum (laurent_field rational_field) (0..m)
                (\b. ring_mul (laurent_field rational_field)
                      (laurent_const rational_field
                        (ring_of_int rational_field (c a b)))
                      (ring_pow (laurent_field rational_field)
                        (modular_jq rational_field) b)))
          ==> ring_irreducible
               (poly_ring (subfield_generated (laurent_field rational_field)
                                              {modular_jq rational_field})
                                                  (:1))
               P`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPEC `rational_field` LAURENT_FIELD) THEN
    MP_TAC(ISPEC `rational_field` LAURENT_CONST) THEN
    MP_TAC(ISPEC `rational_field` MODULAR_JQ) THEN
    REWRITE_TAC[FIELD_RATIONAL_FIELD] THEN REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `laurent_qexpand rational_field N (modular_jq rational_field) IN
      ring_carrier(laurent_field rational_field)`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[LAURENT_QEXPAND; FIELD_RATIONAL_FIELD]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!a. (!b. (c:num->num->int) a b = &0)
          ==> coeff a P = ring_0(laurent_field rational_field)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      ASM_REWRITE_TAC[RING_OF_INT_OF_NUM; RING_OF_NUM_0] THEN
      MATCH_MP_TAC RING_SUM_EQ_0 THEN GEN_TAC THEN STRIP_TAC THEN
      ASM_SIMP_TAC[RING_HOMOMORPHISM_0; RING_MUL_LZERO; RING_POW] THEN
      FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0 th]) THEN
      MATCH_MP_TAC RING_MUL_LZERO THEN ASM_SIMP_TAC[RING_POW];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `coeff (dedekind_psi N) P = ring_1(laurent_field rational_field)`
    ASSUME_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      TRANS_TAC EQ_TRANS
       `ring_sum (laurent_field rational_field) (0..m)
         (\b. if b = 0 then ring_1(laurent_field rational_field)
              else ring_0(laurent_field rational_field))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RING_SUM_EQ THEN GEN_TAC THEN DISCH_TAC THEN
        REWRITE_TAC[] THEN COND_CASES_TAC THEN
        ASM_REWRITE_TAC[ring_pow; RING_OF_INT_OF_NUM; RING_OF_NUM_1;
                        RING_OF_NUM_0] THEN
        FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0 th])
            THEN
        SIMP_TAC[LAURENT_CONST_1; FIELD_RATIONAL_FIELD] THEN
        ASM_SIMP_TAC[RING_MUL_LID; RING_MUL_LZERO; RING_POW; RING_1];
        REWRITE_TAC[RING_SUM_DELTA; IN_NUMSEG; LE_0; RING_1]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_polynomial (subfield_generated (laurent_field rational_field)
                                          {modular_jq rational_field})
       (P:(1->num)->(((1->num)->real)#((1->num)->real)->bool))`
    ASSUME_TAC THENL
     [UNDISCH_TAC
       `P IN ring_carrier
             (poly_ring (subfield_generated (laurent_field rational_field)
                                            {modular_jq rational_field})
                        (:1))` THEN
      SIMP_TAC[POLY_RING; IN_ELIM_THM];
      ALL_TAC] THEN
    SUBGOAL_THEN `dedekind_psi N <= m` ASSUME_TAC THENL
     [REWRITE_TAC[GSYM NOT_LT] THEN DISCH_TAC THEN
      UNDISCH_TAC
       `!b. (c:num->num->int) (dedekind_psi N) b = if b = 0 then &1 else &0`
           THEN
      DISCH_THEN(MP_TAC o SPEC `0`) THEN
      ASM_SIMP_TAC[INT_OF_NUM_EQ; ARITH_EQ];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `poly_deg (subfield_generated (laurent_field rational_field)
                                   {modular_jq rational_field})
       (P:(1->num)->(((1->num)->real)#((1->num)->real)->bool)) =
      dedekind_psi N`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[POLY_DEG_EQ_COEFF_EQ] THEN REWRITE_TAC[SUBFIELD_GENERATED]
         THEN
      CONJ_TAC THENL
       [GEN_TAC THEN ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN
        REWRITE_TAC[NOT_LE] THEN ASM_MESON_TAC[];
        DISJ2_TAC THEN ASM_REWRITE_TAC[] THEN
            ASM_SMT_TAC[FIELD_NONTRIVIAL]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `poly_extend (subfield_generated (laurent_field rational_field)
                                      {modular_jq rational_field},
                   laurent_field rational_field) I
       (\v:1. laurent_qexpand rational_field N (modular_jq rational_field))
           P =
      ring_0(laurent_field rational_field)`
    ASSUME_TAC THENL
     [TRANS_TAC EQ_TRANS
       `ring_sum (laurent_field rational_field) (0..m)
         (\i. ring_mul (laurent_field rational_field) (I (coeff i P))
               (ring_pow (laurent_field rational_field)
                 ((\v:1. laurent_qexpand rational_field N
                          (modular_jq rational_field)) one) i))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC POLY_EXTEND_UNIVARIATE_LE THEN ASM_REWRITE_TAC[LE_REFL]
           THEN
        ASM_SMT_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED; field_extension;
                      ring_monomorphism];
        REWRITE_TAC[I_THM] THEN ASM_REWRITE_TAC[] THEN
        UNDISCH_TAC
         `laurent_zpoly2 rational_field c m (modular_jq rational_field)
           (laurent_qexpand rational_field N (modular_jq rational_field)) =
          ring_0 (laurent_field rational_field)` THEN
        REWRITE_TAC[LAURENT_ZPOLY2]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `algebraic_over (subfield_generated (laurent_field rational_field)
                                         {modular_jq rational_field},
                      laurent_field rational_field) I
       (laurent_qexpand rational_field N (modular_jq rational_field))`
    ASSUME_TAC THENL
     [REWRITE_TAC[algebraic_over] THEN ASM_REWRITE_TAC[] THEN
      EXISTS_TAC `P:(1->num)->(((1->num)->real)#((1->num)->real)->bool)` THEN
      ASM_REWRITE_TAC[POLY_RING] THEN DISCH_THEN(fun th ->
        UNDISCH_TAC
         `coeff (dedekind_psi N) P = ring_1(laurent_field rational_field)`
             THEN
        REWRITE_TAC[th; COEFF_POLY_0; SUBFIELD_GENERATED]) THEN
      ONCE_REWRITE_TAC[EQ_SYM_EQ] THEN ASM_SIMP_TAC[FIELD_NONTRIVIAL];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `field_extension (subfield_generated (laurent_field rational_field)
                                          {modular_jq rational_field},
                       laurent_field rational_field) I`
    ASSUME_TAC THENL
     [ASM_REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`I:(((1->num)->real)#((1->num)->real)->bool)->
         (((1->num)->real)#((1->num)->real)->bool)`;
      `subfield_generated (laurent_field rational_field)
                          {modular_jq rational_field}`;
      `laurent_field rational_field`;
      `laurent_qexpand rational_field N (modular_jq rational_field)`]
     SUBFIELD_GENERATED_SIMPLE_ALGEBRAIC) THEN
    ASM_REWRITE_TAC[IMAGE_I] THEN STRIP_TAC THEN
    MP_TAC(SPEC `N:num` FINRANK_ADJOIN_JQN_EQ_DEDEKIND_PSI) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `minimal_polynomial
       (subfield_generated (laurent_field rational_field)
                           {modular_jq rational_field},
        laurent_field rational_field) I
       (laurent_qexpand rational_field N (modular_jq rational_field)) =
      P`
    (SUBST1_TAC o SYM) THENL
     [MATCH_MP_TAC MINIMAL_POLYNOMIAL_UNIQUE_DEG THEN ASM_REWRITE_TAC[] THEN
         CONJ_TAC THENL
       [REWRITE_TAC[monic; SUBFIELD_GENERATED] THEN
        UNDISCH_TAC
         `coeff (dedekind_psi N) P = ring_1(laurent_field rational_field)`
             THEN
        ASM_REWRITE_TAC[];
        ASM_SMT_TAC[LE_REFL]];
      ALL_TAC] THEN
    MATCH_MP_TAC MINIMAL_POLYNOMIAL_IRREDUCIBLE THEN ASM_REWRITE_TAC[]);;

(* -------------------------------------------------------------------------- *)
(* EXISTS_MODULAR_POLYNOMIAL_DATA_PHI_IRREDUCIBLE: for N nonzero there are    *)
(* modular polynomial data of level N with P irreducible                      *)
(* (MODULAR_POLYNOMIAL_DATA_NONEMPTY).                                        *)
(* -------------------------------------------------------------------------- *)
let EXISTS_MODULAR_POLYNOMIAL_DATA_PHI_IRREDUCIBLE = prove
 (`!N. ~(N = 0)
       ==> ?(c:num->num->int) m.
             (!a b. m < a \/ m < b ==> c a b = &0) /\
             (!b. c (dedekind_psi N) b = if b = 0 then &1 else &0) /\
             (!a b. dedekind_psi N < a ==> c a b = &0) /\
             laurent_zpoly2 rational_field c m (modular_jq rational_field)
              (laurent_qexpand rational_field N (modular_jq rational_field)) =
             ring_0 (laurent_field rational_field) /\
             (?P. P IN ring_carrier
                    (poly_ring (subfield_generated (laurent_field
                        rational_field)
                                                   {modular_jq
                                                       rational_field})
                               (:1)) /\
                  (!a. coeff a P =
                       ring_sum (laurent_field rational_field) (0..m)
                        (\b. ring_mul (laurent_field rational_field)
                              (laurent_const rational_field
                                (ring_of_int rational_field (c a b)))
                              (ring_pow (laurent_field rational_field)
                                (modular_jq rational_field) b))) /\
                  ring_irreducible
                   (poly_ring
                     (subfield_generated (laurent_field rational_field)
                                         {modular_jq rational_field}) (:1))
                   P)`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC `N:num` MODULAR_POLYNOMIAL_DATA_NONEMPTY) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `c:num->num->int` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `m:num` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`c:num->num->int`; `m:num`]
    MODULAR_POLYNOMIAL_DATA_POLY_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `P:(1->num)->(((1->num)->real)#((1->num)->real)->bool)` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MODULAR_POLYNOMIAL_DATA_PHI_IRREDUCIBLE THEN
  MAP_EVERY EXISTS_TAC [`N:num`; `c:num->num->int`; `m:num`] THEN
  ASM_REWRITE_TAC[]);;

(* -------------------------------------------------------------------------- *)
(* EXISTS_MODULAR_POLYNOMIAL_DATA_PHI_IRREDUCIBLE_EVAL_SYMM: for l prime      *)
(* there are modular polynomial data of level l with P irreducible and        *)
(* Phi(x,y) = Phi(y,x) on Q((q)) (EXISTS_MODULAR_POLYNOMIAL_DATA_EVAL_SYMM of *)
(* FLT/modcurve_heckeprime.ml).                                               *)
(* -------------------------------------------------------------------------- *)
let EXISTS_MODULAR_POLYNOMIAL_DATA_PHI_IRREDUCIBLE_EVAL_SYMM = prove
 (`!l. prime l
       ==> ?(c:num->num->int) m.
             (!a b. m < a \/ m < b ==> c a b = &0) /\
             (!b. c (dedekind_psi l) b = if b = 0 then &1 else &0) /\
             (!a b. dedekind_psi l < a ==> c a b = &0) /\
             laurent_zpoly2 rational_field c m (modular_jq rational_field)
              (laurent_qexpand rational_field l (modular_jq rational_field)) =
             ring_0 (laurent_field rational_field) /\
             (?P. P IN ring_carrier
                    (poly_ring (subfield_generated (laurent_field
                        rational_field)
                                                   {modular_jq
                                                       rational_field})
                               (:1)) /\
                  (!a. coeff a P =
                       ring_sum (laurent_field rational_field) (0..m)
                        (\b. ring_mul (laurent_field rational_field)
                              (laurent_const rational_field
                                (ring_of_int rational_field (c a b)))
                              (ring_pow (laurent_field rational_field)
                                (modular_jq rational_field) b))) /\
                  ring_irreducible
                   (poly_ring
                     (subfield_generated (laurent_field rational_field)
                                         {modular_jq rational_field}) (:1))
                   P) /\
             (!x y. x IN ring_carrier(laurent_field rational_field) /\
                    y IN ring_carrier(laurent_field rational_field)
                    ==> laurent_zpoly2 rational_field c m x y =
                        laurent_zpoly2 rational_field c m y x)`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC `l:num` EXISTS_MODULAR_POLYNOMIAL_DATA_EVAL_SYMM) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `c:num->num->int` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `m:num` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`c:num->num->int`; `m:num`]
    MODULAR_POLYNOMIAL_DATA_POLY_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `P:(1->num)->(((1->num)->real)#((1->num)->real)->bool)` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MODULAR_POLYNOMIAL_DATA_PHI_IRREDUCIBLE THEN
  MAP_EVERY EXISTS_TAC [`l:num`; `c:num->num->int`; `m:num`] THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[PRIME_0]);;

(* -------------------------------------------------------------------------- *)
(* EXISTS_FRICKE_AUT: for l prime there is a Fricke automorphism of the       *)
(* function field Q(j, j(q^l)) of X_0(l) over Q: an element of its Galois     *)
(* group swapping j and j(q^l) (EXISTS_FRICKE_AUT_OF_MODULAR_POLYNOMIAL_DATA  *)
(* of FLT/modcurve_frickeexists.ml).                                          *)
(* -------------------------------------------------------------------------- *)
let EXISTS_FRICKE_AUT = prove
 (`!l. prime l
       ==> ?s. s IN group_carrier
                 (galois_group
                   (rational_field,x0_function_field rational_field l)
                   (laurent_const rational_field)) /\
               s (modular_jq rational_field) =
               laurent_qexpand rational_field l (modular_jq rational_field) /\
               s (laurent_qexpand rational_field l
                   (modular_jq rational_field)) =
               modular_jq rational_field`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC `l:num`
    EXISTS_MODULAR_POLYNOMIAL_DATA_PHI_IRREDUCIBLE_EVAL_SYMM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC EXISTS_FRICKE_AUT_OF_MODULAR_POLYNOMIAL_DATA THEN
  MAP_EVERY EXISTS_TAC
   [`c:num->num->int`; `m:num`;
    `P:(1->num)->(((1->num)->real)#((1->num)->real)->bool)`] THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[PRIME_0]);;

(* -------------------------------------------------------------------------- *)
(* EXISTS_FRICKE_AUT_FULL: for l prime there is a Fricke automorphism of the  *)
(* full function field x0_function_field_full rational_field l over Q         *)
(* (is_fricke_aut_full of FLT/modcurve_mazurff.ml): the full field is the     *)
(* function field of X_0(l) (X0_FUNCTION_FIELD_EQ_FULL), and a * b = l forces *)
(* a = 1 or b = 1.                                                            *)
(* -------------------------------------------------------------------------- *)
let EXISTS_FRICKE_AUT_FULL = prove
 (`!l. prime l
       ==> ?s. s IN group_carrier
                 (galois_group
                   (rational_field,x0_function_field_full rational_field l)
                   (laurent_const rational_field)) /\
               is_fricke_aut_full l s`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(l = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  MP_TAC(SPEC `l:num` EXISTS_FRICKE_AUT) THEN
  ASM_SIMP_TAC[X0_FUNCTION_FIELD_EQ_FULL] THEN
  MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `s:(((1->num)->real)#((1->num)->real)->bool)->
               (((1->num)->real)#((1->num)->real)->bool)` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[is_fricke_aut_full] THEN
  MAP_EVERY X_GEN_TAC [`a:num`; `b:num`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
  SUBGOAL_THEN `a = 1 \/ b = 1` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `prime((a:num) * b)` THEN REWRITE_TAC[prime] THEN STRIP_TAC
       THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `a:num`) THEN REWRITE_TAC[divides] THEN
    ANTS_TAC THENL [MESON_TAC[]; ALL_TAC] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN DISJ2_TAC THEN
    ASM_SMT_TAC[EQ_MULT_LCANCEL; MULT_CLAUSES];
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[MULT_CLAUSES]) THEN
    ASM_SIMP_TAC[MODULAR_JQN_ONE; FIELD_RATIONAL_FIELD];
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[MULT_CLAUSES]) THEN
    ASM_SIMP_TAC[MODULAR_JQN_ONE; FIELD_RATIONAL_FIELD]]);;

the_interface := modcurve_phigenirred_saved_interface;;
